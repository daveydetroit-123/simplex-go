/**
 * dipsource.js
 *
 * A LIVE magnetic-dip position source for the Simplex GO web app.
 *
 * Exposes a pluggable position source with the SAME shape as the
 * browser Geolocation API, so the app can switch between GPS and the
 * magnetic field-engine without changing its update plumbing:
 *
 *   DipSource.start(onUpdate, onError)
 *       onUpdate({ lat, lon, dip, source, confidence })
 *   DipSource.stop()
 *   DipSource.available() -> { motion: boolean, reason: string }
 *   DipSource.requestPermission() -> Promise<boolean>   // call from a user tap (iOS)
 *
 * DESIGN PRINCIPLE: degrade honestly.
 *   - On Android Chrome (secure context) with the generic Magnetometer +
 *     Accelerometer sensors, we compute a real magnetic dip from the field
 *     vector vs gravity, convert dip -> magnetic latitude, and emit a
 *     LATITUDE BAND (not a unique point). Longitude is left null for the
 *     app's WMM / field_bridge step to resolve.
 *   - On iOS web, the raw 3-axis magnetometer is NOT exposed to web pages.
 *     DeviceOrientation gives only a compass heading + tilt, never the field
 *     vector, so a true magnetic dip CANNOT be computed. We detect this,
 *     report it via available().reason, and call onError so the app falls
 *     back to geolocation. We NEVER fabricate a dip.
 *
 * Dependency-free, model_id-free, framework-free. Plain ES5-compatible JS.
 */
(function (root, factory) {
  'use strict';
  var mod = factory();
  if (typeof module === 'object' && module.exports) {
    module.exports = mod;
  } else {
    root.DipSource = mod;
  }
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  var RAD2DEG = 180 / Math.PI;
  var SMOOTH_WINDOW = 8;        // moving-average window for the dip signal
  var EMIT_THROTTLE_MS = 200;   // minimum spacing between onUpdate emits

  // ---- internal state ------------------------------------------------------
  var _magSensor = null;
  var _accSensor = null;
  var _running = false;
  var _onUpdate = null;
  var _onError = null;
  var _dipBuffer = [];          // recent dip samples for moving average
  var _lastMag = null;          // {x,y,z} microtesla
  var _lastAcc = null;          // {x,y,z} m/s^2
  var _lastEmit = 0;
  var _lastKnownLon = null;     // app may set this; we echo it through

  // ---- environment probes --------------------------------------------------

  function isSecureContext() {
    return (typeof self !== 'undefined' && self.isSecureContext === true) ||
           (typeof location !== 'undefined' && location.protocol === 'https:');
  }

  function hasGenericSensors() {
    return typeof Magnetometer === 'function' &&
           typeof Accelerometer === 'function';
  }

  function isProbablyIOS() {
    if (typeof navigator === 'undefined') return false;
    var ua = navigator.userAgent || '';
    // iPadOS 13+ reports as Mac; detect via touch points.
    var iPadOS = /Macintosh/.test(ua) && (navigator.maxTouchPoints || 0) > 1;
    return /iPad|iPhone|iPod/.test(ua) || iPadOS;
  }

  function needsMotionPermissionGesture() {
    return (typeof DeviceMotionEvent !== 'undefined' &&
            typeof DeviceMotionEvent.requestPermission === 'function') ||
           (typeof DeviceOrientationEvent !== 'undefined' &&
            typeof DeviceOrientationEvent.requestPermission === 'function');
  }

  /**
   * available() -> { motion, reason }
   *   motion: true  => a real magnetic dip CAN be computed in this environment.
   *   motion: false => it cannot; reason explains why (the honest message).
   */
  function available() {
    if (typeof window === 'undefined' && typeof self === 'undefined') {
      return { motion: false, reason: 'Not a browser environment.' };
    }
    if (!isSecureContext()) {
      return {
        motion: false,
        reason: 'Sensors require a secure (HTTPS) context.'
      };
    }
    if (hasGenericSensors()) {
      return {
        motion: true,
        reason: 'Generic Magnetometer + Accelerometer sensors available.'
      };
    }
    if (isProbablyIOS()) {
      return {
        motion: false,
        reason: 'iOS web cannot read the raw magnetometer; only a compass ' +
                'heading and tilt are exposed, not the field vector. A true ' +
                'magnetic dip cannot be computed here.'
      };
    }
    return {
      motion: false,
      reason: 'No raw magnetometer access in this browser; ' +
              'a true magnetic dip cannot be computed.'
    };
  }

  // ---- iOS permission gesture ----------------------------------------------

  /**
   * requestPermission() MUST be called from a user gesture (a button tap) on
   * iOS. It triggers the DeviceMotionEvent/DeviceOrientationEvent permission
   * prompts when present. Resolves to true if granted (or not required).
   *
   * NOTE: granting motion permission on iOS still does NOT expose the raw
   * field vector, so available() may still report motion:false. We request
   * anyway so any heading-based fallback the app uses can function.
   */
  function requestPermission() {
    var requests = [];

    if (typeof DeviceMotionEvent !== 'undefined' &&
        typeof DeviceMotionEvent.requestPermission === 'function') {
      requests.push(
        DeviceMotionEvent.requestPermission().catch(function () { return 'denied'; })
      );
    }
    if (typeof DeviceOrientationEvent !== 'undefined' &&
        typeof DeviceOrientationEvent.requestPermission === 'function') {
      requests.push(
        DeviceOrientationEvent.requestPermission().catch(function () { return 'denied'; })
      );
    }

    if (requests.length === 0) {
      // No gesture-gated permission API (e.g. Android / desktop): nothing to do.
      return Promise.resolve(true);
    }

    return Promise.all(requests).then(function (results) {
      // Granted if every prompt that ran returned 'granted'.
      for (var i = 0; i < results.length; i++) {
        if (results[i] !== 'granted') return false;
      }
      return true;
    });
  }

  // ---- dip math ------------------------------------------------------------

  /**
   * Magnetic dip (inclination) = angle between the field vector and the
   * horizontal plane. The horizontal plane is the plane perpendicular to
   * gravity. With "down" defined as -accel (accelerometer measures the
   * reaction to gravity, i.e. it points up while at rest), we project the
   * field onto the gravity axis and onto the horizontal plane.
   *
   *   dip = atan2( B . downHat , |B_horizontal| )
   *
   * This is the validated method used by the field engine.
   */
  function computeDip(mag, acc) {
    // down unit vector = -acc / |acc|
    var ax = -acc.x, ay = -acc.y, az = -acc.z;
    var accMag = Math.sqrt(ax * ax + ay * ay + az * az);
    if (accMag < 1e-6) return null;
    var dx = ax / accMag, dy = ay / accMag, dz = az / accMag;

    // vertical (down) component of B
    var bDown = mag.x * dx + mag.y * dy + mag.z * dz;

    // horizontal component of B = B - (B.down)down
    var hx = mag.x - bDown * dx;
    var hy = mag.y - bDown * dy;
    var hz = mag.z - bDown * dz;
    var bHoriz = Math.sqrt(hx * hx + hy * hy + hz * hz);

    // dip positive when the field points downward into the earth (N hemis.)
    return Math.atan2(bDown, bHoriz) * RAD2DEG; // degrees
  }

  /**
   * Convert magnetic dip (inclination) to geomagnetic latitude using the
   * classic dipole relation:  tan(I) = 2 tan(lat_m)
   *   => lat_m = atan( tan(I) / 2 )
   * Returns geomagnetic latitude in DEGREES. This is a LATITUDE BAND, not a
   * unique geographic point.
   */
  function dipToMagLatitude(dipDeg) {
    var I = dipDeg / RAD2DEG;
    var latM = Math.atan(Math.tan(I) / 2);
    return latM * RAD2DEG;
  }

  function pushDip(dipDeg) {
    _dipBuffer.push(dipDeg);
    if (_dipBuffer.length > SMOOTH_WINDOW) _dipBuffer.shift();
    var sum = 0;
    for (var i = 0; i < _dipBuffer.length; i++) sum += _dipBuffer[i];
    return sum / _dipBuffer.length; // smoothed dip
  }

  // Confidence: a single dip gives only a latitude band, and the dipole
  // model is approximate. Cap modestly and reduce near the ambiguous edges.
  function confidenceFor(dipDeg, samples) {
    var fill = Math.min(1, samples / SMOOTH_WINDOW);
    // Near-vertical / near-horizontal dips are noisier for lat inversion.
    var absDip = Math.abs(dipDeg);
    var geom = 1 - Math.abs(absDip - 45) / 90; // peaks around mid dips
    if (geom < 0) geom = 0;
    var c = 0.45 * fill * (0.5 + 0.5 * geom);
    return Math.max(0.05, Math.min(0.5, c)); // band-only => cap at 0.5
  }

  // ---- sample handling -----------------------------------------------------

  function tryEmit() {
    if (!_running || !_lastMag || !_lastAcc) return;

    var now = Date.now();
    if (now - _lastEmit < EMIT_THROTTLE_MS) return;

    var dipRaw = computeDip(_lastMag, _lastAcc);
    if (dipRaw === null || !isFinite(dipRaw)) return;

    var dip = pushDip(dipRaw);
    var lat = dipToMagLatitude(dip);
    var conf = confidenceFor(dip, _dipBuffer.length);

    _lastEmit = now;

    // ----------------------------------------------------------------------
    // WMM LONGITUDE-RESOLUTION PLUGS IN HERE.
    // A single dip yields a magnetic-latitude band only; longitude is
    // undetermined. The app's field_bridge / WMM step should take this
    // { lat (band), dip } and resolve a unique { lat, lon } against the
    // World Magnetic Model (and any heading / declination it has). Until
    // then we emit lon as null (or the last-known longitude the app gave us).
    // ----------------------------------------------------------------------
    var lon = _lastKnownLon; // null unless the app set a last-known longitude

    if (typeof _onUpdate === 'function') {
      _onUpdate({
        lat: lat,
        lon: lon,
        dip: dip,
        source: 'magnetic-dip',
        confidence: conf
      });
    }
  }

  function onMagReading() {
    if (!_magSensor) return;
    _lastMag = { x: _magSensor.x, y: _magSensor.y, z: _magSensor.z };
    tryEmit();
  }

  function onAccReading() {
    if (!_accSensor) return;
    _lastAcc = { x: _accSensor.x, y: _accSensor.y, z: _accSensor.z };
    tryEmit();
  }

  // ---- lifecycle -----------------------------------------------------------

  function start(onUpdate, onError) {
    _onUpdate = onUpdate;
    _onError = onError;

    var status = available();
    if (!status.motion) {
      // Honest degradation: tell the app to fall back to geolocation.
      if (typeof _onError === 'function') {
        _onError({
          code: 'DIP_UNAVAILABLE',
          message: status.reason,
          fallback: 'geolocation'
        });
      }
      return false;
    }

    try {
      _magSensor = new Magnetometer({ frequency: 10, referenceFrame: 'device' });
      _accSensor = new Accelerometer({ frequency: 10, referenceFrame: 'device' });
    } catch (e) {
      if (typeof _onError === 'function') {
        _onError({
          code: 'SENSOR_INIT_FAILED',
          message: 'Could not construct Magnetometer/Accelerometer: ' +
                   (e && e.message ? e.message : String(e)),
          fallback: 'geolocation'
        });
      }
      _cleanup();
      return false;
    }

    _magSensor.addEventListener('reading', onMagReading);
    _accSensor.addEventListener('reading', onAccReading);
    _magSensor.addEventListener('error', onSensorError);
    _accSensor.addEventListener('error', onSensorError);

    try {
      _magSensor.start();
      _accSensor.start();
    } catch (e) {
      onSensorError({ error: e });
      return false;
    }

    _running = true;
    _dipBuffer = [];
    _lastMag = null;
    _lastAcc = null;
    _lastEmit = 0;
    return true;
  }

  function onSensorError(ev) {
    var err = (ev && ev.error) || {};
    var name = err.name || 'SensorError';
    var msg;
    if (name === 'NotAllowedError') {
      msg = 'Sensor permission denied.';
    } else if (name === 'NotReadableError') {
      msg = 'Magnetometer reported it cannot be read on this device.';
    } else {
      msg = err.message || 'Sensor error (' + name + ').';
    }
    if (typeof _onError === 'function') {
      _onError({ code: name, message: msg, fallback: 'geolocation' });
    }
    stop();
  }

  function _cleanup() {
    if (_magSensor) {
      _magSensor.removeEventListener('reading', onMagReading);
      _magSensor.removeEventListener('error', onSensorError);
      try { _magSensor.stop(); } catch (e) { /* ignore */ }
      _magSensor = null;
    }
    if (_accSensor) {
      _accSensor.removeEventListener('reading', onAccReading);
      _accSensor.removeEventListener('error', onSensorError);
      try { _accSensor.stop(); } catch (e) { /* ignore */ }
      _accSensor = null;
    }
  }

  function stop() {
    _running = false;
    _cleanup();
    _dipBuffer = [];
    _lastMag = null;
    _lastAcc = null;
  }

  // Optional: let the app feed a last-known longitude so emits can carry it
  // through until the WMM step resolves a precise lon.
  function setLastKnownLongitude(lon) {
    _lastKnownLon = (typeof lon === 'number' && isFinite(lon)) ? lon : null;
  }

  // ---- public API ----------------------------------------------------------
  return {
    start: start,
    stop: stop,
    available: available,
    requestPermission: requestPermission,
    setLastKnownLongitude: setLastKnownLongitude,
    // exposed for unit testing of the validated math
    _computeDip: computeDip,
    _dipToMagLatitude: dipToMagLatitude
  };
});
