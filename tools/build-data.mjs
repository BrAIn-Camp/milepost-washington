// Turns the raw downloads in data/raw into site/geo.json.
// Usage: node tools/build-data.mjs data/raw site/geo.json
// Sources:
//   US Census Bureau cartographic boundary files: state outlines (cb_2023_us_state_500k)
//     and city limits (cb_2023_53_place_500k).
//   US Census Bureau TIGER/Line 2023 primary and secondary roads (tl_2023_53_prisecroads).
//   OpenStreetMap via Overpass: lakes, rivers, ferry routes, place and peak positions.
//   Natural Earth 1:50m admin-1: British Columbia, as background only.
import fs from 'node:fs';

const [rawDir, outFile] = process.argv.slice(2);
const J = f => JSON.parse(fs.readFileSync(`${rawDir}/${f}`, 'utf8'));
const rd = (v, d) => +v.toFixed(d);

// ---------- geometry helpers (points are [lon, lat]) ----------
function dp(pts, tol) {
  if (pts.length < 3) return pts.slice();
  const keep = new Uint8Array(pts.length);
  keep[0] = keep[pts.length - 1] = 1;
  const stack = [[0, pts.length - 1]];
  while (stack.length) {
    const [a, b] = stack.pop();
    const [ax, ay] = pts[a], [bx, by] = pts[b];
    const dx = bx - ax, dy = by - ay, len2 = dx * dx + dy * dy;
    let worst = -1, wd = 0;
    for (let i = a + 1; i < b; i++) {
      const [px, py] = pts[i];
      let d;
      if (len2 === 0) d = Math.hypot(px - ax, py - ay);
      else {
        const t = Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / len2));
        d = Math.hypot(px - (ax + t * dx), py - (ay + t * dy));
      }
      if (d > wd) { wd = d; worst = i; }
    }
    if (wd > tol && worst > 0) { keep[worst] = 1; stack.push([a, worst], [worst, b]); }
  }
  return pts.filter((_, i) => keep[i]);
}

function clipRing(ring, [w, s, e, n]) {
  const edges = [
    [p => p[0] >= w, (a, b) => [w, a[1] + (b[1] - a[1]) * (w - a[0]) / (b[0] - a[0])]],
    [p => p[0] <= e, (a, b) => [e, a[1] + (b[1] - a[1]) * (e - a[0]) / (b[0] - a[0])]],
    [p => p[1] >= s, (a, b) => [a[0] + (b[0] - a[0]) * (s - a[1]) / (b[1] - a[1]), s]],
    [p => p[1] <= n, (a, b) => [a[0] + (b[0] - a[0]) * (n - a[1]) / (b[1] - a[1]), n]],
  ];
  let out = ring;
  for (const [inside, cut] of edges) {
    const src = out; out = [];
    for (let i = 0; i < src.length; i++) {
      const a = src[i], b = src[(i + 1) % src.length];
      const ia = inside(a), ib = inside(b);
      if (ia && ib) out.push(b);
      else if (ia && !ib) out.push(cut(a, b));
      else if (!ia && ib) { out.push(cut(a, b)); out.push(b); }
    }
    if (!out.length) return [];
  }
  return out;
}

const bboxOf = ring => {
  let w = 1e9, s = 1e9, e = -1e9, n = -1e9;
  for (const [x, y] of ring) { if (x < w) w = x; if (x > e) e = x; if (y < s) s = y; if (y > n) n = y; }
  return [w, s, e, n];
};
const span = ring => { const [w, s, e, n] = bboxOf(ring); return Math.max(e - w, n - s); };
const roundRing = (ring, d) => {
  const out = [];
  for (const [x, y] of ring) {
    const p = [rd(x, d), rd(y, d)];
    const q = out[out.length - 1];
    if (!q || q[0] !== p[0] || q[1] !== p[1]) out.push(p);
  }
  return out;
};
const lineLen = l => { let n = 0; for (let i = 1; i < l.length; i++) n += Math.hypot(l[i][0] - l[i - 1][0], l[i][1] - l[i - 1][1]); return n; };
function inRings(p, rings) {
  let inside = false;
  for (const ring of rings) {
    for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
      const a = ring[i], b = ring[j];
      if ((a[1] > p[1]) !== (b[1] > p[1]) && p[0] < (b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1]) + a[0]) inside = !inside;
    }
  }
  return inside;
}
// A point well inside a shape, for labels: the interior grid point farthest from the outline.
function pole(rings) {
  const [w, s, e, n] = bboxOf(rings.flat());
  let best = null, bd = -1;
  const N = 36;
  for (let i = 1; i < N; i++) for (let j = 1; j < N; j++) {
    const p = [w + (e - w) * i / N, s + (n - s) * j / N];
    if (!inRings(p, rings)) continue;
    let d = Infinity;
    for (const r of rings) for (const q of r) { const k = Math.hypot((q[0] - p[0]) * 0.67, q[1] - p[1]); if (k < d) d = k; }
    if (d > bd) { bd = d; best = p; }
  }
  return best ? [rd(best[0], 4), rd(best[1], 4)] : [rd((w + e) / 2, 4), rd((s + n) / 2, 4)];
}

// Join lines that share an exact end point into longer lines.
function chain(lines, digits = 6) {
  const key = p => p[0].toFixed(digits) + ',' + p[1].toFixed(digits);
  const left = new Set(lines.map((_, i) => i));
  const ends = new Map();
  const add = (k, i) => { if (!ends.has(k)) ends.set(k, []); ends.get(k).push(i); };
  lines.forEach((l, i) => { add(key(l[0]), i); add(key(l[l.length - 1]), i); });
  const takeAt = k => { const c = (ends.get(k) || []).find(i => left.has(i)); return c; };
  const out = [];
  for (const start of lines.keys()) {
    if (!left.has(start)) continue;
    left.delete(start);
    let cur = lines[start].slice();
    for (let grew = true; grew;) {
      grew = false;
      let i = takeAt(key(cur[cur.length - 1]));
      if (i != null) {
        left.delete(i);
        let nxt = lines[i];
        if (key(nxt[0]) !== key(cur[cur.length - 1])) nxt = nxt.slice().reverse();
        cur = cur.concat(nxt.slice(1)); grew = true; continue;
      }
      i = takeAt(key(cur[0]));
      if (i != null) {
        left.delete(i);
        let nxt = lines[i];
        if (key(nxt[nxt.length - 1]) !== key(cur[0])) nxt = nxt.slice().reverse();
        cur = nxt.concat(cur.slice(1)); grew = true;
      }
    }
    out.push(cur);
  }
  return out;
}

// Divided highways come as two lines side by side. Keep the longest lines whole and
// only the parts of the others that are not right beside a line already kept.
function dedupe(lines, near = 0.0035, minKeep = 0.012) {
  const cell = near;
  const grid = new Set();
  const mark = l => {
    for (let i = 1; i < l.length; i++) {
      const [ax, ay] = l[i - 1], [bx, by] = l[i];
      const n = Math.max(1, Math.ceil(Math.hypot(bx - ax, by - ay) / (cell * 0.5)));
      for (let k = 0; k <= n; k++) grid.add(Math.round((ax + (bx - ax) * k / n) / cell) + ':' + Math.round((ay + (by - ay) * k / n) / cell));
    }
  };
  const isNear = p => {
    const cx = Math.round(p[0] / cell), cy = Math.round(p[1] / cell);
    for (let dx = -1; dx <= 1; dx++) for (let dy = -1; dy <= 1; dy++) if (grid.has((cx + dx) + ':' + (cy + dy))) return true;
    return false;
  };
  const out = [];
  for (const l of lines.slice().sort((a, b) => lineLen(b) - lineLen(a))) {
    if (!grid.size) { out.push(l); mark(l); continue; }
    // densify, then split into runs that are away from kept lines
    const runs = []; let run = [];
    for (let i = 0; i < l.length; i++) {
      const far = !isNear(l[i]);
      if (far) run.push(l[i]);
      else { if (run.length) { run.push(l[i]); runs.push(run); run = []; } }
      if (!far && i + 1 < l.length && !isNear(l[i + 1])) run.push(l[i]);
    }
    if (run.length) runs.push(run);
    const keep = runs.filter(r => r.length >= 2 && lineLen(r) >= minKeep);
    for (const r of keep) out.push(r);
    for (const r of keep) mark(r);
  }
  return out;
}

// Join OSM ways (arrays of {lat, lon}) end to end into closed rings.
function stitchRings(ways) {
  const key = p => p.lon.toFixed(7) + ',' + p.lat.toFixed(7);
  const left = ways.map(w => w.slice());
  const rings = [];
  while (left.length) {
    let cur = left.pop();
    let guard = 0;
    while (key(cur[0]) !== key(cur[cur.length - 1]) && guard++ < 5000) {
      const end = key(cur[cur.length - 1]);
      const i = left.findIndex(w => key(w[0]) === end || key(w[w.length - 1]) === end);
      if (i < 0) break;
      let nxt = left.splice(i, 1)[0];
      if (key(nxt[0]) !== end) nxt = nxt.slice().reverse();
      cur = cur.concat(nxt.slice(1));
    }
    rings.push(cur.map(p => [p.lon, p.lat]));
  }
  return rings;
}

// ---------- state outlines (Census) ----------
const stateKml = fs.readFileSync(`${rawDir}/state/cb_2023_us_state_500k.kml`, 'utf8').split('<Placemark').slice(1);
const kmlRings = pm => [...pm.matchAll(/<outerBoundaryIs>[\s\S]*?<coordinates>([\s\S]*?)<\/coordinates>/g)]
  .map(m => m[1].trim().split(/\s+/).map(t => t.split(',').slice(0, 2).map(Number)));
const stateNamed = name => {
  const pm = stateKml.find(p => new RegExp(`name="NAME">${name}<`).test(p));
  if (!pm) throw new Error(name + ' not found in the state file');
  return kmlRings(pm);
};
const stateRings = stateNamed('Washington');

// Whole state, medium detail: used by regional views, the state view and the fog map.
const state = stateRings
  .filter(r => span(r) > 0.012)
  .map(r => roundRing(dp(r, 0.0013), 4))
  .filter(r => r.length >= 4);

// Seattle metro, fine detail.
const METRO = [-122.95, 47.0, -121.1, 48.15];
const land = stateRings
  .map(r => clipRing(r, METRO))
  .filter(r => r.length >= 4 && span(r) > 0.004)
  .map(r => roundRing(dp(r, 0.0005), 4))
  .filter(r => r.length >= 4);

// Neighbours, as plain background.
const AROUND = [-128.5, 43.2, -113.5, 51.2];
const outside = [];
for (const name of ['Oregon', 'Idaho', 'Montana']) {
  for (const r of stateNamed(name)) {
    const c = clipRing(r, AROUND);
    if (c.length >= 4 && span(c) > 0.05) outside.push(roundRing(dp(c, 0.006), 3));
  }
}
const ne = J('ne_admin1.geojson').features.find(f => f.properties.name === 'British Columbia');
if (!ne) throw new Error('British Columbia not found');
for (const poly of (ne.geometry.type === 'MultiPolygon' ? ne.geometry.coordinates : [ne.geometry.coordinates])) {
  const c = clipRing(poly[0].map(p => [p[0], p[1]]), AROUND);
  if (c.length >= 4 && span(c) > 0.05) outside.push(roundRing(c, 3));
}

// ---------- city limits (Census) ----------
const placeKml = fs.readFileSync(`${rawDir}/placekml/cb_2023_53_place_500k.kml`, 'utf8').split('<Placemark').slice(1);
const censusPlace = {};
for (const pm of placeKml) {
  const name = (pm.match(/name="NAME">([^<]*)</) || [])[1];
  if (name) (censusPlace[name] ||= []).push(pm);
}
const CITIES = {
  sea: 'Seattle', bel: 'Bellevue', kir: 'Kirkland', red: 'Redmond', iss: 'Issaquah', mer: 'Mercer Island', med: 'Medina',
  ren: 'Renton', ken: 'Kenmore', new: 'Newcastle', sam: 'Sammamish', bot: 'Bothell', woo: 'Woodinville', snq: 'Snoqualmie', nbd: 'North Bend',
  eve: 'Everett', lyn: 'Lynnwood', edm: 'Edmonds', sho: 'Shoreline', bur: 'Burien', knt: 'Kent', aub: 'Auburn', fed: 'Federal Way',
  tac: 'Tacoma', puy: 'Puyallup', oly: 'Olympia',
  bai: 'Bainbridge Island', bre: 'Bremerton', pou: 'Poulsbo', sil: 'Silverdale', por: 'Port Orchard', kin: 'Kingston', vas: 'Vashon', gig: 'Gig Harbor',
  mon: 'Monroe', gol: 'Gold Bar', lea: 'Leavenworth', cle: 'Cle Elum', ell: 'Ellensburg', enu: 'Enumclaw',
  wen: 'Wenatchee', che: 'Chelan', van: 'Vantage', mos: 'Moses Lake', yak: 'Yakima', ric: 'Richland', kew: 'Kennewick', pas: 'Pasco', oma: 'Omak',
  spo: 'Spokane', spv: 'Spokane Valley', chy: 'Cheney', rit: 'Ritzville', pul: 'Pullman', cla: 'Clarkston', wal: 'Walla Walla', cov: 'Colville',
  muk: 'Mukilteo', mar: 'Marysville', mtv: 'Mount Vernon', ana: 'Anacortes', oak: 'Oak Harbor', fri: 'Friday Harbor', bhm: 'Bellingham',
  bla: 'Blaine', grf: 'Granite Falls', win: 'Winthrop',
  ptt: 'Port Townsend', seq: 'Sequim', pan: 'Port Angeles', for: 'Forks', abe: 'Aberdeen', ocs: 'Ocean Shores', she: 'Shelton',
  cen: 'Centralia', lon: 'Longview', vnc: 'Vancouver', ste: 'Stevenson', gdl: 'Goldendale', lbe: 'Long Beach',
};
const statePlaces = J('wa_places.json').elements;
const shapes = {}, places = {};
const notes = [];
for (const [id, name] of Object.entries(CITIES)) {
  const pms = censusPlace[name];
  if (!pms || pms.length !== 1) throw new Error(`City limits: expected one "${name}", found ${pms ? pms.length : 0}`);
  const full = kmlRings(pms[0]);
  const big = Math.max(...full.map(span));
  // Some cities own detached land well outside town (Everett's watershed, for one). Keep only what touches or
  // sits close to the main body, so the shape on the map is the city people mean.
  const main = bboxOf(full.find(r => span(r) === big));
  const apart = r => { const b = bboxOf(r); return Math.max(b[0] - main[2], main[0] - b[2], 0) * 0.67 + Math.max(b[1] - main[3], main[1] - b[3], 0); };
  const dropped = full.filter(r => span(r) >= 0.006 && apart(r) > 0.015).length;
  if (dropped) notes.push(`${name}: left out ${dropped} detached piece(s) of the city limits`);
  const rings = full.filter(r => span(r) >= Math.min(0.006, big) && apart(r) <= 0.015).map(r => roundRing(dp(r, 0.0006), 4)).filter(r => r.length >= 4);
  shapes[id] = rings;
  const [w, s, e, n] = bboxOf(full.flat());
  const m = 0.01;
  const rank = { city: 0, town: 1, village: 2, hamlet: 3 };
  const hits = statePlaces.filter(p => p.tags.name === name && p.lon >= w - m && p.lon <= e + m && p.lat >= s - m && p.lat <= n + m)
    .sort((a, b) => rank[a.tags.place] - rank[b.tags.place]);
  if (hits.length) places[id] = [rd(hits[0].lon, 4), rd(hits[0].lat, 4)];
  else { places[id] = pole(full.filter(r => span(r) === big)); notes.push(`no OSM place node for ${name}; used the middle of its city limits`); }
  if (hits.length > 1) notes.push(`${name}: ${hits.length} OSM nodes, took the ${hits[0].tags.place}`);
}

// ---------- lakes (OSM) ----------
const lakes = [];
const metroLakeIds = { 'Lake Washington': 'lkwa', 'Lake Sammamish': 'lksa', 'Lake Union': 'lkun' };
for (const el of J('lakes.json').elements) {
  const id = metroLakeIds[el.tags.name];
  if (!id || el.type !== 'relation') continue;
  const outer = stitchRings(el.members.filter(m => m.role === 'outer' && m.geometry).map(m => m.geometry));
  const inner = stitchRings(el.members.filter(m => m.role === 'inner' && m.geometry).map(m => m.geometry));
  const rings = [...outer.filter(r => span(r) > 0.01), ...inner.filter(r => span(r) > 0.006)].map(r => roundRing(dp(r, 0.0004), 4));
  lakes.push({ id, rings });
}
const bigLakeIds = { 'Lake Chelan': 'lkch', 'Moses Lake': 'lkmo', 'Banks Lake': 'lkba', 'Lake Roosevelt': 'lkro', 'Ross Lake': 'lkrs',
  'Diablo Lake': 'lkdi', 'Keechelus Lake': 'lkke', 'Kachess Lake': 'lkka', 'Cle Elum Lake': 'lkce', 'Lake Crescent': 'lkcr',
  'Lake Whatcom': 'lkwh', 'Potholes Reservoir': 'lkpo', 'Ozette Lake': 'lkoz', 'Lake Quinault': 'lkqu', 'Riffe Lake': 'lkri',
  'Baker Lake': 'lkbk', 'Lake Wenatchee': 'lkwe', 'Lake Cushman': 'lkcu' };
const bigLakes = {};
for (const el of J('wa_lakes.json').elements) {
  const id = bigLakeIds[el.tags.name];
  if (!id || el.type !== 'relation') continue;
  const outer = stitchRings(el.members.filter(m => m.role === 'outer' && m.geometry).map(m => m.geometry));
  const big = Math.max(...outer.map(span));
  const tol = id === 'lkro' ? 0.0025 : id === 'lkdi' ? 0.0006 : 0.0012;
  const rings = outer.filter(r => span(r) > big * 0.25).map(r => roundRing(dp(r, tol), 4)).filter(r => r.length >= 4);
  if (!bigLakes[id] || big > bigLakes[id].big) bigLakes[id] = { id, rings, big };
}
for (const l of Object.values(bigLakes)) lakes.push({ id: l.id, rings: l.rings });
for (const id of Object.values(bigLakeIds)) if (!bigLakes[id]) notes.push('lake missing: ' + id);

// ---------- rivers (OSM) ----------
const riverIds = { 'Columbia River': 'col', 'Snake River': 'snk', 'Yakima River': 'yki', 'Skagit River': 'skg', 'Spokane River': 'spr' };
const riverWays = {};
for (const w of J('wa_rivers.json').elements) {
  const id = riverIds[w.tags.name];
  if (id && w.geometry) (riverWays[id] ||= []).push(w.geometry.map(p => [p.lon, p.lat]));
}
const rivers = Object.entries(riverWays).map(([id, ways]) => ({
  id, lines: chain(ways, 7).filter(l => lineLen(l) > 0.03).map(l => roundRing(dp(l, 0.0018), 3)).filter(l => l.length >= 2),
}));

// ---------- ferries (OSM) ----------
const ferryNames = { 'Seattle–Bainbridge Ferry': 'fy_bai', 'Seattle-Bremerton Ferry': 'fy_bre', 'Edmonds - Kingston Ferry': 'fy_kin',
  'Fauntleroy - Vashon Island Ferry': 'fy_vas', 'Vashon Island - Southworth Ferry': 'fy_sou', 'Mukilteo-Clinton Ferry': 'fy_cli',
  'Port Townsend-Coupeville Ferry': 'fy_cou', 'Anacortes ↔ Friday Harbor': 'fy_fri', 'Point Defiance-Tahlequah Ferry': 'fy_tah',
  'Port Angeles ↔ Victoria': 'fy_vic' };
const ferryBest = {};
for (const w of J('wa_ferries.json').elements) {
  const id = ferryNames[w.tags.name];
  if (!id) continue;
  const line = w.geometry.map(p => [p.lon, p.lat]);
  if (!ferryBest[id] || lineLen(line) > lineLen(ferryBest[id])) ferryBest[id] = line;
}
const ferries = Object.entries(ferryBest).map(([id, l]) => ({ id, lines: [roundRing(dp(l, 0.0008), 4)] }));
for (const id of Object.values(ferryNames)) if (!ferryBest[id]) notes.push('ferry missing: ' + id);

// ---------- highways (TIGER/Line) ----------
// TIGER names the same route several ways ("State Rte 3", "State Hwy 3 NW", "W State Hwy 16"),
// and files a few US routes under "State Rte". Work out the route number and keep the ones wanted.
const WANT = new Set(['i5', 'i90', 'i405', 'i82', 'i182', 'i205', 'us2', 'us12', 'us97', 'us101', 'us195', 'us395',
  'sr520', 'sr20', 'sr16', 'sr3', 'sr14', 'sr18', 'sr167', 'sr522', 'sr8', 'sr104', 'sr305', 'sr525', 'sr410', 'sr17', 'sr26',
  'sr28', 'sr542', 'sr530', 'sr92', 'sr9', 'sr970']);
const US = new Set(['2', '12', '97', '101', '195', '395']);
function roadIds(name) {
  if (name === 'Hood Canal Floating Brg') return ['sr104'];
  if (/\b(Alt|Bus|Spr|Byp|Expy)\b/.test(name)) return [];
  let m = name.match(/^I- (\d+)$/);
  if (m) return ['i' + m[1]];
  m = name.match(/^(?:[NSEW]{1,2} )?(?:US Hwy|State Rte|State Hwy|Hwy) (\d+(?:\/\d+)?)(?: [NSEW]{1,2})?$/);
  if (!m) return [];
  return m[1].split('/').map(n => (US.has(n) ? 'us' : 'sr') + n);
}
const shp = fs.readFileSync(`${rawDir}/prisec/tl_2023_53_prisecroads.shp`);
const dbf = fs.readFileSync(`${rawDir}/prisec/tl_2023_53_prisecroads.dbf`);
const nrec = dbf.readUInt32LE(4), hlen = dbf.readUInt16LE(8), rlen = dbf.readUInt16LE(10);
const fields = [];
for (let o = 32; dbf[o] !== 0x0d; o += 32) fields.push({ name: dbf.toString('latin1', o, o + 11).replace(/\0.*$/, ''), len: dbf[o + 16] });
const byRoad = {}, seenNames = {};
let off = 100;
for (let i = 0; i < nrec; i++) {
  let o = hlen + i * rlen + 1; const rec = {};
  for (const f of fields) { rec[f.name] = dbf.toString('latin1', o, o + f.len).trim(); o += f.len; }
  const clen = shp.readInt32BE(off + 4) * 2;
  const body = off + 8;
  off = body + clen;
  seenNames[rec.FULLNAME] = (seenNames[rec.FULLNAME] || 0) + 1;
  const ids = roadIds(rec.FULLNAME).filter(x => WANT.has(x));
  if (!ids.length || shp.readInt32LE(body) !== 3) continue;
  const nParts = shp.readInt32LE(body + 36), nPts = shp.readInt32LE(body + 40);
  const partAt = k => (k < nParts ? shp.readInt32LE(body + 44 + 4 * k) : nPts);
  const p0 = body + 44 + 4 * nParts;
  for (let k = 0; k < nParts; k++) {
    const line = [];
    for (let j = partAt(k); j < partAt(k + 1); j++) line.push([shp.readDoubleLE(p0 + 16 * j), shp.readDoubleLE(p0 + 16 * j + 8)]);
    if (line.length >= 2) for (const id of ids) (byRoad[id] ||= []).push(line);
  }
}
const roads = [];
for (const id of WANT) {
  if (!byRoad[id]) { notes.push('road missing: ' + id); continue; }
  const metro = ['i405', 'sr520', 'sr522', 'sr167', 'sr18'].includes(id);
  const kept = dedupe(chain(byRoad[id]));
  const lines = chain(kept).map(l => roundRing(dp(l, metro ? 0.0004 : 0.0007), 4)).filter(l => l.length >= 2);
  roads.push({ id, lines });
}

// ---------- other positions ----------
const metroPlaces = J('places.json').elements;
const osmPlace = name => {
  const m = metroPlaces.filter(p => p.tags.name === name);
  if (m.length !== 1) throw new Error(`Expected one "${name}", found ${m.length}`);
  return [rd(m[0].lon, 4), rd(m[0].lat, 4)];
};
const peakEls = J('peaks.json').elements;
const osmPeak = name => {
  const m = peakEls.filter(p => p.tags.name === name);
  if (m.length !== 1) throw new Error(`Expected one peak "${name}", found ${m.length}`);
  return [rd(m[0].lon, 4), rd(m[0].lat, 4)];
};
const lakePt = id => pole(lakes.find(l => l.id === id).rings.slice(0, 1));

Object.assign(places, {
  ihl: osmPlace('Issaquah Highlands'),
  cap: osmPlace('Capitol Hill'),
  bal: osmPlace('Ballard'),
  wse: osmPlace('West Seattle'),
  // From OSM lookups: university, bay, bridges, airport, dam, capes, passes, summits.
  uw: [-122.3047, 47.6569],
  elb: [-122.3759, 47.6119],
  b90: [-122.2705, 47.5899],
  b520: [-122.2650, 47.6410],
  sta: [-122.3084, 47.4475],
  tnb: [-122.5509, 47.2688],
  hcb: [-122.6240, 47.8596],
  dec: [-122.6446, 48.4062],
  gcd: [-118.9810, 47.9575],
  pfa: [-118.2237, 46.6634],
  hur: [-123.4990, 47.9691],
  cfl: [-124.7258, 48.3855],
  pst: [-121.0892, 47.7456],
  psn: [-121.4121, 47.4252],
  pbl: [-120.5783, 47.3349],
  pwa: [-120.6542, 48.5236],
  pwh: [-121.3893, 46.6387],
  rai: [-121.7575, 46.8522],
  bak: [-121.8146, 48.7768],
  hel: [-122.1955, 46.1914],
  ada: [-121.4910, 46.2024],
  mol: [-123.7109, 47.8012],
  msp: [-117.1141, 47.9213],
  // Hand-placed: no single OSM point, or outside the downloaded area.
  den: [-122.3370, 47.6175],
  lkwa: [-122.2450, 47.7000],
  lksa: [-122.0880, 47.5800],
  lkun: [-122.3330, 47.6390],
  pug: [-122.4500, 47.6900],
  gor: [-119.9965, 47.1010],
  whi: [-122.5900, 48.1300],
  cda: [-116.7805, 47.6777],
  pdx: [-122.6765, 45.5231],
  // Lake label points, worked out from the lake shapes.
  lkch: lakePt('lkch'), lkke: lakePt('lkke'), lkdi: lakePt('lkdi'), lkcr: lakePt('lkcr'),
  // Peaks (OSM).
  cou: osmPeak('Cougar Mountain (Anti-Aircraft Peak)'),
  squ: osmPeak('Squak Mountain Central Peak'),
  tig: osmPeak('West Tiger #1'),
  // Hikes: summit, lake or trailhead positions from OSM.
  h_rat: [-121.7785, 47.4360],
  h_si: osmPeak('Mount Si / q̓əlbc̓'),
  h_ten: [-121.7081, 47.5021],
  h_mail: osmPeak('Mailbox Peak'),
  h_mason: [-121.5514, 47.4236],
  h_def: osmPeak('Mount Defiance'),
  h_tal: [-121.5187, 47.4151],
  h_gran: osmPeak('Granite Mountain'),
  h_snow: [-121.4566, 47.4666],
  h_snoq: osmPeak('Snoqualmie Mountain'),
  h_wal: [-121.6790, 47.8669],
  h_ser: [-121.5696, 47.7855],
  h_big4: [-121.5192, 48.0541],
  h_l22: [-121.7642, 48.0641],
  h_diab: [-121.1086, 48.7008],
  h_ici: [-120.6808, 47.5688],
  h_iron: [-120.7289, 47.3681],
});

const out = { state, land, outside, lakes, rivers, roads, ferries, shapes, places };
fs.writeFileSync(outFile, JSON.stringify(out));

const count = rings => rings.reduce((n, r) => n + r.length, 0);
const size = v => JSON.stringify(v).length;
console.log('state rings', state.length, 'pts', count(state), size(state));
console.log('land rings', land.length, 'pts', count(land), size(land));
console.log('outside rings', outside.length, 'pts', count(outside), size(outside));
console.log('lakes', lakes.length, lakes.map(l => l.id + ':' + count(l.rings)).join(' '), size(lakes));
console.log('rivers', rivers.map(r => `${r.id}:${r.lines.length}/${count(r.lines)}`).join(' '), size(rivers));
console.log('ferries', ferries.map(f => `${f.id}:${count(f.lines)}`).join(' '), size(ferries));
console.log('roads', roads.map(r => `${r.id}:${r.lines.length}/${count(r.lines)}`).join(' '), size(roads));
console.log('shapes', Object.keys(shapes).length, 'pts', Object.values(shapes).reduce((n, r) => n + count(r), 0), size(shapes));
console.log('places', Object.keys(places).length);
for (const n of notes) console.log('note:', n);
if (process.argv.includes('--names')) console.log(Object.entries(seenNames).filter(([k]) => /^(I-|US Hwy|State Rte)/.test(k)).map(([k, v]) => k + ':' + v).join(' | '));
console.log('bytes', fs.statSync(outFile).size);
