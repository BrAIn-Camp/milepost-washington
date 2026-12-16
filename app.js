/* Milepost Washington: game logic.
   Sections: helpers, geometry, map, saved progress, scheduling, question types, screens.
   What the game teaches lives in content.js. Map shapes and positions come from geo.json
   (built by tools/build-data.mjs from Census, TIGER and OpenStreetMap data). */
(() => {
'use strict';

/* ================= helpers ================= */
const $ = (sel, el = document) => el.querySelector(sel);
const NS = 'http://www.w3.org/2000/svg';
function build(el, attrs, kids) {
  for (const k in attrs || {}) {
    const v = attrs[k];
    if (v == null || v === false) continue;
    if (k === 'text') el.textContent = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else el.setAttribute(k, v === true ? '' : v);
  }
  for (const kid of kids.flat(3)) {
    if (kid == null || kid === false) continue;
    el.append(kid.nodeType ? kid : document.createTextNode(String(kid)));
  }
  return el;
}
const h = (tag, attrs, ...kids) => build(document.createElement(tag), attrs, kids);
const s = (tag, attrs, ...kids) => build(document.createElementNS(NS, tag), attrs, kids);
const shuffle = arr => { const a = arr.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
const pick = arr => arr[Math.floor(Math.random() * arr.length)];
const cap = t => t.charAt(0).toUpperCase() + t.slice(1);
const fmt = mi => (mi < 10 ? mi.toFixed(1) : String(Math.round(mi)));
const today = () => Math.floor((Date.now() - new Date().getTimezoneOffset() * 60000) / 86400000);

/* ================= content (filled in at start) ================= */
let VIEWS, P, MYPINS, ROADS, MINOR, WATER_Z, IDEAS, LINKS, TRIPS, FACTS, MCS, CHAPTERS;
let HIKES = [], RKEYS = [], VORDER = [], METRO = [];
const placeCh = {}, roadCh = {};
const TYPE_LABEL = { pin: 'Pin drop', name: 'Name that dot', side: 'Which side?', band: 'Between the bridges', dir: 'Compass',
  near: 'Closer or farther', roadname: 'Name that road', roadpick: 'Find the road', link: 'Which road?', trip: 'Road trip',
  fact: 'True or false', idea: 'The big picture', meetroad: 'New road', mc: 'Which one?' };
const SIDE = { w: ['Seattle side', 'west of the lake'], e: ['Eastside', 'east of the lake'], n: ['North tip', 'top of the lake'], s: ['South tip', 'bottom of the lake'] };
const BAND = { north: 'North of 520', mid: 'Between the bridges', south: 'South of I-90' };
const nm = id => P[id].short || (P[id].the ? 'the ' + P[id].name : P[id].name);
const isPt = id => { const p = P[id]; return !!p && p.kind !== 'water' && !p.line && !p.river; };
const isLine = id => !!(P[id].line || P[id].river);

/* ================= geometry ================= */
let GEO = null, G = null;
const COS = Math.cos(47.6 * Math.PI / 180), K = 1000, MI = 69.05 / K; // miles per map unit
const X = lon => (lon + 122.2) * COS * K;
const Y = lat => (47.6 - lat) * K;
const proj = p => [X(p[0]), Y(p[1])];
const unproj = (x, y) => [x / (COS * K) - 122.2, 47.6 - y / K];
const miles = (a, b) => Math.hypot((a[0] - b[0]) * COS, a[1] - b[1]) * 69.05;
const bearing = (a, b) => (Math.atan2((b[0] - a[0]) * COS, b[1] - a[1]) * 180 / Math.PI + 360) % 360;
const DIRS = ['north', 'north-east', 'east', 'south-east', 'south', 'south-west', 'west', 'north-west'];
const DIRS_SHORT = ['N', 'NE', 'E', 'SE', 'S', 'SW', 'W', 'NW'];
const dirName = deg => DIRS[Math.round(deg / 45) % 8];
const pathOf = (rings, close) => rings.map(r => 'M' + r.map(p => X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1)).join('L') + (close ? 'Z' : '')).join('');
const inBox = (p, b, m = 0) => p[0] >= b[0] + m && p[0] <= b[2] - m && p[1] >= b[1] + m * COS && p[1] <= b[3] - m * COS;
function inRing(p, ring) {
  let inside = false;
  for (let i = 0, j = ring.length - 1; i < ring.length; j = i++) {
    const a = ring[i], b = ring[j];
    if ((a[1] > p[1]) !== (b[1] > p[1]) && p[0] < (b[0] - a[0]) * (p[1] - a[1]) / (b[1] - a[1]) + a[0]) inside = !inside;
  }
  return inside;
}
const inRings = (p, rings) => rings.reduce((n, r) => n + (inRing(p, r) ? 1 : 0), 0) % 2 === 1;
const onLand = p => GEO.land.some(r => inRing(p, r));
const lakeOf = id => GEO.lakes.find(l => l.id === id);
const inLake = (id, p) => inRings(p, lakeOf(id).rings);
const inAnyLake = p => ['lkwa', 'lksa', 'lkun'].some(id => inLake(id, p));
const inShape = (id, p) => !!GEO.shapes[id] && GEO.shapes[id].some(r => inRing(p, r));
// Distance from a point to a set of lines (already projected), and the nearest point on them.
function nearestOn(lines, p) {
  const [px, py] = proj(p);
  let best = Infinity, bx = 0, by = 0;
  for (const line of lines) {
    for (let i = 1; i < line.length; i++) {
      const [ax, ay] = line[i - 1], [cx, cy] = line[i];
      const dx = cx - ax, dy = cy - ay, l2 = dx * dx + dy * dy;
      const t = l2 ? Math.max(0, Math.min(1, ((px - ax) * dx + (py - ay) * dy) / l2)) : 0;
      const qx = ax + t * dx, qy = ay + t * dy, d = Math.hypot(px - qx, py - qy);
      if (d < best) { best = d; bx = qx; by = qy; }
    }
  }
  return { d: best * MI, pt: unproj(bx, by) };
}
const roadLines = {}, roadPath = {}, featLines = {}, shieldPts = {};
const milesToRoad = (id, p) => nearestOn(roadLines[id], p).d;
// The lines of a long feature (a river, a channel, an island's spine), as [lon, lat] and projected.
function feature(id) {
  if (!featLines[id]) {
    const p = P[id];
    const ll = p.river ? GEO.rivers.find(r => r.id === p.river).lines : [p.line];
    featLines[id] = { ll, xy: ll.map(l => l.map(proj)) };
  }
  return featLines[id];
}
const lakeXY = {};
const lakeEdge = id => lakeXY[id] || (lakeXY[id] = lakeOf(id).rings.map(r => r.concat([r[0]]).map(proj)));

function viewFor(ids, margin = 0.012, pool = VORDER) {
  const pts = ids.map(i => (typeof i === 'string' ? G[i] : i));
  for (const v of pool) {
    const m = margin * Math.max(1, (v.box[2] - v.box[0]) / 0.6);
    if (pts.every(p => inBox(p, v.box, m))) return v;
  }
  return pool === METRO ? VIEWS.wide : VIEWS.state;
}
// The map a place is normally asked on: the smallest metro map for chapters 1 and 2, the chapter's own map after that.
function homeView(id) {
  const ci = placeCh[id];
  if (ci >= 2) return VIEWS[CHAPTERS[ci].view];
  return viewFor([id], 0.012, ci == null ? VORDER : METRO);
}
const roadSeen = {};
function roadInView(id, view) {
  const k = id + ':' + view.name;
  if (!(k in roadSeen)) roadSeen[k] = GEO.roads.find(r => r.id === id).lines.some(l => l.some(p => inBox(p, view.box)));
  return roadSeen[k];
}

/* ================= map ================= */
function shieldG(id) {
  const r = ROADS[id], small = r.num.length > 2;
  if (r.type === 'I') {
    return s('g', {},
      s('path', { class: 'sh-i', d: 'M-11,-10 Q-5.5,-8.2 0,-11.5 Q5.5,-8.2 11,-10 Q14,2 0,12.5 Q-14,2 -11,-10Z' }),
      s('path', { class: 'sh-r', d: 'M-10.2,-8.9 Q-5.5,-7.2 0,-10.3 Q5.5,-7.2 10.2,-8.9 L10.8,-4.4 L-10.8,-4.4Z' }),
      s('text', { class: 'sh-t', x: 0, y: 5.4, 'text-anchor': 'middle', 'font-size': small ? 8.4 : 10.5, text: r.num }));
  }
  if (r.type === 'U') {
    return s('g', {},
      s('path', { class: 'sh-u', d: 'M-11.5,-10.5 Q-5.5,-8.3 0,-11.5 Q5.5,-8.3 11.5,-10.5 Q14.5,0 9,7 Q4.5,10.8 0,12.5 Q-4.5,10.8 -9,7 Q-14.5,0 -11.5,-10.5Z' }),
      s('text', { class: 'sh-t dark', x: 0, y: 4.2, 'text-anchor': 'middle', 'font-size': small ? 8.6 : 11, text: r.num }));
  }
  return s('g', {},
    s('rect', { class: 'sh-s', x: -13, y: -8.5, width: 26, height: 17, rx: 8.5 }),
    s('text', { class: 'sh-t dark', x: 0, y: 3.8, 'text-anchor': 'middle', 'font-size': 10, text: r.num }));
}
const shieldIcon = id => s('svg', { width: 40, height: 34, viewBox: '-16 -14 32 28', 'aria-hidden': 'true' }, shieldG(id));

function createMap(host) {
  const svg = s('svg', { class: 'map', role: 'img', 'aria-label': 'Map of Washington state' });
  const gLand = s('g'), gShape = s('g'), gWater = s('g'), gGrat = s('g', { class: 'grat' }), gRoads = s('g'), gDyn = s('g'), gScale = s('g', { class: 'scale' });
  const zoomed = [];
  const put = (g, zs, el) => { g.append(el); zoomed.push({ el, zs }); return el; };
  gLand.append(s('path', { class: 'land-out', d: pathOf(GEO.outside, true) }));
  put(gLand, '2', s('path', { class: 'land', d: pathOf(GEO.land, true) }));
  put(gLand, '01', s('path', { class: 'land', d: pathOf(GEO.state, true) }));
  for (const r of GEO.rivers) put(gWater, WATER_Z[r.id] || '1', s('path', { class: 'river' + (WATER_Z[r.id] ? ' main' : ''), d: pathOf(r.lines, false) }));
  const lakePath = {};
  for (const l of GEO.lakes) {
    lakePath[l.id] = pathOf(l.rings, true);
    put(gWater, WATER_Z[l.id] || '1', s('path', { class: 'lake', d: lakePath[l.id], 'fill-rule': 'evenodd' }));
  }
  const ferryPath = {};
  for (const f of GEO.ferries) { ferryPath[f.id] = pathOf(f.lines, false); put(gRoads, '12', s('path', { class: 'ferry', d: ferryPath[f.id] })); }
  for (const major of [false, true]) {
    for (const r of GEO.roads) {
      if (!!ROADS[r.id] !== major) continue;
      const zs = major ? ROADS[r.id].zs : MINOR[r.id];
      if (!zs) continue;
      put(gRoads, zs, s('path', { class: 'road-case' + (major ? '' : ' minor'), d: roadPath[r.id] }));
      put(gRoads, zs, s('path', { class: 'road' + (major ? '' : ' minor'), d: roadPath[r.id] }));
    }
  }
  svg.append(gLand, gShape, gWater, gGrat, gRoads, gDyn, gScale);
  host.append(svg);

  let view = VIEWS.lake, scene = null, clickFn = null, u = 1, vis = { x0: 0, y0: 0, w: 1, h: 1 };

  function fit() {
    const [w, so, e, n] = view.box;
    const x0 = X(w), y0 = Y(n), vw = X(e) - x0, vh = Y(so) - y0;
    svg.setAttribute('viewBox', `${x0} ${y0} ${vw} ${vh}`);
    const r = host.getBoundingClientRect();
    const pw = Math.max(r.width, 10), ph = Math.max(r.height, 10);
    u = Math.max(vw / pw, vh / ph);
    vis = { x0: x0 - (pw * u - vw) / 2, y0: y0 - (ph * u - vh) / 2, w: pw * u, h: ph * u };
    const z = String(view.z);
    for (const o of zoomed) o.el.style.display = o.zs.includes(z) ? '' : 'none';
  }
  const dms = v => { const m = Math.round(Math.abs(v) * 60); return `${Math.floor(m / 60)}°${String(m % 60).padStart(2, '0')}′`; };
  function drawFrame() {
    gGrat.replaceChildren(); gScale.replaceChildren();
    const [lonA, latA] = unproj(vis.x0, vis.y0 + vis.h), [lonB, latB] = unproj(vis.x0 + vis.w, vis.y0);
    // Grid lines at least 64 px apart, so their labels never run together on a narrow screen.
    const step = [0.1, 0.2, 0.5, 1, 2].find(st => st * COS * K / u >= 64) || 2;
    for (let i = Math.ceil(lonA / step); i * step < lonB; i++) {
      const x = X(i * step);
      gGrat.append(s('line', { x1: x, y1: vis.y0, x2: x, y2: vis.y0 + vis.h }),
        s('text', { x: x + 4 * u, y: vis.y0 + vis.h - 7 * u, 'font-size': 10 * u, text: dms(i * step) + 'W' }));
    }
    for (let i = Math.ceil(latA / step); i * step < latB; i++) {
      const y = Y(i * step);
      gGrat.append(s('line', { x1: vis.x0, y1: y, x2: vis.x0 + vis.w, y2: y }),
        s('text', { x: vis.x0 + vis.w - 7 * u, y: y - 4 * u, 'text-anchor': 'end', 'font-size': 10 * u, text: dms(i * step) + 'N' }));
    }
    const mi = [100, 50, 20, 10, 5, 2, 1].find(m => m / MI / u <= 150) || 1;
    const len = mi / MI, bx = vis.x0 + 16 * u, by = vis.y0 + vis.h - 30 * u;
    gScale.append(s('line', { x1: bx, y1: by, x2: bx + len, y2: by }),
      s('line', { x1: bx, y1: by - 4 * u, x2: bx, y2: by + 4 * u }), s('line', { x1: bx + len, y1: by - 4 * u, x2: bx + len, y2: by + 4 * u }),
      s('text', { x: bx + len + 6 * u, y: by + 3.5 * u, 'font-size': 10.5 * u, text: mi + ' mi' }));
  }

  const D = {
    get u() { return u; },
    get view() { return view; },
    dot(pt, cls = '') { const [x, y] = proj(pt); gDyn.append(s('circle', { class: 'dot ' + cls, cx: x, cy: y, r: 5 * u })); },
    ring(pt) { const [x, y] = proj(pt); gDyn.append(s('circle', { class: 'pulse', cx: x, cy: y, r: 13 * u })); },
    tri(pt, cls = '') {
      const [x, y] = proj(pt), k = 6.5 * u;
      gDyn.append(s('path', { class: 'tri ' + cls, d: `M${x},${y - k}L${x + k * 0.95},${y + k * 0.7}L${x - k * 0.95},${y + k * 0.7}Z` }));
    },
    dia(pt, cls = '') {
      const [x, y] = proj(pt), k = 6.2 * u;
      gDyn.append(s('path', { class: 'dia ' + cls, d: `M${x},${y - k}L${x + k},${y}L${x},${y + k}L${x - k},${y}Z` }));
    },
    label(pt, text, side = 'r', cls = '') {
      const [x, y] = proj(pt);
      const a = { r: ['start', 9, 4.6], l: ['end', -9, 4.6], t: ['middle', 0, -10], b: ['middle', 0, 20] }[side];
      gDyn.append(s('text', { class: 'lbl ' + cls, x: x + a[1] * u, y: y + a[2] * u, 'text-anchor': a[0], 'font-size': 14 * u, 'stroke-width': 3.6 * u, text }));
    },
    water(pt, text) { const [x, y] = proj(pt); gDyn.append(s('text', { class: 'lbl water', x, y, 'text-anchor': 'middle', 'font-size': 15 * u, 'stroke-width': 3 * u, text })); },
    area(pt, text) { const [x, y] = proj(pt); gDyn.append(s('text', { class: 'lbl area', x, y, 'text-anchor': 'middle', 'font-size': 17 * u, text })); },
    shape(id, cls = '') {
      if (GEO.shapes[id]) gShape.append(s('path', { class: 'shape ' + cls, d: pathOf(GEO.shapes[id], true), 'fill-rule': 'evenodd' }));
    },
    // A long feature drawn as a wide translucent band, as wide as the area that counts as a hit.
    band(id, cls = '') {
      gDyn.append(s('path', { class: 'band ' + cls, d: pathOf(feature(id).ll, false), 'stroke-width': Math.max(8, 2 * P[id].w / (MI * u)) }));
    },
    place(id, cls = '', o = {}) {
      const p = P[id], pt = G[id];
      if (isLine(id)) {
        D.band(id, cls);
        if (!o.noLabel) (p.kind === 'water' ? D.water(pt, p.name) : D.label(pt, p.name, p.lab || 'r', cls));
        return;
      }
      if (p.kind === 'water') { if (!o.noLabel) D.water(pt, p.name); return; }
      const mine = p.kind === 'home' && !cls ? 'mine' : cls;
      D.shape(id, mine);
      if (p.kind === 'peak' || p.kind === 'hike') D.tri(pt, p.kind === 'hike' ? 'hike' : mine);
      else if (p.kind === 'mark' || p.kind === 'pass') D.dia(pt, mine);
      else D.dot(pt, mine);
      if (!o.noLabel) D.label(pt, p.map || p.name, p.lab || 'r', mine);
    },
    guess(pt) {
      const [x, y] = proj(pt), k = 5 * u;
      gDyn.append(s('circle', { class: 'guess-ring', cx: x, cy: y, r: 10 * u }),
        s('line', { class: 'guess-x', x1: x - k, y1: y, x2: x + k, y2: y }), s('line', { class: 'guess-x', x1: x, y1: y - k, x2: x, y2: y + k }));
    },
    tol(pt, mi) { const [x, y] = proj(pt); gDyn.append(s('circle', { class: 'tol', cx: x, cy: y, r: mi / MI })); },
    link(a, b, cls = 'err', text) {
      const [x1, y1] = proj(a), [x2, y2] = proj(b);
      gDyn.append(s('line', { class: cls, x1, y1, x2, y2 }));
      if (text) gDyn.append(s('text', { class: 'lbl miles', x: (x1 + x2) / 2, y: (y1 + y2) / 2 - 5 * u, 'text-anchor': 'middle', 'font-size': 12 * u, 'stroke-width': 3.6 * u, text }));
    },
    road(id, cls = '') { gDyn.append(s('path', { class: 'road-hl ' + cls, d: roadPath[id] })); },
    river(id, cls = '') { gDyn.append(s('path', { class: 'road-hl river-hl ' + cls, d: pathOf(GEO.rivers.find(r => r.id === id).lines, false) })); },
    ferry(id) { if (ferryPath[id]) gDyn.append(s('path', { class: 'ferry-hl', d: ferryPath[id] })); },
    lake(id) { gDyn.append(s('path', { class: 'lake-hl', d: lakePath[id], 'fill-rule': 'evenodd' })); },
    shields(ids) {
      const z = String(view.z);
      for (const id of ids) for (const sp of shieldPts[id] || []) {
        if (!sp.zs.includes(z)) continue;
        const [x, y] = proj(sp.pt);
        const m = 16 * u;
        if (x < vis.x0 + m || x > vis.x0 + vis.w - m || y < vis.y0 + m || y > vis.y0 + vis.h - m) continue;
        const g = shieldG(id); g.setAttribute('transform', `translate(${x},${y}) scale(${u * 1.05})`); gDyn.append(g);
      }
    },
    badge(pt, n) {
      const [x, y] = proj(pt);
      gDyn.append(s('circle', { class: 'badge-c', cx: x, cy: y, r: 10 * u }),
        s('text', { class: 'badge-t', x, y: y + 4.3 * u, 'text-anchor': 'middle', 'font-size': 12.5 * u, text: n }));
    },
    compass(pt, st, onPick) {
      const [cx, cy] = proj(pt), R = Math.min(vis.w, vis.h) * 0.2, r0 = R * 0.3;
      const at = (r, deg) => { const a = deg * Math.PI / 180; return [cx + r * Math.sin(a), cy - r * Math.cos(a)]; };
      for (let i = 0; i < 8; i++) {
        const a0 = i * 45 - 22.5, a1 = i * 45 + 22.5;
        const [p1, p2, p3, p4] = [at(r0, a0), at(R, a0), at(R, a1), at(r0, a1)];
        const locked = st.picked != null;
        const cls = 'wedge' + (locked ? ' is-locked' : '') + (st.right === i ? ' is-right' : st.picked === i ? ' is-picked' : '');
        const w = s('path', { class: cls, d: `M${p1}L${p2}A${R},${R} 0 0 1 ${p3}L${p4}A${r0},${r0} 0 0 0 ${p1}Z`,
          tabindex: locked ? null : 0, role: 'button', 'aria-label': DIRS[i] });
        if (!locked) {
          w.addEventListener('click', ev => { ev.stopPropagation(); onPick(i); });
          w.addEventListener('keydown', ev => { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); ev.stopPropagation(); onPick(i); } });
        }
        const [tx, ty] = at((R + r0) / 2, i * 45);
        gDyn.append(w, s('text', { class: 'wedge-t', x: tx, y: ty + 4.5 * u, 'text-anchor': 'middle', 'font-size': 13 * u, text: DIRS_SHORT[i] }));
      }
    },
  };

  function redraw() { fit(); drawFrame(); gDyn.replaceChildren(); gShape.replaceChildren(); if (scene) scene(D); }
  svg.addEventListener('click', ev => {
    if (!clickFn) return;
    const pt = svg.createSVGPoint(); pt.x = ev.clientX; pt.y = ev.clientY;
    const q = pt.matrixTransform(svg.getScreenCTM().inverse());
    clickFn(unproj(q.x, q.y));
  });
  new ResizeObserver(() => redraw()).observe(host);
  return {
    show(v, fn) { view = v; scene = fn; redraw(); },
    redraw,
    onClick(fn) { clickFn = fn; svg.classList.toggle('is-clickable', !!fn); },
  };
}
let map = null;

/* ================= saved progress ================= */
const LS_KEY = 'milepost-wa-v1';
const blank = () => ({ v: 1, cards: {}, intro: [], ch: 0, passed: {}, days: [], sessions: 0, updatedAt: 0, resetAt: 0 });
let state = blank();
function clean(x) {
  if (!x || typeof x !== 'object' || x.v !== 1) return null;
  const b = blank();
  return { ...b, ...x, cards: { ...(x.cards || {}) }, intro: [...(x.intro || [])], passed: { ...(x.passed || {}) }, days: [...(x.days || [])] };
}
function merge(a, b) {
  if (!a) return b; if (!b) return a;
  if ((a.resetAt || 0) > (b.updatedAt || 0)) return a;
  if ((b.resetAt || 0) > (a.updatedAt || 0)) return b;
  const out = blank();
  for (const k of new Set([...Object.keys(a.cards), ...Object.keys(b.cards)])) {
    const x = a.cards[k], y = b.cards[k];
    out.cards[k] = !x ? y : !y ? x : ((x.at || 0) >= (y.at || 0) ? x : y);
  }
  out.intro = [...new Set([...a.intro, ...b.intro])];
  out.ch = Math.max(a.ch, b.ch);
  out.passed = { ...a.passed, ...b.passed };
  out.days = [...new Set([...a.days, ...b.days])].sort((p, q) => p - q);
  out.sessions = Math.max(a.sessions, b.sessions);
  out.updatedAt = Math.max(a.updatedAt, b.updatedAt);
  out.resetAt = Math.max(a.resetAt || 0, b.resetAt || 0);
  return out;
}
// Move on to the next chapter if the current one was cleared before later chapters existed,
// and drop anything saved that this version no longer teaches.
function normalize() {
  state.ch = Math.max(0, Math.min(state.ch || 0, CHAPTERS.length - 1));
  while (state.ch < CHAPTERS.length - 1 && state.passed[CHAPTERS[state.ch].id]) state.ch++;
  const known = k => { const id = k.slice(2); return { p: P, r: ROADS, i: IDEAS, l: LINKS, t: TRIPS, f: FACTS, m: MCS }[k[0]]?.[id]; };
  state.intro = state.intro.filter(known);
  for (const k of Object.keys(state.cards)) if (!known(k)) delete state.cards[k];
}
function loadLocal() { try { return clean(JSON.parse(localStorage.getItem(LS_KEY))); } catch { return null; } }
function saveLocal() { try { localStorage.setItem(LS_KEY, JSON.stringify(state)); return true; } catch { return false; } }
let cloud = null, cloudBusy = false, cloudDirty = false, localOk = true;
function pushCloud() {
  if (!cloud) { cloudDirty = true; return; }
  if (cloudBusy) { cloudDirty = true; return; }
  cloudBusy = true; cloudDirty = false;
  cloud.set({ json: JSON.stringify(state), updatedAt: state.updatedAt })
    .catch(() => {})
    .finally(() => { cloudBusy = false; if (cloudDirty) pushCloud(); });
}
function save() { state.updatedAt = Date.now(); localOk = saveLocal(); pushCloud(); queueRemote(); syncNote(); }
function syncNote() {
  const el = $('#sync');
  el.hidden = false;
  el.textContent = cloud ? 'Progress saved to your account'
    : who ? (remoteStatus === 'ok' ? 'Synced as ' + who : remoteStatus === 'error' ? 'Sync is offline · saved in this browser' : 'Syncing as ' + who)
    : localOk ? 'Progress saved in this browser' : 'Progress is not being saved';
}

/* Sync by name, for copies of the game that run outside Claude. There is no password: the name is the key,
   and capitals do not matter. Progress is kept at textdb.dev, a free public text store, and merged with this
   browser's own copy, so neither side can lose what the other has. */
const NAME_KEY = 'milepost-wa-name', STORE = 'https://textdb.dev/api/data/milepost-wa-';
const inClaude = !!(window.claude && window.claude.use);
let who = null, remoteBusy = false, remoteAgain = false, remoteTimer = 0, remoteStatus = 'idle', remoteUnsent = false;
const cleanName = t => String(t || '').trim().toLowerCase().replace(/[^a-z0-9_-]/g, '').slice(0, 24);
function loadName() { try { who = cleanName(localStorage.getItem(NAME_KEY)) || null; } catch { who = null; } }
function setName(name) {
  who = name || null;
  remoteStatus = 'idle';
  try { if (who) localStorage.setItem(NAME_KEY, who); else localStorage.removeItem(NAME_KEY); } catch { /* the name lasts for this visit only */ }
}
const remoteSend = (name, body, keepalive) => fetch(STORE + name, { method: 'POST', headers: { 'Content-Type': 'text/plain' }, body, keepalive });
// Fetch what is stored under the name, merge it with this browser's copy, and send back anything new.
async function remoteSync() {
  if (!who) return;
  if (remoteBusy) { remoteAgain = true; return; }
  remoteBusy = true; remoteAgain = false;
  clearTimeout(remoteTimer);
  const name = who;
  try {
    const res = await fetch(STORE + name, { cache: 'no-store' });
    if (!res.ok) throw new Error('read');
    let remote = null;
    try { remote = clean(JSON.parse(await res.text())); } catch { remote = null; }
    if (name === who) {
      const before = JSON.stringify(state);
      state = merge(state, remote) || state;
      normalize();
      const now = JSON.stringify(state);
      if (now !== before) { saveLocal(); headerStats(); if (screen === 'home') renderHome(); }
      if (state.updatedAt && now !== JSON.stringify(remote)) {
        const put = await remoteSend(name, now, false);
        if (!put.ok) throw new Error('write');
      }
      remoteUnsent = JSON.stringify(state) !== now;
      remoteStatus = 'ok';
    }
  } catch { if (name === who) remoteStatus = 'error'; }
  remoteBusy = false;
  syncNote();
  if (screen === 'home' && $('#syncState')) $('#syncState').textContent = syncLine();
  if (remoteAgain || remoteUnsent) queueRemote();
}
// Wait for a pause before syncing, and wait longer in the middle of a session.
function queueRemote() {
  if (!who) return;
  remoteUnsent = true;
  clearTimeout(remoteTimer);
  remoteTimer = setTimeout(remoteSync, screen === 'play' ? 20000 : 1200);
}
// Called when a session or test ends, or the player goes back to the map: send what is waiting without the long pause.
function flushRemote() {
  if (!who || !remoteUnsent) return;
  clearTimeout(remoteTimer);
  remoteTimer = setTimeout(remoteSync, 600);
}
const syncLine = () => (remoteStatus === 'error' ? 'The sync service can’t be reached right now. Progress is staying in this browser and will sync when it can.'
  : 'Enter the same name on another device to pick up where you left off.');
document.addEventListener('visibilitychange', () => {
  if (!who) return;
  if (document.visibilityState === 'visible') { remoteSync(); return; }
  if (!remoteUnsent) return;
  const body = JSON.stringify(state);
  remoteSend(who, body, body.length < 60000).then(r => { if (r.ok && JSON.stringify(state) === body) remoteUnsent = false; }).catch(() => {});
});
async function initCloud() {
  try {
    if (!window.claude || !window.claude.use) return;
    const [db, user] = await Promise.all([window.claude.use('db'), window.claude.use('user')]);
    if (!db || !user) return;
    const id = await user.id();
    if (!id) return;
    const ref = db.doc('data/users/' + id + '/progress');
    const snap = await ref.get();
    const fromCache = !!(snap.metadata && snap.metadata.fromCache);
    let remote = null;
    if (snap.exists) { try { remote = clean(JSON.parse(snap.data().json)); } catch { remote = null; } }
    if (!snap.exists && fromCache) return; // can't tell whether anything is stored: stay local
    const before = state.updatedAt;
    state = merge(state, remote) || state;
    normalize();
    cloud = ref;
    saveLocal();
    if (state.updatedAt !== (remote ? remote.updatedAt : 0) && state.updatedAt) pushCloud();
    syncNote();
    if (state.updatedAt !== before && screen === 'home') renderHome();
  } catch { /* stay local */ }
}

/* ================= scheduling ================= */
const IV = [0, 1, 2, 4, 8, 16, 30];
const has = key => state.intro.includes(key);
const card = key => state.cards[key];
const introPlaces = () => state.intro.filter(k => k[0] === 'p').map(k => k.slice(2));
const metRoads = () => RKEYS.filter(r => has('r:' + r));
const knownRoads = () => RKEYS.filter(r => roadCh[r] <= state.ch);
const isHeavy = key => 'pri'.includes(key[0]);
function introduce(key) {
  if (!has(key)) state.intro.push(key);
  if (key[0] !== 'i' && !state.cards[key]) state.cards[key] = { box: 0, due: today(), t: {}, at: Date.now() };
}
function applyGrade(key, type, grade, retry) {
  const c = card(key), now = today();
  if (!c) return;
  const t = c.t[type] || (c.t[type] = [0, 0]);
  t[0]++; if (grade === 2) t[1]++;
  c.last = type; c.at = Date.now();
  if (!retry) {
    if (grade === 2) {
      const dueNow = c.due <= now || c.box < 2;
      if (dueNow && !(c.day === now && c.box >= 2)) { c.box = Math.min(6, c.box + 1); c.due = now + IV[c.box]; }
    } else if (grade === 1) {
      c.box = Math.max(1, c.box);
      if (c.due <= now) c.due = now + 1;
    } else { c.box = 1; c.due = now + 1; }
  }
  c.day = now;
}
function typesFor(key) {
  const kind = key[0], id = key.slice(2);
  if (kind === 'r') return ['roadname', 'roadpick'];
  if (kind === 'l') return ['link'];
  if (kind === 't') return ['trip'];
  if (kind === 'f') return ['fact'];
  if (kind === 'm') return ['mc'];
  const p = P[id], out = ['pin', 'name'];
  if (isPt(id)) {
    if (p.side && has('i:sides') && ('we'.includes(p.side) || has('i:ends'))) out.push('side');
    if (p.band && has('r:i90') && has('r:sr520')) out.push('band');
    if (dirAnchors(id).length) out.push('dir');
    if (nearPairs(id).length) out.push('near');
  }
  return out;
}
function pickType(key) {
  const c = card(key), types = typesFor(key);
  const pool = types.length > 1 ? types.filter(t => t !== c.last) : types;
  const score = t => ((c.t[t] || [0, 0])[1]) + Math.random() * 0.9;
  return pool.slice().sort((a, b) => score(a) - score(b))[0];
}
const ANCHOR_PRI = ['sea', 'ihl', 'bel', 'kir', 'uw', 'iss', 'red'];
// Reference places to show on a map: home ground first, then big cities, then whatever is nearest.
function anchorsFor(id, view, k) {
  const T = id ? G[id] : null, sep = 2.5 * view.tol;
  const pri = a => { const i = ANCHOR_PRI.indexOf(a); return i >= 0 && (view.z === 2 || i < 2) ? i : P[a].big ? 20 : 50; };
  const cands = introPlaces().filter(a => a !== id && isPt(a) && inBox(G[a], view.box, 0.01 * view.tol) && (!T || miles(G[a], T) >= sep))
    .sort((a, b) => pri(a) - pri(b) || (T ? miles(G[a], T) - miles(G[b], T) : 0));
  const out = [];
  for (const c of cands) { if (out.every(o => miles(G[o], G[c]) >= sep)) out.push(c); if (out.length >= k) break; }
  return out;
}
function dirAnchors(id) {
  const ci = placeCh[id] ?? 0;
  const pool = ci < 2 ? ANCHOR_PRI : ['sea', 'ihl', ...introPlaces().filter(a => P[a].big || placeCh[a] === ci)];
  const min = ci < 2 ? 3 : Math.max(3, 2 * homeView(id).tol);
  return [...new Set(pool)].filter(a => a !== id && has('p:' + a) && isPt(a) && miles(G[a], G[id]) >= min);
}
function nearPairs(id) {
  const ci = placeCh[id] ?? 0, out = [];
  const anchors = ci < 2 ? ANCHOR_PRI.slice(0, 5) : ['sea', 'ihl', ...introPlaces().filter(a => P[a].big && placeCh[a] === ci)];
  const others = introPlaces().filter(o => o !== id && isPt(o) && (ci < 2 ? (placeCh[o] ?? 0) < 2 : placeCh[o] === ci || P[o].big));
  const min = ci < 2 ? 1.5 : 1.5 * homeView(id).tol;
  for (const a of anchors) {
    if (a === id || !has('p:' + a)) continue;
    const dT = miles(G[a], G[id]);
    if (dT < min) continue;
    for (const c of others) {
      if (c === a) continue;
      const dC = miles(G[a], G[c]);
      if (dC < min) continue;
      const ratio = dT / dC;
      if (ratio <= 0.72 || ratio >= 1.38) out.push([a, c]);
    }
  }
  return out;
}
function distractors(id) {
  const group = k => ({ water: 'w', peak: 'p', hike: 'h', pass: 's', island: 'w' }[P[k].kind] || 'c');
  const g = group(id);
  const known = new Set(CHAPTERS.slice(0, state.ch + 1).flatMap(c => c.units.filter(u => u[0] === 'p').map(u => u.slice(2))));
  const near = (a, b) => miles(G[a], G[id]) - miles(G[b], G[id]);
  let pool = Object.keys(P).filter(k => k !== id && G[k] && group(k) === g && (g !== 'c' || known.has(k))).sort(near);
  if (pool.length < 3) pool = pool.concat(Object.keys(P).filter(k => k !== id && G[k] && !pool.includes(k) && known.has(k) && P[k].kind !== 'hike').sort(near));
  return shuffle(pool.slice(0, 6)).slice(0, 3);
}
// The road asked about, plus three others the player has reason to know, in a fixed order.
function roadChoices(id, view) {
  const others = knownRoads().filter(r => r !== id);
  const here = shuffle(others.filter(r => roadInView(r, view))), away = shuffle(others.filter(r => !roadInView(r, view)));
  const picks = new Set([id, ...here.concat(away).slice(0, 3)]);
  return RKEYS.filter(r => picks.has(r));
}
const roadView = id => (ROADS[id].view ? VIEWS[ROADS[id].view] : state.ch >= 1 ? VIEWS.east : VIEWS.lake);
const curChapter = () => CHAPTERS[Math.min(state.ch, CHAPTERS.length - 1)];
const allDone = () => CHAPTERS.every(c => state.passed[c.id]);
const pendingUnits = c => c.units.filter(u => !has(u));
const placeKeys = c => c.units.filter(u => u[0] === 'p');
function chapterProgress(c) {
  const met = c.units.filter(has).length;
  const solid = placeKeys(c).filter(k => card(k) && card(k).box >= 2).length;
  return (met + solid) / (c.units.length + placeKeys(c).length);
}
function bossReady(c) {
  if (state.passed[c.id] || pendingUnits(c).length) return false;
  const pk = placeKeys(c);
  return pk.filter(k => card(k) && card(k).box >= 2).length >= pk.length * 0.7;
}
const dueKeys = () => Object.keys(state.cards).filter(k => card(k).due <= today());
function planNew() {
  const c = curChapter();
  if (state.passed[c.id]) return [];
  const due = dueKeys().length;
  let heavy = state.sessions === 0 ? 4 : due >= 9 ? 2 : 3, light = 3;
  const out = [];
  for (const u of pendingUnits(c)) {
    if (isHeavy(u)) { if (!heavy) break; heavy--; } else { if (!light) break; light--; }
    out.push(u);
  }
  return out;
}
function composeSession() {
  const news = planNew();
  const due = dueKeys().filter(k => !news.includes(k)).sort((a, b) => card(a).box - card(b).box || card(a).due - card(b).due);
  let newItems = 0;
  for (const u of news) newItems += u[0] === 'p' || u[0] === 'r' ? 3 : 1;
  let reviews = shuffle(due.slice(0, Math.max(3, Math.min(10, 15 - newItems))));
  if (newItems + reviews.length < 10) {
    const extra = Object.keys(state.cards).filter(k => !reviews.includes(k) && !news.includes(k))
      .sort((a, b) => card(a).box - card(b).box || card(a).due - card(b).due).slice(0, 10 - newItems - reviews.length);
    reviews = reviews.concat(shuffle(extra));
  }
  const q = [], tail = [];
  const nextReview = () => { const k = reviews.shift(); if (k) q.push({ kind: 'card', key: k }); };
  for (const u of news) {
    if (u[0] === 'p') {
      q.push({ kind: 'intro', key: u }); nextReview();
      q.push({ kind: 'card', key: u, type: 'name', fresh: true }); nextReview();
      tail.push({ kind: 'card', key: u, type: 'pin', fresh: true });
    } else if (u[0] === 'r') {
      q.push({ kind: 'intro', key: u }); nextReview();
      q.push({ kind: 'card', key: u, type: 'roadname', fresh: true });
      tail.push({ kind: 'card', key: u, type: 'roadpick', fresh: true });
    } else if (u[0] === 'i') {
      q.push({ kind: 'intro', key: u });
    } else {
      tail.push({ kind: 'card', key: u, fresh: true });
    }
  }
  return q.concat(shuffle(tail.concat(reviews.map(k => ({ kind: 'card', key: k })))));
}
function streak() {
  const d = state.days;
  if (!d.length || today() - d[d.length - 1] > 2) return 0;
  let n = 1;
  for (let i = d.length - 1; i > 0 && d[i] - d[i - 1] <= 2; i--) n++;
  return n;
}
const knownCount = () => Object.values(state.cards).filter(c => c.box >= 2).length;

// How good a pin is. Cities count as hit anywhere inside their limits or inside the ring.
function gradePin(id, guess, view) {
  const p = P[id], truth = G[id];
  if (p.hit === 'sound') {
    const hit = !onLand(guess) && !inAnyLake(guess) && guess[0] < -122.3;
    const dist = miles(guess, truth);
    return { grade: hit ? 2 : dist <= 3 * view.tol ? 1 : 0, ref: truth, area: true };
  }
  if (p.kind === 'water' && p.hit) {
    const near = nearestOn(lakeEdge(p.hit), guess);
    const hit = inLake(p.hit, guess) || near.d <= 0.5 * view.tol;
    return { grade: hit ? 2 : near.d <= 2.5 * view.tol ? 1 : 0, ref: near.pt, area: true };
  }
  if (isLine(id)) {
    const near = nearestOn(feature(id).xy, guess);
    return { grade: near.d <= p.w ? 2 : near.d <= 2.5 * p.w ? 1 : 0, ref: near.pt, area: true };
  }
  const tol = (p.r || 1.5) * view.tol, dist = miles(guess, truth);
  const inside = p.shapeHit !== false && inShape(id, guess);
  return { grade: inside || dist <= tol ? 2 : dist <= 2.5 * tol ? 1 : 0, ref: truth, dist, tol, inside };
}

/* ================= play screen ================= */
let screen = 'home', token = 0, nextBtn = null;
const panel = () => $('#panel');
function playShell(q, sess) {
  const prog = h('div', { class: 'progress', 'aria-label': `Question ${sess.i + 1} of ${sess.queue.length}` },
    sess.queue.map((_, i) => h('i', { class: i < sess.i ? 'g' + (sess.log[i] == null ? 'i' : sess.log[i]) : i === sess.i ? 'now' : '' })));
  const els = {
    title: h('h2'), sub: h('p', { class: 'sub' }), controls: h('div', { class: 'group' }),
    feedback: h('div', { class: 'feedback', hidden: true }),
  };
  const tag = q.intro ? 'New' : q.retry ? 'Second try' : '';
  const label = q.intro && q.type === 'pin' ? 'First guess' : q.type === 'mc' ? MCS[q.id].label : TYPE_LABEL[q.type];
  panel().replaceChildren(
    prog,
    h('p', { class: 'eyebrow' }, h('span', {}, sess.label + ' · ' + label, tag && h('span', { class: 'tagnew', text: ' · ' + tag })),
      h('button', { class: 'linkbtn', type: 'button', text: 'Back to the map', onclick: () => renderHome() })),
    h('div', { class: 'group' }, els.title, els.sub), els.controls, els.feedback);
  panel().scrollTop = 0;
  return els;
}
function choose(els, opts) {
  return new Promise(resolve => {
    let locked = false;
    const btns = opts.map((o, i) => h('button', { class: 'sign', type: 'button', 'data-key': i + 1, onclick: () => {
      if (locked) return; locked = true;
      resolve({ id: o.id, mark(rightId) {
        btns.forEach((b, j) => { b.disabled = true; b.classList.add(opts[j].id === rightId ? 'is-right' : opts[j].id === o.id ? 'is-wrong' : 'is-dim'); });
      } });
    } }, o.icon, h('span', {}, o.label, o.small && h('small', { text: o.small })), h('span', { class: 'key', text: i + 1 })));
    els.controls.append(h('div', { class: 'choices' + (opts.length === 2 ? ' two' : '') }, btns));
  });
}
const mapClick = () => new Promise(resolve => map.onClick(pt => { map.onClick(null); resolve(pt); }));
function nudge(text) {
  const el = $('#nudge'); el.textContent = text; el.hidden = false;
  clearTimeout(nudge.t); nudge.t = setTimeout(() => { el.hidden = true; }, 2200);
}
const shieldsFor = c => (c && c.box >= 4 ? [] : metRoads());
const roadOpts = ids => ids.map(id => ({ id, label: ROADS[id].name, icon: shieldIcon(id) }));

const QTYPES = {
  async pin(q, els) {
    const p = P[q.id], truth = G[q.id], c = card('p:' + q.id);
    const wide = p.big && !q.intro && c && c.box >= 3 && Math.random() < 0.5;
    const view = wide ? VIEWS.state : homeView(q.id);
    const anchors = anchorsFor(q.id, view, !c || c.box <= 1 ? 3 : c.box <= 3 ? 2 : 1);
    const area = p.kind === 'water' || isLine(q.id);
    els.title.textContent = q.intro ? (q.id === 'ihl' ? 'Where is home?' : `Where do you think ${nm(q.id)} is?`) : `Where is ${nm(q.id)}?`;
    els.sub.textContent = q.intro ? 'New place. Click the map to take a first guess. This one is not scored.'
      : area ? 'Click anywhere on it.' : wide ? 'Whole-state map this time. Click to drop your pin.' : 'Click the map to drop your pin.';
    let guess = null, res = null, g = null;
    map.show(view, d => {
      d.shields(shieldsFor(c));
      if (res && !area) d.tol(truth, g.tol);
      if (res && p.kind === 'water' && p.hit && p.hit !== 'sound') d.lake(p.hit);
      anchors.forEach(a => d.place(a));
      if (guess && res && res.grade !== 2) d.link(guess, g.ref, 'err g' + res.grade);
      if (guess) d.guess(guess);
      if (res) d.place(q.id, 'truth');
    });
    guess = await mapClick();
    g = gradePin(q.id, guess, view);
    const grade = g.grade;
    if (g.area) {
      res = { grade, verdict: grade === 2 ? 'Right' : grade ? 'Close' : 'Not yet',
        detail: grade === 2 ? `That is ${nm(q.id)}.` : `${cap(nm(q.id))} is to the ${dirName(bearing(guess, g.ref))} of your click.` };
    } else {
      const city = !!GEO.shapes[q.id] && p.shapeHit !== false;
      res = { grade, verdict: grade === 2 ? 'Bullseye' : grade ? 'Close' : 'Not yet',
        detail: grade === 2
          ? (g.inside && g.dist > g.tol ? `Inside the city limits, ${fmt(g.dist)} mi from the centre. That counts as a hit.`
            : `${fmt(g.dist)} mi off. Inside the ring${city ? ' or the city limits' : ''} counts as a hit.`)
          : `Your pin is ${fmt(g.dist)} mi too far ${dirName(bearing(truth, guess))}.` };
    }
    if (q.intro) { res.intro = true; res.verdict = grade === 2 ? 'You already knew' : 'Now you know'; }
    res.hook = q.intro || grade < 2 ? p.hook : null;
    map.redraw();
    return res;
  },

  async name(q, els) {
    const p = P[q.id], truth = G[q.id], lake = p.kind === 'water' && p.hit && p.hit !== 'sound', line = isLine(q.id);
    const view = homeView(q.id);
    const opts = shuffle([q.id, ...distractors(q.id)]).map(id => ({ id, label: P[id].name }));
    els.title.textContent = p.kind === 'water' ? 'Which water is highlighted?' : p.kind === 'island' ? 'Which island is highlighted?'
      : p.kind === 'peak' ? 'Which mountain is this?' : p.kind === 'pass' ? 'Which pass is this?' : 'Which place is marked?';
    els.sub.textContent = 'Use the water and roads around it.';
    let res = null, picked = null;
    map.show(view, d => {
      d.shields(metRoads());
      if (lake) d.lake(p.hit);
      if (!res) {
        if (line) d.band(q.id, 'target');
        else { d.ring(truth); if (p.kind !== 'water') d.place(q.id, 'target', { noLabel: true }); }
      } else {
        d.place(q.id, 'truth');
        if (picked !== q.id && G[picked] && inBox(G[picked], view.box)) d.place(picked, 'ghost');
      }
    });
    const ans = await choose(els, opts);
    picked = ans.id; ans.mark(q.id);
    const grade = picked === q.id ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet',
      detail: grade ? `That is ${nm(q.id)}.` : `That is ${nm(q.id)}. ${P[picked].name} is ${G[picked] && inBox(G[picked], view.box) ? 'shown in grey' : 'somewhere else'}.`,
      hook: grade ? null : p.hook };
    map.redraw();
    return res;
  },

  async side(q, els) {
    const p = P[q.id];
    const view = homeView(q.id);
    const ids = has('i:ends') ? ['w', 'e', 'n', 's'] : ['w', 'e'];
    els.title.textContent = `${p.name}: which side of Lake Washington?`;
    els.sub.textContent = 'No dot this time. Picture it first.';
    let res = null;
    map.show(view, d => { d.lake('lkwa'); if (res) { d.shields(metRoads()); d.place(q.id, 'truth'); } });
    const ans = await choose(els, ids.map(id => ({ id, label: SIDE[id][0], small: SIDE[id][1] })));
    ans.mark(p.side);
    const grade = ans.id === p.side ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet',
      detail: 'we'.includes(p.side) ? `${cap(nm(q.id))} is on the ${SIDE[p.side][0]}, ${SIDE[p.side][1]}.` : `${p.name} is at the ${SIDE[p.side][0].toLowerCase()} of the lake.`,
      hook: grade ? null : p.hook };
    map.redraw();
    return res;
  },

  async band(q, els) {
    const p = P[q.id];
    const view = viewFor([q.id, 'sea', 'bel'], 0.012, METRO);
    els.title.textContent = `Where is ${nm(q.id)} relative to the two bridges?`;
    els.sub.textContent = 'SR-520 is the north bridge. I-90 is the south bridge.';
    let res = null;
    map.show(view, d => { d.road('sr520'); d.road('i90'); d.shields(['sr520', 'i90']); if (res) d.place(q.id, 'truth'); });
    const ans = await choose(els, ['north', 'mid', 'south'].map(id => ({ id, label: BAND[id] })));
    ans.mark(p.band);
    const grade = ans.id === p.band ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet', detail: `${cap(nm(q.id))}: ${BAND[p.band].toLowerCase().replace('i-90', 'I-90')}.`, hook: grade ? null : p.hook };
    map.redraw();
    return res;
  },

  async dir(q, els) {
    const p = P[q.id], all = dirAnchors(q.id), base = all.filter(a => a === 'sea' || a === 'ihl');
    const a = base.length && (placeCh[q.id] ?? 0) >= 2 && Math.random() < 0.4 ? pick(base) : pick(all);
    const A = G[a], T = G[q.id];
    const view = viewFor([a, q.id], 0.1);
    const deg = bearing(A, T);
    els.title.textContent = `From ${nm(a)}, which way is ${nm(q.id)}?`;
    els.sub.textContent = 'Click a direction on the compass.';
    const st = { picked: null, right: null };
    let res = null;
    const chosen = new Promise(resolve => {
      map.show(view, d => {
        d.shields(metRoads());
        if (res) d.link(A, T, 'ray', fmt(miles(A, T)) + ' mi');
        d.compass(A, st, i => resolve(i));
        d.place(a);
        if (res) d.place(q.id, 'truth');
      });
    });
    const i = await chosen;
    const diff = Math.abs(((i * 45 - deg + 540) % 360) - 180);
    const grade = diff <= 30 ? 2 : diff <= 67.5 ? 1 : 0;
    st.picked = i; st.right = Math.round(deg / 45) % 8;
    res = { grade, verdict: grade === 2 ? 'Right' : grade ? 'Close' : 'Not yet',
      detail: `${cap(nm(q.id))} is ${fmt(miles(A, T))} mi ${dirName(deg)} of ${nm(a)}.`, hook: grade ? null : p.hook };
    map.redraw();
    return res;
  },

  async near(q, els) {
    const [a, c] = pick(nearPairs(q.id)), A = G[a];
    const dT = miles(A, G[q.id]), dC = miles(A, G[c]);
    const right = dT < dC ? q.id : c;
    const view = viewFor([a, q.id, c]);
    els.title.textContent = `Which is closer to ${nm(a)}?`;
    els.sub.textContent = 'Straight-line distance, not drive time.';
    let res = null;
    map.show(view, d => {
      d.shields(metRoads());
      if (res) { d.link(A, G[q.id], 'ray', fmt(dT) + ' mi'); d.link(A, G[c], 'ray', fmt(dC) + ' mi'); d.place(q.id, right === q.id ? 'truth' : 'ghost'); d.place(c, right === c ? 'truth' : 'ghost'); }
      d.place(a);
    });
    const ans = await choose(els, shuffle([q.id, c]).map(id => ({ id, label: P[id].name })));
    ans.mark(right);
    const grade = ans.id === right ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet',
      detail: `${P[q.id].name} is ${fmt(dT)} mi away. ${P[c].name} is ${fmt(dC)} mi.`, hook: grade ? null : P[q.id].hook };
    map.redraw();
    return res;
  },

  async roadname(q, els) {
    const r = ROADS[q.id], view = roadView(q.id), ids = roadChoices(q.id, view);
    els.title.textContent = 'Which road is highlighted?';
    els.sub.textContent = view.z === 2 ? 'Look at where it starts, ends and whether it crosses the lake.' : 'Look at where it starts and ends, and what it passes.';
    let res = null;
    const marks = anchorsFor(null, view, 3);
    map.show(view, d => { d.road(q.id, res && res.grade ? 'good' : ''); if (res) d.shields(ids); marks.forEach(a => d.place(a)); });
    const ans = await choose(els, roadOpts(ids));
    ans.mark(q.id);
    const grade = ans.id === q.id ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet', detail: `That is ${r.name}.`, hook: grade ? null : r.hook };
    map.redraw();
    return res;
  },

  async roadpick(q, els) {
    const r = ROADS[q.id], view = roadView(q.id);
    const cands = [...new Set([q.id, ...knownRoads().filter(id => roadInView(id, view) && ROADS[id].zs.includes(String(view.z)))])];
    els.title.textContent = `Click on ${r.name}.`;
    els.sub.textContent = 'The red lines are the highways. Their shields are hidden.';
    let res = null, guess = null;
    const marks = anchorsFor(null, view, 3);
    map.show(view, d => { if (res) { d.road(q.id, 'good'); d.shields(cands); } marks.forEach(a => d.place(a)); if (guess) d.guess(guess); });
    let near = null;
    for (;;) {
      guess = await mapClick();
      near = cands.map(id => [id, milesToRoad(id, guess)]).sort((x, y) => x[1] - y[1]);
      if (near[0][1] <= 1.6 * view.tol) break;
      guess = null; nudge('Click closer to one of the red roads.');
    }
    const mine = near.find(n => n[0] === q.id)[1];
    const grade = near[0][0] === q.id || mine <= 0.35 * view.tol ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet',
      detail: grade ? `That is ${r.name}.` : `You clicked ${ROADS[near[0][0]].name}. ${r.name} is highlighted in green.`, hook: grade ? null : r.hook };
    map.redraw();
    return res;
  },

  async link(q, els) {
    const L = LINKS[q.id];
    const view = L.view ? VIEWS[L.view] : viewFor(L.show);
    const ids = roadChoices(L.a, view);
    els.title.textContent = L.q;
    els.sub.textContent = 'The shields are hidden until you answer.';
    let res = null;
    map.show(view, d => { if (res) { d.road(L.a, 'good'); d.shields(ids); } L.show.forEach(id => d.place(id)); });
    const ans = await choose(els, roadOpts(ids));
    ans.mark(L.a);
    const grade = ans.id === L.a ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet', detail: `${ROADS[L.a].name}, highlighted in green.`, hook: grade ? null : ROADS[L.a].hook };
    map.redraw();
    return res;
  },

  async fact(q, els) {
    const F = FACTS[q.id];
    const view = F.view ? VIEWS[F.view] : viewFor(F.show || ['sea', 'bel']);
    els.title.textContent = F.s;
    els.sub.textContent = 'True or false?';
    let res = null;
    map.show(view, d => { if (res) { if (F.road) d.road(F.road); d.shields(metRoads()); (F.show || []).forEach(id => d.place(id)); } else d.shields(F.road ? [] : metRoads()); });
    const ans = await choose(els, [{ id: true, label: 'True' }, { id: false, label: 'False' }]);
    ans.mark(F.a);
    const grade = ans.id === F.a ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet', detail: `${F.a ? 'True' : 'False'}. ${F.why()}` };
    map.redraw();
    return res;
  },

  async mc(q, els) {
    const M = MCS[q.id];
    const view = VIEWS[M.view];
    const label = o => (P[o] ? P[o].name : o);
    els.title.textContent = M.q;
    els.sub.textContent = 'Pick one.';
    let res = null;
    map.show(view, d => {
      d.shields(metRoads());
      if (res) (M.ferry || []).forEach(f => d.ferry(f));
      (M.show || []).forEach(id => d.place(id));
      if (res) {
        if (M.scene) M.scene(d);
        (M.reveal || (P[M.a] ? [M.a] : [])).forEach(id => d.place(id, id === M.a ? 'truth' : 'ghost'));
      }
    });
    const ans = await choose(els, shuffle(M.opts).map(o => ({ id: o, label: label(o) })));
    ans.mark(M.a);
    const grade = ans.id === M.a ? 2 : 0;
    res = { grade, verdict: grade ? 'Right' : 'Not yet', detail: typeof M.why === 'function' ? M.why() : M.why };
    map.redraw();
    return res;
  },

  async trip(q, els) {
    const T = TRIPS[q.id], n = T.stops.length;
    const view = T.view ? VIEWS[T.view] : viewFor(T.stops, 0.02);
    els.title.textContent = T.q;
    els.sub.textContent = 'Click the stops in order. Click a filled slot to take it back.';
    const order = [];
    let res = null;
    map.show(view, d => {
      if (T.road) { d.road(T.road, res ? 'good' : ''); d.shields([T.road]); }
      if (T.river) d.river(T.river, res ? 'good' : '');
      if (res) T.stops.forEach((id, i) => { d.label(G[id], P[id].map || P[id].name, P[id].lab || 'r', 'truth'); d.badge(G[id], i + 1); });
    });
    const slots = h('div', { class: 'slots' }), chips = h('div', { class: 'chips' });
    const checkBtn = h('button', { class: 'sign purple', type: 'button', disabled: true }, h('span', { text: 'Check the order' }));
    els.controls.append(slots, chips, checkBtn);
    const pool = shuffle(T.stops);
    await new Promise(resolve => {
      const draw = () => {
        slots.replaceChildren(...T.stops.map((_, i) => h('button', { class: 'slot' + (order[i] ? ' is-full' : ''), type: 'button',
          'aria-label': order[i] ? `Stop ${i + 1}: ${P[order[i]].name}. Click to remove.` : `Stop ${i + 1}: empty`,
          onclick: () => { if (order[i]) { order.splice(i, 1); draw(); } } }, order[i] ? P[order[i]].name : '')));
        chips.replaceChildren(...pool.filter(id => !order.includes(id)).map(id => h('button', { class: 'chip', type: 'button', text: P[id].name,
          onclick: () => { order.push(id); draw(); } })));
        checkBtn.disabled = order.length < n;
      };
      checkBtn.addEventListener('click', resolve, { once: true });
      draw();
    });
    const wrong = order.filter((id, i) => id !== T.stops[i]).length;
    const swap = wrong === 2 && (() => { const i = order.findIndex((id, j) => id !== T.stops[j]); return order[i] === T.stops[i + 1] && order[i + 1] === T.stops[i]; })();
    const grade = wrong === 0 ? 2 : swap ? 1 : 0;
    slots.replaceChildren(...order.map((id, i) => h('div', { class: 'slot is-full ' + (id === T.stops[i] ? 'g2' : 'g0'), text: P[id].name })));
    chips.remove(); checkBtn.remove();
    res = { grade, verdict: grade === 2 ? 'Right' : grade ? 'Close' : 'Not yet',
      detail: grade === 2 ? 'Every stop in order.' : 'The real order: ' + T.stops.map(id => P[id].name).join(', ') + '.' };
    map.redraw();
    return res;
  },

  async idea(q, els) {
    const I = IDEAS[q.id];
    els.title.textContent = I.title;
    els.sub.remove();
    els.controls.append(...I.body.map(t => h('p', { text: t })));
    map.show(VIEWS[I.view], d => I.scene(d));
    return { grade: null, intro: true, quiet: true };
  },

  async meetroad(q, els) {
    const r = ROADS[q.id];
    els.title.textContent = `Meet ${r.name}`;
    els.sub.remove();
    els.controls.append(h('p', { text: r.hook }), h('p', { class: 'sub', text: 'Trace it on the map with your eyes, end to end, before you go on.' }));
    const view = roadView(q.id);
    const marks = view.z === 2 ? introPlaces().filter(id => inBox(G[id], view.box)) : anchorsFor(null, view, 7);
    map.show(view, d => { d.road(q.id); d.shields(RKEYS.filter(id => id === q.id || has('r:' + id))); marks.forEach(id => d.place(id)); });
    return { grade: null, intro: true, quiet: true };
  },
};

function makeQuestion(item) {
  const kind = item.key[0], id = item.key.slice(2);
  if (item.kind === 'intro') return { key: item.key, id, intro: true, type: kind === 'p' ? 'pin' : kind === 'r' ? 'meetroad' : 'idea' };
  if (!card(item.key)) introduce(item.key);
  const types = typesFor(item.key);
  const type = item.type && types.includes(item.type) ? item.type : pickType(item.key);
  return { key: item.key, id, type, retry: item.retry };
}
function waitNext(els, label) {
  return new Promise(resolve => {
    nextBtn = h('button', { class: 'sign big ghosty', type: 'button', onclick: () => { nextBtn = null; resolve(); } },
      h('span', { text: label }), h('span', { class: 'key', text: 'Enter' }));
    els.feedback.append(nextBtn);
    els.feedback.hidden = false;
    nextBtn.focus({ preventScroll: true });
    nextBtn.scrollIntoView({ block: 'nearest' });
  });
}
async function ask(item, sess) {
  const q = makeQuestion(item);
  const els = playShell(q, sess);
  const res = await QTYPES[q.type](q, els);
  if (q.intro) introduce(q.key);
  else applyGrade(q.key, q.type, res.grade, q.retry);
  save();
  if (!res.quiet) {
    els.feedback.append(h('span', { class: 'verdict g' + (res.intro ? 'i' : res.grade), text: res.verdict }), h('p', { text: res.detail }));
    if (res.hook) els.feedback.append(h('p', { class: 'hook' }, h('b', { text: 'Remember' }), res.hook));
    if (!q.intro && !q.retry && res.grade === 0) els.feedback.append(h('p', { class: 'sub', text: 'You will get another go at this one in a moment.' }));
  }
  await waitNext(els, res.quiet ? 'Got it' : sess.i === sess.queue.length - 1 ? 'Finish' : 'Next');
  return { q, res };
}

async function runSession() {
  const my = ++token;
  screen = 'play';
  stageMode('map');
  const c = curChapter();
  const sess = { queue: composeSession(), i: 0, log: [], retries: 0, label: 'Chapter ' + (CHAPTERS.indexOf(c) + 1), results: [] };
  if (!sess.queue.length) return renderHome();
  const readyBefore = bossReady(c);
  while (sess.i < sess.queue.length) {
    const item = sess.queue[sess.i];
    const { q, res } = await ask(item, sess);
    if (my !== token) return;
    sess.log[sess.i] = res.grade;
    sess.results.push({ q, res });
    if (item.kind === 'card' && res.grade === 0 && !item.retry && sess.retries < 4) {
      let at = Math.min(sess.queue.length, sess.i + 3);
      const clash = j => (sess.queue[j] && sess.queue[j].key === item.key) || (sess.queue[j - 1] && sess.queue[j - 1].key === item.key);
      while (at < sess.queue.length && clash(at)) at++;
      if (!clash(at)) { sess.queue.splice(at, 0, { kind: 'card', key: item.key, type: q.type, retry: true }); sess.retries++; }
    }
    sess.i++;
  }
  state.sessions++;
  if (!state.days.includes(today())) state.days.push(today());
  save();
  renderSummary(sess, !readyBefore && bossReady(c));
}

/* ================= chapter test: build the map ================= */
// With free set, this is the optional whole-state test: nothing is unlocked or lost by it.
async function runBoss(free) {
  const my = ++token;
  screen = 'play';
  stageMode('map');
  const c = curChapter();
  const view = free ? VIEWS.state : VIEWS[c.view];
  const ids = free ? shuffle(Object.keys(P).filter(id => P[id].big && has('p:' + id))).slice(0, 10) : shuffle(c.boss);
  const placed = {};
  let sel = ids[0], done = false, grades = {};
  const chips = h('div', { class: 'chips' });
  const checkBtn = h('button', { class: 'sign purple big', type: 'button', disabled: true }, h('span', { text: 'Check my map' }));
  const title = h('h2', { text: free ? 'Build the whole state' : 'Build the map' });
  const sub = h('p', { class: 'sub', text: 'No labels, no hints. Pick a sign, then click where it belongs. You can move a pin by picking its sign again.' });
  const feedback = h('div', { class: 'feedback', hidden: true });
  panel().replaceChildren(
    h('p', { class: 'eyebrow' }, h('span', { text: free ? 'Whole-state test' : `Chapter ${CHAPTERS.indexOf(c) + 1} test` }),
      h('button', { class: 'linkbtn', type: 'button', text: 'Back to the map', onclick: () => renderHome() })),
    h('div', { class: 'group' }, title, sub), chips, checkBtn, feedback);
  const drawChips = () => chips.replaceChildren(...ids.map(id => h('button', {
    class: 'chip' + (id === sel && !done ? ' is-on' : placed[id] ? ' is-placed' : ''), type: 'button', text: P[id].map || P[id].name, disabled: done,
    'aria-pressed': id === sel ? 'true' : 'false', onclick: () => { sel = id; drawChips(); } })));
  const scene = d => {
    d.shields(metRoads());
    for (const id of ids) {
      if (!placed[id]) continue;
      if (done) {
        if (grades[id] !== 2) d.link(placed[id], G[id], 'err g' + grades[id]);
        d.place(id, 'truth');
        d.dot(placed[id], 'mine');
      } else { d.dot(placed[id], 'mine'); d.label(placed[id], P[id].map || P[id].name, 'r', 'mine'); }
    }
  };
  drawChips();
  map.show(view, scene);
  map.onClick(pt => {
    if (done || !sel) return;
    placed[sel] = pt;
    sel = ids.find(id => !placed[id]) || null;
    checkBtn.disabled = ids.some(id => !placed[id]);
    drawChips(); map.redraw();
  });
  await new Promise(resolve => checkBtn.addEventListener('click', resolve, { once: true }));
  if (my !== token) return;
  map.onClick(null);
  done = true;
  let total = 0;
  for (const id of ids) {
    const tol = (P[id].r || 1.5) * view.tol * 1.15, dist = miles(placed[id], G[id]);
    grades[id] = dist <= tol || (P[id].shapeHit !== false && inShape(id, placed[id])) ? 2 : dist <= 2.5 * tol ? 1 : 0;
    total += grades[id];
    const cd = card('p:' + id);
    if (cd && grades[id] === 0) { cd.box = 1; cd.due = today(); cd.at = Date.now(); }
  }
  const pass = total / (2 * ids.length) >= 0.7;
  checkBtn.remove(); drawChips(); map.redraw();
  const hits = ids.filter(id => grades[id] === 2).length, close = ids.filter(id => grades[id] === 1).length;
  title.textContent = free ? (pass ? 'That is the state' : 'Most of the way there') : pass ? 'Chapter cleared' : 'Not quite yet';
  sub.textContent = `${hits} on target, ${close} close, ${ids.length - hits - close} off. Green is the real spot, with city limits shaded. Purple dots are yours.`;
  const nextC = CHAPTERS[CHAPTERS.indexOf(c) + 1];
  if (pass && !free) {
    state.passed[c.id] = true;
    if (nextC) state.ch = Math.max(state.ch, CHAPTERS.indexOf(nextC));
  }
  if (!state.days.includes(today())) state.days.push(today());
  save();
  flushRemote();
  feedback.append(
    h('span', { class: 'verdict g' + (pass ? 2 : 1), text: pass ? 'Passed' : 'Keep going' }),
    h('p', { text: free ? (pass ? 'A different set of places comes up each time you take this.' : 'The ones you missed go back into your sessions.')
      : pass ? (nextC ? `The fog lifts over this part of the map. Next up: ${nextC.title}.` : 'That was the last chapter. The whole state is out of the fog. Your reviews will keep it there.')
      : 'The ones you missed go back into your sessions. Come back to the test after a round or two.' }),
    h('button', { class: 'sign big', type: 'button', onclick: () => renderHome() }, h('span', { text: 'Back to the map' })));
  feedback.hidden = false;
}

/* ================= home and summary ================= */
let stage = 'fog';
function stageMode(mode) {
  $('#map').hidden = mode !== 'map';
  $('#fog').hidden = mode !== 'fog';
  $('#tabs').hidden = screen !== 'home';
  $('#tabFog').classList.toggle('is-on', mode === 'fog');
  $('#tabKnown').classList.toggle('is-on', mode === 'map');
  $('#nudge').hidden = true;
  if (mode === 'fog') drawFog(); else map.redraw();
}
// The map of everything met so far, at the current chapter's zoom. Away from the metro maps,
// only this chapter's places and the big cities get a label, so the rest stay readable.
function showKnown() {
  const met = introPlaces();
  const view = state.ch >= 2 ? VIEWS[curChapter().view] : state.ch >= 1 || met.some(id => !inBox(G[id], VIEWS.lake.box)) ? VIEWS.wide : VIEWS.lake;
  map.onClick(null);
  map.show(view, d => {
    d.shields(metRoads());
    HIKES.filter(id => inBox(G[id], view.box)).forEach(id => d.tri(G[id], 'hike'));
    for (const id of met) {
      const named = view.z === 2 || placeCh[id] === state.ch || P[id].big || id === 'sea' || id === 'ihl';
      if (isLine(id) || P[id].kind === 'water') { if (named && view.z < 2 || view.z === 2 && !isLine(id)) d.place(id, 'known'); continue; }
      d.place(id, '', { noLabel: !named });
    }
  });
}
function drawFog() {
  const host = $('#fog');
  host.replaceChildren();
  const r = host.getBoundingClientRect();
  if (r.width < 10) return;
  const [w, so, e, n] = VIEWS.state.box;
  const x0 = X(w), y0 = Y(n), vw = X(e) - x0, vh = Y(so) - y0;
  const u = Math.max(vw / r.width, vh / r.height);
  const stateD = pathOf(GEO.state, true);
  const holes = s('g', { filter: 'url(#fogblur)' });
  const clear = allDone();
  CHAPTERS.forEach((c, i) => {
    const k = state.passed[c.id] ? 1 : i === state.ch ? 0.3 + 0.7 * chapterProgress(c) : 0;
    if (k <= 0 || (i === state.ch && !c.units.some(has))) return;
    const [lon, lat, rx, ry] = c.fog;
    holes.append(s('ellipse', { cx: X(lon), cy: Y(lat), rx: rx * COS * K * k, ry: ry * K * k, fill: '#000' }));
  });
  for (const id of HIKES) { const [x, y] = proj(G[id]); holes.append(s('circle', { cx: x, cy: y, r: 13 * u, fill: '#000' })); }
  const hatch = 7 * u;
  const defs = s('defs', {},
    s('pattern', { id: 'foghatch', width: hatch, height: hatch, patternUnits: 'userSpaceOnUse', patternTransform: 'rotate(38)' },
      s('line', { class: 'st-hatch', x1: 0, y1: 0, x2: 0, y2: hatch })),
    s('filter', { id: 'fogblur', filterUnits: 'userSpaceOnUse', x: x0, y: y0, width: vw, height: vh }, s('feGaussianBlur', { stdDeviation: 7 * u })),
    s('mask', { id: 'fogmask', maskUnits: 'userSpaceOnUse', x: x0, y: y0, width: vw, height: vh },
      s('rect', { x: x0, y: y0, width: vw, height: vh, fill: '#fff' }), holes),
    s('clipPath', { id: 'stateclip' }, s('path', { d: stateD })));
  const z0 = (id, fallback) => (WATER_Z[id] || fallback).includes('0');
  const under = s('g', { 'clip-path': 'url(#stateclip)' },
    GEO.rivers.filter(rv => z0(rv.id, '1')).map(rv => s('path', { class: 'river main', d: pathOf(rv.lines, false) })),
    GEO.lakes.filter(l => z0(l.id, '1')).map(l => s('path', { class: 'lake', d: pathOf(l.rings, true), 'fill-rule': 'evenodd' })),
    RKEYS.filter(id => ROADS[id].zs.includes('0')).map(id => s('path', { class: 'road', d: roadPath[id] })));
  const marks = s('g');
  for (const id of HIKES) {
    const [x, y] = proj(G[id]), k = 5 * u;
    marks.append(s('path', { class: 'tri hike', d: `M${x},${y - k}L${x + k * 0.95},${y + k * 0.7}L${x - k * 0.95},${y + k * 0.7}Z` }, s('title', { text: 'You hiked ' + P[id].name })));
  }
  CHAPTERS.forEach((c, i) => {
    const [x, y] = proj(c.post);
    const cls = state.passed[c.id] ? ' done' : i === state.ch ? ' now' : '';
    marks.append(s('circle', { class: 'post-c' + cls, cx: x, cy: y, r: 11 * u }, s('title', { text: `Chapter ${i + 1}: ${c.title}` })),
      s('text', { class: 'post-t' + cls, x, y: y + 4.5 * u, 'text-anchor': 'middle', 'font-size': 12.5 * u, 'pointer-events': 'none', text: i + 1 }));
  });
  const legX = x0 + 18 * u, legY = y0 + vh - 22 * u;
  marks.append(s('path', { class: 'tri hike', d: `M${legX},${legY - 5 * u}L${legX + 5 * u},${legY + 3.5 * u}L${legX - 5 * u},${legY + 3.5 * u}Z` }),
    s('text', { class: 'fog-note', x: legX + 12 * u, y: legY + 3.5 * u, 'font-size': 11.5 * u, text: 'hikes you have done' }));
  host.append(s('svg', { class: 'map', viewBox: `${x0} ${y0} ${vw} ${vh}`, role: 'img', 'aria-label': clear ? 'Washington, with every chapter cleared' : 'Washington, under fog except the parts you have learned' },
    defs, s('path', { class: 'st-land', d: stateD }), under,
    clear ? null : s('g', { mask: 'url(#fogmask)' }, s('path', { class: 'st-fog', d: stateD }), s('path', { d: stateD, fill: 'url(#foghatch)' })),
    s('path', { class: 'st-edge', d: stateD }), marks));
}

function headerStats() {
  $('#brandNum').textContent = knownCount();
  const n = streak(), el = $('#streak');
  el.hidden = !n;
  el.replaceChildren(h('b', { text: n }), ' day streak');
}
const itemName = key => (key[0] === 'p' ? P[key.slice(2)].name : key[0] === 'r' ? ROADS[key.slice(2)].name : null);

function renderHome() {
  token++;
  screen = 'home';
  nextBtn = null;
  map.onClick(null);
  headerStats();
  const c = curChapter(), ci = CHAPTERS.indexOf(c);
  const news = planNew(), due = dueKeys().length;
  const playedToday = state.days.includes(today());
  const ready = bossReady(c), finished = allDone();
  const prog = chapterProgress(c);
  const kids = [];
  kids.push(h('p', { class: 'eyebrow' }, h('span', { text: `Chapter ${ci + 1} of ${CHAPTERS.length}` })));
  kids.push(h('div', { class: 'group' }, h('h1', { text: finished ? 'The whole state' : c.title }),
    h('p', { text: finished ? 'You have cleared all ten chapters. Reviews keep it fresh, a little less often each time you get something right.' : c.blurb })));
  kids.push(h('div', { class: 'group' },
    h('div', { class: 'meter', role: 'progressbar', 'aria-valuemin': 0, 'aria-valuemax': 100, 'aria-valuenow': Math.round(prog * 100) }, h('i', { style: `width:${Math.round(prog * 100)}%` })),
    h('p', { class: 'sub', text: `${c.units.filter(has).length} of ${c.units.length} steps met · ${placeKeys(c).filter(k => card(k) && card(k).box >= 2).length} of ${placeKeys(c).length} places solid` })));

  const heavyNew = news.filter(isHeavy).length;
  const parts = [];
  if (heavyNew) parts.push(`${heavyNew} new`);
  if (due) parts.push(`${due} to review`);
  const sessLabel = !state.sessions ? 'Start your first session' : playedToday ? 'Play another round' : 'Start today’s session';
  const sessSub = !state.sessions ? 'About 6 minutes. It begins with a place you already know.'
    : parts.length ? parts.join(' · ') + ' · about 6 minutes' : 'Nothing is due. This round is extra practice on your shakiest places.';
  const cta = h('div', { class: 'group' });
  if (ready) {
    cta.append(h('button', { class: 'sign big purple', type: 'button', onclick: () => runBoss() },
      h('span', {}, 'Take the chapter test', h('small', { text: 'Build the map from memory to lift the fog.' }))));
  }
  cta.append(h('button', { class: 'sign big' + (ready ? ' ghosty' : ''), type: 'button', onclick: runSession },
    h('span', {}, sessLabel, h('small', { text: sessSub }))));
  if (finished) {
    cta.append(h('button', { class: 'sign big ghosty', type: 'button', onclick: () => runBoss(true) },
      h('span', {}, 'Build the whole state', h('small', { text: 'Ten big places on a blank state map. Just for you; nothing rides on it.' }))));
  }
  if (!ready && !state.passed[c.id] && !pendingUnits(c).length) {
    cta.append(h('p', { class: 'sub', text: 'The chapter test opens once most of this chapter’s places have been right twice.' }));
  }
  kids.push(cta);

  kids.push(h('div', { class: 'stats' },
    h('div', { class: 'stat' }, h('b', { text: knownCount() }), h('span', { text: 'things you know' })),
    h('div', { class: 'stat' }, h('b', { text: due }), h('span', { text: 'due for review' })),
    h('div', { class: 'stat' }, h('b', { text: streak() }), h('span', { text: 'day streak' }))));

  const row = k => {
    const cd = card(k), d = cd.due - today();
    return h('div', { class: 'arow' }, h('span', { class: 'nm', text: itemName(k) }),
      h('span', { class: 'pips', role: 'img', 'aria-label': `Strength ${Math.min(5, cd.box)} of 5` }, [1, 2, 3, 4, 5].map(i => h('i', { class: cd.box >= i ? 'on' : '' }))),
      h('span', { class: 'due' + (d <= 0 ? ' now' : ''), text: d <= 0 ? 'due now' : d === 1 ? 'tomorrow' : `in ${d} days` }));
  };
  const mine = state.intro.filter(k => 'pr'.includes(k[0]) && card(k));
  const here = mine.filter(k => c.units.includes(k)), earlier = mine.filter(k => !c.units.includes(k));
  if (mine.length) {
    kids.push(h('div', { class: 'group' }, h('h3', { text: 'What you know' }),
      here.length ? h('div', { class: 'atlas' }, here.map(row)) : null,
      earlier.length ? h('details', { class: 'more', open: !here.length }, h('summary', { text: `Earlier chapters (${earlier.length})` }), h('div', { class: 'atlas' }, earlier.map(row))) : null));
  }

  kids.push(h('div', { class: 'group' }, h('h3', { text: 'The road ahead' }),
    h('ol', { class: 'road-ahead' }, CHAPTERS.map((ch, i) => {
      const st = state.passed[ch.id] ? 'done' : i === state.ch ? 'now' : 'locked';
      return h('li', { class: st }, h('span', { class: 'n', text: i + 1 }), h('span', { text: ch.title }),
        h('span', { class: 'st', text: st === 'done' ? 'cleared' : st === 'now' ? 'here' : 'locked' }));
    }))));

  if (!inClaude) {
    const box = h('div', { class: 'group' }, h('h3', { text: 'Play on more than one device' }));
    if (who) {
      box.append(h('p', { class: 'sub' }, 'Syncing as ', h('b', { text: who }), '. ', h('span', { id: 'syncState', text: syncLine() })),
        h('div', {}, h('button', { class: 'linkbtn', type: 'button', text: 'Stop syncing on this device', onclick: () => { setName(null); renderHome(); } })));
    } else {
      const input = h('input', { class: 'field', id: 'syncName', type: 'text', maxlength: 24, autocomplete: 'off', autocapitalize: 'none', spellcheck: 'false', placeholder: 'your name' });
      const msg = h('p', { class: 'sub', hidden: true, role: 'alert' });
      const go = ev => {
        ev.preventDefault();
        const name = cleanName(input.value);
        if (name.length < 2) { msg.textContent = 'Use at least two letters or numbers.'; msg.hidden = false; return; }
        setName(name);
        renderHome();
        remoteSync();
      };
      box.append(h('p', { class: 'sub', text: 'Pick a name and enter it on each device, and your progress follows you. There is no password, so anyone who enters the same name shares that progress. Capitals don’t matter.' }),
        h('form', { class: 'namerow', onsubmit: go }, h('label', { class: 'sr', for: 'syncName', text: 'Name' }), input, h('button', { class: 'btn', type: 'submit', text: 'Sync' })),
        msg, h('p', { class: 'sub', style: 'font-size:12px', text: 'Progress is stored with textdb.dev, a free public data service.' }));
    }
    kids.push(box);
  }
  const resetBox = h('div', { class: 'group' });
  const resetLink = h('button', { class: 'linkbtn', type: 'button', text: 'Reset all progress', onclick: () => {
    resetBox.replaceChildren(h('div', { class: 'confirm' }, h('p', { text: who ? 'Erase everything you have learned and start from fog? This also clears it on every device syncing as ' + who + '. This cannot be undone.' : 'Erase everything you have learned here and start from fog? This cannot be undone.' }),
      h('div', { class: 'row' },
        h('button', { class: 'btn danger', type: 'button', text: 'Erase my progress', onclick: () => { state = blank(); state.resetAt = Date.now(); save(); renderHome(); } }),
        h('button', { class: 'btn', type: 'button', text: 'Keep it', onclick: () => resetBox.replaceChildren(resetLink) }))));
  } });
  resetBox.append(resetLink);
  kids.push(resetBox);
  kids.push(h('p', { class: 'sub', style: 'font-size:12px', text: 'Map data: US Census Bureau, © OpenStreetMap contributors, Natural Earth.' }));

  panel().replaceChildren(...kids);
  panel().scrollTop = 0;
  if (stage === 'map') showKnown();
  stageMode(stage);
  syncNote();
  flushRemote();
}

function renderSummary(sess, bossJustOpened) {
  screen = 'summary';
  flushRemote();
  headerStats();
  const scored = sess.results.filter(r => r.res.grade != null);
  const hits = scored.filter(r => r.res.grade === 2).length;
  const met = sess.results.filter(r => r.q.intro).map(r => (r.q.type === 'idea' ? IDEAS[r.q.id].title : itemName(r.q.key)));
  const shaky = [...new Set(scored.filter(r => r.res.grade === 0 && itemName(r.q.key)).map(r => itemName(r.q.key)))];
  const tomorrow = Object.values(state.cards).filter(c => c.due === today() + 1).length;
  showKnown();
  stageMode('map');
  $('#tabs').hidden = true;
  const kids = [
    h('p', { class: 'eyebrow' }, h('span', { text: 'Session done' })),
    h('h1', { text: `${hits} of ${scored.length} on target` }),
    h('p', { text: 'The map on the left now shows everything you have met so far.' }),
  ];
  if (met.length) kids.push(h('div', { class: 'group' }, h('h3', { text: 'New this session' }), h('p', { text: met.join(', ') + '.' })));
  if (shaky.length) kids.push(h('div', { class: 'group' }, h('h3', { text: 'Coming back sooner' }), h('p', { text: shaky.join(', ') + '. Missing these is how they stick.' })));
  kids.push(h('p', { class: 'sub', text: tomorrow ? `${tomorrow} reviews are lined up for tomorrow.` : 'Nothing is lined up for tomorrow yet.' }));
  const c = curChapter();
  const cta = h('div', { class: 'group' });
  if (bossReady(c)) {
    cta.append(h('button', { class: 'sign big purple', type: 'button', onclick: () => runBoss() },
      h('span', {}, bossJustOpened ? 'Chapter test unlocked' : 'Take the chapter test', h('small', { text: 'Build the map from memory to lift the fog.' }))));
  }
  cta.append(h('button', { class: 'sign big' + (bossReady(c) ? ' ghosty' : ''), type: 'button', onclick: runSession }, h('span', {}, 'Play another round')),
    h('button', { class: 'sign big ghosty', type: 'button', onclick: () => renderHome() }, h('span', {}, 'Back to the map')));
  kids.push(cta);
  panel().replaceChildren(...kids);
  panel().scrollTop = 0;
}

/* ================= self-check (run from the console while building) ================= */
// Looks for content that disagrees with the map data. Returns a list of problems.
function selfCheck() {
  const bad = [];
  const need = (ok, msg) => { if (!ok) bad.push(msg); };
  const tables = { p: P, r: ROADS, i: IDEAS, l: LINKS, t: TRIPS, f: FACTS, m: MCS };
  const seen = new Set();
  CHAPTERS.forEach((c, ci) => {
    need(VIEWS[c.view], `${c.id}: no view ${c.view}`);
    const met = new Set(CHAPTERS.slice(0, ci).flatMap(x => x.units));
    for (const u of c.units) {
      const id = u.slice(2), row = tables[u[0]] && tables[u[0]][id];
      need(row, `${c.id}: unknown unit ${u}`);
      need(!seen.has(u), `${u} appears twice`);
      seen.add(u);
      if (!row) continue;
      const uses = u[0] === 'l' ? [...row.show.map(x => 'p:' + x), 'r:' + row.a] : u[0] === 't' ? row.stops.map(x => 'p:' + x).concat(row.road ? ['r:' + row.road] : [])
        : u[0] === 'f' ? (row.show || []).map(x => 'p:' + x).concat(row.road ? ['r:' + row.road] : []) : u[0] === 'm' ? (row.show || []).map(x => 'p:' + x) : [];
      for (const k of uses) need(met.has(k) || P[k.slice(2)]?.hidden, `${u} uses ${k} before it is taught`);
      if (u[0] === 'p') {
        need(G[id], `${id}: no position`);
        if (G[id] && ci >= 2) need(inBox(G[id], VIEWS[c.view].box, 0.02), `${id}: outside the ${c.view} map`);
        if (row.kind === 'city' && !['uw', 'wse', 'cda', 'pdx'].includes(id)) need(GEO.shapes[id], `${id}: no city limits`);
        if (row.hit && row.hit !== 'sound') need(lakeOf(row.hit), `${id}: no lake ${row.hit}`);
        if (row.river) need(GEO.rivers.some(r => r.id === row.river), `${id}: no river`);
      }
      if (u[0] === 'r') need(roadLines[id], `${id}: no road geometry`);
      if (u[0] === 'l') {
        for (const pl of row.show) { const d = milesToRoad(row.a, G[pl]); need(d < 9, `${u}: ${pl} is ${fmt(d)} mi from ${row.a}`); }
        if (row.view) for (const pl of row.show) need(inBox(G[pl], VIEWS[row.view].box), `${u}: ${pl} outside ${row.view}`);
      }
      if (u[0] === 't') {
        const val = x => ({ n: G[x][1], s: -G[x][1], e: G[x][0], w: -G[x][0] }[row.dir]);
        if (row.dir) for (let i = 1; i < row.stops.length; i++) need(val(row.stops[i]) > val(row.stops[i - 1]), `${u}: ${row.stops[i - 1]} then ${row.stops[i]} is out of order`);
        if (row.view) for (const pl of row.stops) need(inBox(G[pl], VIEWS[row.view].box), `${u}: ${pl} outside ${row.view}`);
      }
      if ((u[0] === 'f' || u[0] === 'm') && row.chk) need(row.chk() === (u[0] === 'f' ? row.a : true), `${u}: the data disagrees with the answer`);
      if (u[0] === 'f') { try { row.why(); } catch (err) { bad.push(`${u}: why() failed, ${err.message}`); } if (row.view) for (const pl of row.show || []) need(inBox(G[pl], VIEWS[row.view].box), `${u}: ${pl} outside ${row.view}`); }
      if (u[0] === 'm') need(row.opts.includes(row.a), `${u}: answer not among options`);
      met.add(u);
    }
    for (const b of c.boss) need(c.units.includes('p:' + b) && isPt(b), `${c.id}: boss place ${b}`);
  });
  for (const id of RKEYS) need(shieldPts[id].length, `${id}: no shield`);
  return bad;
}

/* ================= boot ================= */
document.addEventListener('keydown', ev => {
  if (ev.target && /^(INPUT|TEXTAREA|SELECT)$/.test(ev.target.tagName)) return;
  if (ev.key === 'Enter' && nextBtn && document.activeElement !== nextBtn && !(document.activeElement && document.activeElement.tagName === 'BUTTON')) { ev.preventDefault(); nextBtn.click(); return; }
  if (/^[1-9]$/.test(ev.key) && screen === 'play') {
    const b = $(`#panel .choices .sign[data-key="${ev.key}"]`);
    if (b && !b.disabled) { ev.preventDefault(); b.click(); }
  }
});

async function start() {
  try {
    GEO = await (await fetch('geo.json')).json();
  } catch {
    $('#panel').replaceChildren(h('h2', { text: 'The map did not load' }), h('p', { text: 'Reload the page to try again.' }));
    return;
  }
  G = GEO.places;
  G.msi = G.h_si;
  ({ VIEWS, P, MYPINS, ROADS, MINOR, WATER_Z, IDEAS, LINKS, TRIPS, FACTS, MCS, CHAPTERS } = window.MILEPOST_CONTENT({ G, miles, fmt, bearing }));
  for (const k in VIEWS) VIEWS[k].name = k;
  const area = v => (v.box[2] - v.box[0]) * (v.box[3] - v.box[1]);
  VORDER = Object.values(VIEWS).sort((a, b) => area(a) - area(b));
  METRO = [VIEWS.lake, VIEWS.east, VIEWS.wide];
  HIKES = Object.keys(P).filter(k => P[k].kind === 'hike');
  RKEYS = Object.keys(ROADS);
  CHAPTERS.forEach((c, i) => { for (const u of c.units) { if (u[0] === 'p') placeCh[u.slice(2)] = i; if (u[0] === 'r') roadCh[u.slice(2)] = i; } });
  for (const r of GEO.roads) { roadLines[r.id] = r.lines.map(l => l.map(proj)); roadPath[r.id] = pathOf(r.lines, false); }
  for (const id of RKEYS) {
    const pts = GEO.roads.find(r => r.id === id).lines.flat();
    shieldPts[id] = ROADS[id].hints.map(([lon, lat, zs]) => ({ zs, pt: pts.reduce((best, p) => (miles(p, [lon, lat]) < miles(best, [lon, lat]) ? p : best), pts[0]) }));
  }
  // Label points for long features: the content gives a rough spot, rivers snap it onto the water.
  for (const id in P) if (P[id].at) G[id] = P[id].river ? nearestOn(feature(id).xy, P[id].at).pt : P[id].at;
  state = loadLocal() || blank();
  normalize();
  if (!inClaude) loadName();
  map = createMap($('#map'));
  $('#tabFog').addEventListener('click', () => { stage = 'fog'; stageMode('fog'); });
  $('#tabKnown').addEventListener('click', () => { stage = 'map'; showKnown(); stageMode('map'); });
  new ResizeObserver(() => { if (!$('#fog').hidden) drawFog(); }).observe($('#fog'));
  if (/^(localhost|127\.0\.0\.1)$/.test(location.hostname)) window.__milepost = { check: selfCheck, G, miles, proj, P, CHAPTERS, views: VIEWS, state: () => state,
    reload: () => { state = loadLocal() || blank(); normalize(); renderHome(); },
    show: (v, fn) => { stageMode('map'); map.show(VIEWS[v], fn); } };
  renderHome();
  initCloud();
  remoteSync();
}
start();
})();
