'use strict';

// Wrapped so the scripts' names don't collide when a page loads them all.
(() => {

// The page: draws the board the way the app does and turns touches, mouse clicks and the three buttons into play. The
// rules are in rules.js and the hints in hints.js; the colors are copied from the app's color sets
// (Gatewind/Resources/Colors.xcassets), light and dark.

if (typeof require !== 'undefined' && !(globalThis.Gatewind && globalThis.Gatewind.Route)) require('./rules.js');
const G = globalThis.Gatewind;

// MARK: - Drawing

const PALETTES = {
  light: {
    floorEven: '#bdbdbd', floorOdd: '#e0e0e0', tintEven: '#99b0d4', tintOdd: '#c2d4eb',
    wall: '#b8b8b8', wallOutline: '#404040', shade: '#000000',
    route: '#4578cc', routeOutline: '#1a3375', locked: '#5c5c5c', lockedOutline: '#404040',
    hint: '#1fb391', hintOutline: '#054738', kept: '#e6ad24', keptOutline: '#734f08',
    primary: '#ff9500', secondary: '#af52de', conflict: '#ff3b30',
  },
  dark: {
    floorEven: '#262626', floorOdd: '#333333', tintEven: '#1c2b4d', tintOdd: '#263960',
    wall: '#555555', wallOutline: '#969696', shade: '#ffffff',
    route: '#4c88ee', routeOutline: '#93bbfa', locked: '#b4b4b4', lockedOutline: '#d0d0d0',
    hint: '#4cd1ad', hintOutline: '#c7f7eb', kept: '#e0ad33', keptOutline: '#f7d273',
    primary: '#ff9f0a', secondary: '#bf5af2', conflict: '#ff453a',
  },
};

function mix(a, b, amount) {
  const parse = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));
  const [x, y] = [parse(a), parse(b)];
  return '#' + x.map((v, i) => Math.round(v + (y[i] - v) * amount).toString(16).padStart(2, '0')).join('');
}

// The outer wall as polygons, one per side of each border cell, with the sloped doorway openings the app draws:
// about half a cell wide at the outer face and a little wider on the room side. As in outerWallShapes in BoardLogic.swift.
function outerWallShapes(puzzle, g) {
  const { rows, columns } = puzzle;
  const { cell, wall, reach } = g;
  const outerHalf = (cell - cell * 0.5) / 2, innerHalf = (cell - cell * 0.64) / 2;
  const gridLeft = g.x, gridTop = g.y, gridRight = g.x + cell * columns, gridBottom = g.y + cell * rows;
  const isDoor = (r, c, side) => puzzle.doors.some((d) => d.r === r && d.c === c && d.side === side);
  const shapes = [];
  const across = {
    up: [gridTop - reach, gridTop + wall / 2], down: [gridBottom + reach, gridBottom - wall / 2],
    left: [gridLeft - reach, gridLeft + wall / 2], right: [gridRight + reach, gridRight - wall / 2],
  };
  const pointer = (side) => (along, cross) => (side === 'up' || side === 'down' ? [along, cross] : [cross, along]);

  function side(r, c, name) {
    if (isDoor(r, c, name)) return;
    const alongX = name === 'up' || name === 'down';
    const low = alongX ? g.x + c * cell : g.y + r * cell, high = low + cell;
    const [outerAcross, innerAcross] = across[name];
    const point = pointer(name);
    const extents = (step) => {
      const nr = alongX ? r : r + step, nc = alongX ? c + step : c;
      if (nr < 0 || nr >= rows || nc < 0 || nc >= columns) return [reach, reach];
      if (isDoor(nr, nc, name)) return [outerHalf, innerHalf];
      return [wall / 2, wall / 2];
    };
    const start = extents(-1), end = extents(1);
    shapes.push([point(low - start[0], outerAcross), point(high + end[0], outerAcross),
      point(high + end[1], innerAcross), point(low - start[1], innerAcross)]);
  }
  for (let c = 0; c < columns; c++) { side(0, c, 'up'); side(rows - 1, c, 'down'); }
  for (let r = 0; r < rows; r++) { side(r, 0, 'left'); side(r, columns - 1, 'right'); }

  // A door in a corner cell has no wall beside it on its corner side, so it gets a piece with the same cut.
  for (const door of puzzle.doors) {
    const alongX = door.side === 'up' || door.side === 'down';
    const low = alongX ? g.x + door.c * cell : g.y + door.r * cell, high = low + cell;
    const [outerAcross, innerAcross] = across[door.side];
    const point = pointer(door.side);
    const before = alongX ? [door.r, door.c - 1] : [door.r - 1, door.c];
    const after = alongX ? [door.r, door.c + 1] : [door.r + 1, door.c];
    const inside = ([r, c]) => r >= 0 && r < rows && c >= 0 && c < columns;
    if (!inside(before)) {
      shapes.push([point(low - reach, outerAcross), point(low + outerHalf, outerAcross),
        point(low + innerHalf, innerAcross), point(low - reach, innerAcross)]);
    }
    if (!inside(after)) {
      shapes.push([point(high - outerHalf, outerAcross), point(high + reach, outerAcross),
        point(high + reach, innerAcross), point(high - innerHalf, innerAcross)]);
    }
  }
  // Where two doors sit side by side on the same side of the room, a piece of the outer wall stands between them, with
  // the same angled sides as the other doorways.
  puzzle.doors.forEach((door, index) => {
    for (const other of puzzle.doors.slice(index + 1)) {
      if (other.side !== door.side) continue;
      const alongX = door.side === 'up' || door.side === 'down';
      const isNeighbor = alongX ? door.r === other.r && Math.abs(door.c - other.c) === 1 : door.c === other.c && Math.abs(door.r - other.r) === 1;
      if (!isNeighbor) continue;
      const boundary = alongX ? Math.max(g.x + door.c * cell, g.x + other.c * cell) : Math.max(g.y + door.r * cell, g.y + other.r * cell);
      const [outerAcross, innerAcross] = across[door.side];
      const point = pointer(door.side);
      shapes.push([point(boundary - outerHalf, outerAcross), point(boundary + outerHalf, outerAcross),
        point(boundary + innerHalf, innerAcross), point(boundary - innerHalf, innerAcross)]);
    }
  });
  return shapes;
}


// The thin bars a set of edges makes: each runs half the thickness past both ends, so bars that meet join up.
function barPath(g, edges, thickness) {
  const path = new Path2D();
  for (const key of edges) {
    const { a, b } = G.parseEdge(key);
    const left = g.x + b.c * g.cell, top = g.y + b.r * g.cell;
    const [x1, y1, x2, y2] = a.r === b.r ? [left, top, left, top + g.cell] : [left, top, left + g.cell, top];
    path.rect(Math.min(x1, x2) - thickness / 2, Math.min(y1, y2) - thickness / 2, Math.abs(x2 - x1) + thickness, Math.abs(y2 - y1) + thickness);
  }
  return path;
}

// Draws the board the way PuzzleView does: checkered floor (blue where the route has gone through a cell), the player's wall
// notes, stone walls with a dark border and fine hatching, the route with its dark border, and a hint's marks. `view` has
// the route, and for a hint showing: `cells` (cell key to mark), `edges` (the links and walls it just added) and `labels`.
function draw(context, puzzle, view, width, height, dark) {
  const g = new G.Geometry(puzzle, width, height);
  const colors = PALETTES[dark ? 'dark' : 'light'];
  const route = view.route;
  const left = (c) => g.x + c * g.cell, top = (r) => g.y + r * g.cell;
  const middle = (cell) => [left(cell.c + 0.5), top(cell.r + 0.5)];
  context.clearRect(0, 0, width, height);

  // Floor. A cell the route enters and leaves is tinted blue. Slightly oversized so no hairline shows between cells.
  const counts = new Map();
  for (const key of route.links) {
    const { a, b } = G.parseEdge(key);
    for (const cell of [G.cellKey(a), G.cellKey(b)]) counts.set(cell, (counts.get(cell) || 0) + 1);
  }
  const floor = (r, c) => {
    const even = (r + c) % 2 === 0, tinted = counts.get(`${r},${c}`) === 2;
    return tinted ? (even ? colors.tintEven : colors.tintOdd) : (even ? colors.floorEven : colors.floorOdd);
  };
  for (let r = 0; r < puzzle.rows; r++) {
    for (let c = 0; c < puzzle.columns; c++) {
      context.fillStyle = floor(r, c);
      context.fillRect(left(c) - 0.4, top(r) - 0.4, g.cell + 0.8, g.cell + 0.8);
    }
  }

  // The cells a hint points out: a wash of color and a frame.
  for (const [key, mark] of view.cells) {
    const [r, c] = key.split(',').map(Number);
    context.globalAlpha = 0.3;
    context.fillStyle = colors[mark];
    context.fillRect(left(c), top(r), g.cell, g.cell);
    context.globalAlpha = 1;
    const inset = g.cell * 0.16;
    context.strokeStyle = colors[mark];
    context.lineWidth = 3;
    context.beginPath();
    context.roundRect(left(c) + inset, top(r) + inset, g.cell - 2 * inset, g.cell - 2 * inset, 4);
    context.stroke();
  }

  // The cell outside each door matches the cell inside it, cut off at the outer wall's outer face.
  for (const door of puzzle.doors) {
    context.fillStyle = floor(door.r, door.c);
    const o = door.outside, d = g.reach;
    const rect = {
      up: [left(o.c), g.y - d, g.cell, d], down: [left(o.c), g.y + g.cell * puzzle.rows, g.cell, d],
      left: [g.x - d, top(o.r), d, g.cell], right: [g.x + g.cell * puzzle.columns, top(o.r), d, g.cell],
    }[door.side];
    context.fillRect(rect[0] - 0.4, rect[1] - 0.4, rect[2] + 0.8, rect[3] + 0.8);
  }

  // The player's wall notes go underneath the real walls: dark gray when locked, blue otherwise, gold from a hint and
  // teal while that hint is showing. A little thinner than the real walls. All the outlines first, then all the fills.
  context.lineJoin = 'round';
  const edges = view.edges;
  const noteGroups = [
    [[...route.userWalls].filter((w) => route.lockCountOfWall(w) > 0), colors.locked, colors.lockedOutline],
    [[...route.userWalls].filter((w) => route.lockCountOfWall(w) === 0), colors.route, colors.routeOutline],
    [[...route.hintWalls], colors.kept, colors.keptOutline],
    [[...route.userWalls].filter((w) => edges.has(w)), colors.hint, colors.hintOutline],
  ].map(([list, fill, outline]) => [barPath(g, list, g.wall * 0.8), fill, outline]);
  context.lineWidth = g.border;
  for (const [path, , outline] of noteGroups) { context.fillStyle = outline; context.strokeStyle = outline; context.fill(path); context.stroke(path); }
  for (const [path, fill] of noteGroups) { context.fillStyle = fill; context.fill(path); }

  // Walls: each is a rectangle running half its thickness past both ends, so walls that meet join up.
  const stone = barPath(g, puzzle.walls, g.wall);
  for (let corners of outerWallShapes(puzzle, g)) {
    // Every shape is wound the same way: where two overlap, at the room's corners, opposite windings would cancel out
    // and leave a hole in the fill.
    const area = corners.reduce((total, p, i) => total + p[0] * corners[(i + 1) % corners.length][1] - corners[(i + 1) % corners.length][0] * p[1], 0);
    if (area < 0) corners = corners.slice().reverse();
    stone.moveTo(corners[0][0], corners[0][1]);
    for (const corner of corners.slice(1)) stone.lineTo(corner[0], corner[1]);
    stone.closePath();
  }
  context.lineWidth = g.border;
  context.fillStyle = colors.wallOutline;
  context.strokeStyle = colors.wallOutline;
  context.fill(stone);
  context.stroke(stone);
  context.fillStyle = colors.wall;
  context.fill(stone);

  // Fine diagonal stripes over the stone, a fixed size so they look the same at every puzzle size.
  const area = { x: g.x - g.reach * 2, y: g.y - g.reach * 2, w: g.cell * puzzle.columns + g.reach * 4, h: g.cell * puzzle.rows + g.reach * 4 };
  const hatch = new Path2D();
  for (let offset = -area.h; offset < area.w; offset += 3.75) {
    hatch.moveTo(area.x + offset, area.y);
    hatch.lineTo(area.x + offset + area.h, area.y + area.h);
  }
  context.save();
  context.clip(stone);
  context.strokeStyle = mix(colors.wall, colors.shade, 0.3);
  context.lineWidth = 1.9;
  context.stroke(hatch);
  context.restore();

  // The route: locked links go underneath, so unlocked ones draw over them, then hints' gold, then the hint showing in
  // teal. Every outline first, then every fill.
  const line = (links) => {
    const path = new Path2D();
    for (const key of links) {
      const { a, b } = G.parseEdge(key);
      const [p, q] = [middle(a), middle(b)];
      path.moveTo(p[0], p[1]);
      path.lineTo(q[0], q[1]);
    }
    return path;
  };
  const all = [...route.links];
  const routeGroups = [
    [all.filter((l) => route.lockCount(l) > 0), colors.locked, colors.lockedOutline],
    [all.filter((l) => route.lockCount(l) === 0), colors.route, colors.routeOutline],
    [all.filter((l) => route.hintLinks.has(l)), colors.kept, colors.keptOutline],
    [all.filter((l) => edges.has(l)), colors.hint, colors.hintOutline],
  ].map(([list, fill, outline]) => [line(list), fill, outline]);
  context.lineCap = 'round';
  context.lineJoin = 'round';
  context.lineWidth = g.routeWidth + g.border;
  for (const [path, , outline] of routeGroups) { context.strokeStyle = outline; context.stroke(path); }
  context.lineWidth = g.routeWidth;
  for (const [path, fill] of routeGroups) { context.strokeStyle = fill; context.stroke(path); }

  // Short labels on cells, such as a proof's step numbers, in a white badge.
  for (const [key, label] of view.labels) {
    const [r, c] = key.split(',').map(Number);
    const color = label.includes('✗') ? colors.conflict : colors.secondary;
    const size = g.cell * (label.length > 2 ? 0.62 : 0.5);
    const cx = left(c + 0.5), cy = top(r + 0.5);
    context.beginPath();
    context.arc(cx, cy, size / 2, 0, Math.PI * 2);
    context.fillStyle = '#fff';
    context.fill();
    context.lineWidth = 2.5;
    context.strokeStyle = color;
    context.stroke();
    context.fillStyle = color;
    context.font = `700 ${size * (label.length > 2 ? 0.42 : 0.62)}px -apple-system, system-ui, sans-serif`;
    context.textAlign = 'center';
    context.textBaseline = 'middle';
    context.fillText(label, cx, cy + 0.5);
  }
}

// MARK: - Paper

// The paper texture laid over the whole page with an overlay blend, as PaperTexture.swift does: a fine grain tiled one texel
// to a device pixel, a bumpy relief lit from the top left, and a soft mottling stretched across the screen. All of them
// are mid-gray noise, which overlay leaves alone. Seeded, so the paper looks the same every time.
function paper() {
  function random(seed) {
    let state = seed >>> 0;
    return () => {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = state;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  function image(width, height, pixels) {
    const canvas = document.createElement('canvas');
    canvas.width = width;
    canvas.height = height;
    const context = canvas.getContext('2d');
    const data = context.createImageData(width, height);
    for (let i = 0; i < width * height; i++) data.data.set([pixels[i], pixels[i], pixels[i], 255], i * 4);
    context.putImageData(data, 0, 0);
    return `url(${canvas.toDataURL()})`;
  }
  const clamp = (v) => Math.max(0, Math.min(255, Math.round(v)));
  function noise(width, height, amplitude, seed) {
    const next = random(seed);
    return image(width, height, Array.from({ length: width * height }, () => {
      const bell = (next() * 2 - 1 + next() * 2 - 1 + next() * 2 - 1) / 3;
      return clamp(128 + bell * amplitude);
    }));
  }
  function bump(size, smoothing, gain, seed) {
    const next = random(seed);
    let height = Array.from({ length: size * size }, () => next());
    for (let pass = 0; pass < smoothing; pass++) {
      const blurred = new Array(size * size);
      for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
        let sum = 0;
        for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) sum += height[((y + dy + size) % size) * size + (x + dx + size) % size];
        blurred[y * size + x] = sum / 9;
      }
      height = blurred;
    }
    const slopes = new Array(size * size);
    for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
      slopes[y * size + x] = height[((y + 1) % size) * size + (x + 1) % size] - height[((y - 1 + size) % size) * size + (x - 1 + size) % size];
    }
    const spread = Math.sqrt(slopes.reduce((total, v) => total + v * v, 0) / slopes.length);
    return image(size, size, slopes.map((v) => clamp(128 + (spread ? v / spread * gain : 0))));
  }
  const root = document.documentElement.style;
  root.setProperty('--mottle', noise(12, 22, 30, 2));
  root.setProperty('--bump', bump(256, 4, 40, 3));
  root.setProperty('--grain', noise(256, 256, 125, 1));
  root.setProperty('--texel', `${256 / (window.devicePixelRatio || 1)}px`);
}


// MARK: - Page

const NO_HINT = { cells: new Map(), labels: new Map(), links: [], walls: [] };

function start() {
  // A different link pasted into the address bar is a different puzzle.
  window.addEventListener('hashchange', () => location.reload());
  paper();
  const $ = (id) => document.getElementById(id);
  const canvas = $('board'), status = $('status'), title = document.querySelector('h1');
  const help = $('help');
  const showHelp = (on) => { help.hidden = !on; (on ? $('help-close') : $('help-open')).focus(); };
  $('help-open').addEventListener('click', () => showHelp(true));
  $('help-close').addEventListener('click', () => showHelp(false));
  window.addEventListener('keydown', (e) => { if (e.key === 'Escape' && !help.hidden) showHelp(false); });
  const context = canvas.getContext('2d');
  const puzzle = G.decodePuzzle(location.hash.replace(/^#/, ''));
  if (!puzzle) {
    if (!location.hash.replace(/^#/, '')) $('problem').textContent = 'Open a puzzle link shared from the Gatewind app to play it here.';
    $('problem').hidden = false;
    $('stage').hidden = true;
    $('controls').hidden = true;
    status.textContent = '';
    return;
  }

  const route = new G.Route();
  let hint = null, hintSignature = null, solved = false, drag = null, scribbles = null, points = [], scribbled = false, held = null;
  const dark = window.matchMedia('(prefers-color-scheme: dark)');
  const sizeNow = () => ({ width: canvas.clientWidth, height: canvas.clientHeight });
  const signature = () => JSON.stringify([[...route.links].sort(), [...route.lockCounts], [...route.userWalls].sort(), [...route.userWallLockCounts], route.hintCount]);

  // The room is as big as fits: the width, or what the height leaves once the title and buttons are counted (with a
  // little kept back for a browser's own bars), so the buttons stay on screen.
  const stage = $('stage');
  function fitStage() {
    const main = stage.parentElement, style = getComputedStyle(main);
    const others = [...main.children].filter((c) => c !== stage && !c.hidden && c.id !== 'paper');
    const gap = parseFloat(style.rowGap) || 0;
    const chrome = others.reduce((sum, c) => sum + c.offsetHeight + gap, gap)
      + parseFloat(style.paddingTop) + parseFloat(style.paddingBottom);
    const margin = 12, cell = (stage.clientWidth - 2 * margin) / (puzzle.columns + 1.3);
    const wanted = cell * (puzzle.rows + 1.3) + 2 * margin;
    // Safari on a phone floats its toolbar over the bottom of the page without telling the page, so keep that clear.
    const bars = matchMedia('(pointer: coarse)').matches ? 150 : 24;
    const available = main.clientHeight - chrome - bars;
    stage.style.minHeight = Math.max(280, Math.min(wanted, available)) + 'px';
  }

  function render() {
    fitStage();
    const { width, height } = sizeNow();
    const scale = window.devicePixelRatio || 1;
    if (canvas.width !== Math.round(width * scale) || canvas.height !== Math.round(height * scale)) {
      canvas.width = Math.round(width * scale);
      canvas.height = Math.round(height * scale);
    }
    context.setTransform(scale, 0, 0, scale, 0, 0);
    const shown = hint || NO_HINT;
    draw(context, puzzle, { route, cells: shown.cells, labels: shown.labels, edges: new Set(shown.links.concat(shown.walls)) }, width, height, dark.matches);
  }

  // The buttons, as the app has them: Revert, Hint and Lock. While a hint is showing the other two are put away.
  const offersUnlock = () => route.isFullyLocked && route.hasOwnMarks;
  function refresh() {
    const hintShowing = hint !== null;
    $('revert').disabled = solved || (route.isEmpty && route.hintCount === 0);
    $('revert').classList.toggle('idle', !route.hasDraft);
    $('hint').disabled = !hintShowing && solved;
    $('hint').classList.toggle('closing', hintShowing);
    $('hint').setAttribute('aria-label', hintShowing ? 'Close hint' : 'Hint');
    $('lock').disabled = solved || !route.hasOwnMarks;
    $('lock').classList.toggle('locked', offersUnlock());
    $('lock').querySelector('.caption').textContent = offersUnlock() ? 'Unlock' : 'Lock';
    for (const id of ['revert', 'lock']) $(id).classList.toggle('away', hintShowing);
    $('buttons').hidden = solved;
    $('again').hidden = !solved;
    const card = $('hint-card');
    card.hidden = !hintShowing;
    if (hintShowing) { card.querySelector('h2').textContent = hint.title; card.querySelector('p').textContent = hint.wording; }
    const hints = route.hintCount;
    title.textContent = solved ? 'Solved!' : 'Gatewind';
    status.classList.toggle('solved', solved);
    if (solved) status.textContent = hints === 0 ? 'No hints.' : `${hints} ${hints === 1 ? 'hint' : 'hints'} used.`;
    else status.textContent = hints ? `${hints} ${hints === 1 ? 'hint' : 'hints'} used` : 'Draw one path through every cell, in one gate and out another.';
    render();
  }

  // Any change to the drawing puts a hint away, and a solved puzzle ends the play.
  function changed() {
    if (hint && signature() !== hintSignature) hint = null;
    if (!solved && route.isSolved(puzzle)) {
      // The finished route is shown in the draft blue, as the app's congratulations screen shows it.
      route.unlock();
      hint = null;
      solved = true;
      drag = null;
    }
    refresh();
  }

  // MARK: Touch

  const point = (event) => { const box = canvas.getBoundingClientRect(); return { x: event.clientX - box.left, y: event.clientY - box.top }; };

  function feed(p) {
    const { width, height } = sizeNow();
    const geometry = new G.Geometry(puzzle, width, height);
    points.push(geometry.inCells(p));
    const cell = geometry.cellAt(p);
    if (cell) drag.reach(puzzle, cell, route);
    for (const edge of scribbles.scribbled(p, geometry)) {
      scribbled = true;
      drag.scribble(puzzle, edge, route);
    }
  }

  canvas.addEventListener('pointerdown', (event) => {
    if (solved || drag) return;
    canvas.setPointerCapture(event.pointerId);
    drag = new G.BoardDrag();
    scribbles = new G.EdgeScribbleDetector();
    points = [];
    scribbled = false;
    event.preventDefault();
    feed(point(event));
    changed();
  });
  canvas.addEventListener('pointermove', (event) => {
    if (!drag) return;
    // A fast move can skip cells and edges, so follow each sample.
    const coalesced = event.getCoalescedEvents ? event.getCoalescedEvents() : [];
    for (const sample of coalesced.length ? coalesced : [event]) feed(point(sample));
    changed();
  });
  const end = () => {
    if (!drag) return;
    drag.end(puzzle, route, scribbled, points);
    drag = null;
    changed();
  };
  canvas.addEventListener('pointerup', end);
  canvas.addEventListener('pointercancel', end);

  // MARK: Buttons

  function restart() {
    route.assign(new G.Route());
    hint = null;
    solved = false;
    drag = null;
    refresh();
  }
  function askRestart() {
    if (confirm('Restart this puzzle?\n\nThis clears your drawing, your locks and the hints you\'ve used.')) restart();
  }

  // Tap to discard what isn't locked. Press and hold to start over, after asking.
  $('revert').addEventListener('pointerdown', () => {
    clearTimeout(held);
    held = setTimeout(() => { held = 'done'; askRestart(); }, 600);
  });
  const release = () => { if (held && held !== 'done') clearTimeout(held); };
  $('revert').addEventListener('pointerup', release);
  $('revert').addEventListener('pointerleave', release);
  $('revert').addEventListener('click', () => {
    if (held === 'done') { held = null; return; }
    if (route.hasDraft) { route.revertToLocked(); changed(); }
  });
  $('again').addEventListener('click', restart);

  // Takes the next logical step and explains the strategy behind it.
  $('hint').addEventListener('click', () => {
    if (hint) { hint = null; refresh(); return; }
    const next = globalThis.Gatewind.HintEngine.hint(puzzle, route);
    if (!next) return;
    route.apply(next);
    hint = next;
    hintSignature = signature();
    changed();
  });
  $('hint-card').addEventListener('click', () => { hint = null; refresh(); });

  // Locks the draft; when everything is already locked, unlocks it instead.
  $('lock').addEventListener('click', () => {
    if (route.isFullyLocked) route.unlock(); else route.lock();
    changed();
  });

  window.addEventListener('resize', render);
  new ResizeObserver(render).observe(canvas);
  dark.addEventListener('change', render);
  refresh();
  // Once the layout settles (fonts, mobile toolbars), draw again at the final size.
  requestAnimationFrame(render);

  // For testing the page itself.
  window.gatewindPage = { puzzle, route, get hint() { return hint; }, get solved() { return solved; }, restart };
}


if (typeof document !== 'undefined') start();
})();
