'use strict';

// Wrapped so the scripts' names don't collide when a page loads them all.
(() => {

// The rules of one Gatewind puzzle: the room (unpacked from the link, as Gatewind/Model/PuzzleLink.swift packs it), the
// route the player draws and what a drag does to it, the player's wall notes and locks, and how a finger's path turns
// into cells and edges. Each part follows the Swift of the same name: Route and Stroke in Puzzle.swift, and
// GridGeometry, EdgeScribbleDetector and BoardDrag in BoardLogic.swift.

const G = (globalThis.Gatewind = globalThis.Gatewind || {});

// MARK: - Cells, edges and the room

const SIDES = {
  up: { dr: -1, dc: 0 }, down: { dr: 1, dc: 0 }, left: { dr: 0, dc: -1 }, right: { dr: 0, dc: 1 },
};
const DIRECTIONS = Object.keys(SIDES);

// A link or wall between two cells is named by the two cells, lower one first.
function edgeKey(r1, c1, r2, c2) {
  return (r1 < r2 || (r1 === r2 && c1 < c2)) ? `${r1},${c1},${r2},${c2}` : `${r2},${c2},${r1},${c1}`;
}
function cellEdge(a, b) { return edgeKey(a.r, a.c, b.r, b.c); }
function parseEdge(key) {
  const [r1, c1, r2, c2] = key.split(',').map(Number);
  return { a: { r: r1, c: c1 }, b: { r: r2, c: c2 } };
}
function neighbor(cell, side) { return { r: cell.r + SIDES[side].dr, c: cell.c + SIDES[side].dc }; }
function same(a, b) { return a.r === b.r && a.c === b.c; }
function cellKey(cell) { return `${cell.r},${cell.c}`; }

// Unpacks a puzzle's code. Returns null if it isn't one.
function decodePuzzle(code) {
  if (typeof code !== 'string' || !/^[A-Za-z0-9_-]+$/.test(code)) return null;
  let text = code.replace(/-/g, '+').replace(/_/g, '/');
  while (text.length % 4) text += '=';
  let bytes;
  try {
    bytes = Uint8Array.from(typeof atob === 'function' ? atob(text) : Buffer.from(text, 'base64').toString('binary'), (ch) => ch.charCodeAt(0));
  } catch (error) { return null; }
  if (bytes.length < 2) return null;
  const rows = bytes[0], columns = bytes[1];
  if (!rows || !columns) return null;
  const count = rows * (columns - 1) + (rows - 1) * columns + 2 * columns + 2 * rows;
  if (bytes.length !== 2 + Math.ceil(count / 8)) return null;
  let index = 0;
  const next = () => { const bit = (bytes[2 + (index >> 3)] >> (index & 7)) & 1; index += 1; return bit === 1; };

  const walls = new Set(), doors = [];
  for (let r = 0; r < rows; r++) for (let c = 0; c < columns - 1; c++) if (next()) walls.add(edgeKey(r, c, r, c + 1));
  for (let r = 0; r < rows - 1; r++) for (let c = 0; c < columns; c++) if (next()) walls.add(edgeKey(r, c, r + 1, c));
  for (let c = 0; c < columns; c++) if (next()) doors.push({ r: 0, c, side: 'up' });
  for (let c = 0; c < columns; c++) if (next()) doors.push({ r: rows - 1, c, side: 'down' });
  for (let r = 0; r < rows; r++) if (next()) doors.push({ r, c: 0, side: 'left' });
  for (let r = 0; r < rows; r++) if (next()) doors.push({ r, c: columns - 1, side: 'right' });
  for (const door of doors) {
    door.outside = neighbor(door, door.side);
    door.link = cellEdge(door, door.outside);
  }
  return { rows, columns, walls, doors, cellCount: rows * columns };
}

function contains(puzzle, cell) { return cell.r >= 0 && cell.r < puzzle.rows && cell.c >= 0 && cell.c < puzzle.columns; }
function isDoor(puzzle, cell, side) { return puzzle.doors.some((d) => d.r === cell.r && d.c === cell.c && d.side === side); }

// Whether one step between two cells is allowed by the room: a door lets a step through to the cell outside.
function canStep(puzzle, from, to) {
  const key = cellEdge(from, to);
  if (puzzle.doors.some((door) => door.link === key)) return true;
  if (!contains(puzzle, from) || !contains(puzzle, to)) return false;
  return Math.abs(from.r - to.r) + Math.abs(from.c - to.c) === 1 && !puzzle.walls.has(key);
}

// MARK: - Route

// A drag in progress: where the pen is and what this drag has drawn. Its mode is decided by its first step and then
// fixed: 'draw', 'erase', 'drawWall' or 'eraseWall'.
function newStroke(current) {
  return { current, mode: null, added: new Set(), addedWalls: new Set(), passed: [] };
}
function cloneStroke(stroke) {
  return { current: stroke.current, mode: stroke.mode, added: new Set(stroke.added), addedWalls: new Set(stroke.addedWalls), passed: stroke.passed.slice() };
}

const FLICK_TRAVEL = 0.35, FLICK_STRAIGHTNESS = 1.5, GATE_DEPTH = 0.05, LATE_START = 0.25;

// The link meant by a quick flick that never left one cell: the one across the side of that cell the flick was nearest,
// along the way it moved. `points` are where the finger went, in cells from the room's top-left corner.
function flickThrough(points) {
  const cellAt = (p) => ({ r: Math.floor(p.y), c: Math.floor(p.x) });
  if (!points.length) return null;
  const first = points[0], last = points[points.length - 1];
  if (!points.every((p) => same(cellAt(p), cellAt(first)))) return null;
  const across = Math.abs(last.x - first.x), down = Math.abs(last.y - first.y);
  if (!(Math.max(across, down) >= FLICK_TRAVEL && Math.max(across, down) >= FLICK_STRAIGHTNESS * Math.min(across, down))) return null;
  const start = cellAt(first);
  const horizontal = across > down;
  const middle = horizontal ? (first.x + last.x) / 2 - start.c : (first.y + last.y) / 2 - start.r;
  const side = horizontal ? (middle > 0.5 ? 'right' : 'left') : (middle > 0.5 ? 'down' : 'up');
  return { from: start, to: neighbor(start, side) };
}

// How many times the finger went out through a door's opening, and the farthest past the wall it got, in cells.
function tripsThrough(points, door, puzzle) {
  let isOut = false, count = 0, deepest = 0;
  for (const p of points) {
    let depth, offCenter;
    switch (door.side) {
      case 'left': depth = -p.x; offCenter = Math.abs(p.y - door.r - 0.5); break;
      case 'right': depth = p.x - puzzle.columns; offCenter = Math.abs(p.y - door.r - 0.5); break;
      case 'up': depth = -p.y; offCenter = Math.abs(p.x - door.c - 0.5); break;
      default: depth = p.y - puzzle.rows; offCenter = Math.abs(p.x - door.c - 0.5);
    }
    if (offCenter >= 0.6) continue;
    deepest = Math.max(deepest, depth);
    if (!isOut && depth > GATE_DEPTH) { isOut = true; count += 1; } else if (isOut && depth <= 0) isOut = false;
  }
  return { count, deepest };
}

// The player's drawing: a set of links between adjacent cells, wall notes between cells, and locks and hint marks on
// both. Every cell has at most two links. Loops can be drawn, but never count as a solution.
class Route {
  constructor() {
    this.links = new Set();
    // How many times each link or wall has been locked since the last unlock. No entry means unlocked and editable;
    // anything above zero can't be erased. Locking stacks, which tells the links locked earlier from the latest ones.
    this.lockCounts = new Map();
    this.userWalls = new Set();
    this.userWallLockCounts = new Map();
    // What hints drew. It stays (gold once the hint is dismissed) until the puzzle is started over.
    this.hintLinks = new Set();
    this.hintWalls = new Set();
    this.hintCount = 0;
  }

  clone() {
    const copy = new Route();
    copy.assign(this);
    return copy;
  }

  // Becomes a copy of `other`.
  assign(other) {
    this.links = new Set(other.links);
    this.lockCounts = new Map(other.lockCounts);
    this.userWalls = new Set(other.userWalls);
    this.userWallLockCounts = new Map(other.userWallLockCounts);
    this.hintLinks = new Set(other.hintLinks);
    this.hintWalls = new Set(other.hintWalls);
    this.hintCount = other.hintCount;
  }

  lockCount(link) { return this.lockCounts.get(link) || 0; }
  lockCountOfWall(edge) { return this.userWallLockCounts.get(edge) || 0; }

  // Whether anything drawn is still unlocked. Links and walls made by hints are never draft: they can't be discarded.
  get hasDraft() {
    return [...this.links].some((l) => this.lockCount(l) === 0 && !this.hintLinks.has(l))
      || [...this.userWalls].some((w) => this.lockCountOfWall(w) === 0 && !this.hintWalls.has(w));
  }
  get isEmpty() { return this.links.size === 0 && this.userWalls.size === 0; }
  // Whether the player has anything of their own on the board, which locking and unlocking could act on.
  get hasOwnMarks() {
    return [...this.links].some((l) => !this.hintLinks.has(l)) || [...this.userWalls].some((w) => !this.hintWalls.has(w));
  }
  get isFullyLocked() { return !this.isEmpty && !this.hasDraft; }

  degree(cell) { return DIRECTIONS.filter((side) => this.links.has(cellEdge(cell, neighbor(cell, side)))).length; }

  // Locks everything drawn: every link and wall has its lock count raised by one.
  lock() {
    for (const link of this.links) this.lockCounts.set(link, this.lockCount(link) + 1);
    for (const wall of this.userWalls) this.userWallLockCounts.set(wall, this.lockCountOfWall(wall) + 1);
  }
  // Drops every lock, however many times it was applied.
  unlock() {
    this.lockCounts = new Map();
    this.userWallLockCounts = new Map();
  }
  // Discards everything that isn't locked.
  revertToLocked() {
    this.links = new Set([...this.links].filter((l) => this.lockCount(l) > 0 || this.hintLinks.has(l)));
    this.userWalls = new Set([...this.userWalls].filter((w) => this.lockCountOfWall(w) > 0 || this.hintWalls.has(w)));
  }

  // Draws a link outright, as a hint does.
  addLink(edge, byHint) {
    if (this.links.has(edge)) return;
    this.links.add(edge);
    if (byHint) this.hintLinks.add(edge);
  }
  // Marks a wall note on `edge`. Nothing happens if a link already crosses it.
  addUserWall(edge, byHint) {
    if (this.links.has(edge) || this.userWalls.has(edge)) return;
    this.userWalls.add(edge);
    if (byHint) this.hintWalls.add(edge);
  }
  // Takes away links and walls a hint found to be wrong, locked or not.
  removeMistakes(links, walls) {
    for (const link of links) { this.links.delete(link); this.lockCounts.delete(link); this.hintLinks.delete(link); }
    for (const wall of walls) { this.userWalls.delete(wall); this.userWallLockCounts.delete(wall); this.hintWalls.delete(wall); }
  }
  // Draws what a hint suggests and counts the hint as used. What it draws is marked as the hint's, so it stays.
  apply(hint) {
    // Wrong things go first, so what replaces them can go on the same edges.
    this.removeMistakes(hint.removedLinks, hint.removedWalls);
    for (const link of hint.links) this.addLink(link, true);
    for (const wall of hint.walls) this.addUserWall(wall, true);
    this.hintCount += 1;
  }

  // Moves the pen one cell from `stroke.current` to `cell`. A stroke whose first step crosses an existing link erases for
  // its whole length; any other stroke only draws, apart from undoing links it drew itself. A locked or hint link can't
  // be erased, so a stroke that starts along one slides over it and draws. Returns whether anything changed.
  step(puzzle, cell, stroke) {
    const from = stroke.current;
    if (stroke.mode === 'drawWall' || stroke.mode === 'eraseWall') return false;
    if (!canStep(puzzle, from, cell)) return false;
    const key = cellEdge(from, cell);
    // The route can't go through a wall the player has drawn.
    if (this.userWalls.has(key)) return false;

    // Backing out of a segment the stroke slid along.
    if (stroke.passed.length && stroke.passed[stroke.passed.length - 1] === key) {
      stroke.passed.pop();
      stroke.current = cell;
      return true;
    }

    // Starting along a link that can't be erased slides over it, to draw from further on.
    const isFixed = this.lockCount(key) > 0 || this.hintLinks.has(key);
    if (this.links.has(key) && isFixed && stroke.added.size === 0 && stroke.passed.length === 0 && stroke.mode !== 'erase') {
      stroke.mode = 'draw';
      stroke.passed.push(key);
      stroke.current = cell;
      return true;
    }

    // A draw stroke that has joined the end of an existing segment slides along it to the other end.
    if (this.links.has(key) && stroke.mode === 'draw' && !stroke.added.has(key) && !stroke.passed.includes(key)) {
      const entering = DIRECTIONS.map((side) => cellEdge(from, neighbor(from, side))).filter((e) => e !== key && this.links.has(e));
      if (entering.length === 1 && (stroke.added.has(entering[0]) || stroke.passed.includes(entering[0]))) {
        stroke.passed.push(key);
        stroke.current = cell;
        return true;
      }
    }

    if (this.links.has(key)) {
      // Retracing a link this stroke drew undoes it, in either mode. Anything else only erases in erase mode.
      const isOwn = stroke.added.has(key);
      if (!(isOwn || stroke.mode !== 'draw') || this.lockCount(key) !== 0 || this.hintLinks.has(key)) return false;
      if (!stroke.mode) stroke.mode = 'erase';
      this.links.delete(key);
      stroke.added.delete(key);
      stroke.current = cell;
      return true;
    }

    if (stroke.mode === 'erase' || this.degree(from) >= 2 || this.degree(cell) >= 2) return false;
    if (!stroke.mode) stroke.mode = 'draw';
    this.links.add(key);
    stroke.added.add(key);
    stroke.current = cell;
    return true;
  }

  // Walks the pen one cell at a time toward `target`, as far as the rules allow, so a fast drag doesn't skip cells. A drag
  // that hasn't done anything yet and can't get there picks the pen up at `target`, so one that began in a full cell,
  // or just the wrong side of a line, isn't dead from the start.
  extend(puzzle, target, stroke) {
    while (!same(stroke.current, target)) {
      const dr = target.r - stroke.current.r, dc = target.c - stroke.current.c;
      const vertical = dr === 0 ? null : (dr > 0 ? 'down' : 'up');
      const horizontal = dc === 0 ? null : (dc > 0 ? 'right' : 'left');
      const ordered = (Math.abs(dr) >= Math.abs(dc) ? [vertical, horizontal] : [horizontal, vertical]).filter(Boolean);
      const current = stroke.current;
      if (!ordered.some((side) => this.step(puzzle, neighbor(current, side), stroke))) {
        if (!stroke.mode) stroke.current = target;
        return;
      }
    }
  }

  // Handles a back-and-forth scribble along `edge`. A stroke whose first scribble lands on an existing wall note erases
  // wall notes for its whole length; otherwise it draws them. Notes can't go on real walls or the outer wall (except
  // across a door, which marks the door as not used), or through the route. Returns whether anything changed.
  toggleWall(puzzle, edge, stroke) {
    // A stroke that has already been drawing or erasing route links stays a route stroke.
    if (stroke.mode && stroke.mode !== 'drawWall' && stroke.mode !== 'eraseWall') return false;
    const { a, b } = parseEdge(edge);
    const isDoorEdge = puzzle.doors.some((d) => d.link === edge);
    const isInterior = contains(puzzle, a) && contains(puzzle, b) && !puzzle.walls.has(edge);
    if (!isInterior && !isDoorEdge) return false;

    const exists = this.userWalls.has(edge);
    const mode = stroke.mode || (exists ? 'eraseWall' : 'drawWall');
    if (mode === 'drawWall') {
      // A wall can't go through the route: no link may cross this edge.
      if (exists || this.links.has(edge)) return false;
      this.userWalls.add(edge);
      stroke.addedWalls.add(edge);
    } else {
      if (!exists || this.lockCountOfWall(edge) !== 0 || this.hintWalls.has(edge)) return false;
      this.userWalls.delete(edge);
      stroke.addedWalls.delete(edge);
    }
    stroke.mode = mode;
    return true;
  }

  // Settles, when a drag ends, what couldn't be told while it was still going. `before` is the route as the drag found
  // it, and `points` is where the finger went, in cells from the room's top-left corner. Not for a drag that scribbled
  // a wall. Returns the names of the allowances made.
  finishDrag(puzzle, before, points) {
    // Going back and forth across a gate, only just past the wall, doesn't mean to leave a route through it.
    for (const door of puzzle.doors) {
      if (this.links.has(door.link) && !before.links.has(door.link)) {
        const trips = tripsThrough(points, door, puzzle);
        if (trips.count >= 2 && trips.deepest < 0.3) {
          this.removeMistakes([door.link], []);
          return ['gateWobble'];
        }
      }
    }
    if (!this.sameMarks(before)) return [];

    // The drag did nothing: it may have been a flick too short to leave its cell, or have landed a little late.
    const flick = this.flick(puzzle, points);
    if (flick) return [flick];
    return this.drawBehind(puzzle, points) ? ['lateStart'] : [];
  }

  sameMarks(other) {
    const eq = (a, b) => a.size === b.size && [...a].every((x) => b.has(x));
    return eq(this.links, other.links) && eq(this.userWalls, other.userWalls);
  }

  flick(puzzle, points) {
    // One that ran into the outer wall, away from any gate, counts as having stayed in the room. A finger barely past
    // the wall at a gate hasn't gone through it, so that counts as staying in too.
    const wentOut = puzzle.doors.some((d) => tripsThrough(points, d, puzzle).deepest > GATE_DEPTH);
    const inRoom = wentOut ? points : points.map((p) => ({
      x: Math.min(Math.max(p.x, 0), puzzle.columns - 0.001), y: Math.min(Math.max(p.y, 0), puzzle.rows - 0.001),
    }));
    const flick = flickThrough(inRoom);
    if (!flick) return null;
    // Drags one cell across, as a longer stroke would, and says whether that changed anything.
    const drag = (cell) => {
      const pen = newStroke(flick.from);
      const was = this.links.size;
      const had = new Set(this.links);
      this.step(puzzle, cell, pen);
      return this.links.size !== was || [...this.links].some((l) => !had.has(l));
    };
    const isThere = this.links.has(cellEdge(flick.from, flick.to));
    if (drag(flick.to)) return isThere ? 'flickErase' : 'flick';
    // The nearest side can't take a link, so the one on the other side of the cell was meant.
    const opposite = { r: 2 * flick.from.r - flick.to.r, c: 2 * flick.from.c - flick.to.c };
    if (!isThere && !this.links.has(cellEdge(flick.from, opposite)) && drag(opposite)) return 'flickOtherSide';
    return null;
  }

  // A finger that lands just past a grid line starts the drag a cell late. When it went on to somewhere it couldn't draw,
  // draws the link into its first cell from the one behind. Says whether it did.
  drawBehind(puzzle, points) {
    if (!points.length) return false;
    const first = points[0], last = points[points.length - 1];
    const across = last.x - first.x, down = last.y - first.y;
    const horizontal = Math.abs(across) > Math.abs(down);
    const travel = horizontal ? across : down;
    if (!(Math.abs(travel) >= FLICK_TRAVEL && Math.abs(travel) >= FLICK_STRAIGHTNESS * Math.min(Math.abs(across), Math.abs(down)))) return false;
    const start = { r: Math.floor(first.y), c: Math.floor(first.x) };
    const inside = horizontal ? first.x - start.c : first.y - start.r;
    if (!contains(puzzle, start) || (travel > 0 ? inside : 1 - inside) > LATE_START) return false;
    const onward = horizontal ? (travel > 0 ? 'right' : 'left') : (travel > 0 ? 'down' : 'up');
    const ahead = neighbor(start, onward);
    const behind = { r: 2 * start.r - ahead.r, c: 2 * start.c - ahead.c };
    // A drag that could have drawn ahead and didn't was taken back on purpose.
    const forward = this.clone();
    forward.step(puzzle, ahead, newStroke(start));
    if ([...forward.links].some((l) => !this.links.has(l)) || this.links.has(cellEdge(behind, start))) return false;
    const was = new Set(this.links);
    this.step(puzzle, start, newStroke(behind));
    return [...this.links].some((l) => !was.has(l)) || this.links.size !== was.size;
  }

  // Solved when the links form one path through every cell from one door to another, with no other links (so no loops,
  // stray segments or extra doors).
  isSolved(puzzle) {
    const used = puzzle.doors.filter((door) => this.links.has(door.link));
    if (used.length !== 2 || this.links.size !== puzzle.cellCount + 1) return false;
    const [start, end] = used;
    let previous = start.outside, current = { r: start.r, c: start.c }, visited = 0;
    for (;;) {
      visited += 1;
      if (visited > puzzle.cellCount) return false;
      const onward = DIRECTIONS.map((side) => neighbor(current, side))
        .filter((cell) => !same(cell, previous) && this.links.has(cellEdge(current, cell)));
      if (onward.length !== 1) return false;
      const next = onward[0];
      if (!contains(puzzle, next)) return same(next, end.outside) && visited === puzzle.cellCount;
      previous = current;
      current = next;
    }
  }
}

// MARK: - Geometry

// Every size is a fraction of the cell's, as in GridGeometry in Gatewind/Model/BoardLogic.swift.
class Geometry {
  constructor(puzzle, width, height, margin = 12) {
    this.puzzle = puzzle;
    this.rows = puzzle.rows;
    this.columns = puzzle.columns;
    this.cell = Math.max(1, Math.min((width - 2 * margin) / (puzzle.columns + 1.3), (height - 2 * margin) / (puzzle.rows + 1.3)));
    this.x = (width - this.cell * puzzle.columns) / 2;
    this.y = (height - this.cell * puzzle.rows) / 2;
    this.wall = this.cell * 0.13;
    this.reach = this.wall * 1.5;
    this.border = this.cell * 0.084375;
    this.routeWidth = this.cell * 0.22;
  }

  static get cellReach() { return 0.30; }

  // `point` measured in cells from the room's top-left corner, so it means the same on any screen.
  inCells(point) { return { x: (point.x - this.x) / this.cell, y: (point.y - this.y) / this.cell }; }

  inGrid(point) {
    const u = (point.x - this.x) / this.cell, v = (point.y - this.y) / this.cell;
    return u >= 0 && v >= 0 && u < this.columns && v < this.rows;
  }

  // The cell under a point. A point just outside a door, near the middle of its opening, is the cell beyond that door.
  cellAt(point) {
    const u = (point.x - this.x) / this.cell, v = (point.y - this.y) / this.cell;
    if (u >= 0 && v >= 0 && u < this.columns && v < this.rows) {
      return { r: Math.min(this.rows - 1, Math.floor(v)), c: Math.min(this.columns - 1, Math.floor(u)) };
    }
    // The cell outside a door counts once the finger is just past the wall and near the middle of the opening. The little
    // margin keeps a finger resting on the line from counting.
    const depth = 0.05, reach = 0.6;
    for (const door of this.puzzle.doors) {
      const o = door.outside;
      let isOutside;
      switch (door.side) {
        case 'up': isOutside = v < -depth && Math.abs(u - o.c - 0.5) <= reach; break;
        case 'down': isOutside = v > this.rows + depth && Math.abs(u - o.c - 0.5) <= reach; break;
        case 'left': isOutside = u < -depth && Math.abs(v - o.r - 0.5) <= reach; break;
        default: isOutside = u > this.columns + depth && Math.abs(v - o.r - 0.5) <= reach;
      }
      if (isOutside) return o;
    }
    return null;
  }

  // The edge between two cells the finger is lying along, if it's in the strip beside a grid line and away from the
  // corners, and how far along that line (in cells) it is. If the finger is already following `current`, it keeps
  // counting as that edge through a little wobble across the line and overshoot past either end.
  edgeAt(point, current) {
    const puzzle = this.puzzle, rows = this.rows, columns = this.columns;
    const { x: u, y: v } = this.inCells(point);

    if (current) {
      const e = parseEdge(current);
      const vertical = e.a.r === e.b.r;
      const line = vertical ? e.b.c : e.b.r;
      const start = vertical ? e.a.r : e.a.c;
      const across = vertical ? u : v;
      const along = vertical ? v : u;
      const tolerance = 0.4;
      if (Math.abs(across - line) < 0.5 - Geometry.cellReach + 0.10 && along > start - tolerance && along < start + 1 + tolerance) {
        return { edge: current, along: Math.min(start + 1, Math.max(start, along)) };
      }
    }

    // A door's opening can be picked up anywhere along its width.
    const band = 0.5 - Geometry.cellReach;
    for (const door of puzzle.doors) {
      let across, along, start, line;
      switch (door.side) {
        case 'up': [across, along, start, line] = [v, u, door.c, 0]; break;
        case 'down': [across, along, start, line] = [v, u, door.c, rows]; break;
        case 'left': [across, along, start, line] = [u, v, door.r, 0]; break;
        default: [across, along, start, line] = [u, v, door.r, columns];
      }
      if (Math.abs(across - line) < band && along >= start && along < start + 1) return { edge: door.link, along };
    }

    // Allow a little beyond the room so a scribble across a door's opening can stray outside.
    const slack = 0.3;
    if (u < -slack || v < -slack || u > columns + slack || v > rows + slack) return null;

    const nearU = Math.round(u), nearV = Math.round(v);
    const nearVerticalLine = Math.abs(u - nearU) < band;
    const nearHorizontalLine = Math.abs(v - nearV) < band;
    const scribbleable = (edge) => {
      const e = parseEdge(edge);
      return (contains(puzzle, e.a) && contains(puzzle, e.b) && !puzzle.walls.has(edge)) || puzzle.doors.some((d) => d.link === edge);
    };

    if (nearVerticalLine && !nearHorizontalLine) {
      if (v < 0 || v >= rows) return null;
      const line = nearU, row = Math.min(rows - 1, Math.floor(v));
      let edge;
      if (line >= 1 && line < columns) edge = edgeKey(row, line - 1, row, line);
      else if (line === 0) edge = edgeKey(row, -1, row, 0);
      else if (line === columns) edge = edgeKey(row, columns - 1, row, columns);
      else return null;
      return scribbleable(edge) ? { edge, along: v } : null;
    }
    if (nearHorizontalLine && !nearVerticalLine) {
      if (u < 0 || u >= columns) return null;
      const line = nearV, column = Math.min(columns - 1, Math.floor(u));
      let edge;
      if (line >= 1 && line < rows) edge = edgeKey(line - 1, column, line, column);
      else if (line === 0) edge = edgeKey(-1, column, 0, column);
      else if (line === rows) edge = edgeKey(rows - 1, column, rows, column);
      else return null;
      return scribbleable(edge) ? { edge, along: u } : null;
    }
    return null;
  }
}

// MARK: - Scribbles and drags

// Recognises dragging back and forth along a cell edge, which draws or erases a wall note there. The first scribble of a
// drag needs a reversal of direction and about half a cell of travel; after that, sliding along further edges counts
// straight away.
class EdgeScribbleDetector {
  constructor() { this.reset(); }

  reset() {
    this.isRuledOut = false;
    this.startPoint = null;
    this.edge = null;
    this.lastAlong = 0;
    this.direction = 0;
    this.travel = 0;
    this.reversals = 0;
    this.lastToggled = null;
    this.scribbledThisDrag = false;
    this.doorRegion = null;
    this.lastPoint = { x: 0, y: 0 };
    this.directionX = 0;
    this.directionY = 0;
    this.regionTravel = 0;
    this.regionReversals = 0;
    this.lastToggledDoor = null;
  }

  // Feeds in the next finger position and returns the edges it has just scribbled on, if any.
  scribbled(point, geometry) {
    this.track(point, geometry.cell);
    if (this.isRuledOut) return [];
    const hit = geometry.edgeAt(point, this.edge);
    const along = this.updateEdge(hit ? hit.edge : null, hit ? hit.along : 0);
    const door = this.updateDoor(point, geometry);
    return [along, door].filter(Boolean);
  }

  // A scribble stays close to where it began. Once the finger has gone well beyond that without scribbling, the drag is a
  // route and the detector stops looking for scribbles.
  track(point, cellSize) {
    if (this.isRuledOut || this.scribbledThisDrag) return;
    if (!this.startPoint) { this.startPoint = point; return; }
    if (Math.hypot(point.x - this.startPoint.x, point.y - this.startPoint.y) > cellSize * 1.5) {
      this.isRuledOut = true;
      this.edge = null;
      this.doorRegion = null;
    }
  }

  // While the finger is inside the cell outside a door, a scribble back and forth (two reversals, about a cell of travel,
  // along either axis) marks that door, even away from the door's opening itself.
  updateDoor(point, geometry) {
    const door = geometry.puzzle.doors.find((d) => {
      const o = d.outside, x = geometry.x + o.c * geometry.cell, y = geometry.y + o.r * geometry.cell;
      return point.x >= x && point.x < x + geometry.cell && point.y >= y && point.y < y + geometry.cell;
    });
    if (!door) { this.doorRegion = null; return null; }

    const cell = geometry.cell;
    if (door !== this.doorRegion) {
      this.doorRegion = door;
      this.lastPoint = { x: point.x, y: point.y };
      this.directionX = 0;
      this.directionY = 0;
      this.regionTravel = 0;
      this.regionReversals = 0;
      if (this.lastToggledDoor !== door) this.lastToggledDoor = null;
    } else {
      const dx = point.x - this.lastPoint.x, dy = point.y - this.lastPoint.y;
      if (Math.abs(dx) >= cell * 0.02) {
        const sign = dx > 0 ? 1 : -1;
        if (this.directionX !== 0 && sign !== this.directionX) this.regionReversals += 1;
        this.directionX = sign;
        this.regionTravel += Math.abs(dx) / cell;
        this.lastPoint.x = point.x;
      }
      if (Math.abs(dy) >= cell * 0.02) {
        const sign = dy > 0 ? 1 : -1;
        if (this.directionY !== 0 && sign !== this.directionY) this.regionReversals += 1;
        this.directionY = sign;
        this.regionTravel += Math.abs(dy) / cell;
        this.lastPoint.y = point.y;
      }
    }

    if (this.lastToggledDoor === door) return null;
    const scribbled = this.scribbledThisDrag ? this.regionTravel >= 0.35 : (this.regionReversals >= 2 && this.regionTravel >= 0.8);
    if (!scribbled) return null;
    this.lastToggledDoor = door;
    this.scribbledThisDrag = true;
    return door.link;
  }

  // Feeds in where the finger is along an edge (or null if it isn't on one). Returns the edge when the finger has just
  // scribbled on it.
  updateEdge(newEdge, along) {
    if (!newEdge) { this.edge = null; return null; }
    if (newEdge !== this.edge) {
      this.edge = newEdge;
      this.lastAlong = along;
      this.direction = 0;
      this.travel = 0;
      this.reversals = 0;
      if (this.lastToggled !== newEdge) this.lastToggled = null;
    } else {
      const delta = along - this.lastAlong;
      if (Math.abs(delta) >= 0.01) {
        const sign = delta > 0 ? 1 : -1;
        if (this.direction !== 0 && sign !== this.direction) this.reversals += 1;
        this.direction = sign;
        this.travel += Math.abs(delta);
        this.lastAlong = along;
      }
    }
    if (this.lastToggled === newEdge) return null;
    const scribbled = this.scribbledThisDrag ? this.travel >= 0.3 : (this.reversals >= 1 && this.travel >= 0.55);
    if (!scribbled) return null;
    this.lastToggled = newEdge;
    this.scribbledThisDrag = true;
    return newEdge;
  }
}

// What a drag does to the route, from the cells and wall scribbles it passes over. It changes the route it is given.
class BoardDrag {
  constructor() {
    this.stroke = null;
    // The route as it was when the drag began, so a drag that turns out to be an edge scribble can throw away the route
    // changes it made on the way.
    this.start = null;
  }

  // The finger is over `cell`.
  reach(puzzle, cell, route) {
    if (!this.stroke) {
      this.stroke = newStroke(cell);
      this.start = route.clone();
      return;
    }
    route.extend(puzzle, cell, this.stroke);
  }

  // The finger scribbled on `edge`: every drag starts out as a route, so undo what this one did to the route and draw (or
  // erase) the wall instead.
  scribble(puzzle, edge, route) {
    const current = this.stroke ? cloneStroke(this.stroke) : newStroke(parseEdge(edge).a);
    const updated = route.clone();
    if (current.mode === 'draw' || current.mode === 'erase') {
      if (this.start) updated.assign(this.start);
      current.added = new Set();
      current.passed = [];
      current.mode = null;
    }
    if (updated.toggleWall(puzzle, edge, current)) {
      if (!this.stroke) this.start = route.clone();
      route.assign(updated);
      this.stroke = current;
    } else if (!this.stroke) {
      this.start = route.clone();
      this.stroke = current;
    }
  }

  // The finger lifted. `points` is where it went, in cells from the room's top-left corner, and `scribbled` is whether the
  // drag scribbled on any edge. Returns the names of the allowances made.
  end(puzzle, route, scribbled, points) {
    const made = scribbled ? [] : route.finishDrag(puzzle, this.start || route, points);
    this.stroke = null;
    this.start = null;
    return made;
  }
}

Object.assign(G, {
  edgeKey, cellEdge, parseEdge, neighbor, same, cellKey, decodePuzzle, contains, isDoor, canStep, SIDES, DIRECTIONS,
  newStroke, Route, Geometry, EdgeScribbleDetector, BoardDrag, flickThrough,
});
if (typeof module !== 'undefined') module.exports = G;
})();
