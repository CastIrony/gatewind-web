'use strict';

// Wrapped so the scripts' names don't collide when a page loads them all.
(() => {

// The hint engine, ported from Gatewind/Model/Hint.swift: it works out the next logical step of a puzzle from what the
// player has drawn and explains the strategy behind it. The rules, the order of strategies and the wording are the app's.
// Where the app picks among equally good steps at random, so does this (`board.random` can be replaced for tests).

if (typeof require !== 'undefined' && !(globalThis.Gatewind && globalThis.Gatewind.Route)) require('./rules.js');
const G = globalThis.Gatewind;

// A hint: what to draw, why, and which cells to point out. Orange ('primary') cells are what the hint is about, purple
// ('secondary') ones what it points to along the way, and red ('conflict') where something goes wrong.
function makeHint(fields) {
  return Object.assign({
    title: '', wording: '', links: [], walls: [], cells: new Map(), labels: new Map(),
    isMistake: false, removedLinks: [], removedWalls: [], kind: null,
  }, fields);
}

function listOf(names) {
  if (names.length <= 1) return names.join('');
  if (names.length === 2) return `${names[0]} and ${names[1]}`;
  return `${names.slice(0, -1).join(', ')}, and ${names[names.length - 1]}`;
}

function randomElement(list, random) { return list.length ? list[Math.floor(random() * list.length)] : undefined; }
function shuffled(list, random) {
  const copy = list.slice();
  for (let i = copy.length - 1; i > 0; i--) {
    const j = Math.floor(random() * (i + 1));
    [copy[i], copy[j]] = [copy[j], copy[i]];
  }
  return copy;
}
const range = (n) => Array.from({ length: n }, (_, i) => i);

class UnionFind {
  constructor(count) { this.parent = range(count); }
  find(node) {
    while (this.parent[node] !== node) {
      this.parent[node] = this.parent[this.parent[node]];
      node = this.parent[node];
    }
    return node;
  }
  union(first, second) {
    const a = this.find(first), b = this.find(second);
    if (a !== b) this.parent[a] = b;
  }
}

// What propagation did, step by step, so a proof can show the chain that led to a contradiction.
class Trace {
  constructor() { this.events = []; this.lastEvent = new Map(); this.conflictPremises = new Set(); }

  record(kind, cell, used, closed, board) {
    let premises;
    if (cell !== null && cell !== undefined && kind !== 'avoidLoop') {
      premises = new Set(board.incident[cell].filter((l) => this.lastEvent.has(l)).map((l) => this.lastEvent.get(l)));
    } else if (kind === 'avoidLoop' && cell !== null && cell !== undefined) {
      // Loops depend on the path drawn so far as well as the cell's own sides.
      premises = new Set(board.incident[cell].filter((l) => this.lastEvent.has(l)).map((l) => this.lastEvent.get(l)));
      this.events.forEach((event, index) => { if (event.used.length) premises.add(index); });
    } else {
      premises = new Set(this.events.map((_, i) => i));
    }
    this.events.push({ kind, cell, used, closed, premises });
    for (const link of used.concat(closed)) this.lastEvent.set(link, this.events.length - 1);
  }

  // The events the contradiction rests on, in order, leaving out the assumption itself.
  chain() {
    const needed = new Set();
    const queue = [...this.conflictPremises];
    while (queue.length) {
      const index = queue.pop();
      if (!needed.has(index)) {
        needed.add(index);
        queue.push(...this.events[index].premises);
      }
    }
    return [...needed].sort((a, b) => a - b).map((i) => this.events[i]).filter((e) => e.kind !== 'assumption');
  }
}

// The puzzle as a set of links that are each used (1), ruled out (-1), or still unknown (0).
class HintBoard {
  constructor(puzzle) {
    this.puzzle = puzzle;
    this.cellCount = puzzle.cellCount;
    this.nodeCount = puzzle.cellCount + puzzle.doors.length;
    this.links = [];
    this.incident = range(puzzle.cellCount).map(() => []);
    this.doorLinks = [];
    this.indexOfEdge = new Map();
    this.random = Math.random;

    const add = (link) => {
      const index = this.links.length;
      this.links.push(link);
      this.indexOfEdge.set(link.edge, index);
      this.incident[link.a].push(index);
      if (!link.isDoor) this.incident[link.b].push(index);
      if (link.isDoor) this.doorLinks.push(index);
    };
    for (let r = 0; r < puzzle.rows; r++) {
      for (let c = 0; c < puzzle.columns; c++) {
        const cell = { r, c };
        for (const side of ['right', 'down']) {
          const next = G.neighbor(cell, side);
          if (!G.contains(puzzle, next) || puzzle.walls.has(G.cellEdge(cell, next))) continue;
          add({ a: r * puzzle.columns + c, b: next.r * puzzle.columns + next.c, edge: G.cellEdge(cell, next), isDoor: false });
        }
      }
    }
    puzzle.doors.forEach((door, index) => {
      add({ a: door.r * puzzle.columns + door.c, b: puzzle.cellCount + index, edge: door.link, isDoor: true });
    });
    for (const link of this.links) link.other = (node) => (node === link.a ? link.b : link.a);
  }

  cell(index) { return { r: Math.floor(index / this.puzzle.columns), c: index % this.puzzle.columns }; }

  // 1 for a link the route uses, -1 for one ruled out by a wall the player drew, 0 for the rest.
  status(route) {
    const status = new Array(this.links.length).fill(0);
    for (const edge of route.links) { const i = this.indexOfEdge.get(edge); if (i !== undefined) status[i] = 1; }
    for (const edge of route.userWalls) {
      const i = this.indexOfEdge.get(edge);
      if (i !== undefined && status[i] === 0) status[i] = -1;
    }
    return status;
  }

  // The state with every undecided link that is closed off for an obvious reason marked closed: one touching a cell that
  // already has two links, one that would close a loop, or a door once two are used.
  closingImplicit(status) {
    const result = status.slice();
    const { uf, degree, usedDoors } = this.components(status);
    this.links.forEach((link, index) => {
      if (status[index] !== 0) return;
      const closed = link.isDoor
        ? usedDoors === 2 || degree[link.a] === 2
        : degree[link.a] === 2 || degree[link.b] === 2 || uf.find(link.a) === uf.find(link.b);
      if (closed) result[index] = -1;
    });
    return result;
  }

  // The pieces of route the used links make, how many links each cell has, and how many doors are used.
  components(status) {
    const uf = new UnionFind(this.nodeCount);
    const degree = new Array(this.cellCount).fill(0);
    let usedDoors = 0, loopCell = null;
    this.links.forEach((link, index) => {
      if (status[index] !== 1) return;
      if (uf.find(link.a) === uf.find(link.b) && loopCell === null) loopCell = link.a;
      uf.union(link.a, link.b);
      degree[link.a] += 1;
      if (link.isDoor) usedDoors += 1; else degree[link.b] += 1;
    });
    return { uf, degree, usedDoors, loopCell };
  }

  // The ways `cell` could take the `needed` links it still lacks from `unknown`, leaving out any that would join two ends
  // of the same piece of route into a loop.
  validCombinations(cell, unknown, needed, uf) {
    if (needed <= 0) return [[]];
    const own = uf.find(cell);
    const far = unknown.map((l) => uf.find(this.links[l].other(cell)));
    if (needed === 1) return unknown.map((_, i) => i).filter((i) => far[i] !== own).map((i) => [unknown[i]]);
    const result = [];
    for (let first = 0; first < unknown.length; first++) {
      for (let second = first + 1; second < unknown.length; second++) {
        if (far[first] !== far[second] && far[first] !== own && far[second] !== own) result.push([unknown[first], unknown[second]]);
      }
    }
    return result;
  }

  // MARK: Propagation

  // Applies the rules until nothing more follows: every cell ends with two links, none closes a loop, and exactly two
  // doors are used. Returns what goes wrong if the state can't be completed, as { kind, cell }.
  propagate(status, trace) {
    const result = this.propagateCore(status, trace);
    if (trace && result) {
      if (result.kind === 'deadEnd' || result.kind === 'tooManyLinks') {
        trace.conflictPremises = new Set(this.incident[result.cell].filter((l) => trace.lastEvent.has(l)).map((l) => trace.lastEvent.get(l)));
      } else {
        trace.conflictPremises = new Set(trace.events.map((_, i) => i));
      }
    }
    return result;
  }

  propagateCore(status, trace) {
    const doorLinks = this.doorLinks;
    pass: for (;;) {
      const { uf, degree, usedDoors, loopCell } = this.components(status);
      if (loopCell !== null) return { kind: 'loop', cell: loopCell };

      // Parity: color the cells like a chessboard, and a route alternates colors. Through an even number of cells it starts
      // on one color and ends on the other; through an odd number, both ends are on the color with more cells.
      const doorsUsed = [], doorsClosed = [];
      if (this.cellCount % 2 === 1) {
        for (const index of doorLinks) {
          if (this.doorColor(index) === 0) continue;
          if (status[index] === 1) return { kind: 'wrongDoorCount' };
          if (status[index] === 0) { status[index] = -1; doorsClosed.push(index); }
        }
      } else {
        for (const color of [0, 1]) {
          const used = doorLinks.filter((l) => status[l] === 1 && this.doorColor(l) === color);
          const open = doorLinks.filter((l) => status[l] === 0 && this.doorColor(l) === color);
          if (used.length > 1 || used.length + open.length < 1) return { kind: 'wrongDoorCount' };
          if (used.length === 1) {
            for (const index of open) { status[index] = -1; doorsClosed.push(index); }
          } else if (open.length === 1) {
            status[open[0]] = 1;
            doorsUsed.push(open[0]);
          }
        }
      }
      if (doorsUsed.length || doorsClosed.length) {
        if (trace) trace.record('doors', null, doorsUsed, doorsClosed, this);
        continue pass;
      }

      const unknownDoors = doorLinks.filter((l) => status[l] === 0);
      if (usedDoors > 2 || usedDoors + unknownDoors.length < 2) return { kind: 'wrongDoorCount' };
      if (unknownDoors.length) {
        if (usedDoors === 2) {
          for (const index of unknownDoors) status[index] = -1;
          if (trace) trace.record('doors', null, [], unknownDoors, this);
          continue pass;
        }
        if (usedDoors + unknownDoors.length === 2) {
          for (const index of unknownDoors) status[index] = 1;
          if (trace) trace.record('doors', null, unknownDoors, [], this);
          continue pass;
        }
      }
      if (usedDoors === 2) {
        const ends = doorLinks.filter((l) => status[l] === 1).map((l) => this.links[l].a);
        if (uf.find(ends[0]) === uf.find(ends[1])) {
          const root = uf.find(ends[0]);
          for (let cell = 0; cell < this.cellCount; cell++) if (uf.find(cell) !== root) return { kind: 'earlyFinish', cell };
        }
      }

      for (let cell = 0; cell < this.cellCount; cell++) {
        if (degree[cell] > 2) return { kind: 'tooManyLinks', cell };
        const needed = 2 - degree[cell];
        const unknown = this.incident[cell].filter((l) => status[l] === 0);
        if (unknown.length < needed) return { kind: 'deadEnd', cell };
        if (!unknown.length) continue;
        const valid = this.validCombinations(cell, unknown, needed, uf);
        if (!valid.length) return { kind: 'deadEnd', cell };
        let forced = new Set(valid[0]);
        const possible = new Set();
        for (const combination of valid) {
          forced = new Set([...forced].filter((l) => combination.includes(l)));
          for (const l of combination) possible.add(l);
        }
        const usedNow = [], closedNow = [];
        for (const index of unknown) {
          if (forced.has(index)) { status[index] = 1; usedNow.push(index); }
          else if (!possible.has(index)) { status[index] = -1; closedNow.push(index); }
        }
        if (usedNow.length || closedNow.length) {
          const kind = needed === 0 ? 'complete' : (unknown.length === needed ? 'onlyOpen' : 'avoidLoop');
          if (trace) trace.record(kind, cell, usedNow, closedNow, this);
          continue pass;
        }
      }
      return null;
    }
  }

  // MARK: Simple steps

  // Why each closed side is closed, with the complete neighbors said together rather than one clause each.
  clauses(blocked) {
    const full = blocked.filter((s) => s.kind === 'full');
    if (full.length < 2) return blocked.map((s) => this.clause(s));
    const together = `the ${listOf(full.map((s) => s.direction))} purple cells are already complete`;
    return blocked.filter((s) => s.kind !== 'full' || s === full[0]).map((s) => (s === full[0] ? together : this.clause(s)));
  }

  // Why a closed side is closed, as a clause. Purple cells are the neighbors that close the side.
  clause(side) {
    switch (side.kind) {
      case 'full': return `the ${side.direction} purple cell is already complete`;
      case 'loop': return `the ${side.direction} purple cell is the other end of the same path, which would close a loop`;
      default: return `the ${side.direction} is ${this.reason(side.kind)}`;
    }
  }

  reason(kind) {
    switch (kind) {
      case 'outer': return 'an outer wall';
      case 'wall': return 'a wall';
      case 'userWall': return 'a wall you drew';
      case 'doorsUsed': return 'a gate, and the path already uses two gates';
      default: return '';
    }
  }

  // The simplest step the cells' sides force, or the doors if nothing else does. A cell that is plainly forced by walls
  // and complete neighbors beats one that needs the loop rule, which beats one that needs the doors; among equals one is
  // chosen at random so the hints don't sweep the board in order.
  simpleStep(status) {
    const { uf, degree, usedDoors } = this.components(status);
    const offers = [];
    const offer = (score, hint) => offers.push({ score, hint });

    for (let index = 0; index < this.cellCount; index++) {
      if (degree[index] >= 2) continue;
      const cell = this.cell(index);
      const sides = [];
      for (const direction of G.DIRECTIONS) {
        const next = G.neighbor(cell, direction);
        const link = this.indexOfEdge.get(G.cellEdge(cell, next));
        if (link === undefined) {
          sides.push({ direction, kind: G.contains(this.puzzle, next) ? 'wall' : 'outer', link: null });
          continue;
        }
        let kind;
        switch (status[link]) {
          case 1: kind = 'linked'; break;
          case -1: kind = 'userWall'; break;
          default:
            if (this.links[link].isDoor) kind = usedDoors === 2 ? 'doorsUsed' : 'open';
            else if (degree[this.links[link].other(index)] === 2) kind = 'full';
            else if (uf.find(this.links[link].other(index)) === uf.find(index)) kind = 'loop';
            else kind = 'open';
        }
        sides.push({ direction, kind, link });
      }

      const open = sides.filter((s) => s.kind === 'open');
      const needed = 2 - degree[index];
      if (!(open.length >= needed && open.length > 0)) continue;
      const unknown = open.map((s) => s.link);
      const combinations = this.validCombinations(index, unknown, needed, uf);
      if (!combinations.length) continue;
      let forced = new Set(combinations[0]);
      for (const combination of combinations) forced = new Set([...forced].filter((l) => combination.includes(l)));
      if (!forced.size) continue;

      const forcedSides = open.filter((s) => forced.has(s.link));
      const blocked = sides.filter((s) => s.kind !== 'open' && s.kind !== 'linked');
      const highlighted = new Map([[G.cellKey(cell), 'primary']]);
      for (const side of blocked) if (side.kind === 'full' || side.kind === 'loop') highlighted.set(G.cellKey(G.neighbor(cell, side.direction)), 'secondary');
      const forcedEdges = forcedSides.map((s) => this.links[s.link].edge);

      let text, title, kind = 'avoidingLoop';
      if (open.length === needed) {
        kind = needed === 2 ? 'twoOpenSides' : 'oneOpenSide';
        if (needed === 2) {
          title = 'Only two open sides';
          text = `The orange cell has only two open sides, so the path has to go through both: the ${listOf(forcedSides.map((s) => s.direction))}.`;
        } else {
          const linked = sides.filter((s) => s.kind === 'linked').map((s) => s.direction);
          title = 'Only one open side left';
          text = `The path already goes through the ${listOf(linked)} of the orange cell, which has just one other open side, the ${forcedSides[0].direction}, so the path has to continue that way.`;
        }
        if (blocked.length) {
          const clauses = this.clauses(blocked);
          // Two whole clauses read better with a comma before "and" than the plain list does.
          const joined = clauses.length === 2 ? `${clauses[0]}, and ${clauses[1]}` : listOf(clauses);
          text += ' ' + joined.charAt(0).toUpperCase() + joined.slice(1) + '.';
        }
        if (blocked.some((s) => s.kind === 'loop')) {
          // The loop rule is what decided it, so it names the step.
          offer(10, makeHint({ title: 'Avoiding a loop', wording: text, links: forcedEdges, cells: highlighted, kind: 'avoidingLoop' }));
          continue;
        }
        if (blocked.some((s) => s.kind === 'doorsUsed')) {
          offer(20, makeHint({ title: 'Only two gates', wording: text, links: forcedEdges, cells: highlighted, kind: 'twoGates' }));
          continue;
        }
      } else {
        // More open sides than links needed, but some pairs would close a loop.
        title = 'Avoiding a loop';
        const bad = [];
        for (let first = 0; first < unknown.length; first++) {
          for (let second = first + 1; second < unknown.length; second++) {
            if (!combinations.some((c) => c[0] === unknown[first] && c[1] === unknown[second])) bad.push([first, second]);
          }
        }
        const pairText = bad.map(([x, y]) => `the ${open[x].direction} and ${open[y].direction}`);
        text = `The orange cell has ${open.length} open sides, but a path through ${listOf(pairText)} together would join the two ends of one path into a loop, so the path has to use the ${listOf(forcedSides.map((s) => s.direction))}.`;
      }
      offer(open.length === needed ? 0 : 10, makeHint({ title, wording: text, links: forcedEdges, cells: highlighted, kind }));
    }
    // Among the simplest, any cell will do, so choose one at random.
    if (offers.length) {
      const simplest = Math.min(...offers.map((o) => o.score));
      return randomElement(offers.filter((o) => o.score === simplest), this.random).hint;
    }

    // Exactly two doors are used, so if only two are left available, both are.
    const available = this.doorLinks.filter((l) => status[l] !== -1);
    const unknownDoors = available.filter((l) => status[l] === 0);
    if (available.length === 2 && unknownDoors.length) {
      return makeHint({
        title: 'Exactly two gates',
        wording: 'The path comes in through one gate and leaves through another, so exactly two gates are used. Only two are still possible, so the path has to use both.',
        links: unknownDoors.map((l) => this.links[l].edge),
        cells: new Map(available.map((l) => [G.cellKey(this.cell(this.links[l].a)), 'primary'])),
        kind: 'twoGates',
      });
    }
    return null;
  }

  // MARK: Parity

  // 0 for the dark cells (the corner's color) and 1 for the light ones.
  colorOfCell(index) { const cell = this.cell(index); return (cell.r + cell.c) % 2; }
  doorColor(link) { return this.colorOfCell(this.links[link].a); }
  colorName(color) { return color === 0 ? 'dark' : 'light'; }

  // Which doors can be used, from the colors of their cells.
  doorParityStep(status) {
    const doorCell = (index) => this.cell(this.links[index].a);
    const cellsOf = (list, mark) => new Map(list.map((l) => [G.cellKey(doorCell(l)), mark]));
    if (this.cellCount % 2 === 1) {
      const excluded = this.doorLinks.filter((l) => status[l] === 0 && this.doorColor(l) !== 0);
      if (!excluded.length) return null;
      return makeHint({
        title: 'Parity: gate colors',
        wording: excluded.length === 1
          ? 'The room has an odd number of cells, so a path through all of them starts and ends on the color that has more cells, which is dark. The orange cell is light and its gate can\'t be used. I\'ve marked it with a wall.'
          : 'The room has an odd number of cells, so a path through all of them starts and ends on the color that has more cells, which is dark. The orange cells are light and their gates can\'t be used. I\'ve marked them with a wall.',
        walls: excluded.map((l) => this.links[l].edge), cells: cellsOf(excluded, 'primary'), kind: 'gateColors',
      });
    }

    // Even: one door on a dark cell and one on a light cell.
    for (const color of [0, 1]) {
      const used = this.doorLinks.filter((l) => status[l] === 1 && this.doorColor(l) === color);
      const open = this.doorLinks.filter((l) => status[l] === 0 && this.doorColor(l) === color);
      if (used.length === 0 && open.length === 1) {
        return makeHint({
          title: 'Parity: gate colors',
          wording: `The room has an even number of cells, so the path starts on one color and ends on the other: one gate is on a dark cell and the other on a light one. Only one gate on a ${this.colorName(color)} cell is left, on the orange cell, so the path has to use it.`,
          links: [this.links[open[0]].edge], cells: cellsOf(open, 'primary'), kind: 'gateColors',
        });
      }
    }
    for (const color of [0, 1]) {
      const used = this.doorLinks.filter((l) => status[l] === 1 && this.doorColor(l) === color);
      const open = this.doorLinks.filter((l) => status[l] === 0 && this.doorColor(l) === color);
      if (used.length === 1 && open.length) {
        const cells = cellsOf(open, 'primary');
        for (const [key, mark] of cellsOf(used, 'secondary')) if (!cells.has(key)) cells.set(key, mark);
        const lead = `The room has an even number of cells, so the path starts on one color and ends on the other. It already uses the gate on the purple cell, which is ${this.colorName(color)}, so its other gate has to be on a ${this.colorName(1 - color)} cell.`;
        return makeHint({
          title: 'Parity: gate colors',
          wording: open.length === 1
            ? `${lead} The orange cell is ${this.colorName(color)} and has a gate, so it can't be used. I've marked it with a wall.`
            : `${lead} The orange cells are ${this.colorName(color)} and have gates, so they can't be used. I've marked them with a wall.`,
          walls: open.map((l) => this.links[l].edge), cells, kind: 'gateColors',
        });
      }
    }
    return null;
  }

  // Splits the cells joined by links that aren't ruled out, leaving out up to two links.
  regions(removed, status) {
    const label = new Array(this.cellCount).fill(-1);
    const result = [];
    for (let start = 0; start < this.cellCount; start++) {
      if (label[start] >= 0) continue;
      const region = [start];
      label[start] = result.length;
      for (let next = 0; next < region.length; next++) {
        const cell = region[next];
        for (const index of this.incident[cell]) {
          if (this.links[index].isDoor || status[index] === -1 || removed.includes(index)) continue;
          const other = this.links[index].other(cell);
          if (label[other] < 0) { label[other] = result.length; region.push(other); }
        }
      }
      result.push(region);
    }
    return result;
  }

  // A region that only a few links and doors connect to the rest of the board. The route alternates colors, so each
  // separate stretch of it inside a region covers at most one more cell of one color than the other, and every stretch
  // has two ends: a link across the region's border, or a door.
  regionParityStep(status) {
    const live = this.links.map((_, i) => i).filter((i) => !this.links[i].isDoor && status[i] !== -1);
    const cuts = live.map((l) => [l]);
    // Only the rooms small enough to search every pair of links are searched.
    if (live.length <= 400) {
      for (let first = 0; first < live.length; first++) {
        for (let second = first + 1; second < live.length; second++) cuts.push([live[first], live[second]]);
      }
    }

    const found = [];
    for (const cut of cuts) {
      const parts = this.regions(cut, status);
      if (parts.length !== 2) continue;
      // Every link of the cut must really join the two parts.
      const owner = new Array(this.cellCount).fill(0);
      parts.forEach((part, number) => { for (const cell of part) owner[cell] = number; });
      if (!cut.every((l) => owner[this.links[l].a] !== owner[this.links[l].b])) continue;
      parts.forEach((part, number) => {
        const hint = this.regionHint(part, owner, number, cut, status);
        if (hint) found.push({ size: part.length, hint });
      });
    }
    if (!found.length) return null;
    const smallest = Math.min(...found.map((f) => f.size));
    return randomElement(found.filter((f) => f.size === smallest), this.random).hint;
  }

  regionHint(region, owner, number, cut, status) {
    const dark = region.filter((c) => this.colorOfCell(c) === 0).length;
    const light = region.length - dark;
    const surplus = Math.abs(dark - light);
    const majority = dark > light ? 0 : 1;

    // The places the route could cross the border or use a door, and the cell each one is on.
    const ends = cut.map((index) => ({ link: index, cell: owner[this.links[index].a] === number ? this.links[index].a : this.links[index].b }));
    for (const index of this.doorLinks) {
      if (status[index] !== -1 && owner[this.links[index].a] === number) ends.push({ link: index, cell: this.links[index].a });
    }
    const needed = 2 * Math.max(1, surplus);
    if (!(ends.length >= needed && ends.length <= needed + 1)) return null;
    // A "spare" end exists only when there is a surplus color to constrain.
    if (ends.length === needed + 1 && surplus === 0) return null;

    // The region is orange; the cells where the route can enter or leave it are purple.
    const marks = new Map();
    for (const index of region) marks.set(G.cellKey(this.cell(index)), 'primary');
    for (const end of ends) marks.set(G.cellKey(this.cell(end.cell)), 'secondary');
    const count = `${dark} dark and ${light} light`;
    const name = (c) => this.colorName(c);
    if (ends.length === needed) {
      const open = ends.filter((e) => status[e.link] === 0);
      if (!open.length) return null;
      if (surplus > 0) {
        if (!ends.every((e) => this.colorOfCell(e.cell) === majority)) return null;
        return makeHint({
          title: 'Parity: cut-off region',
          wording: `The orange region has ${count} cells, so ${surplus} more ${name(majority)} than ${name(1 - majority)}. The path alternates colors, so each stretch of it inside the region covers at most one extra ${name(majority)} cell, and a stretch has two ends. Covering ${surplus} extra cells takes ${needed} ends (gates or paths crossing the region's border), and only ${ends.length} are left, on the purple cells. So the path has to use every one.`,
          links: open.map((e) => this.links[e.link].edge), cells: marks, kind: 'region',
        });
      }
      if (this.colorOfCell(ends[0].cell) === this.colorOfCell(ends[1].cell)) return null;
      return makeHint({
        title: 'Parity: cut-off region',
        wording: `The orange region has the same number of dark and light cells (${dark} each), and it's cut off from the rest of the board except for two places the path can get in or out, on the purple cells: one dark and one light. The path has to cover the region in one stretch, which starts and ends on different colors, so it has to use both.`,
        links: open.map((e) => this.links[e.link].edge), cells: marks, kind: 'region',
      });
    }

    // One spare end: every end that is used must be on the surplus color, so any on the other color is out.
    if (ends.some((e) => status[e.link] === 1 && this.colorOfCell(e.cell) !== majority)) return null;
    const out = ends.filter((e) => status[e.link] === 0 && this.colorOfCell(e.cell) !== majority);
    if (!out.length) return null;
    const lead = `The orange region has ${count} cells, so ${surplus} more ${name(majority)} than ${name(1 - majority)}. Covering the extra cells takes at least ${needed} ends (gates or paths crossing the region's border), each on a ${name(majority)} cell, and only ${ends.length} places are left, on the purple cells. Using one on a ${name(1 - majority)} cell would leave too few, so`;
    return makeHint({
      title: 'Parity: cut-off region',
      wording: out.length === 1
        ? `${lead} the place on ${name(1 - majority)} cells can't be used. I've marked it with a wall.`
        : `${lead} the places on ${name(1 - majority)} cells can't be used. I've marked them with a wall.`,
      walls: out.map((e) => this.links[e.link].edge), cells: marks, kind: 'region',
    });
  }

  // MARK: Cleverer steps

  // A link that follows from the rules once their consequences are chased through several cells.
  chainStep(status) {
    const after = status.slice();
    if (this.propagate(after)) return null;
    const candidates = this.links.map((_, i) => i).filter((i) => status[i] === 0 && after[i] === 1);
    const index = randomElement(candidates, this.random);
    if (index === undefined) return null;
    return makeHint({
      title: 'Chain of deductions',
      wording: 'Following what each closed-off side forces on the cells next to it, one after another, leaves only one way for the orange cells to connect.',
      links: [this.links[index].edge], cells: this.endpoints(index), kind: 'chain',
    });
  }

  endpoints(index) {
    const link = this.links[index];
    const cells = new Map([[G.cellKey(this.cell(link.a)), 'primary']]);
    if (!link.isDoor) cells.set(G.cellKey(this.cell(link.b)), 'primary');
    return cells;
  }

  // Tries each undecided link both ways. A way that leads to a contradiction can't be right, which decides the link. Of
  // everything that works, the proof with the fewest steps is offered (a wall counts as a little longer than a path, which
  // does more).
  lookaheadStep(status) {
    let best = null;
    for (const index of shuffled(this.links.map((_, i) => i), this.random)) {
      if (status[index] !== 0) continue;
      for (const assumedUsed of [true, false]) {
        const trial = status.slice();
        trial[index] = assumedUsed ? 1 : -1;
        const trace = new Trace();
        trace.record('assumption', null, assumedUsed ? [index] : [], assumedUsed ? [] : [index], this);
        const problem = this.propagate(trial, trace);
        if (!problem) continue;
        const chain = trace.chain();
        // Assuming a link is used and failing means a wall; assuming it's closed and failing means a path.
        const score = chain.length + (assumedUsed ? 3 : 0);
        if (!best || score < best.score) best = { score, index, assumedUsed, problem, chain };
        // The shortest possible proof is as simple as it gets.
        if (best.score <= 1) return this.proofHint(best.index, best.assumedUsed, best.problem, best.chain);
      }
    }
    if (!best || best.chain.length > 10) return null;
    return this.proofHint(best.index, best.assumedUsed, best.problem, best.chain);
  }

  // The side of a cell that a link leaves by.
  sideOf(link, from) {
    const candidate = this.links[link];
    if (candidate.isDoor) return this.puzzle.doors[candidate.b - this.cellCount].side;
    const a = this.cell(from), b = this.cell(candidate.other(from));
    return G.DIRECTIONS.find((d) => G.same(G.neighbor(a, d), b)) || '?';
  }

  stepText(event, ids) {
    const sides = (list, from) => listOf(list.map((l) => this.sideOf(l, from)));
    const cell = event.cell === null ? 0 : event.cell;
    const number = listOf(ids);
    const many = ids.length > 1;
    switch (event.kind) {
      case 'assumption': return '';
      case 'complete': return `Cell ${number} is complete, so the path can't use its ${sides(event.closed, cell)}.`;
      case 'onlyOpen': return `Cell ${number} has just enough open sides, so the path must use its ${sides(event.used, cell)}.`;
      case 'avoidLoop':
        if (event.closed.length && event.used.length) return `Cell ${number} using its ${sides(event.closed, cell)} would close a loop, so the path must use its ${sides(event.used, cell)}.`;
        if (event.closed.length) return `Cell ${number} using its ${sides(event.closed, cell)} would close a loop, so it doesn't.`;
        return `Cell ${number} must use its ${sides(event.used, cell)} to avoid a loop.`;
      default: {
        const usedNone = event.used.length === 0;
        if (many) return usedNone ? `Only two gates can be used, so the gates at cells ${number} can't be used.` : `Only two gates can be used, so the gates at cells ${number} must be used.`;
        return usedNone ? `Only two gates can be used, so the gate at cell ${number} can't be used.` : `Only two gates can be used, so the gate at cell ${number} must be used.`;
      }
    }
  }

  // The contradiction in words, and the cell it's about. `cellName` is how the cell the problem is about is described.
  describe(problem, cellName) {
    switch (problem.kind) {
      case 'deadEnd': return [`${cellName} would be left with fewer than two ways through`, this.cell(problem.cell)];
      case 'tooManyLinks': return [`the path would branch at ${cellName}`, this.cell(problem.cell)];
      case 'loop': return ['the path would close into a loop', this.cell(problem.cell)];
      case 'wrongDoorCount': return ["the path couldn't use exactly two gates", null];
      default: return [`the path would run from gate to gate without passing through ${cellName}`, this.cell(problem.cell)];
    }
  }

  // A proof by contradiction as numbered steps: each step's cell is labeled on the board, and the cell where things go
  // wrong is marked in red.
  proofHint(index, assumedUsed, problem, chain) {
    const cells = this.endpoints(index);
    const labels = new Map();
    const isDoorLink = this.links[index].isDoor;
    const lines = [assumedUsed
      ? (isDoorLink ? 'Suppose the path used the gate on the orange cell.' : 'Suppose the path went between the orange cells.')
      : (isDoorLink ? 'Suppose the path did not use the gate on the orange cell.' : 'Suppose the path did not go between the orange cells.')];
    // Cells are numbered in the order the proof first reaches them, and keep their number.
    const numbers = new Map();
    for (const event of chain) {
      const places = event.cell !== null ? [this.cell(event.cell)] : event.used.concat(event.closed).map((l) => this.cell(this.links[l].a));
      const ids = [];
      for (const place of places) {
        const key = G.cellKey(place);
        const number = numbers.has(key) ? numbers.get(key) : numbers.size + 1;
        numbers.set(key, number);
        ids.push(`${number}`);
        labels.set(key, `${number}`);
        if (!cells.has(key)) cells.set(key, 'secondary');
      }
      lines.push(this.stepText(event, ids));
    }

    const [text, conflict] = this.describe(problem, 'the red cell');
    if (conflict) {
      const key = G.cellKey(conflict);
      cells.set(key, 'conflict');
      labels.set(key, labels.has(key) ? labels.get(key) + ',✗' : '✗');
    }
    let ending;
    if (assumedUsed && isDoorLink) ending = `Then ${text}. That's impossible, so the path can't use that gate. I've marked it with a wall.`;
    else if (assumedUsed) ending = `Then ${text}. That's impossible, so the path can't go between the orange cells. I've marked it with a wall.`;
    else if (isDoorLink) ending = `Then ${text}. That's impossible, so the path has to use that gate.`;
    else ending = `Then ${text}. That's impossible, so the path has to go between the orange cells.`;
    lines.push(ending);

    return makeHint({
      title: 'Proof by contradiction', wording: lines.join(' '),
      links: assumedUsed ? [] : [this.links[index].edge], walls: assumedUsed ? [this.links[index].edge] : [],
      cells, labels, kind: 'contradiction',
    });
  }

  // Last resort: searches for the way to finish the route and offers one of its links.
  searchStep(status) {
    const budget = { left: 40000 };
    const solution = this.solve(status, budget);
    if (!solution) return null;
    const index = this.links.findIndex((_, i) => status[i] === 0 && solution[i] === 1);
    if (index < 0) return null;
    return makeHint({
      title: 'Searching ahead',
      wording: 'No simple rule decides anything here, so I searched ahead for the way to finish the path from what\'s drawn. The path I drew is part of it.',
      links: [this.links[index].edge], cells: this.endpoints(index), kind: 'search',
    });
  }

  // The links and walls the player drew that no solution can contain: links the solution doesn't use, and walls across
  // edges it does. Null when the solution can't be found in reasonable time.
  mistakes(route) {
    const budget = { left: 200000 };
    const solution = this.solve(new Array(this.links.length).fill(0), budget);
    if (!solution) return null;
    const wrongLinks = [...route.links].filter((edge) => {
      const i = this.indexOfEdge.get(edge);
      return i === undefined ? true : solution[i] !== 1;
    });
    const wrongWalls = [...route.userWalls].filter((edge) => {
      const i = this.indexOfEdge.get(edge);
      return i === undefined ? false : solution[i] === 1;
    });
    return { links: wrongLinks, walls: wrongWalls };
  }

  solve(status, budget) {
    budget.left -= 1;
    if (budget.left < 0) return null;
    const state = status.slice();
    if (this.propagate(state)) return null;
    // Branch on a link of the most constrained undecided cell.
    let best = null;
    for (let cell = 0; cell < this.cellCount; cell++) {
      const unknown = this.incident[cell].filter((l) => state[l] === 0);
      if (unknown.length && (!best || unknown.length < best.count)) best = { index: unknown[0], count: unknown.length };
    }
    if (!best) return state;
    for (const value of [1, -1]) {
      const trial = state.slice();
      trial[best.index] = value;
      const solution = this.solve(trial, budget);
      if (solution) return solution;
    }
    return null;
  }
}

// MARK: - Engine

const HintEngine = {
  // The next hint for what the player has drawn, or null if the puzzle is solved or nothing can be found.
  hint(puzzle, route, random) {
    const hint = HintEngine.find(puzzle, route, random);
    if (!hint) return null;
    // A correction explains itself.
    if (hint.isMistake) return hint;
    // Say how what it drew is shown.
    if (hint.links.length) hint.wording += ' ' + (hint.links.length === 1 ? 'The new path is shown in green.' : 'The new paths are shown in green.');
    else if (hint.walls.length) hint.wording += ' ' + (hint.walls.length === 1 ? 'The new wall is shown in green.' : 'The new walls are shown in green.');
    return hint;
  },

  find(puzzle, route, random) {
    if (route.isSolved(puzzle)) return null;
    const board = new HintBoard(puzzle);
    if (random) board.random = random;
    const state = board.status(route);

    // Wrong paths and walls are put right before anything new is offered, one to a hint, so the next step is never worked
    // out from a drawing with something wrong in it.
    const mistakes = board.mistakes(route);
    if (mistakes) {
      const correction = HintEngine.correction(mistakes, board.random);
      if (correction) return correction;
    }

    // The drawing can still be impossible if the solution couldn't be found to name what's wrong.
    const checked = state.slice();
    const problem = board.propagate(checked);
    if (problem) {
      const [text, cell] = board.describe(problem, 'the orange cell');
      return makeHint({
        title: 'Something doesn\'t fit',
        wording: `What's drawn so far can't be part of a solution: ${text}. Try undoing the path or walls you drew most recently.`,
        cells: cell ? new Map([[G.cellKey(cell), 'primary']]) : new Map(), isMistake: true,
      });
    }
    return HintEngine.step(board, state);
  },

  // The simplest step from a state that has nothing wrong in it.
  step(board, state) {
    const simple = board.simpleStep(state);
    if (simple) return simple;
    const doors = board.doorParityStep(state);
    if (doors) return doors;
    // From here on, links that are already closed off for obvious reasons (a cell that has two links already, a loop, doors
    // used up) count as closed, so no hint is about one of them.
    const tidy = board.closingImplicit(state);
    return board.regionParityStep(tidy) || board.chainStep(state) || board.lookaheadStep(tidy) || board.searchStep(state);
  },

  // Takes away one wrong path or wall and puts the right thing across the same edge. Wrong paths go first: while one is
  // left, a path put where a wrong wall was could branch off it or close a loop.
  correction(mistakes, random) {
    const title = 'Something doesn\'t fit';
    const link = randomElement(mistakes.links, random);
    if (link !== undefined) {
      return makeHint({ title, wording: 'A path you drew can\'t be part of any solution. I\'ve replaced it with a wall, shown in green.', walls: [link], isMistake: true, removedLinks: [link] });
    }
    const wall = randomElement(mistakes.walls, random);
    if (wall !== undefined) {
      return makeHint({ title, wording: 'A wall you drew is where the path has to go. I\'ve replaced it with a path, shown in green.', links: [wall], isMistake: true, removedWalls: [wall] });
    }
    return null;
  },
};

Object.assign(G, { HintBoard, HintEngine, makeHint });
if (typeof module !== 'undefined') module.exports = G;
})();
