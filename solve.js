// A faster drop-in for makefun-diff 1.0.0: run(input) returns exactly the
// reference's patch for every input, by the reference's own rule (its header
// states it): tokenize on "\n" (the newline stays on its line; a last line
// may lack one), trim the common prefix and then the common suffix of what
// is left, and between them run Myers's greedy search — furthest reach per
// diagonal, the deletion winning ties, no edge pruning, every snake followed
// to its end — then write the patch with 3 lines of context per hunk and
// hunks merged across gaps of at most 6 kept lines.
//
// Where the speed comes from: the reference carries a linked list of path
// objects for every diagonal of every edit count, allocating objects at
// every step. This module keeps only what the answer needs — the furthest
// reach of every diagonal of every edit count, as plain integers in one
// flat Int32Array (edit count d's row starts at d*d) — and recovers the
// winning path by walking those rows back from the first reach of both
// ends, re-applying the same tie-break at each step. Lines are interned to
// small integers per case, so the search compares numbers, never strings,
// and the snake is inlined into the search loop.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const UNDEF = -2; // a diagonal no path reaches at this edit count

/** Intern a text's lines: returns the line ids and one string per id. */
function intern(text, ids, reps) {
  const mine = [];
  const len = text.length;
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    const end = nl === -1 ? len : nl + 1;
    const line = text.slice(pos, end);
    let id = ids.get(line);
    if (id === undefined) {
      id = reps.length;
      ids.set(line, id);
      reps.push(line);
    }
    mine.push(id);
    pos = end;
  }
  return mine;
}

/**
 * The edit runs of aIds into bIds (the middle left after trimming), as
 * [kind, count] pairs in order, by the greedy search of the header.
 * Positions follow the reference: oldPos is the last old line consumed,
 * and diagonal k = oldPos - newPos.
 */
function editRuns(a, b) {
  const oldLen = a.length;
  const newLen = b.length;
  // buf holds one row per edit count: row d starts at d * d and its entry
  // for diagonal k sits at d * d + (k + d). Grows (doubling the edit-count
  // capacity) only if a search runs deeper than expected.
  let capD = 2048;
  let buf = new Int32Array(capD * capD);
  const ensure = (d) => {
    if (d < capD) return;
    let next = capD;
    while (d >= next) next *= 2;
    const grown = new Int32Array(next * next);
    // Rows keep their d * d offsets only while capacity squares align:
    // copy row by row to the new offsets.
    for (let r = 0; r < capD; r++) grown.set(buf.subarray(r * r, r * r + 2 * r + 1), r * r);
    buf = grown;
    capD = next;
  };
  // The seed: no edits, diagonal 0, then its snake.
  let seedPos = -1;
  {
    let newPos = -1;
    while (seedPos + 1 < oldLen && newPos + 1 < newLen && a[seedPos + 1] === b[newPos + 1]) {
      seedPos++;
      newPos++;
    }
  }
  buf[0] = seedPos;
  if (seedPos + 1 >= oldLen && seedPos + 1 >= newLen) return seedPos + 1 > 0 ? [[KEEP, seedPos + 1]] : [];
  let winD = -1;
  let winK = 0;
  const maxEdit = oldLen + newLen;
  for (let d = 1; d <= maxEdit && winD === -1; d++) {
    ensure(d);
    const prevOff = (d - 1) * (d - 1);
    const curOff = d * d;
    const lastJ = 2 * d;
    for (let j = 0; j <= lastJ; j += 2) {
      const k = j - d;
      const removePath = j >= 2 ? buf[prevOff + j - 2] : UNDEF;
      const addPath = j <= lastJ - 2 ? buf[prevOff + j] : UNDEF;
      const canRemove = removePath !== UNDEF && removePath + 1 < oldLen;
      const canAdd = addPath !== UNDEF && addPath - k < newLen;
      if (!canRemove && !canAdd) {
        buf[curOff + j] = UNDEF;
        continue;
      }
      const byDeletion = canRemove ? removePath + 1 : -2;
      const byInsertion = canAdd ? addPath : -2;
      let oldPos = byDeletion >= byInsertion ? byDeletion : byInsertion;
      let newPos = oldPos - k;
      while (oldPos + 1 < oldLen && newPos + 1 < newLen && a[oldPos + 1] === b[newPos + 1]) {
        oldPos++;
        newPos++;
      }
      buf[curOff + j] = oldPos;
      if (oldPos + 1 >= oldLen && newPos + 1 >= newLen) {
        winD = d;
        winK = k;
        break;
      }
    }
  }
  if (winD === -1) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Walk the rows back from the winning reach, re-applying the tie-break
  // at each step, and collect the runs in reverse (merging as we go).
  const reversed = [];
  const emit = (kind, count) => {
    if (count <= 0) return;
    const last = reversed[reversed.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else reversed.push([kind, count]);
  };
  let k = winK;
  let pos = buf[winD * winD + (winK + winD)];
  for (let d = winD; d >= 1; d--) {
    const prevOff = (d - 1) * (d - 1);
    const j = k + d;
    const removePath = j >= 2 ? buf[prevOff + j - 2] : UNDEF;
    const addPath = j <= 2 * d - 2 ? buf[prevOff + j] : UNDEF;
    const canRemove = removePath !== UNDEF && removePath + 1 < oldLen;
    const canAdd = addPath !== UNDEF && addPath - k < newLen;
    const byDeletion = canRemove ? removePath + 1 : -2;
    const byInsertion = canAdd ? addPath : -2;
    if (byDeletion >= byInsertion) {
      emit(KEEP, pos - byDeletion);
      emit(DELETE, 1);
      pos = removePath;
      k = k - 1;
    } else {
      emit(KEEP, pos - byInsertion);
      emit(INSERT, 1);
      pos = addPath;
      k = k + 1;
    }
  }
  emit(KEEP, pos + 1); // the seed's snake: oldPos from -1 consumes pos + 1 lines
  return reversed.reverse();
}

/** A line as the patch writes it: op, the line, and a "%" line when it had no newline. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff 1.0.0's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const ids = new Map();
  const reps = [];
  const a = intern(input.old, ids, reps);
  const b = intern(input.new, ids, reps);
  const n = a.length;
  const m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push([KEEP, prefix]);
  if (prefix + suffix < n || prefix + suffix < m) {
    for (const r of editRuns(a.slice(prefix, n - suffix), b.slice(prefix, m - suffix))) runs.push(r);
  }
  if (suffix > 0) runs.push([KEEP, suffix]);

  // Change runs: stretches of deletions and insertions between kept lines,
  // each at old line o and new line p (0-based counts consumed so far).
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', reps[a[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', reps[a[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', reps[b[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', reps[a[at]]));
  }
  return out.join('');
}
