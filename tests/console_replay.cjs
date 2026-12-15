"use strict";
const assert = require("node:assert/strict");
const fixture = require("../docs/console/case.js");
const Replay = require("../docs/console/replay.js");
const q = new Replay(fixture);
const ids = list => list.map(t => t.id);
assert.deepEqual(q.done, fixture.history.slice(0, 12));
assert.deepEqual(q.free(), [2, 3]);
assert.deepEqual(ids(q.list("ready")), [16, 15]);
assert.deepEqual(ids(q.blockers(22)), [16, 15, 8, 9]);
assert.deepEqual(ids(q.blockers(18)), [16]);
assert.deepEqual(ids(q.blockers(17)), [15, 8]);
assert.equal(q.assign(22, 2), false); // blocked
assert.equal(q.assign(16, 0), false); // already occupied
assert.equal(q.assign(16, -1), false);
assert.equal(q.assign(16, 4), false);
assert.equal(q.assign(7, 2), false);  // already passed
assert.equal(q.assign(15, 3), true);
assert.equal(q.assign(15, 2), false);
assert.deepEqual(q.fill(), [16]);
assert.deepEqual(q.free(), []);
assert.deepEqual(q.fill(), []);
assert.deepEqual(q.advance(), [8]);
assert.equal(q.status(17), "blocked");
assert.equal(q.release(15), true);
assert.equal(q.release(15), false);
assert.equal(q.status(15), "ready");
assert.equal(q.status(17), "blocked");
assert.equal(q.assign(15, 0), true);
assert.equal(q.slots[0].left, q.get(15).ms);
assert.deepEqual(q.advance(), [9]);
assert.deepEqual(q.advance(), [16]);
assert.equal(q.status(18), "ready");
assert.equal(q.status(17), "blocked");
const saved = q.snapshot();
assert.deepEqual(new Replay(fixture, saved).snapshot(), saved);
const base = new Replay(fixture).snapshot();
for (const bad of [
  { version: "wrong" }, { done: [22] }, { done: saved.done.concat(22) },
  { slots: [null, null, null, { id: 22, left: 1 }] },
  { slots: [null, null, null, { id: 16, left: 1 }] },
  { slots: [null, null, null, { id: 15, left: -1 }] },
  { slots: [saved.slots[0], saved.slots[0], null, null] },
  { slots: [null] }, { selected: 99 }, { order: "bogus" },
]) assert.deepEqual(new Replay(fixture, { ...saved, ...bad }).snapshot(), base);

q.reset();
q.slots[0].left = q.slots[1].left;
assert.deepEqual(q.advance(), [8, 9]); // a simultaneous completion
assert.deepEqual(q.advance(), []);
for (const order of ["plan", "depth"]) {
  q.reset();
  q.order = order;
  assert.deepEqual(q.fill(), order === "plan" ? [15, 16] : [16, 15]);
  for (let i = 0; i < 10 && q.done.length < 22; i++) {
    q.fill();
    const before = new Set(q.done);
    const finished = q.advance();
    assert.ok(finished.length, "the replay must not deadlock");
    for (const id of finished) assert.ok(q.get(id).deps.every(p => before.has(p)));
    const active = q.slots.filter(Boolean).map(job => job.id);
    assert.equal(new Set([...q.done, ...active]).size, q.done.length + active.length);
    assert.deepEqual(new Replay(fixture, q.snapshot()).snapshot(), q.snapshot());
  }
  assert.equal(q.done.length, 22);
  assert.equal(q.done.at(-1), 22);
  assert.deepEqual(q.free(), [0, 1, 2, 3]);
  assert.deepEqual(q.fill(), []);
  assert.deepEqual(q.advance(), []);
}
q.reset();
assert.deepEqual(q.snapshot(), base);
