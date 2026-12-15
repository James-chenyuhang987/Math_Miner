// Discrete-event rehearsal. No timers, database writes, or Lean invocations.
class MMReplay {
  constructor(source, saved) {
    this.source = source;
    this.tasks = source.tasks;
    this.reset();
    if (saved) this.restore(saved);
  }

  reset() {
    this.done = this.source.history.slice(0, 12);
    // The archive supplies the completed prefix and service times only.
    // These two in-flight tasks are an illustrative four-slot continuation.
    this.slots = [{ id: 8, left: 1450 }, { id: 9, left: 2600 }, null, null];
    this.order = "depth";
    this.selected = 16;
    this.elapsed = 0;
  }

  get(id) { return this.tasks[id - 1]; }
  slotOf(id) { return this.slots.findIndex(job => job?.id === id); }
  free() { return this.slots.flatMap((job, i) => job ? [] : [i]); }
  needed(id) { return this.get(id).deps.filter(p => !this.done.includes(p)); }
  next(id) { return this.tasks.filter(t => t.deps.includes(id)).map(t => t.id); }
  status(id) {
    if (this.done.includes(id)) return "done";
    if (this.slotOf(id) >= 0) return "running";
    return this.needed(id).length ? "blocked" : "ready";
  }

  list(status) {
    const items = this.tasks.filter(task => this.status(task.id) === status);
    if (status === "ready" && this.order === "depth") items.sort((a, b) => b.depth - a.depth || a.id - b.id);
    if (status === "done") items.sort((a, b) => this.done.indexOf(b.id) - this.done.indexOf(a.id));
    return items;
  }

  // Skip over other blocked nodes on the way to the earliest actionable work.
  blockers(id) {
    const frontier = new Set();
    const visit = child => {
      for (const parent of this.needed(child)) {
        if (this.status(parent) === "blocked") visit(parent);
        else frontier.add(parent);
      }
    };
    visit(id);
    return [...this.list("ready"), ...this.list("running")].filter(t => frontier.has(t.id));
  }

  assign(id, index) {
    if (!Number.isInteger(id) || !this.get(id) || this.slots[index] !== null ||
        !Number.isInteger(index) || this.status(id) !== "ready") return false;
    this.slots[index] = { id, left: this.get(id).ms };
    return true;
  }

  fill() {
    const available = this.free();
    const jobs = this.list("ready").slice(0, available.length);
    return jobs.filter((t, i) => this.assign(t.id, available[i])).map(t => t.id);
  }

  release(id) {
    const i = this.slotOf(id);
    if (i < 0) return false;
    this.slots[i] = null;
    return true;
  }

  advance() {
    const running = this.slots.filter(Boolean);
    if (!running.length) return [];
    const step = Math.min(...running.map(job => job.left));
    this.elapsed += step;
    const finished = [];
    for (const job of running) {
      job.left -= step;
      if (job.left === 0) {
        this.release(job.id);
        this.done.push(job.id);
        finished.push(job.id);
      }
    }
    return finished;
  }

  snapshot() {
    const { done, slots, selected, elapsed, order } = this;
    return { version: this.source.version, done: [...done], slots: slots.map(s => s && { ...s }),
      selected, elapsed, order };
  }

  restore(data) {
    // Host state is optional. Accept only reachable, mutually exclusive states.
    const valid = id => Number.isInteger(id) && !!this.get(id);
    if (data.version !== this.source.version || !valid(data.selected) ||
        !["plan", "depth"].includes(data.order) || !Number.isSafeInteger(data.elapsed) ||
        data.elapsed < 0 || !Array.isArray(data.done) || !Array.isArray(data.slots) ||
        data.slots.length !== 4 || data.done.length > this.tasks.length ||
        !this.source.history.slice(0, 12).every((id, i) => data.done[i] === id)) return;
    const seen = new Set();
    const ready = id => valid(id) && !seen.has(id) && this.get(id).deps.every(p => seen.has(p));
    for (const id of data.done) {
      if (!ready(id)) return;
      seen.add(id);
    }
    const running = new Set();
    for (const job of data.slots) {
      if (job === null) continue;
      if (!job || !ready(job.id) || running.has(job.id) || !Number.isInteger(job.left) ||
          job.left < 1 || job.left > this.get(job.id).ms) return;
      running.add(job.id);
    }
    this.done = data.done.slice();
    this.slots = data.slots.map(s => s && { id: s.id, left: s.left });
    this.order = data.order;
    this.selected = data.selected;
    this.elapsed = data.elapsed;
  }
}
if (typeof module !== "undefined") module.exports = MMReplay;
