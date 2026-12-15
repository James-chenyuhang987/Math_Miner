"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
globalThis.MMErdos = require("../docs/console/erdos.js");
globalThis.MMRoadmap = require("../docs/console/planner.js");
const { Plan, suggestions } = globalThis.MMRoadmap;
const paperArchive = require("../docs/console/blueprint.js");
const records = [{id:"erdos-732-sharp",targets:["Sharp732.exact_constant"]}];
const plan = new Plan(records);
assert.deepEqual(plan.pending(),suggestions);
assert.equal(plan.pending()[0].number,607);
assert.equal(MMErdos.problemNumber("https://www.erdosproblems.com/748"),748);
assert.equal(MMErdos.problemNumber("https://www.erdosproblems.com/latex/607#proof"),607);
assert.equal(MMErdos.problemNumber("Erdős #716"),716);
assert.equal(MMErdos.problemNumber("https://copy.example/748"),null);
assert.equal(MMErdos.problemNumber("https://www.erdosproblems.com.example/748"),null);
const catalog = JSON.parse(fs.readFileSync(path.join(__dirname,"../docs/console/library.js"),"utf8")
  .split("const MMLibrary = ")[1].trim().slice(0,-1));
const layeredLayout=require("../docs/console/layout.js");
for (const record of catalog) {
  const graph=layeredLayout(record.blocks);
  assert.equal(graph.points.length,record.blocks.length);
  for (const b of record.blocks) {
    const [x,y]=graph.points[b.id-1];
    assert.ok(0<x && x<100 && 0<y && y<100);
    for (const [ox,oy] of graph.points.slice(0,b.id-1)) {
      assert.ok(Math.abs(x-ox)*graph.width/100>=44 || Math.abs(y-oy)*graph.height/100>=44);
    }
    for (const prior of b.deps) {
      let left=graph.points[prior-1][0];
      for (const [viaX,viaY] of graph.via(prior,b.id)) {
        assert.ok(left<viaX && 0<viaY && viaY<100);
        left=viaX;
      }
      assert.ok(left<x);
    }
  }
}
for (const goal of [...suggestions, ...MMErdos.cards]) {
  if (goal.number) assert.ok(!catalog.some(c=>c.id===goal.id),"Review completed problem "+goal.id);
  for (const [id,name] of goal.refs||[]) {
    assert.ok(catalog.find(c=>c.id===id)?.targets.includes(name),"Missing reference "+name);
  }
}
plan.prioritize("erdos-716");
plan.prioritize("erdos-716");
assert.equal(plan.pending().length,suggestions.length+1);
assert.equal(new Plan(records,plan.snapshot()).pending()[0].number,716);
plan.defer("erdos-716");
assert.deepEqual(plan.pending(),suggestions);
const task = {title:"奇数和",statement:"∀ n : ℕ，\nS(n) = n²。",source:"手记，第 3 页",
  steps:["S(0) = 0", "证明从 n 的结论可以推出 n+1 的结论。"],parents:[[],[1]]};
assert.throws(()=>plan.save({...task,title:"   "},"current"));
assert.throws(()=>plan.save({...task,statement:"\n "},"next"));
assert.throws(()=>plan.save({...task,steps:Array(41).fill("x")},"last"));
for (const parents of [[], [[],[2]], [[1],[]], [[],[0]], [[],["1"]], [[],[1,1]]]) {
  assert.throws(()=>plan.save({...task,parents},"last"));
}
const custom = plan.save(task,"next");
assert.equal(plan.pending()[0],custom);
assert.throws(()=>plan.save({...task,title:"奇 数 和"},"next"));
const empty = plan.save({title:"测试无前置",statement:"1 < 2",steps:[]},"last");
assert.equal(plan.pending().at(-1),empty);
plan.select(custom.id);
assert(!plan.pending().includes(custom));
assert.equal(plan.pending()[0],suggestions[0]);
plan.move(empty.id,0);
assert.equal(plan.pending()[0],empty);
const restored = new Plan(records,JSON.parse(JSON.stringify(plan.snapshot())));
assert.deepEqual(restored.snapshot(),plan.snapshot());
const legacy=plan.snapshot();
for (const d of legacy.drafts) delete d.parents;
assert.deepEqual(new Plan(records,legacy).goal(custom.id).parents,[[],[]]);
for (const bad of [{version:0}, {order:[]}, {focus:"x"}, {target:"fake"},
  {drafts:[...plan.drafts,...plan.drafts]}, {order:plan.order.map(()=>plan.order[0])}]) {
  assert.throws(()=>new Plan(records,{...plan.snapshot(),...bad}));
}
plan.save({...task,source:"修改后"},"next",custom.id);
assert.equal(plan.goal(custom.id).source,"修改后");
plan.remove(custom.id);
assert.equal(plan.focus,empty.id);
assert.throws(()=>plan.remove("suggested-733"));
assert.throws(()=>plan.select("erdos-732-sharp","not_checked"));
plan.select("erdos-732-sharp");
assert.equal(plan.pending().at(-1).id,empty.id);
async function write() {
  for (const [name,goal] of [["user",custom],["empty",empty],...[...suggestions,...MMErdos.cards.slice(1)].map(t=>[t.id,t])]) {
    const zip=await paperArchive(goal).arrayBuffer();
    fs.writeFileSync(path.join(process.argv[2],name+".zip"),Buffer.from(zip));
  }
}
write().catch(err=>{console.error(err);process.exitCode=1;});
