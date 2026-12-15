// Percent positions for the reviewed 22-block plan, shared with the simulator.
const MM732Layout = {
  points: [
    [6, 16], [6, 36], [6, 70], [6, 52], [30, 9], [46, 9], [6, 88],
    [39, 57], [61, 50], [17, 10], [17, 25], [17, 65], [21, 87],
    [28, 40], [39, 82], [43, 29], [56, 74], [56, 21], [75, 73],
    [69, 21], [81, 29], [94, 52]
  ],
  captioned: [1, 5, 7, 8, 9, 14, 15, 16, 17, 18, 19, 21, 22]
};

// The exporter numbers blocks in topological order. Give long edges a narrow
// slot in each intermediate layer so they do not pass through unrelated nodes.
function layeredLayout(blocks) {
  const layers=[], nodes=[], routes=new Map();
  const named=blocks.length<=5;
  function place(layer, height) {
    const column=layers[layer] ??= [];
    const point={layer, height, rank:column.length, before:[], after:[]};
    column.push(point);
    return point;
  }
  for (const b of blocks) {
    const level=b.deps.reduce((max,id)=>Math.max(max,nodes[id-1].layer+1),0);
    const node=place(level,named?84:50);
    nodes.push(node);
    for (const id of b.deps) {
      let prior=nodes[id-1];
      const handles=[];
      while (prior.layer<level) {
        const next=prior.layer+1===level ? node : place(prior.layer+1,12);
        if (next!==node) handles.push(next);
        prior.after.push(next);
        next.before.push(prior);
        prior=next;
      }
      routes.set(id+"-"+b.id,handles);
    }
  }
  // Order each layer by the positions of its neighbours, keeping ties stable.
  for (const field of ["before","after","before","after"]) {
    for (const column of field==="before" ? layers : layers.slice().reverse()) {
      for (const p of column) {
        const adjacent=p[field];
        p.score=adjacent.length ? adjacent.reduce((sum,q)=>sum+q.rank,0)/adjacent.length : p.rank;
      }
      column.sort((a,b)=>a.score-b.score);
      column.forEach((p,i)=>{p.rank=(i+.5)/column.length;});
    }
  }
  const heights=layers.map(column=>column.reduce((sum,p)=>sum+p.height,0));
  const height=Math.max(1,...heights);
  layers.forEach((column,i)=>{
    let y=(height-heights[i])/2;
    for (const p of column) {
      p.point=[100*(i+.5)/layers.length,100*(y+p.height/2)/height];
      y+=p.height;
    }
  });
  return {points:nodes.map(p=>p.point), width:layers.length*(named?136:56), height,
    captioned:named ? blocks.map(b=>b.id) : [],
    via:(a,b)=>routes.get(a+"-"+b).map(p=>p.point)};
}
if (typeof module !== "undefined") module.exports = layeredLayout;
