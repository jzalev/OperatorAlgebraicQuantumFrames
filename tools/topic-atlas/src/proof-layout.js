/* Exact source projection and deterministic declaration layout. Used both by
 * the static capture and by the browser for uncaptured selections. */
'use strict';
function hash(value){let h=2166136261;for(const c of value){h^=c.charCodeAt(0);h=Math.imul(h,16777619)}return(h>>>0)/4294967296}
function projectProof(rows, declarations, depthSetting) {
  const owners = new Map();
  for (const topic of rows) for (const endpoint of topic.endpoints || []) {
    const id = endpoint.profile + ':' + endpoint.declaration;
    if (declarations[id] && !owners.has(id)) owners.set(id, topic);
  }
  const ids = new Set(owners.keys());
  let front = [...ids];
  const depth = depthSetting === 'all' ? Infinity : Number(depthSetting);
  for (let step = 0; step < depth && front.length; step++) {
    const next = [];
    for (const id of front) for (const dependency of declarations[id].deps) {
      if (ids.has(dependency)) continue;
      ids.add(dependency);
      next.push(dependency);
    }
    front = next;
  }
  const nodes = [], edges = [];
  for (const id of ids) {
    const declaration = declarations[id];
    nodes.push({id, title:declaration.name, number:declaration.name.split('.').at(-1),
      profile:declaration.profile, part:owners.get(id)?.part || modulePart(declaration.module),
      graphKind:'declaration', module:declaration.module, root:owners.has(id)});
    const values = new Set(declaration.value_deps);
    for (const target of declaration.deps) if (ids.has(target)) {
      edges.push({source:id, target, kind:values.has(target) ? 'proof/body dependency' : 'type dependency'});
    }
  }
  return {nodes, edges, title:'The formal dependency neighbourhood',
    note:'Arrow: declaration → a constant it uses. Exact compiler edges; external libraries not expanded.'};
}
function modulePart(module){if(/PartV(?!I)|Nonlocal|Occurrence|Joint|Inertia|Momentum|Coupl/.test(module))return'V';if(/PartIV|ChallengeIV|Defect|Sector|ParentDerived|Face/.test(module))return'IV';if(/PartIII|Metric|Geometry|Field/.test(module))return'III';if(/PartII|Window|Curvature/.test(module))return'II';return'I'}

function aForce(a,b,x,y){a.vx+=x;a.vy+=y;b.vx-=x;b.vy-=y}

function proofEdges(graph) {
  const lookup = new Map(graph.nodes.map(n => [n.id,n]));
  return graph.edges.map(e => ({...e,a:lookup.get(e.source),b:lookup.get(e.target)}));
}

function computeProofPositions(nodes, edges) {
  const parts = [...new Set(nodes.map(n => n.part))];
  const centers = new Map(parts.map((p,i) => {
    const angle = i * 2 * Math.PI / parts.length - 1.6;
    return [p, {x:600 + 310*Math.cos(angle), y:365 + 235*Math.sin(angle)}];
  }));
  // The initial radius grows with the population. Highly connected modules
  // otherwise begin on top of each other and need many more iterations.
  const spread = 95 + 2 * Math.sqrt(nodes.length);
  for (const n of nodes) {
    n.center = centers.get(n.part);
    const angle = hash(n.id) * Math.PI * 2, r = (0.15 + Math.sqrt(hash(n.id+'r'))) * spread;
    n.x = n.center.x + r*Math.cos(angle); n.y = n.center.y + r*Math.sin(angle);
    n.vx = n.vy = 0;
  }
  const steps = nodes.length > 1000 ? 36 : 70;
  const cellSize = 44;
  for (let pass = 0; pass < steps; pass++) {
    const grid = new Map();
    for (const n of nodes) {
      n.cell = Math.floor(n.x/cellSize) + 65536*Math.floor(n.y/cellSize);
      let cell = grid.get(n.cell);
      if (!cell) { cell = {x:0,y:0,size:0}; grid.set(n.cell,cell); }
      cell.x += n.x; cell.y += n.y; cell.size++;
    }
    // Approximate nearby charge by its cell centroid, excluding the current
    // node. Each node samples nine cells regardless of the graph population.
    for (const n of nodes) {
      n.vx += (n.center.x-n.x)*.006; n.vy += (n.center.y-n.y)*.006;
      for (let dy=-1;dy<=1;dy++) for (let dx=-1;dx<=1;dx++) {
        const cell = grid.get(n.cell+dx+65536*dy);
        if (!cell) continue;
        const own = Number(dx===0 && dy===0), mass = cell.size-own;
        if (!mass) continue;
        const xx=n.x-(cell.x-own*n.x)/mass, yy=n.y-(cell.y-own*n.y)/mass;
        const d2=xx*xx+yy*yy+25, f=Math.min(8,200*mass/d2)/Math.sqrt(d2);
        n.vx+=xx*f; n.vy+=yy*f;
      }
    }
    for (const e of edges) {
      const dx=e.b.x-e.a.x,dy=e.b.y-e.a.y,d=Math.sqrt(dx*dx+dy*dy)||1;
      const f=(d-88)*.004/d;
      aForce(e.a,e.b,dx*f,dy*f);
    }
    const cool=1-pass/steps;
    for (const n of nodes) {
      n.vx *= .62; n.vy *= .62;
      n.x+=n.vx*cool; n.y+=n.vy*cool;
    }
  }
  let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity;
  for (const n of nodes) { left=Math.min(left,n.x); right=Math.max(right,n.x); top=Math.min(top,n.y); bottom=Math.max(bottom,n.y); }
  const scale=Math.min(1040/Math.max(1,right-left),570/Math.max(1,bottom-top));
  for(const n of nodes){n.x=600+(n.x-(right+left)/2)*scale;n.y=360+(n.y-(bottom+top)/2)*scale;}
}

function proofLayoutSignature(graph) {
  // A pair of independently mixed 32-bit checks includes ordered IDs, part
  // assignment and the ordered spring endpoints, all inputs to the layout.
  let first=2166136261, second=5381;
  function mix(value) {
    first=Math.imul(first ^ value,16777619);
    second=Math.imul(second ^ value,2246822519) ^ (second >>> 13);
  }
  const ordinals=new Map();
  graph.nodes.forEach((node,i)=>{
    ordinals.set(node.id,i);
    for(const ch of node.id)mix(ch.codePointAt(0));
    mix(0);
    for(const ch of node.part)mix(ch.codePointAt(0));
    mix(0);
  });
  for(const edge of graph.edges){mix(ordinals.get(edge.source));mix(ordinals.get(edge.target));}
  return (first>>>0).toString(16)+':'+(second>>>0).toString(16);
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports={projectProof,proofEdges,computeProofPositions,proofLayoutSignature};
}
