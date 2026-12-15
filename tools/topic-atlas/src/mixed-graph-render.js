/* Force layout and keyed transitions for the combined heading/object graph. */
const mixedPalette = {
  challenge: '#b75b29', lean: '#425976', mapping: '#aa7e21', support: '#577779', route: '#687276'
};
const challengeInks = {C1:'#ce7932', C2:'#b65a25', C3:'#a04120'};
const mixedPositions = new Map();
let mixedFrameHandle = 0;
let mixedLastSelection;
let mixedFocus;

function stopMixedAnimation() {
  cancelMixedLayout();
  cancelAnimationFrame(mixedFrameHandle);
  mixedFrameHandle = 0;
  state.mixedAnimating = false;
}

function mixedCaption(node) {
  if (node.kind === 'lean') return node.title;
  if (node.sourceKind === 'part' && node.kind === 'solution') {
    const part = PRESENTATION.parts.find(row => row.root === node.id);
    if (part) return 'Part ' + part.id + ' · ' + part.display_title;
  }
  const number = node.number && node.number !== node.title ? node.number + ' · ' : '';
  return number + headingText(node.title);
}

function mixedColor(node) {
  if (node.sourceKind === 'root') return node.kind === 'solution' ? '#214e70' : '#963e1d';
  if (node.kind === 'solution') return solutionInks[node.part] || solutionInks.I;
  return challengeInks[node.cluster] || mixedPalette[node.kind];
}

function mixedRadius(node) {
  if (node.sourceKind === 'root') return 19;
  const radius = node.kind === 'lean' ? 4.7 : PRESENTATION.radii[Math.max(1, Math.min(5, node.depth))] || 5;
  if (!state.graphBranch) return radius;
  return node.id === state.graphBranch ? Math.max(15,radius) : Math.max(7,radius);
}

function mixedEdgeStyle(edge, a, b) {
  const weight = Math.log1p(Number(edge.route_count) || 1);
  const focused = Boolean(state.graphBranch);
  switch (edge.kind) {
    case 'mapping': return [mixedPalette.mapping, '7 4', focused ? 2.5 : 1.4, focused ? .7 : .35];
    case 'compiler route': return [mixedPalette.route, '.55 7', (focused ? 2.15 : 1.9) + Math.min(weight,3)*.19, focused ? .64 : .52];
    case 'lean-body': return [mixedPalette.lean, '', focused ? 2.4 : 1.35, focused ? .72 : .36];
    case 'lean-type': return [mixedPalette.lean, '2 3', focused ? 2.2 : 1.25, focused ? .65 : .36];
    case 'hierarchy': {
      const depth = Math.min(5, Math.max(a.depth,b.depth));
      const width = [5.6,5.6,3.7,2.5,1.95,1.65][depth];
      return [mixedColor(b), '', width * (focused ? 1.2 : 1), focused ? .86 : .73];
    }
    case 'shared-use':
    case 'shared-support': return [mixedPalette.support, '4 5', (focused ? 2.2 : 1.35) + weight * .25, focused ? .63 : .30];
    default: return [a.cluster && a.cluster===b.cluster ? mixedColor(a) : mixedPalette.support, '',
      (focused ? 2.4 : 1.45) + Math.min(weight,3) * .40, focused ? .74 : .36];
  }
}

// Split a book's space in manuscript order, allowing larger topics more room.
// Positions within each Solution cluster reuse the measured five-part geometry.
function splitMixedGroups(groups, area, place) {
  if (!groups.length) return;
  if (groups.length===1) { place(groups[0],area); return; }
  const total=groups.reduce((sum,g)=>sum+g.weight,0);
  let cut=1, mass=groups[0].weight;
  while (cut<groups.length-1 && Math.abs(mass+groups[cut].weight-total/2)<Math.abs(mass-total/2)) {
    mass+=groups[cut++].weight;
  }
  const horizontal=area.w>area.h, fraction=mass/total;
  const a={...area}, b={...area};
  if(horizontal){a.w*=fraction; b.x+=a.w; b.w-=a.w;}
  else {a.h*=fraction; b.y+=a.h; b.h-=a.h;}
  splitMixedGroups(groups.slice(0,cut),a,place);
  splitMixedGroups(groups.slice(cut),b,place);
}

function challengeCoordinates(nodes) {
  const ids=new Set(nodes.map(n=>n.id)), children=new Map();
  for(const n of nodes){
    const parent=ids.has(n.parent)?n.parent:null;
    if(!children.has(parent))children.set(parent,[]);
    children.get(parent).push(n);
  }
  const sizes=new Map(), points=new Map();
  const size=n=>{
    const weight=1+(children.get(n.id)||[]).reduce((s,c)=>s+size(c),0);
    sizes.set(n.id,weight);
    return weight;
  };
  const roots=children.get(null)||[];
  roots.forEach(size);
  function fan(family,start,end,depth){
    const total=family.reduce((s,n)=>s+sizes.get(n.id),0);
    let a=start;
    for(const [i,n] of family.entries()){
      const b=a+(end-start)*sizes.get(n.id)/total, angle=(a+b)/2;
      // Spread siblings through their sector instead of stacking every leaf
      // on its depth ring. Consecutive levels still follow the same branch.
      const radius=(1-Math.pow(.47,depth))*(.52+.48*((i+.5)*.61803398875%1));
      points.set(n.id,[Math.cos(angle)*radius,Math.sin(angle)*radius]);
      if(children.has(n.id))fan(children.get(n.id),a,b,depth+1);
      a=b;
    }
  }
  fan(roots,-Math.PI,Math.PI,roots.length===1?0:1);
  return points;
}

// Distribute each lane over its free area in three horizontal bands. The
// key occupies the upper right and the dismissible tips occupy the lower left.
function mixedAvailablePoint(x, y, lane, key, tips) {
  const limit=(v,max)=>Math.max(0,Math.min(max,v));
  const topW=key ? limit(key.x-lane.x-14,lane.w) : lane.w;
  const topH=key ? limit(key.y+key.height+14-lane.y,lane.h) : 0;
  const lowW=tips ? limit(lane.x+lane.w-tips.x-tips.width-14,lane.w) : lane.w;
  const lowH=tips ? limit(lane.y+lane.h-tips.y+14,lane.h-topH) : 0;
  const top=topW*topH, middle=lane.w*(lane.h-topH-lowH), total=top+middle+lowW*lowH;
  if(total<=0)return [x,y];
  const area=limit((y-lane.y)/lane.h,1)*total;
  if(area<top) return [lane.x+(x-lane.x)*topW/lane.w,lane.y+area/topW];
  if(area>top+middle && lowW) return [lane.x+lane.w-(lane.x+lane.w-x)*lowW/lane.w,lane.y+lane.h-(total-area)/lowW];
  return [x,lane.y+topH+(area-top)/lane.w];
}

function mixedAnchors(scene) {
  const {width,height,obstacle}=scene;
  const inner={x:5,y:8,w:Math.max(50,width-10),h:Math.max(50,height-16)};
  const branch=state.graphBranch;
  const seed=(n,x,y,lane=inner)=>{
    [n.ax,n.ay]=mixedAvailablePoint(x,y,lane,obstacle,scene.tips);
    n.left=lane.x; n.right=lane.x+lane.w;
  };
  const both=scene.nodes.some(n=>n.kind==='solution') && scene.nodes.some(n=>n.kind==='challenge');
  // A focused leaf has only contextual neighbours. Keep its illustration
  // central, even when many references would normally split the two books.
  if(branch && (scene.nodes.length<=(both?12:28) || isHeadingLeaf(scene.map.get(branch)))){
    const rest=scene.nodes.filter(n=>n.id!==branch), rings=Math.max(1,Math.ceil(Math.sqrt(rest.length/12)));
    const centre=scene.map.get(branch);
    if(centre)seed(centre,width/2,height/2);
    if (rest.length===1) {
      seed(centre,inner.x+inner.w*.16,inner.y+inner.h*.25);
      seed(rest[0],inner.x+inner.w*.84,inner.y+inner.h*.75);
      return;
    }
    let i=0;
    for(let ring=1;ring<=rings;ring++){
      const count=Math.round(rest.length*ring*(ring+1)/(rings*(rings+1)))-i;
      for(let j=0;j<count;j++){
        const angle=2*Math.PI*j/count-Math.PI/2+(ring-1)*.32+(count===2? .82 : 0);
        const r=.45*ring/rings;
        seed(rest[i++],width/2+Math.cos(angle)*inner.w*r,height/2+Math.sin(angle)*inner.h*r);
      }
    }
    return;
  }
  for(const book of ['challenge','solution']){
    const lane={...inner};
    if(both){
      const split=inner.w*.433;
      if(book==='challenge')lane.w=split-7;
      else{lane.x+=split+7;lane.w-=split+7;}
    }
    const headings=scene.nodes.filter(n=>n.kind===book && n.sourceKind!=='root');
    const root=scene.map.get(book);
    const coarse=!branch && state.headingDetail==='parts';
    if (root) {
      // The book hubs face their first-level branches. Neither book has a
      // pre-existing position in the Solution's fixed five-part figure.
      const outside=coarse ? .075 : .145;
      const fraction=!headings.length ? .5 : book==='challenge' ? outside : 1-outside;
      seed(root,lane.x+lane.w*fraction,lane.y+lane.h*.50,lane);
    }
    if(!branch && state.headingDetail==='parts'){
      // Give the headings facing the opposite book evenly spaced rows.
      for(const [index,n] of headings.entries()){
        const y=lane.y+lane.h*(headings.length===1 ? .5 : .08+.84*index/(headings.length-1));
        const x=book==='challenge' ? .72 : .34;
        seed(n,lane.x+lane.w*x,y,lane);
      }
      continue;
    }
    const groups=new Map();
    for(const n of headings){
      if(!groups.has(n.cluster))groups.set(n.cluster,[]);
      groups.get(n.cluster).push(n);
    }
    const entries=[...groups.values()].map(nodes=>({nodes,weight:Math.pow(nodes.length,.73)}));
    splitMixedGroups(entries,lane,({nodes},area)=>{
      const points=book==='challenge'?challengeCoordinates(nodes):new Map(nodes.map(n=>[n.id,PRESENTATION.nodes[n.id].position]));
      const xs=nodes.map(n=>points.get(n.id)[0]),ys=nodes.map(n=>points.get(n.id)[1]);
      const x0=Math.min(...xs),x1=Math.max(...xs),y0=Math.min(...ys),y1=Math.max(...ys);
      for(const n of nodes){
        const [px,py]=points.get(n.id);
        const dx=x1>x0?(px-x0)/(x1-x0)-.5:0,dy=y1>y0?(py-y0)/(y1-y0)-.5:0;
        seed(n,area.x+area.w*(.5+.955*dx),area.y+area.h*(.5+.90*dy),lane);
      }
    });
  }
  const lean=scene.nodes.filter(n=>n.kind==='lean');
  lean.forEach((n,i)=>{
    const u=Math.sqrt((i+.5)/lean.length),angle=i*Math.PI*(3-Math.sqrt(5));
    seed(n,width/2+Math.cos(angle)*u*inner.w*.49,height/2+Math.sin(angle)*u*inner.h*.475);
  });
}

function mixedSolve(scene, initial) {
  mixedAnchors(scene);
  for (const node of scene.nodes) {
    const old = mixedPositions.get(node.id);
    node.x = old?.x ?? node.ax;
    node.y = old?.y ?? node.ay;
    initial.set(node.id, {x:node.x,y:node.y});
  }
  // A declaration starts near its actual heading owners. A shared declaration
  // is centred between its owners. Sibling objects fan out around that centre.
  // The body/type springs can still draw a declaration toward its dependencies.
  const siblingCounts=new Map();
  for(const node of scene.nodes){
    if(node.kind!=='lean' || state.graphBranch)continue;
    const owners=(node.ownerIds||[]).map(id=>scene.map.get(id)).filter(Boolean);
    if(!owners.length)continue;
    const key=owners[0].id,ordinal=siblingCounts.get(key)||0;
    siblingCounts.set(key,ordinal+1);
    const phase=(ordinal+owners[0].order)*Math.PI*(3-Math.sqrt(5));
    const spread=Math.min(110,24+14*Math.sqrt(ordinal+.5));
    const ownerX=owners.reduce((sum,n)=>sum+n.ax,0)/owners.length;
    const ownerY=owners.reduce((sum,n)=>sum+n.ay,0)/owners.length;
    node.ax=.92*ownerX+.08*node.ax+Math.cos(phase)*spread;
    node.ay=.76*ownerY+.24*node.ay+42+Math.sin(phase)*spread;
    if(!mixedPositions.has(node.id)){
      node.x=node.ax;node.y=node.ay;
      initial.set(node.id,{x:node.x,y:node.y});
    }
  }
  const degrees=new Map(scene.nodes.map(node=>[node.id,0]));
  for(const edge of scene.edges){degrees.set(edge.source,degrees.get(edge.source)+1);degrees.set(edge.target,degrees.get(edge.target)+1)}
  const links = scene.edges.map(edge => {
    const a = scene.map.get(edge.source), b = scene.map.get(edge.target);
    const different = a.kind !== b.kind;
    // A popular heading may have dozens of mapped objects. Normalising its
    // combined attraction preserves space for the internal structure of a part.
    const hub=Math.max(degrees.get(a.id),degrees.get(b.id));
    const hubLink=a.sourceKind==='root'||b.sourceKind==='root';
    const strength=hubLink || (state.headingDetail==='parts' && !state.graphBranch) ? .0009 : state.graphBranch ? .002 : different ? .0018 : .009;
    const weight = strength/Math.sqrt(1+.22*hub);
    return {a, b, weight, rest: different ? 100 : 46};
  });
  // Warm-start entering objects from their already displayed neighbours.
  const seeds = new Map();
  for (const {a,b} of links) {
    for (const [node, adjacent] of [[a,b],[b,a]]) {
      if (mixedPositions.has(node.id) || !mixedPositions.has(adjacent.id)) continue;
      const seed = seeds.get(node.id) || {x:0,y:0,count:0};
      seed.x += adjacent.x; seed.y += adjacent.y; seed.count++;
      seeds.set(node.id, seed);
    }
  }
  for (const [id,s] of seeds) {
    const n = scene.map.get(id);
    initial.set(id, {x: .8 * s.x / s.count + .2 * n.ax, y: .8 * s.y / s.count + .2 * n.ay});
  }
  return {
    nodes: scene.nodes.map(({order,ax,ay,radius,left,right}) => ({order,x:ax,y:ay,ax,ay,radius,left,right,vx:0,vy:0})),
    pairs: links.map(({a,b,weight,rest}) => [a.order,b.order,weight,rest]),
    width:scene.width, height:scene.height, obstacle:scene.obstacle, tips:scene.tips, branch:state.graphBranch
  };
}

// Use margins in screen units. Changing the visible levels can collapse a
// whole branch to a handful of points, especially in a wide or rotated pane.
// Refit the settled dots before interpolating from the preceding frame.
function fitMixedExtent(scene) {
  if (scene.nodes.length<2) return;
  const {nodes,width,height}=scene;
  const span = axis => {
    let low=Infinity, high=-Infinity;
    for (const node of nodes) {
      low=Math.min(low,node[axis]-node.radius);
      high=Math.max(high,node[axis]+node.radius);
    }
    const size=axis==='x'?width:height;
    const pad=Math.min(54, size*(nodes.length<6 ? .115 : nodes.length<18 ? .06 : .02));
    const scale=Math.max(1,(size-pad*2)/Math.max(1,high-low));
    return value=>scale>1.02 ? pad+(value-low)*scale : value;
  };
  const fitX=span('x'),fitY=span('y');
  for (const n of nodes) {
    let x=fitX(n.x), y=fitY(n.y);
    const pad=n.radius+4;
    if(n.id===scene.branch && isHeadingLeaf(n)){
      const inset=Math.min(width*.25,height*.26,335);
      x=Math.max(inset,Math.min(width-inset,x));
      y=Math.max(inset,Math.min(height-inset,y));
    }
    // With a non-rectangular plot, only apply an axis expansion when the
    // result remains in free space. Preserve the solver's overlay clearance.
    const blocked=(x,y)=>(scene.branch && x<195+pad && y<86+pad) ||
      scene.overlays.some(o=>x>o.x-pad && x<o.x+o.width+pad && y>o.y-pad && y<o.y+o.height+pad);
    if (!blocked(x,y)) {n.x=x;n.y=y;}
    else if (!blocked(x,n.y)) n.x=x;
    else if (!blocked(n.x,y)) n.y=y;
  }
}

// The same deterministic solver runs in the layout worker and in short slices
// when the browser does not allow workers for a local HTML file.
function* mixedPhysics({nodes, pairs, width, height, obstacle, tips, branch}) {
  const cellSize = 70;
  const links = pairs.map(([a,b,weight,rest]) => ({a:nodes[a], b:nodes[b], weight, rest}));
  for (let pass = 0; pass < (branch ? 40 : 80); pass++) {
    const grid = new Map();
    for (const n of nodes) {
      const anchorStrength=branch ? .075 : .037;
      n.fx = (n.ax - n.x) * anchorStrength; n.fy = (n.ay - n.y) * anchorStrength;
      const cx = Math.floor(n.x / cellSize), cy = Math.floor(n.y / cellSize);
      const key = cx + cy * 128;
      const cell = grid.get(key);
      if (cell) cell.push(n); else grid.set(key,[n]);
    }
    for (const n of nodes) {
      const cx = Math.floor(n.x / cellSize), cy = Math.floor(n.y / cellSize);
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
        const cell = grid.get(cx + dx + (cy + dy) * 128);
        if (!cell) continue;
        for (const m of cell) {
          if (m.order <= n.order) continue;
          const xx = n.x - m.x, yy = n.y - m.y;
          const d = Math.max(.15, Math.sqrt(xx*xx+yy*yy));
          const collision = Math.max(0, n.radius + m.radius + 3.5 - d);
          const push = (115 / (d*d + 5) + collision * .42) / d;
          n.fx += xx*push; n.fy += yy*push;
          m.fx -= xx*push; m.fy -= yy*push;
        }
      }
    }
    for (const {a,b,weight,rest} of links) {
      const xx = b.x - a.x, yy = b.y - a.y;
      const d = Math.max(.1,Math.sqrt(xx*xx+yy*yy));
      const f = (d-rest) * weight / d;
      a.fx += xx*f; a.fy += yy*f; b.fx -= xx*f; b.fy -= yy*f;
    }
    for (const n of nodes) {
      n.vx = Math.max(-12,Math.min(12, n.vx*.66 + n.fx));
      n.vy = Math.max(-12,Math.min(12, n.vy*.66 + n.fy));
      const pad=n.radius+3;
      n.x = Math.max(n.left+pad,Math.min(n.right-pad,n.x+n.vx));
      n.y = Math.max(pad+4,Math.min(height-pad-4,n.y+n.vy));
      // Keep the return button clear in focused views, including dense branches.
      if(branch && n.x<195+pad && n.y<86+pad){
        if(n.y>n.x-109){n.y=86+pad;n.vy=0;}
        else if(195+pad<=n.right-pad){n.x=195+pad;n.vx=0;}
        else{n.y=86+pad;n.vy=0;}
      }
      if (tips) {
        const right=tips.x+tips.width+pad, top=tips.y-pad;
        if(n.x<right && n.y>top && n.x>tips.x-pad && n.y<tips.y+tips.height+pad){
          if(right<=n.right-pad && right-n.x<n.y-top){n.x=right;n.vx=0;}
          else{n.y=top;n.vy=0;}
        }
      }
      if (obstacle) {
        const left=obstacle.x-pad, bottom=obstacle.y+obstacle.height+pad;
        if(n.x>left && n.x<obstacle.x+obstacle.width+pad && n.y<bottom && n.y>obstacle.y-pad){
          if(left>=n.left+pad && n.x-left<bottom-n.y){n.x=left;n.vx=0;}
          else{n.y=bottom;n.vy=0;}
        }
      }
    }
    yield;
  }
  return Float64Array.from(nodes.flatMap(n => [n.x,n.y]));
}

const mixedLayoutCache = new Map();
let mixedLayoutWorker, mixedFallbackHandle = 0, mixedLayoutSerial = 0;
function cancelMixedLayout() {
  mixedLayoutSerial++;
  cancelAnimationFrame(mixedFallbackHandle);
  mixedFallbackHandle = 0;
  if (mixedLayoutWorker) mixedLayoutWorker.terminate();
  mixedLayoutWorker = null;
}

function solveMixedAsync(input, done) {
  const serial = mixedLayoutSerial;
  const apply = positions => { if (serial === mixedLayoutSerial) done(positions); };
  function fallback() {
    const steps = mixedPhysics(input);
    function slice() {
      if (serial !== mixedLayoutSerial) return;
      const until = performance.now() + 6;
      let result;
      do { result = steps.next(); } while (!result.done && performance.now() < until);
      if (result.done) apply(result.value);
      else mixedFallbackHandle = requestAnimationFrame(slice);
    }
    mixedFallbackHandle = requestAnimationFrame(slice);
  }
  const source = mixedPhysics.toString() + '\nonmessage = ({data}) => { const steps=mixedPhysics(data); let r; do { r=steps.next(); } while (!r.done); postMessage(r.value, [r.value.buffer]); };';
  const url = URL.createObjectURL(new Blob([source], {type:'text/javascript'}));
  try {
    const worker = new Worker(url);
    mixedLayoutWorker = worker;
    worker.onmessage = ({data}) => {
      worker.terminate();
      if (serial !== mixedLayoutSerial) return;
      mixedLayoutWorker = null;
      apply(data);
    };
    worker.onerror = event => {
      event.preventDefault();
      worker.terminate();
      if (serial !== mixedLayoutSerial) return;
      mixedLayoutWorker = null;
      fallback();
    };
    worker.postMessage(input);
  } catch { fallback(); }
  finally { URL.revokeObjectURL(url); }
}

function inspectMixedEdge(edge) {
  if (edge.kind === 'mapping') {
    // This edge identifies which passage of a shared declaration to read.
    inspect(edge.source);
    highlight(edge.source);
    updateReaderLeanSource(edge.target);
  } else {
    inspectRelation(edge);
  }
}

function mixedNodeElement(node) {
  const color = mixedColor(node), r = node.radius;
  const group = svgEl('g', {class:'node mixed-node','data-id':node.id,'data-kind':node.kind,
    tabindex:0,role:'button','aria-label':mixedCaption(node)});
  const attrs={fill:color,stroke:'#fffdf7','stroke-width':.9};
  if (node.kind === 'lean') group.append(svgEl('path',{...attrs,d:'M0 '+(-r*1.17)+'L'+r+' 0L0 '+(r*1.17)+'L'+(-r)+' 0Z'}));
  else drawHeadingStar(group,node.kind,color,r);
  return group;
}

function mixedEdgeElement(edge, style) {
  const [stroke,dash,width] = style;
  const path=svgEl('path',{class:'mixed-edge',fill:'none',stroke,'stroke-width':width,
    'stroke-dasharray':dash||'none','stroke-linecap':'round','pointer-events':'stroke',
    'data-source':edge.source,'data-target':edge.target,'data-kind':edge.kind});
  path.onclick=()=>inspectMixedEdge(edge);
  if (edge.kind==='mapping'||edge.kind==='compiler route') {
    path.setAttribute('role','button'); path.setAttribute('tabindex',0);
    path.setAttribute('aria-label',edge.tooltip || edge.kind);
    path.onkeydown=event=>{if(event.key==='Enter')inspectMixedEdge(edge)};
  }
  return path;
}

function fitMixedLine(line, ctx, maxWidth) {
  if (ctx.measureText(line).width <= maxWidth) return line;
  let low=0, high=line.length;
  while (low+1<high) {
    const mid=Math.floor((low+high)/2);
    if (ctx.measureText(line.slice(0,mid)+'…').width>maxWidth) high=mid;
    else low=mid;
  }
  return line.slice(0,low)+'…';
}

// A single click previews a topic. Only a new branch changes level zero.
function isGraphRoot(n) {
  return state.graphBranch ? n.id===state.graphBranch : n.sourceKind==='root';
}

function rootCaptionBox(n,x,y,width,height) {
  const ink=mixedColor(n);
  // Deepen the branch hue for contrast with ivory text, including amber branches.
  const shade='#'+ink.slice(1).match(/../g).map(v=>Math.round(parseInt(v,16)*.8).toString(16).padStart(2,'0')).join('');
  return svgEl('rect',{x,y,width,height,rx:11,fill:shade,'fill-opacity':.94,stroke:ink,'stroke-opacity':.88,'stroke-width':2});
}

function placeMixedLabels(scene, layer, focus, pinned) {
  if(!state.labels) return [];
  const all = state.labelDensity === 'all';
  const focalBook=scene.map.get(state.graphBranch)?.kind;
  const externalHeading = node => focalBook && focalBook!=='lean' && node.kind!=='lean' && node.kind!==focalBook;
  const visible = scene.nodes.filter(node => {
    if (node.sourceKind==='root') return true;
    if(all || node.id===focus || node.id===state.graphBranch) return true;
    if(state.graphBranch) return scene.nodes.length<=12 || node.parent===state.graphBranch ||
      (scene.height>460 && scene.nodes.length<=36 && externalHeading(node));
    if(state.labelDensity==='auto' && focus) return node.parent===focus;
    if(state.headingDetail==='parts') return node.kind!=='lean';
    return node.depth===1 && node.kind!=='lean' && node.sourceKind!=='setup';
  });
  const labels=[],boxes=[];
  const landmarks = !all && visible.length<=12 ? [...visible] : [];
  if(scene.foreground && !landmarks.includes(scene.foreground)) landmarks.push(scene.foreground);
  const obstacles=scene.overlays.map(({x,y,width,height})=>({x:x+width/2,y:y+height/2,w:width,h:height}));
  if (!graphBack.hidden) obstacles.push({x:95,y:38,w:190,h:76});
  const ctx=document.createElement('canvas').getContext('2d');
  const spaciousFocus = Boolean(state.graphBranch) && scene.nodes.length<=16 && scene.height>=520;
  for(const n of visible.sort((a,b)=>Number(b===pinned?.node)-Number(a===pinned?.node) ||
    Number(isGraphRoot(b))-Number(isGraphRoot(a)) ||
    Number(b.id===focus)-Number(a.id===focus)||a.depth-b.depth||a.id.localeCompare(b.id))) {
    const root=isGraphRoot(n);
    const large=scene.width>=1400 && scene.height>=900;
    const rootFont=scene.height<=460 ? 26 : large ? 37 : 33;
    const font=root ? (n.sourceKind==='root' ? rootFont : rootFont-3) :
      all ? 15 : spaciousFocus ? 25 : n.depth===1 ? (large ? 25 : 21) : large ? 22 : 19;
    const weight=root ? 600 : 500;
    ctx.font=weight+' '+font+'px "Segoe UI",Arial,sans-serif';
    const fullCaption=mixedCaption(n);
    const shortLandmark=!all && !root && n.kind!=='lean' &&
      ((scene.height<=460 && (!state.graphBranch || (n.id!==state.graphBranch && scene.nodes.length>3))) ||
      (scene.nodes.length>12 && externalHeading(n)));
    const caption=shortLandmark?(n.sourceKind==='part'?'Part '+n.part:n.number):fullCaption;
    const single=root ? Math.min(680,scene.width*.62) : Math.min(all?270:large?470:420,scene.width*(state.graphBranch ? .52 : .28));
    const padX=root?16:9, padY=root?9:5;
    const lines=balancedNetworkLines(caption,ctx,single,Math.max(160,single-15),n.sourceKind==='part'?3:1)
      .map(line=>fitMixedLine(line,ctx,scene.width-2*padX-18));
    const w=Math.max(...lines.map(s=>ctx.measureText(s).width))+2*padX,h=lines.length*font*1.2+2*padY;
    let best,score=Infinity;
    for(const gap of [3,18,38,68,105,155]) for(const [ux,uy] of [[0,-1],[0,1],[1,0],[-1,0],[.71,-.71],[-.71,.71],[-.71,-.71],[.71,.71]]) {
      const offset=Math.min(w/2/Math.max(.001,Math.abs(ux)),h/2/Math.max(.001,Math.abs(uy)))+gap+n.radius;
      const x=Math.max(w/2+8,Math.min(scene.width-w/2-8,n.x+offset*ux));
      const y=Math.max(h/2+8,Math.min(scene.height-h/2-8,n.y+offset*uy));
      const box={x,y,w,h},conflicts=boxes.reduce((sum,b)=>sum+Number(overlapsRect(b,box,3)),0);
      const obscured=obstacles.some(b=>overlapsRect(b,box,4));
      const coversAnchor=Math.abs(x-n.x)<w/2+n.radius && Math.abs(y-n.y)<h/2+n.radius ||
        landmarks.some(m=>Math.abs(x-m.x)<w/2+m.radius && Math.abs(y-m.y)<h/2+m.radius);
      const cost=Number(obscured)*1e9+conflicts*1e6+Number(coversAnchor)*1e5+(x-n.x)**2+(y-n.y)**2;
      if(cost<score){score=cost;best=box}
    }
    // The first tap reveals related headings. Keep the tapped caption under
    // the pointer so the second tap still targets the same heading.
    if (n===pinned?.node) best={x:n.x+pinned.dx,y:n.y+pinned.dy,w,h};
    if (!root && !all && score>=1e6 && n.id!==state.graphBranch && n.id!==focus) continue;
    boxes.push(best);
    const group=svgEl('g',{class:'mixed-label','data-id':n.id,style:'cursor:pointer','aria-label':fullCaption});
    if(lines.join(' ')===fullCaption)n.fullCaption=group;
    if(root) group.classList.add('root-caption');
    group.append(root ? rootCaptionBox(n,-w/2,-h/2,w,h) :
      svgEl('rect',{x:-w/2,y:-h/2,width:w,height:h,rx:font*.30,
        fill:'url(#atlas-caption)','fill-opacity':.86,stroke:mixedColor(n),'stroke-opacity':.4,'stroke-width':1.25}));
    const text=svgEl('text',{'text-anchor':'middle','font-family':'Segoe UI,Arial,sans-serif','font-size':font,'font-weight':weight,fill:root?'#fffefa':'#273e3b'});
    lines.forEach((line,i)=>text.append(svgEl('tspan',{x:0,y:-h/2+font+padY-1+i*font*1.2},line)));
    group.append(text);group.onclick=n.element.onclick;group.ondblclick=n.element.ondblclick;layer.append(group);
    labels.push({group,node:n,dx:best.x-n.x,dy:best.y-n.y,width:w,height:h});
  }
  return labels;
}

function drawMixedNetwork() {
  stopMixedAnimation();
  const settings={
    solution:$('#show-solution-headings').checked,
    challenge:$('#show-challenge-headings').checked,
    lean:$('#show-lean-objects').checked
  };
  const raw=narrowGraph(buildMixedGraph(settings));
  const showMappings=$('#show-object-mappings')?.checked ?? true;
  const nodes=raw.nodes.map((n,i)=>({...n,order:i,radius:mixedRadius(n)}));
  const map=new Map(nodes.map(n=>[n.id,n]));
  const shownEdges=raw.edges.filter(e=>showMappings || e.kind!=='mapping');
  // Cross-book references are a background layer, including during reflow.
  shownEdges.sort((a,b)=>Number(b.kind==='compiler route')-Number(a.kind==='compiler route'));
  const scene={...raw,nodes,map,edges:shownEdges,settings};
  const layers=setupMixedPlot(scene);
  scene.width=layers.width;
  scene.height=layers.height;
  scene.obstacle=mixedOverlayObstacle(graphKey);
  scene.tips=mixedOverlayObstacle(graphTips);
  scene.overlays=[scene.obstacle,scene.tips].filter(Boolean);
  const branchChanged=(state.mixedScene?.branch ?? null)!==(state.graphBranch ?? null);
  scene.branch=state.graphBranch;
  const initial=new Map(), input=mixedSolve(scene,initial);
  state.mixedScene=scene;state.graph=scene;
  // Opening or returning from a branch already restores its tapped heading.
  if(!renderingFocus && mixedLastSelection!==state.selected) {
    mixedFocus=state.graphBranch || (topics.get(state.selected)?.kind==='root' ? null : state.selected);
  }
  mixedLastSelection=state.selected;
  const focusId=()=>map.has(mixedFocus)?mixedFocus:null;
  const oldNodes=new Map([...layers.nodes.querySelectorAll(':scope > .mixed-node')].map(g=>[g.dataset.id,g]));
  const nodeStage=document.createDocumentFragment(),edgeStage=document.createDocumentFragment();
  const mappingCount=shownEdges.reduce((sum,e)=>sum+Number(e.kind==='mapping'),0);
  const mappingAlpha=.35-.13*Math.min(1,mappingCount/650);
  const edges=shownEdges.map(edge=>{
    const style=mixedEdgeStyle(edge,map.get(edge.source),map.get(edge.target));
    const path=mixedEdgeElement(edge,style);
    if(edge.kind!=='compiler route')edgeStage.append(path);
    return {a:map.get(edge.source),b:map.get(edge.target),path,edge,style,
      bend:null,
      normal:edge.kind==='mapping'&&!state.graphBranch?mappingAlpha:style[3]};
  });
  headingMaterials(layers.svg,edges);
  const references=bookReferences(scene,edges);
  for(const n of nodes) {
    const oldNode=oldNodes.get(n.id);
    n.element=oldNode?.dataset.radius===String(n.radius)?oldNode:mixedNodeElement(n);
    n.element.classList.remove('trace-end');
    n.element.dataset.radius=n.radius;
    n.element.dataset.cluster=n.cluster || '';
    const activate=()=>{
      if(topics.has(n.id))rememberGraphSelection();
      mixedFocus=n.id;
      refreshFocus();
      inspect(n.id);
    };
    n.element.onclick=activate;n.element.onkeydown=e=>{if(e.key==='Enter')activate()};
    n.element.ondblclick=()=>expandGraphNode(n.id);
    nodeStage.append(n.element);
  }
  const finalEdges=svgEl('g',{}), movingEdges=svgEl('g',{'pointer-events':'none'});
  finalEdges.append(references.layer,edgeStage);
  layers.nodes.replaceChildren(nodeStage);layers.edges.replaceChildren(finalEdges,movingEdges);
  paintReadingHighlights();
  const labelLayer=svgEl('g',{});layers.nodes.append(labelLayer);
  let labels=[], batches=[], destinationReady=false, moving=false;
  const art = constellationLayer(scene,layers);
  function positionLabels() {
    art.position();
    for (const l of labels) l.group.setAttribute('transform','translate('+coord(l.node.drawX+l.dx)+' '+coord(l.node.drawY+l.dy)+')');
  }
  function buildLabels(pinned) {
    labelLayer.replaceChildren();
    labels=placeMixedLabels(scene,labelLayer,focusId(),pinned);
    art.compose(labels,focusId());
    positionLabels();
  }
  function refreshFocus() {
    const focus=focusId(), related=new Set(focus?[focus]:[]);
    const highlightNeighbours=focus && focus!==state.graphBranch;
    for(const e of edges) {
      if(e.a.id===focus)related.add(e.b.id);
      if(e.b.id===focus)related.add(e.a.id);
    }
    for(const n of nodes) {
      n.element.classList.toggle('active',n.id===focus);
      const alpha=(highlightNeighbours&&!related.has(n.id)?.35:1)*(scene.subset&&!n.challengeUse?.17:1);
      if(n.alpha!==alpha){n.element.setAttribute('opacity',alpha);n.alpha=alpha;}
    }
    const styles=new Map(), composeBatches=!destinationReady||moving;
    for(const e of edges) {
      const alpha=focus?(e.a.id===focus||e.b.id===focus?.90:e.normal*(state.graphBranch?.8:.55)):e.normal;
      const opacity=alpha*(scene.subset&&(!e.a.challengeUse||!e.b.challengeUse)?.18:1);
      if(e.alpha!==opacity){e.path.setAttribute('opacity',opacity);e.alpha=opacity;}
      if(!composeBatches)continue;
      // While dots move, paths with matching paint are a single compound SVG
      // stroke. On settling each relationship regains its own hit target.
      const [stroke,dash,width]=e.style;
      const alphaMoving=e.edge.kind==='compiler route'?e.alpha*Number(references.layer.getAttribute('opacity')):e.alpha;
      const key=[stroke,dash,width,alphaMoving].join('|');
      let group=styles.get(key);
      if(!group){
        group={path:svgEl('path',{fill:'none',stroke,'stroke-linecap':'round',
          'stroke-width':width,'stroke-dasharray':dash||'none',opacity:alphaMoving}),edges:[]};
        styles.set(key,group);
      }
      group.edges.push(e);
    }
    if(composeBatches){batches=[...styles.values()];movingEdges.replaceChildren(...batches.map(b=>b.path));}
    if (moving) paintEdges(false);
    if (destinationReady) {
      buildLabels(labels.find(l=>l.node.id===focus));
      if (!moving) routeAndPaint();
    }
  }
  function geometry(e) {
    if(e.edge.kind==='compiler route')return referencePath(e);
    if(e.gradient) {
      e.gradient.setAttribute('x1',e.a.drawX);e.gradient.setAttribute('y1',e.a.drawY);
      e.gradient.setAttribute('x2',e.b.drawX);e.gradient.setAttribute('y2',e.b.drawY);
    }
    const bend=e.bend ?? headingBend(e,map,true);
    return routedPath(e.a.drawX,e.a.drawY,e.b.drawX,e.b.drawY,bend);
  }
  function route() {routeGraphEdges(nodes,edges,scene.width,scene.height,labels,e=>headingBend(e,map));}
  function routeAndPaint() {
    route();
    paintEdges(true);
  }
  function paintEdges(final) {
    references.position();
    if(final) for(const e of edges) e.path.setAttribute('d',geometry(e));
    else for(const batch of batches) batch.path.setAttribute('d',batch.edges.map(geometry).join(''));
  }
  function paint(t,final) {
    for(const n of nodes) {
      const start=initial.get(n.id);
      n.drawX=coord(start.x+(n.x-start.x)*t);n.drawY=coord(start.y+(n.y-start.y)*t);
      n.element.setAttribute('transform','translate('+n.drawX+' '+n.drawY+')');
      mixedPositions.set(n.id,{x:n.drawX,y:n.drawY});
    }
    paintEdges(final);
    positionLabels();
  }
  function settle() {
    route();
    paint(1,true);
    moving=false;
    finalEdges.removeAttribute('display'); movingEdges.setAttribute('display','none');
    state.mixedAnimating=false;
    mixedFrameHandle=0;
    if(typeof startGraphFocusMotion==='function')startGraphFocusMotion();
  }
  const layoutKey=[...Object.values(settings),state.headingDetail,showMappings,
    ...Object.values(state.supportLayers),state.graphBranch,scene.width,scene.height,JSON.stringify(scene.overlays)].join('|');
  function onLayout(positions) {
    for(const n of nodes){ n.x=positions[2*n.order]; n.y=positions[2*n.order+1]; }
    fitMixedExtent(scene);
    destinationReady=true;
    buildLabels();
    if(!nodes.length || branchChanged || matchMedia('(prefers-reduced-motion: reduce)').matches){settle();return}
    const start=performance.now(), duration=420;
    let last=start;
    function tick(now) {
      if(now-start>=duration){settle();return}
      if(now-last>=25){paint(1-(1-(now-start)/duration)**3,false);last=now}
      mixedFrameHandle=requestAnimationFrame(tick);
    }
    mixedFrameHandle=requestAnimationFrame(tick);
  }
  scene.pickEdge = (point,tolerance) => {
    let nearest=null, best=tolerance*tolerance;
    for(const e of edges) {
      if(e.curve) {
        const cost=referenceDistanceSquared(point,e.curve);
        if(cost<best){nearest=e.edge;best=cost;}
        continue;
      }
      const ax=e.a.drawX,ay=e.a.drawY,bx=e.b.drawX,by=e.b.drawY;
      const dx=bx-ax,dy=by-ay,squared=dx*dx+dy*dy;
      if(!squared) continue;
      // Projection along the chord is linear in t for a normal midpoint
      // offset. One tangent correction gives a close distance to the curve.
      let t=Math.max(0,Math.min(1,((point.x-ax)*dx+(point.y-ay)*dy)/squared));
      const bend=e.bend ?? headingBend(e,map,true);
      let shift=2*t*(1-t)*bend;
      const ex=ax+t*dx-shift*dy-point.x, ey=ay+t*dy+shift*dx-point.y;
      const normal=(2-4*t)*bend,tx=dx-normal*dy,ty=dy+normal*dx;
      t=Math.max(0,Math.min(1,t-(ex*tx+ey*ty)/(tx*tx+ty*ty)));
      shift=2*t*(1-t)*bend;
      const ox=ax+t*dx-shift*dy-point.x,oy=ay+t*dy+shift*dx-point.y;
      const cost=ox*ox+oy*oy;
      if(cost<best){nearest=e.edge;best=cost;}
    }
    return nearest;
  };
  bindGraphInteraction(nodes,edges,(parts,changed)=>{
    for(const {node:n} of parts) {
      n.drawX=n.x;n.drawY=n.y;
      n.element.setAttribute('transform','translate('+coord(n.x)+' '+coord(n.y)+')');
      mixedPositions.set(n.id,{x:n.x,y:n.y});
    }
    references.position();
    const repaint=new Set(changed);
    for(const edge of changed)if(edge.bundle)for(const member of edge.bundle)repaint.add(member);
    for(const edge of repaint){
      edge.bend=null;
      edge.path.setAttribute('d',geometry(edge));
    }
    positionLabels();
  },{
    bounds:[scene.width,scene.height],
    hover(node) {art.hover(node);references.hover(node);},
    proximity(x,y) {if(x==null)art.hover(null);else art.proximity(x,y);},
    settled() {
      buildLabels();
      routeAndPaint();
    },
    interrupt(centre) {
      // A moved dot must keep its hit target when it lands among other dots.
      // Keep captions above it and give its centre clearance when relabelling.
      scene.foreground=centre;
      layers.nodes.insertBefore(centre.element,labelLayer);
      if(!moving)return;
      stopMixedAnimation();
      for(const n of nodes){n.x=n.drawX;n.y=n.drawY;}
      destinationReady=true;moving=false;
      paintEdges(true);
      finalEdges.removeAttribute('display');movingEdges.setAttribute('display','none');
      buildLabels();
    }
  });
  refreshFocus();
  moving=true;
  state.mixedAnimating=true;
  finalEdges.setAttribute('display','none');
  paint(0,false);
  // The new grouping can be expensive for the first visit. Show the existing
  // positions immediately and compute the destinations outside the UI thread.
  finishMixedFrame(scene);
  if(!nodes.length) {
    const message=scene.hiddenFocus ? 'The selected node is hidden by a filter.' : 'Choose a heading or Lean object layer to display.';
    layers.nodes.append(svgEl('text',{x:scene.width/2,y:scene.height/2,'text-anchor':'middle',fill:'#617570','font-size':Math.min(28,scene.width/26)},message));
    settle();return;
  }
  const cached=mixedLayoutCache.get(layoutKey);
  if(cached && cached.ids.length===nodes.length && cached.ids.every((id,i)=>id===nodes[i].id)) {
    onLayout(cached.positions);return;
  }
  if(state.graphBranch && nodes.length<=80){
    const solver=mixedPhysics(input);
    let result;
    do {result=solver.next();} while(!result.done);
    onLayout(result.value);
    return;
  }
  solveMixedAsync(input,positions=>{
    if(mixedLayoutCache.size>=16) mixedLayoutCache.delete(mixedLayoutCache.keys().next().value);
    mixedLayoutCache.set(layoutKey,{ids:nodes.map(n=>n.id),positions});
    onLayout(positions);
  });
}

// Pick a thin curve on release within a screen-space tolerance, including in
// the batched animation. Dragging continues to pan without scanning the graph.
let mixedTap;
$('#graph').addEventListener('pointerdown',event=>{
  mixedTap=null;
  if(state.mode==='proof'||!isMixedView()||event.button!==0 ||
      event.target.closest('.node,.mixed-label,.mixed-edge,#figure-frame'))return;
  const plot=$('#figure-plot')?.getBoundingClientRect();
  if(!plot || event.clientX<plot.left || event.clientX>plot.right ||
      event.clientY<plot.top || event.clientY>plot.bottom)return;
  mixedTap={scene:state.mixedScene,x:event.clientX,y:event.clientY,pointer:event.pointerId};
},true);
$('#graph').addEventListener('pointercancel',()=>{mixedTap=null});
$('#graph').addEventListener('pointerup',event=>{
  const tap=mixedTap; mixedTap=null;
  if(!tap||event.pointerId!==tap.pointer||state.mixedScene!==tap.scene||
    Math.hypot(event.clientX-tap.x,event.clientY-tap.y)>4)return;
  const transform=$('#viewport').getScreenCTM();
  if(!transform)return;
  const p=new DOMPoint(event.clientX,event.clientY).matrixTransform(transform.inverse());
  const tolerance=(event.pointerType==='touch'?9:4)/Math.max(.001,Math.hypot(transform.a,transform.b));
  const edge=tap.scene.pickEdge(p,tolerance);
  if(edge)inspectMixedEdge(edge);
});
