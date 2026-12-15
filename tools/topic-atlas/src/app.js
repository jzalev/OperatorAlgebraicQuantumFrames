'use strict';
const DATA=readBrowserGraph(document.getElementById('data').textContent);
const SEMANTIC=readBrowserSemantic(document.getElementById('semantic-data').textContent,DATA.declarations);
const PRESENTATION=JSON.parse(document.getElementById('presentation-data').textContent);
// Use one part palette in every live view, including the full-width Solution.
const solutionInks = {I:'#147f86', II:'#6751a3', III:'#3487b3', IV:'#168062', V:'#38599c'};
for (const part of PRESENTATION.parts) part.color = solutionInks[part.id] || part.color;
const $=s=>document.querySelector(s), NS='http://www.w3.org/2000/svg';
const escapeHtml=s=>String(s??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const topics=new Map(DATA.nodes.map(n=>[n.id,n]));
const children=new Map();for(const n of DATA.nodes){if(n.parent){if(!children.has(n.parent))children.set(n.parent,[]);children.get(n.parent).push(n.id)}}
const colors={'I':'#267d7b','II':'#8a75ad','III':'#b97d56','IV':'#6f9460','V':'#637caa','Setup':'#a39879','C1':'#267d7b','C2':'#8a75ad','C3':'#b97d56','wrapper':'#bd9c4c'};
const displayNumber=n=>n.scope==='solution'&&/^[IVX]/.test(n.number)&&state.scope!=='solution'?'S-'+n.number:n.number;
const state = {
  selected:'solution', scope:'solution', mode:'topics', headingDetail:$('#heading-detail').value,
  labelDensity:$('#network-labels').value, community:-1,
  supportLayers:Object.fromEntries([...document.querySelectorAll('[data-layer]')].map(input=>[input.dataset.layer,input.checked])),
  depth:$('#depth').value, labels:true, pan:{x:0,y:0,k:1}, graph:null, inspected:null
};
let layoutToken=0;
function descendants(id){const out=[],pending=[id];while(pending.length){const x=pending.pop();if(!topics.has(x))continue;out.push(topics.get(x));pending.push(...[...(children.get(x)||[])].reverse())}return out}
function ancestors(id){const out=[];let n=topics.get(id);while(n){out.unshift(n);n=topics.get(n.parent)}return out}
function inheritedPart(n){if(n.part)return n.part;return ancestors(n.id).reverse().find(x=>x.part)?.part||'Setup'}
function color(n){return colors[inheritedPart(n)]||colors[n.profile]||'#8b9b90'}
function svgEl(tag,attrs={},content){const e=document.createElementNS(NS,tag);for(const[k,v]of Object.entries(attrs))e.setAttribute(k,String(v));if(content!==undefined)e.textContent=content;return e}
function select(id,mode){if(!topics.has(id))return;clearGraphBranch();state.selected=id;state.scope=topics.get(id).scope;if(mode)state.mode=mode;history.replaceState(null,'','#'+encodeURIComponent(id)+'|'+state.mode);state.pan={x:0,y:0,k:1};nav();render();inspect(id)}
function topicGraph(){const selected=topics.get(state.selected);const rows=descendants(state.selected);const ids=new Set(rows.map(n=>n.id));const graphNodes=rows.map(n=>({...n,graphKind:'topic'}));const edges=DATA.edges.filter(e=>e.kind==='contains'&&ids.has(e.source)&&ids.has(e.target));return{nodes:graphNodes,edges,title:selected.kind==='root'?'The structure of the mathematics':displayNumber(selected)+' · topic structure',note:'Links show containment in the source document.'}}
function proofGraph() {
  if (state.graphBranch && DATA.declarations[state.graphBranch]) return branchProofGraph(state.graphBranch);
  return projectProof(descendants(state.selected).filter(isGraphTopic), DATA.declarations, state.depth);
}
function challengeGraph(){const selected=topics.get(state.selected);let routes=[];let ids=new Set();const selection=new Set(descendants(state.selected).map(n=>n.id));if(selected.scope==='challenge'){routes=DATA.edges.filter(e=>e.kind==='compiler route'&&selection.has(e.source));for(const n of descendants(state.selected))ids.add(n.id)}else{routes=DATA.edges.filter(e=>e.kind==='compiler route'&&selection.has(e.target));for(const n of descendants(state.selected))ids.add(n.id)}for(const r of routes){ids.add(r.source);ids.add(r.target);for(const p of ancestors(r.source))ids.add(p.id);for(const p of ancestors(r.target))ids.add(p.id)}const nodes=[...ids].map(id=>({...topics.get(id),graphKind:'topic'}));const edges=DATA.edges.filter(e=>e.kind==='contains'&&ids.has(e.source)&&ids.has(e.target)).concat(routes);return{nodes,edges,title:'Challenge → supporting solution routes',note:'Dashed links are compiler routes from annotated wrapper clauses. Absence of a route is not proof of irrelevance.'}}
function render() {
  if ($('#graph-pane').hidden) return;
  document.querySelectorAll('[data-mode]').forEach(b=>b.classList.toggle('active', b.dataset.mode === state.mode));
  const proof = state.mode === 'proof';
  $('#depth-control').style.display = proof ? '' : 'none';
  $('#heading-control').style.display = proof ? 'none' : '';
  $('#art-control').hidden = proof;
  $('#support-controls').style.display = proof ? 'none' : '';
  $('#labels-control').style.display = proof ? '' : 'none';
  state.labels = proof ? $('#show-labels').checked : state.labelDensity !== 'none';
  $('#depth').value = state.depth;
  $('#network-label-control').style.display = proof ? 'none' : '';
  $('#heading-detail').value = state.headingDetail;
  $('#heading-depth-label').textContent = state.graphBranch ? 'Levels from focus' : 'Heading levels';
  $('#network-labels').value = state.labelDensity;
  const selection = topics.get(state.selected);
  $('#breadcrumb').textContent = state.graphBranch ? '' : ancestors(state.selected).slice(0,-1).map(displayNumber).join(' / ');
  const heading = $('#selection-title');
  heading.textContent = selection.kind === 'root' ? selection.title : topicSection(selection) + ' · ' + networkTitle(selection);
  if (state.graphBranch && selection.kind === 'root' && !proof) {
    heading.textContent = graphBranchTitle();
  } else if (state.mode === 'topics' && selection.kind === 'root') {
    heading.textContent = mixedViewTitle();
  }
  heading.classList.toggle('visual-guide', !state.graphBranch && heading.textContent === 'Challenge and Solution');
  if (!proof) { draw(null); return; }
  const graph = proofGraph();
  state.graph = graph;
  $('#graph-title').textContent = 'Lean dependencies';
  $('#graph-count').textContent = graph.nodes.length.toLocaleString() + ' declarations · ' + graph.edges.length.toLocaleString() + ' connections';
  $('#layout-note').textContent = 'Arrows point to the declarations used.';
  $('#graph-hint').textContent = 'Click to read · drag to pull · double-click for dependencies';
  legend(graph);
  draw(graph);
}
function legend(graph){const parts=[...new Set(graph.nodes.map(n=>inheritedPart(n)).filter(Boolean))].sort((a,b)=>Object.keys(colors).indexOf(a)-Object.keys(colors).indexOf(b));$('#legend').innerHTML=parts.map(p=>`<span class="legend-item"><i class="legend-dot" style="background:${colors[p]||'#8b9b90'}"></i>${escapeHtml(/^[IVX]+$/.test(p)?'Part '+p:p)}</span>`).join('')+(state.mode==='proof'?'<span class="legend-item">◆ declaration linked to a topic</span>':'')}
function topicSection(topic) {
  if (topic.kind === 'part') return 'Part ' + topic.number;
  return topic.number.split(' / ')[0];
}
const proofPositions = new Map();
let proofSurfaceSize = '', previousProof = null, proofMotion = null;

function layout(graph, width, height) {
  const nodes=graph.nodes, edges=proofEdges(graph);
  const key=(state.graphBranch || state.selected)+'|'+state.depth;
  let points=proofPositions.get(key);
  if (points) state.proofLayoutOrigin='memory';
  else {
    const saved=DATA.proof_layouts?.[key];
    if(saved?.version===1 && saved.xy.length===2*nodes.length &&
      saved.signature===proofLayoutSignature(graph) && saved.xy.every(Number.isSafeInteger)) {
      points=Float64Array.from(saved.xy,x=>x/10);
      state.proofLayoutOrigin='snapshot';
    } else {
      computeProofPositions(nodes,edges);
      points=Float64Array.from(nodes.flatMap(n=>[n.x,n.y]));
      state.proofLayoutOrigin='computed';
    }
    if(proofPositions.size>=8)proofPositions.delete(proofPositions.keys().next().value);
    proofPositions.set(key,points);
  }
  const spacing=Math.sqrt(width*height/nodes.length);
  const radiusScale=Math.min(1,Math.max(.66,spacing/20));
  nodes.forEach((n,i)=>{
    n.x=points[2*i]; n.y=points[2*i+1];
    n.radius=(n.root ? 7 : 3.7)*radiusScale;
  });
  // Refit both axes when the aspect ratio or declaration set changes. Mixing
  // rank with distance prevents a few outliers using most of one dimension.
  for (const [axis,extent] of [['x',width],['y',height]]) {
    const ordered=[...nodes].sort((a,b)=>a[axis]-b[axis]);
    const first=ordered[0][axis], range=ordered.at(-1)[axis]-first;
    const margin=nodes.length<6 ? Math.max(15,extent*.12) : 14;
    const weight=nodes.length<8 ? .12 : .58;
    ordered.forEach((node,i)=>{
      const rank=nodes.length>1 ? i/(nodes.length-1) : .5;
      const fraction=range ? (node[axis]-first)/range : rank;
      node[axis]=margin+(extent-2*margin)*(weight*rank+(1-weight)*fraction);
    });
  }
  // Keep the overlaid return control accessible in small branches.
  if (!graphBack.hidden) {
    const right=(graphBack.offsetLeft+graphBack.offsetWidth+4)*2;
    const bottom=(graphBack.offsetTop+graphBack.offsetHeight+4)*2;
    for (const n of nodes) {
      if (n.x < right+n.radius && n.y < bottom+n.radius) n.y=bottom+n.radius;
    }
  }
  separateProofDots(nodes,width,height);
  return edges;
}

function separateProofDots(nodes,width,height) {
  const stride=Math.ceil(width/18)+2;
  for (let pass=0;pass<6;pass++) {
    const cells=new Map();
    let moved=false;
    for (const n of nodes) {
      const key=Math.floor(n.x/18)+stride*Math.floor(n.y/18);
      for (let ix=-1;ix<=1;ix++) for(let iy=-1;iy<=1;iy++) {
        const cell=cells.get(key+ix+iy*stride);
        if (!cell) continue;
        for(const other of cell) {
          const dx=n.x-other.x, dy=n.y-other.y, gap=n.radius+other.radius+1;
          if (dx*dx+dy*dy>=gap*gap) continue;
          const d=Math.hypot(dx,dy)||.01, push=(gap-d)/2;
          const sx=dx/d*push, sy=dy/d*push;
          n.x+=sx; n.y+=sy; other.x-=sx; other.y-=sy;
          moved=true;
        }
      }
      if (!cells.has(key)) cells.set(key,[]);
      cells.get(key).push(n);
    }
    if (!moved) break;
    for (const n of nodes) {
      n.x=Math.max(n.radius+2,Math.min(width-n.radius-2,n.x));
      n.y=Math.max(n.radius+2,Math.min(height-n.radius-2,n.y));
    }
  }
}

function paintProofEdges(parent, edges) {
  // Composite strokes keep the cold graph small. During drag, we recompute
  // geometry for the incident records and update only their SVG batches.
  function updateGeometry(e) {
    const {a,b,bend,batch,slot} = e;
    const dx=b.x-a.x,dy=b.y-a.y;
    batch.curves[slot]=routedPath(a.x,a.y,b.x,b.y,bend);
    const tx=.5*dx+bend*dy, ty=.5*dy-bend*dx, d=Math.hypot(tx,ty)||1;
    const ux=tx/d,uy=ty/d, r=b.radius+1;
    const x=b.x-r*ux,y=b.y-r*uy;
    batch.arrows[slot]='M'+coord(x)+' '+coord(y)+'l'+coord(-4*ux+1.5*uy)+' '+coord(-4*uy-1.5*ux)+'l'+coord(-3*uy)+' '+coord(3*ux)+'Z';
  }
  function paint(batch) {
    batch.curvePath.setAttribute('d',batch.curves.join(' '));
    batch.arrowPath.setAttribute('d',batch.arrows.join(' '));
  }
  for(const kind of ['type dependency','proof/body dependency']) {
    const body=kind==='proof/body dependency',ink=body?'#5d9796':'#9a8aaf';
    const focusStyle=state.graphBranch ? {style:'stroke-opacity:.82;stroke-width:1.45px', 'vector-effect':'non-scaling-stroke'}
      : edges.length<800 ? {style:'stroke-opacity:.57;stroke-width:1.6px'} : {};
    let batch=null;
    for(const e of edges) {
      if(e.kind!==kind)continue;
      if(!batch || batch.curves.length===96){
        if(batch)paint(batch);
        batch={curves:[],arrows:[],curvePath:svgEl('path',{class:'edge '+(body?'body':'type'),
          fill:'none',stroke:ink,'stroke-opacity':body?.28:.35,'stroke-width':1,...(body?{}:{'stroke-dasharray':'2 3'}),...focusStyle}),
          arrowPath:svgEl('path',{fill:ink,opacity:state.graphBranch ? .82 : .45,'pointer-events':'none'})};
        parent.append(batch.curvePath,batch.arrowPath);
      }
      e.batch=batch;e.slot=batch.curves.length;
      updateGeometry(e);
    }
    if(batch)paint(batch);
  }
  return changed=>{
    const dirty=new Set();
    for(const e of changed){updateGeometry(e);dirty.add(e.batch);}
    for(const batch of dirty)paint(batch);
  };
}

function stopProofTransition() {
  if (!proofMotion) return;
  cancelAnimationFrame(proofMotion.frame);
  proofMotion.canvas.remove();
  $('#graph').style.removeProperty('opacity');
  proofMotion=null;
  state.proofAnimating=false;
}

function animateProofLayout(scene, previous) {
  if (!previous || renderingFocus || matchMedia('(prefers-reduced-motion: reduce)').matches) return;
  const {nodes,edges,width,height}=scene;
  const sx=width/previous.width, sy=height/previous.height;
  let moved=false;
  for (const node of nodes) {
    const old=previous.byId.get(node.id);
    node.startX=old ? old.x*sx : width/2;
    node.startY=old ? old.y*sy : height/2;
    if (!old || Math.hypot(node.x-node.startX,node.y-node.startY)>1) moved=true;
  }
  if (!moved) return;
  // Interpolate on one temporary drawing surface. Thousands of live edge
  // paths and accessible controls need no per-frame attribute mutations.
  const canvas=document.createElement('canvas');
  canvas.width=width; canvas.height=height;
  canvas.style.cssText='position:absolute;inset:0;width:100%;height:100%;pointer-events:none';
  canvas.setAttribute('aria-hidden','true');
  const ctx=canvas.getContext('2d');
  if (!ctx) return;
  graphSurface.append(canvas);
  $('#graph').style.opacity='0';
  const start=performance.now();
  state.proofAnimating=true;
  proofMotion={canvas,frame:0};
  function tick(now) {
    const t=Math.max(0,(now-start)/330);
    if (t>=1) {stopProofTransition();return;}
    const remaining=(1-t)**3;
    ctx.setTransform(1,0,0,1,0,0);
    ctx.clearRect(0,0,width,height);
    const {x,y,k}=state.pan;
    ctx.setTransform(k,0,0,k,x,y);
    for (const n of nodes) {
      n.px=n.x+(n.startX-n.x)*remaining;
      n.py=n.y+(n.startY-n.y)*remaining;
    }
    ctx.lineWidth=1;
    ctx.strokeStyle='#647f863d';
    ctx.beginPath();
    for (const {a,b} of edges) {ctx.moveTo(a.px,a.py);ctx.lineTo(b.px,b.py);}
    ctx.stroke();
    for (const n of nodes) {
      ctx.fillStyle=color(n);
      const r=n.radius;
      ctx.beginPath();
      if (n.root) {
        ctx.moveTo(n.px,n.py-r);ctx.lineTo(n.px+r,n.py);
        ctx.lineTo(n.px,n.py+r);ctx.lineTo(n.px-r,n.py);
      } else ctx.arc(n.px,n.py,r,0,2*Math.PI);
      ctx.fill();
    }
    proofMotion.frame=requestAnimationFrame(tick);
  }
  tick(start);
}

function draw(graph) {
  stopProofTransition();
  resetGraphInteraction();
  updateObjectControls();
  if (state.mode!=='proof') {
    previousProof=null;
    if (isMixedView()) return drawMixedNetwork();
    stopMixedAnimation();
    return drawFivePartNetwork(graph);
  }
  stopMixedAnimation();
  const svg=$('#graph');
  leaveFigureView(svg);
  svg.dataset.figure='proof-network';
  fitGraphSurface();
  svg.style.maxHeight='none';
  svg.style.minHeight='0';
  const w=graphSurface.clientWidth || 460, h=graphSurface.clientHeight || 480;
  proofSurfaceSize=w+'x'+h;
  const width=w*2, height=h*2;
  svg.setAttribute('viewBox','0 0 '+width+' '+height);
  const background=[...svg.children].find(el=>el.localName==='rect');
  background.setAttribute('width',width);
  background.setAttribute('height',height);
  background.setAttribute('fill','url(#dots)');
  $('#network-landscape')?.remove();
  layoutToken++;
  const edgeGroup=$('#edges'), nodeGroup=$('#nodes');
  edgeGroup.replaceChildren();nodeGroup.replaceChildren();
  movePlot();
  const {nodes}=graph;
  if (!nodes.length) {
    previousProof=null;
    nodeGroup.append(svgEl('text',{x:width/2,y:height/2,'text-anchor':'middle',fill:'#586f66',
      'font-family':'Segoe UI','font-size':22},'No Lean declarations are linked to this selection.'));
    return;
  }
  const edges=layout(graph,width,height);
  const labels=paintProofNodes(nodeGroup,graph,width,height);
  const route=()=>routeGraphEdges(nodes,edges,width,height,labels);
  route();
  const updateEdges=paintProofEdges(edgeGroup,edges);
  const current={nodes,edges,width,height,byId:new Map(nodes.map(n=>[n.id,n]))};
  bindGraphInteraction(nodes,edges,(parts,links)=>{
    for (const {node:n} of parts) n.element.setAttribute('transform','translate('+coord(n.x)+' '+coord(n.y)+')');
    for (const link of links) link.bend=0;
    updateEdges(links);
  },{bounds:[width,height], interrupt:stopProofTransition, settled:()=>{route();updateEdges(edges);}});
  animateProofLayout(current,previousProof);
  previousProof=current;
}

function paintProofNodes(parent,graph,width,height) {
  if (!$('#proof-symbol-style')) $('#graph defs').append(svgEl('style',{id:'proof-symbol-style'},
    '.proof-symbol:is(circle,path):is(.active,.reader-graph-target,:focus-visible,:hover){stroke:#23493f;stroke-width:2.2px}.proof-symbol:is(circle,path):focus-visible{outline:none}'));
  const degrees=new Map();
  for(const {source,target} of graph.edges){
    degrees.set(source,(degrees.get(source)||0)+1);
    degrees.set(target,(degrees.get(target)||0)+1);
  }
  const limit=Math.max(3,Math.min(32,Math.floor(width*height/120000)));
  const weight=n=>(n.root?100:0)+(degrees.get(n.id)||0);
  const labels = new Set([...graph.nodes].sort((a,b)=>weight(b)-weight(a)).slice(0,limit).map(n=>n.id));
  const occupied=[], captions=[], batch=document.createDocumentFragment();
  const measure=document.createElement('canvas').getContext('2d');
  measure.font='21px "Segoe UI",sans-serif';
  // Only the focused declaration is level zero. Many endpoints may be marked root.
  const origin=state.labels && state.graphBranch && graph.nodes.find(n=>n.id===state.graphBranch);
  if (origin) {
    labels.add(origin.id);
    measure.font='600 27px "Segoe UI",sans-serif';
    const txt=fitMixedLine(origin.number,measure,Math.min(625,width*.72));
    const w=measure.measureText(txt).width+28, h=48;
    const left=Math.min(width-w-8,Math.max(8,origin.x-w/2));
    const top=origin.y-h-16 < (left<205 ? 86 : 8) ? origin.y+16 : origin.y-h-16;
    occupied.push({left,right:left+w,top,bottom:top+h});
    const dx=left+w/2-origin.x, dy=top+h/2-origin.y;
    const tag=svgEl('g',{class:'root-caption',transform:'translate('+dx+' '+dy+')'});
    tag.append(rootCaptionBox({kind:'lean'},-w/2,-h/2,w,h),
      svgEl('text',{y:9,'text-anchor':'middle',style:'font:600 27px "Segoe UI",sans-serif;fill:#fffefa;stroke:none'},txt));
    origin.labelElement=tag;
    captions.push({node:origin,dx,dy,width:w,height:h});
    measure.font='21px "Segoe UI",sans-serif';
  }
  for(const n of graph.nodes) {
    const labelled=state.labels&&labels.has(n.id);
    const r=n.radius;
    const symbol=n.root ? svgEl('path',{d:'M0 '+(-r)+'L'+r+' 0L0 '+r+'L'+(-r)+' 0Z'})
                        : svgEl('circle',{r});
    symbol.setAttribute('fill',color(n));symbol.setAttribute('stroke','#fffefa');symbol.setAttribute('stroke-width',1);
    // Unlabelled declarations need only their actual SVG geometry. A label
    // adds a grouping element only to the dozen or so nodes that display one.
    const el=labelled?svgEl('g'):symbol;
    n.element=el;n.radius=r;
    el.setAttribute('class','node proof-symbol');
    el.setAttribute('data-id',n.id);el.setAttribute('tabindex',0);el.setAttribute('role','button');
    el.setAttribute('aria-label',n.title+' · '+n.module);
    el.setAttribute('transform','translate('+coord(n.x)+' '+coord(n.y)+')');
    if(labelled) {
      el.append(symbol);
      if(n===origin) {
        el.append(n.labelElement);
        continue;
      }
      const txt=fitMixedLine(n.number,measure,Math.min(445,width*.58));
      const labelWidth=measure.measureText(txt).width;
      const offsets=[[r+5,7,'start'],[-r-5,7,'end'],[r+5,-11,'start'],[-r-5,-11,'end'],[r+5,25,'start'],[-r-5,25,'end']];
      for(const [x,y,anchor] of offsets){
        const left=n.x+x-(anchor==='end'?labelWidth:0),top=n.y+y-18;
        const box={left,right:left+labelWidth,top,bottom:top+25};
        if (left<6 || box.right>width-6 || top<6 || box.bottom>height-6) continue;
        if (!graphBack.hidden && left<205 && top<85) continue;
        if (occupied.some(b=>box.left<b.right&&box.right>b.left&&box.top<b.bottom&&box.bottom>b.top)) continue;
        occupied.push(box);
        n.labelElement=svgEl('text',{x,y,'text-anchor':anchor,
          style:'font:21px "Segoe UI",sans-serif;stroke-width:6px;pointer-events:none'},txt);
        el.append(n.labelElement);
        captions.push({node:n,dx:left+labelWidth/2-n.x,dy:top+12-n.y,width:labelWidth,height:24});
        break;
      }
    }
    batch.append(el);
  }
  if (origin) batch.append(origin.element);
  parent.append(batch);
  return captions;
}

for (const type of ['click','keydown']) {
  $('#nodes').addEventListener(type,e=>{
    const el=e.target.closest('.proof-symbol');
    if(!el)return;
    if(type==='click'||e.key==='Enter'){
      inspect(el.dataset.id);highlight(el.dataset.id);
    }
  });
}
function highlight(id) {
  for(const el of $('#nodes').querySelectorAll('.node.active'))el.classList.remove('active');
  $('#nodes').querySelector('.node[data-id="'+CSS.escape(id)+'"]')?.classList.add('active');
}
function fitGraph() {
  state.pan={x:0,y:0,k:1};
  render();
}
for (const input of document.querySelectorAll('[data-layer]')) {
  input.onchange=()=>{state.supportLayers[input.dataset.layer]=input.checked;fitGraph();};
}
$('#clear-community').onclick=()=>{state.community=-1;fitGraph();};
$('#network-labels').onchange=e=>{state.labelDensity=e.target.value;render();};
$('#heading-detail').onchange=e=>{state.headingDetail=e.target.value;fitGraph();};
for (const button of document.querySelectorAll('[data-mode]')) {
  button.onclick=()=>{
    if (state.mode===button.dataset.mode) return;
    if (state.graphBranch) {
      state.mode=button.dataset.mode;
      fitGraph();
      return;
    }
    const active = topics.get(state.inspected);
    const id = active && isGraphTopic(active) ? active.id : state.selected;
    state.selected = id;
    state.scope = topics.get(id).scope;
    state.mode = button.dataset.mode;
    fitGraph();
  };
}
$('#depth').onchange=e=>{state.depth=e.target.value;fitGraph();};
$('#show-labels').onchange=render;
$('#reset').onclick=fitGraph;
const svg=$('#graph');
let drag=null;
function plotPoint(event) {
  const plot = svg.querySelector('#figure-plot') || svg;
  const transform = plot.getScreenCTM();
  return new DOMPoint(event.clientX,event.clientY).matrixTransform(transform.inverse());
}
function movePlot() {
  $('#viewport').setAttribute('transform', `translate(${state.pan.x},${state.pan.y}) scale(${state.pan.k})`);
}
svg.addEventListener('pointerdown', e => {
  if (e.target.closest('.node,.network-label,.semantic-edge,.mixed-node,.mixed-edge,#figure-frame')) return;
  drag = {point:plotPoint(e),pan:{...state.pan}};
  svg.setPointerCapture(e.pointerId);
});
svg.addEventListener('pointermove', e => {
  if (!drag) return;
  const point=plotPoint(e);
  state.pan.x=drag.pan.x+point.x-drag.point.x;
  state.pan.y=drag.pan.y+point.y-drag.point.y;
  movePlot();
});
svg.addEventListener('pointerup', () => {drag=null});
svg.addEventListener('pointercancel', () => {drag=null});
svg.addEventListener('wheel', e => {
  if (e.target.closest('#figure-frame')) return;
  e.preventDefault();
  const point=plotPoint(e),old=state.pan.k,k=Math.max(.25,Math.min(6,old*(e.deltaY>0?.9:1.1)));
  state.pan={x:point.x-(point.x-state.pan.x)*k/old,y:point.y-(point.y-state.pan.y)*k/old,k};
  movePlot();
},{passive:false});
$('#export').onclick=()=>exportCurrentGraph('svg');$('#export-png').onclick=()=>exportCurrentGraph('png');
$('#snapshot').textContent = 'Edition of ' + new Date(DATA.meta.built_at_utc).toLocaleDateString(undefined, {year:'numeric',month:'long',day:'numeric',timeZone:'UTC'}) + ' (UTC)';
$('#about').onclick = () => {
  $('#about-content').innerHTML = '<p>Read the challenge alongside the five parts of the solution. Select a topic to open its passage or switch on Lean declarations to see where they connect to the text.</p>' +
    '<p>Theorem-use arrows follow links between formal results in Lean. The heading hierarchy follows the order of the manuscript.</p>';
  const extra = document.createElement('p');
  extra.textContent = DATA.meta.declaration_graph
    ? 'The Lean files and dependency links correspond to this edition. A link can concern just one statement within a heading.'
    : 'This edition contains the manuscript and Lean sources. Compiler dependency links are unavailable.';
  $('#about-content').append(extra);
  $('#about-dialog').showModal();
};
$('#close-about').onclick = () => $('#about-dialog').close();
const initial=decodeURIComponent(location.hash.slice(1)).split('|');if(topics.has(initial[0])){state.selected=initial[0];state.scope=topics.get(initial[0]).scope;if(['topics','proof','challenge'].includes(initial[1]))state.mode=initial[1]}
if (!DATA.meta.declaration_graph) {
  document.querySelectorAll('[data-mode="proof"],[data-mode="challenge"],#show-lean-objects,#support-controls input').forEach(el=>{el.disabled=true;el.checked=false;});
  $('#snapshot').textContent += ' · Manuscript and source files only';
  $('#about-content').textContent = 'This edition contains the manuscript and all Lean source files. Compiler dependency links are unavailable.';
  $('#about').onclick = () => $('#about-dialog').showModal();
}
window.graphDemo={data:DATA,state,select,descendants,proofGraph,challengeGraph};
