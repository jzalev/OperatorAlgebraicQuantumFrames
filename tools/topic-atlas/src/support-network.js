/* Reader-facing network of compiled support between stable source headings.
 * Community membership and positions are computed in semantic_graph.py.
 * No document-part coordinates or prose-reference proof arrows are used here.
 */
const COMMUNITY_COLORS=['#387f7b','#8670aa','#b17750','#628d59','#467fac','#b29a45','#b04f78','#6b9b97','#7b83ac','#8a8b58','#a17b9c'];
const RELATION_LABELS={
  'proof-use':'Theorem use', 'shared-support':'Shared formal result',
  'shared-use':'Shared support with multiple mappings', 'definition-use':'Definition support', 'hierarchy':'Document hierarchy'
};
function canonicalTopic(id){let n=topics.get(id);while(n&&['theorem','definition'].includes(n.kind)&&topics.has(n.parent))n=topics.get(n.parent);return n?.id||id}
function supportColor(id){const c=SEMANTIC.membership[id];return c>=0?COMMUNITY_COLORS[c%COMMUNITY_COLORS.length]:'#9b9d92'}
function relationEnabled(kind){return kind==='proof-use'?state.supportLayers.proof:kind==='definition-use'?state.supportLayers.definitions:kind==='hierarchy'?state.supportLayers.hierarchy:state.supportLayers.shared}
function challengeSelection(){
  const selected=topics.get(state.selected);const scope=new Set(descendants(state.selected).map(n=>n.id));
  let routes=SEMANTIC.challenge.routes;
  if(selected.scope==='challenge')routes=routes.filter(e=>scope.has(e.source));
  else if(selected.kind!=='root')routes=routes.filter(e=>scope.has(e.target)||scope.has(canonicalTopic(e.target)));
  const direct=new Set(routes.map(e=>canonicalTopic(e.target))),used=new Set(direct),pending=[...direct];
  while(pending.length){const id=pending.pop();for(const e of SEMANTIC.edges){if(e.kind==='proof-use'&&e.source===id&&!used.has(e.target)){used.add(e.target);pending.push(e.target)}}}
  const expanded=new Set();
  for(const n of DATA.nodes.filter(n=>n.scope==='solution'&&n.kind!=='root'))if(used.has(canonicalTopic(n.id)))expanded.add(n.id);
  for(const id of [...expanded])for(const a of ancestors(id))if(a.scope==='solution'&&a.kind!=='root')expanded.add(a.id);
  return{routes,direct,used,expanded};
}
function supportGraph(input){
  const selected=topics.get(state.selected),challenge=selected.scope==='challenge'||state.mode==='challenge';
  const visible=new Set(DATA.nodes.filter(n=>n.scope==='solution'&&n.kind!=='root'&&isGraphTopic(n)).map(n=>n.id));
  const subset=challenge?challengeSelection():null;
  const nodes=[...visible].map(id=>({...topics.get(id),graphKind:'topic',community:SEMANTIC.membership[id],challengeUse:subset?.expanded.has(id)||false,canonical:canonicalTopic(id)}));
  const edges=SEMANTIC.edges.map((e,index)=>({...e,index})).filter(e=>visible.has(e.source)&&visible.has(e.target)&&relationEnabled(e.kind));
  return projectHeadingGraph({nodes,edges,title:challenge?'Challenge support within the solution':'Formal support across the solution',subset,
    note:challenge?'Highlighted topics connect to this challenge passage.':'Arrows connect topics through the Lean results they use.'});
}
function convexHull(points){
  const p=[...points].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);if(p.length<3)return p;
  const cross=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]);
  const low=[],high=[];for(const x of p){while(low.length>1&&cross(low.at(-2),low.at(-1),x)<=0)low.pop();low.push(x)}
  for(const x of p.reverse()){while(high.length>1&&cross(high.at(-2),high.at(-1),x)<=0)high.pop();high.push(x)}low.pop();high.pop();return low.concat(high);
}
function chooseLabels(scene){
  if(state.labelDensity==='all')return scene.nodes;
  const wanted=new Set();
  for(const c of SEMANTIC.communities){const candidates=c.representatives.filter(id=>scene.map.has(id)&&(!scene.subset||scene.map.get(id).challengeUse));for(const id of candidates.slice(0,c.core_members.length>20?2:1))wanted.add(id)}
  if(scene.map.has(state.selected))wanted.add(state.selected);
  return scene.nodes.filter(n=>wanted.has(n.id));
}
function placeSupportLabels(labels,scene){
  const all=state.labelDensity==='all',font=all?12:16,maxWidth=all?206:270;
  const occupied=[],results=[];
  const bounds={left:45,top:125,right:scene.width-(all?650:520),bottom:scene.height-80};
  const order=[...labels].sort((a,b)=>(b.degree||0)-(a.degree||0)||a.id.localeCompare(b.id));
  for(const n of order){
    const lines=wrapHeading(displayNumber(n)+'  '+headingText(n.title),maxWidth-16,font);
    const w=Math.min(maxWidth,Math.max(...lines.map(x=>x.length))*font*.53+18),h=lines.length*font*1.32+13;
    let best=null,bestCost=Infinity;
    const consider=(x,y)=>{
      if(x<bounds.left||x+w>bounds.right||y<bounds.top||y+h>bounds.bottom)return;
      let overlap=0;for(const b of occupied)overlap+=Math.max(0,Math.min(x+w+5,b.x+b.w+5)-Math.max(x,b.x))*Math.max(0,Math.min(y+h+4,b.y+b.h+4)-Math.max(y,b.y));
      let hidden=0;for(const point of scene.nodes)if(point.id!==n.id&&point.x>x&&point.x<x+w&&point.y>y&&point.y<y+h)hidden++;
      const cost=(overlap>0?1e12+overlap*1e6:0)+hidden*40000+(x+w/2-n.x)**2+(y+h/2-n.y)**2;
      if(cost<bestCost){best={x,y,w,h,lines,font,node:n,overlap};bestCost=cost}
    };
      for(const d of [16,40,75,125,200,300])for(const a of [0,Math.PI,-Math.PI/2,Math.PI/2,.7,-.7,2.4,-2.4])consider(n.x+Math.cos(a)*d-(Math.cos(a)<0?w:0),n.y+Math.sin(a)*d-h/2);
    if(!best||best.overlap>0){for(let y=bounds.top;y+h<=bounds.bottom;y+=all?20:30)for(let x=bounds.left;x+w<=bounds.right;x+=all?35:45)consider(x,y)}
    if(!best)best={x:Math.max(bounds.left,Math.min(bounds.right-w,n.x)),y:Math.max(bounds.top,Math.min(bounds.bottom-h,n.y)),w,h,lines,font,node:n,overlap:1};
    occupied.push(best);results.push(best);
  }
  return results;
}
function drawTopicNetwork(input){
  const graph=supportGraph(input);state.graph=graph;
  const all=state.labelDensity==='all',width=all?3600:2400,height=all?2500:1600,scale=all?1.5:1;
  const nodes=graph.nodes.map(n=>{const p=SEMANTIC.positions[n.id];return{...n,x:p[0]*scale,y:p[1]*scale,degree:0}}),map=new Map(nodes.map(n=>[n.id,n]));
  for(const e of graph.edges)if(e.kind==='proof-use'){map.get(e.source).degree++;map.get(e.target).degree++}
  const scene={...graph,nodes,map,width,height};state.semanticScene=scene;
  $('#graph-title').textContent=graph.title;$('#graph-count').textContent=`${nodes.length} source topics · ${graph.edges.filter(e=>e.kind==='proof-use').length} theorem-use arrows`;
  $('#support-controls').style.display='';
  $('#graph-hint').textContent='Select a connection to read the linked topic';
  $('#layout-note').textContent='Colours group related topics.';
  const svg=$('#graph'),edgeLayer=$('#edges'),nodeLayer=$('#nodes');edgeLayer.replaceChildren();nodeLayer.replaceChildren();
  svg.setAttribute('viewBox',`0 0 ${width} ${height}`);svg.style.maxHeight='none';svg.style.minHeight='420px';
  const bg=[...svg.children].find(e=>e.tagName==='rect');if(bg){bg.setAttribute('width',width);bg.setAttribute('height',height);bg.setAttribute('fill','#faf9f5')}
  const defs=svg.querySelector('defs');if(!defs.querySelector('#proof-arrow')){const marker=svgEl('marker',{id:'proof-arrow',viewBox:'0 0 10 10',refX:9,refY:5,markerWidth:4,markerHeight:4,orient:'auto'});marker.append(svgEl('path',{d:'M0 0L10 5L0 10Z',fill:'#748b83'}));defs.append(marker)}
  $('#viewport').setAttribute('transform',`translate(${state.pan.x},${state.pan.y}) scale(${state.pan.k})`);
  for(const community of SEMANTIC.communities){
    const p=community.core_members.filter(id=>map.has(id)).map(id=>[map.get(id).x,map.get(id).y]);if(p.length<3)continue;
    const hull=convexHull(p),cx=p.reduce((s,v)=>s+v[0],0)/p.length,cy=p.reduce((s,v)=>s+v[1],0)/p.length;
    const outline=hull.map(v=>[cx+(v[0]-cx)*1.08,cy+(v[1]-cy)*1.08].join(',')).join(' ');
    edgeLayer.append(svgEl('polygon',{points:outline,fill:COMMUNITY_COLORS[community.id%COMMUNITY_COLORS.length],'fill-opacity':.025}));
  }
  for(const e of graph.edges){
    const a=map.get(e.source),b=map.get(e.target),proof=e.kind==='proof-use',shared=e.kind.startsWith('shared');
    const inSubset=!graph.subset||(a.challengeUse&&b.challengeUse),inCommunity=state.community<0||a.community===state.community||b.community===state.community;
    const opacity=(proof?.24:shared?.17:e.kind==='hierarchy'?.10:.14)*(inSubset?1:.08)*(inCommunity?1:.08);
    const group=svgEl('g',{class:'semantic-edge','data-source':e.source,'data-target':e.target,'data-edge':e.index,'data-kind':e.kind,'data-base-opacity':opacity,opacity:(inSubset?1:.08)*(inCommunity?1:.08)});
    const attrs={x1:a.x,y1:a.y,x2:b.x,y2:b.y,stroke:proof?'#72938b':shared?'#b28c59':e.kind==='hierarchy'?'#aeb6ab':'#8b87a1','stroke-opacity':opacity,'stroke-width':proof?1:.8,...(!proof?{'stroke-dasharray':shared?'4 4':e.kind==='hierarchy'?'1 5':'2 3'}:{'marker-end':'url(#proof-arrow)'})};
    group.append(svgEl('line',attrs));group.append(svgEl('line',{x1:a.x,y1:a.y,x2:b.x,y2:b.y,stroke:'transparent','stroke-width':9,style:'pointer-events:stroke;cursor:pointer'}));
    group.append(svgEl('title',{},RELATION_LABELS[e.kind]+': '+displayNumber(a)+' → '+displayNumber(b)));
    group.onclick=()=>inspectRelation(e);edgeLayer.append(group);
  }
  for(const n of nodes){
    const hasRoot=!!SEMANTIC.topic_roots[n.canonical]?.length,open=!hasRoot;
    const alias=['theorem','definition'].includes(n.kind),r=alias?3:hasRoot?4.5:4;
    const alpha=(!graph.subset||n.challengeUse?1:.1)*(state.community<0||n.community===state.community?1:.1);
    const g=svgEl('g',{class:'node topic-network-node semantic-topic','data-id':n.id,tabindex:0,role:'button','aria-label':displayNumber(n)+': '+headingText(n.title),opacity:alpha});
    if(alias)g.append(svgEl('rect',{x:n.x-r,y:n.y-r,width:r*2,height:r*2,fill:supportColor(n.id),'fill-opacity':.85}));
    else g.append(svgEl('circle',{cx:n.x,cy:n.y,r,fill:open?'#faf9f5':supportColor(n.id),stroke:supportColor(n.id),'stroke-width':open?1.6:.7}));
    g.append(svgEl('title',{},displayNumber(n)+' · '+networkTitle(n)));
    g.onclick=()=>{inspect(n.id);highlight(n.id);highlightSupport(n.id)};g.ondblclick=()=>select(n.id,'topics');g.onmouseenter=()=>highlightSupport(n.id);g.onmouseleave=()=>highlightSupport(null);g.onkeydown=e=>{if(e.key==='Enter')inspect(n.id)};nodeLayer.append(g);
  }
  const labels=state.labels?placeSupportLabels(chooseLabels(scene),scene):[];state.labelOverlapCount=labels.filter(b=>b.overlap>0).length;
  for(const b of labels){
    const n=b.node,alpha=(!graph.subset||n.challengeUse?1:.13)*(state.community<0||n.community===state.community?1:.13);
    const nearestX=Math.max(b.x,Math.min(n.x,b.x+b.w)),nearestY=Math.max(b.y,Math.min(n.y,b.y+b.h));
    nodeLayer.append(svgEl('line',{x1:n.x,y1:n.y,x2:nearestX,y2:nearestY,stroke:supportColor(n.id),'stroke-opacity':.5*alpha,'stroke-width':.9}));
    const g=svgEl('g',{class:'network-label','data-topic':n.id,opacity:alpha,style:'cursor:pointer'});
    g.append(svgEl('rect',{x:b.x,y:b.y,width:b.w,height:b.h,rx:3,fill:'#faf9f5','fill-opacity':.97,stroke:supportColor(n.id),'stroke-width':1}));
    headingSvgText(g,b.lines,b.x+8,b.y+b.font+3,b.font,'#2f4640',500);g.onclick=()=>{inspect(n.id);highlightSupport(n.id)};g.ondblclick=()=>select(n.id,'topics');nodeLayer.append(g);
  }
  drawSupportLegend(nodeLayer,scene);
}
function drawSupportLegend(layer,scene){
  const all=state.labelDensity==='all',x=scene.width-(all?600:455),font=all?17:16;
  headingSvgText(layer,['Reading the graph'],x,190,29,'#30443e',400,'Georgia,serif');
  headingSvgText(layer,['→  Theorem use','– –  Shared formal support','···  Document hierarchy','●  Topic linked to Lean','○  Topic without a direct Lean link'],x,235,font,'#30443e');
  headingSvgText(layer,['COMPUTED TOPIC COMMUNITIES'],x,365,14,'#758074',650);
  let y=407;
  for(const c of SEMANTIC.communities){
    const group=svgEl('g',{class:'community-key','data-community':c.id,role:'button',tabindex:0,style:'cursor:pointer',opacity:state.community<0||state.community===c.id?1:.3});
    group.append(svgEl('circle',{cx:x+5,cy:y-6,r:5.5,fill:COMMUNITY_COLORS[c.id%COMMUNITY_COLORS.length]}));
    const lines=wrapHeading(c.title,all?495:385,font);
    headingSvgText(group,lines,x+24,y,font,'#30443e');
    y+=lines.length*font*1.3+13;headingSvgText(group,[`${c.all_members.length} source topics`],x+24,y,12,'#7f897c');y+=27;
    group.onclick=()=>{state.community=state.community===c.id?-1:c.id;render()};group.onkeydown=e=>{if(e.key==='Enter')group.onclick()};layer.append(group);
  }
  const base=Math.max(y+22,scene.height-260);
  headingSvgText(layer,[`${scene.nodes.length} source topics`,`${scene.edges.filter(e=>e.kind==='proof-use').length} theorem-use arrows`,`${SEMANTIC.meta.community_count} computed communities`],x,base,17,'#30443e',600);
  const note=scene.subset?'Highlighted: captured challenge support. Faded: outside these routes; necessity not assessed.':'Colour communities are computed from theorem use and shared support, rather than document parts. Topic names are provisional descriptions.';
  headingSvgText(layer,wrapHeading(note,all?500:385,14),x,base+100,14,'#7a8579');
}
let hoveredSupportScene, supportIndex, lastSupport;
function highlightSupport(id) {
  const scene=state.fivePartScene;
  if(!scene)return;
  if(hoveredSupportScene!==scene) {
    hoveredSupportScene=scene;
    supportIndex=new Map();
    for(const g of $('#edges').querySelectorAll('.semantic-edge')) {
      for(const key of [g.dataset.source,g.dataset.target]) {
        if(!supportIndex.has(key))supportIndex.set(key,[]);
        supportIndex.get(key).push(g);
      }
    }
    scene.symbols=new Map([...$('#nodes').querySelectorAll('.semantic-topic')].map(g=>[g.dataset.id,g]));
    lastSupport=null;
  }
  if(id===lastSupport?.id || (!id && !lastSupport))return;
  const layer=$('#edges');
  if(lastSupport) {
    for(const g of lastSupport.edges)g.classList.remove('support-neighbour');
    for(const dot of lastSupport.dots)dot.classList.remove('support-neighbour');
  }
  layer.classList.toggle('has-support-focus',Boolean(id));
  lastSupport=null;
  if(!id)return;
  const canonical=canonicalTopic(id), edges=supportIndex.get(canonical)||[], neighbours=new Set([id,canonical]);
  for(const g of edges) {
    g.classList.add('support-neighbour');
    if(g.dataset.kind!=='hierarchy'){neighbours.add(g.dataset.source);neighbours.add(g.dataset.target);}
  }
  const dots=[...neighbours].map(key=>scene.symbols.get(key)).filter(Boolean);
  for(const dot of dots)dot.classList.add('support-neighbour');
  lastSupport={id,edges,dots};
}
function inspectRelation(edge) {
  const id = state.inspected === edge.target ? edge.source : edge.target;
  inspect(id);
  highlight(id);
}
function inspect(id, follow = true) {
  if (follow) readerNavigation.before();
  state.inspected = id;
  if (follow) followReaderObject(id);
}
