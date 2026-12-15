/* Five part colours; depth-sized dots; dynamic typography and force layout. */
function partInk(part){return PRESENTATION.parts.find(p=>p.id===part)?.color||'#2d8084'}
function tintInk(hex,amount){const rgb=hex.match(/\w\w/g).map(s=>parseInt(s,16));return'#'+rgb.map(c=>Math.round(amount>=0?c+(255-c)*amount:c*(1+amount)).toString(16).padStart(2,'0')).join('')}
function fitFigurePlot(svg, scene) {
  let plot = svg.querySelector('#figure-plot');
  if (!plot) {
    plot = svgEl('svg', {id:'figure-plot', overflow:'hidden'});
    const viewport = svg.querySelector('#viewport');
    viewport.replaceWith(plot);
    plot.append(viewport);
  }
  const scale = scene.width / 2400;
  const bounds = scene.nodes.map(n => [n.x-n.radius, n.y-n.radius, n.x+n.radius, n.y+n.radius]);
  for (const l of scene.labels) bounds.push([l.x-l.w/2,l.y-l.h/2,l.x+l.w/2,l.y+l.h/2]);
  const left = Math.min(...bounds.map(b=>b[0])) - 32;
  const top = Math.min(...bounds.map(b=>b[1])) - 32;
  const right = Math.max(...bounds.map(b=>b[2])) + 32;
  const bottom = Math.max(...bounds.map(b=>b[3])) + 32;
  for (const [name,value] of Object.entries({x:65*scale, y:210*scale, width:2220*scale, height:1425*scale, viewBox:[left,top,right-left,bottom-top].join(' ')})) {
    plot.setAttribute(name,value);
  }
}
function leaveFigureView(svg) {
  removeFigureFrame(svg);
  const plot = svg.querySelector('#figure-plot');
  if (plot) plot.replaceWith(plot.querySelector('#viewport'));
  svg.removeAttribute('data-figure');
}
function networkMaterials(svg,scene){
  const defs=svg.querySelector('defs');defs.querySelectorAll('.network-material').forEach(n=>n.remove());
  const material=(tag,attrs)=>svgEl(tag,{...attrs,class:'network-material'});
  // Scoped to this SVG so the same relation emphasis survives standalone export.
  defs.append(svgEl('style',{class:'network-material'},'.has-support-focus .semantic-edge>path:first-child{stroke-opacity:.025}.has-support-focus .semantic-edge.support-neighbour>path:first-child{stroke-opacity:.85}.semantic-topic.support-neighbour{filter:drop-shadow(0 0 3px #2f6252)}'));
  const paper=material('radialGradient',{id:'network-paper',cx:'48%',cy:'42%',r:'76%'});
  for(const[o,c]of[['0%','#fffffb'],['62%','#faf9f3'],['100%','#eeece3']])paper.append(svgEl('stop',{offset:o,'stop-color':c}));defs.append(paper);
  const shadow=material('filter',{id:'network-dot-shadow',x:'-70%',y:'-70%',width:'240%',height:'250%'});
  shadow.append(svgEl('feDropShadow',{dx:0,dy:1.5,stdDeviation:1.8,'flood-color':'#354c45','flood-opacity':.15}));defs.append(shadow);
  for(const p of PRESENTATION.parts){
    const dot=material('radialGradient',{id:'network-dot-'+p.id,cx:'32%',cy:'26%',r:'76%'});
    for(const[o,c]of[['0%',tintInk(p.color,.17)],['60%',p.color],['100%',tintInk(p.color,-.08)]])dot.append(svgEl('stop',{offset:o,'stop-color':c}));defs.append(dot);
    const wash=material('radialGradient',{id:'network-wash-'+p.id});
    wash.append(svgEl('stop',{offset:'0%','stop-color':p.color,'stop-opacity':.09}),svgEl('stop',{offset:'65%','stop-color':p.color,'stop-opacity':.025}),svgEl('stop',{offset:'100%','stop-color':p.color,'stop-opacity':0}));defs.append(wash);
  }
  for(const a of PRESENTATION.parts)for(const b of PRESENTATION.parts){
    if(a.id===b.id)continue;
    const pa=scene.centres[a.id],pb=scene.centres[b.id];
    const gradient=material('linearGradient',{id:'network-edge-'+a.id+'-'+b.id,gradientUnits:'userSpaceOnUse',x1:pa[0],y1:pa[1],x2:pb[0],y2:pb[1]});
    gradient.append(svgEl('stop',{offset:'0%','stop-color':tintInk(a.color,.14)}),svgEl('stop',{offset:'100%','stop-color':tintInk(b.color,.14)}));defs.append(gradient);
  }
}
const headingLayouts = new Map();
function fitHeadingLayout(scene) {
  const key=[state.graphBranch || '',state.headingDetail,state.labels,state.labelDensity,
    state.labelDensity==='auto'?state.selected:'',...Object.values(state.supportLayers)].join('|');
  let entry=headingLayouts.get(key);
  if (entry) {
    scene.nodes.forEach((n,i)=>{n.x=entry.points[i*2];n.y=entry.points[i*2+1]});
    state.layoutReport={...entry.report};
    state.labelOverlapCount=entry.report.labelOverlaps;
    return entry.labels.map(l=>({...l,node:scene.map.get(l.topic)}));
  }
  const labels=labelsForNetwork(scene);
  relaxNetwork(scene,labels);
  if(headingLayouts.size>=12)headingLayouts.delete(headingLayouts.keys().next().value);
  headingLayouts.set(key,{
    points:Float64Array.from(scene.nodes.flatMap(n=>[n.x,n.y])),
    report:{...state.layoutReport},labels:labels.map(({node,...rest})=>({...rest,topic:node.id}))
  });
  return labels;
}
function drawFivePartNetwork(input){
  const graph=narrowGraph(supportGraph(input));state.graph=graph;
  const all=state.labelDensity==='all',width=all?5400:2400,height=all?3600:1600,scale=all?2.2:1;
  const nodes=graph.nodes.map(n=>{const p=PRESENTATION.nodes[n.id];return{...n,part:p.part,depth:p.depth,radius:p.radius,x:width/2+(p.position[0]-1200)*scale,y:height/2+(p.position[1]-790)*scale}});
  const scene={...graph,nodes,map:new Map(nodes.map(n=>[n.id,n])),width,height};
  const labels=fitHeadingLayout(scene);scene.labels=labels;
  scene.centres=Object.fromEntries(PRESENTATION.parts.map(p=>{const group=nodes.filter(n=>n.part===p.id);return[p.id,group.length?[group.reduce((s,n)=>s+n.x,0)/group.length,group.reduce((s,n)=>s+n.y,0)/group.length]:[width/2,height/2]]}));
  state.semanticScene=scene;state.fivePartScene=scene;
  const svg=$('#graph'),edges=$('#edges'),layer=$('#nodes');edges.replaceChildren();layer.replaceChildren();
  edges.classList.remove('has-support-focus');
  const figureWidth=width*2940/2400,figureHeight=height*1780/1600;
  svg.setAttribute('viewBox',`0 0 ${figureWidth} ${figureHeight}`);svg.setAttribute('shape-rendering','geometricPrecision');svg.style.maxHeight='none';svg.style.minHeight='0';
  svg.setAttribute('data-figure','heading-network');
  fitFigurePlot(svg,scene);
  networkMaterials(svg,scene);
  const bg=[...svg.children].find(n=>n.tagName==='rect');bg.setAttribute('width',figureWidth);bg.setAttribute('height',figureHeight);bg.setAttribute('fill','url(#network-paper)');
  $('#viewport').querySelector('#network-landscape')?.remove();
  const landscape=svgEl('g',{id:'network-landscape','aria-hidden':'true',style:'pointer-events:none'});$('#viewport').insertBefore(landscape,edges);
  for(const p of PRESENTATION.parts){
    const group=nodes.filter(n=>n.part===p.id),c=scene.centres[p.id];
    if(!group.length)continue;
    const rx=Math.max(155,Math.sqrt(group.reduce((s,n)=>s+(n.x-c[0])**2,0)/group.length)*2.8),ry=Math.max(155,Math.sqrt(group.reduce((s,n)=>s+(n.y-c[1])**2,0)/group.length)*2.8);
    landscape.append(svgEl('ellipse',{cx:c[0],cy:c[1],rx,ry,fill:'url(#network-wash-'+p.id+')',opacity:graph.subset?.55:1}));
  }
  $('#viewport').setAttribute('transform',`translate(${state.pan.x},${state.pan.y}) scale(${state.pan.k})`);
  let initialRouteCost=0,routeCost=0;
  const ordered=[...graph.edges].sort((a,b)=>(a.kind==='proof-use'?1:0)-(b.kind==='proof-use'?1:0)||a.route_count-b.route_count);
  const springs=[];
  for(const e of ordered){
    const a=scene.map.get(e.source),b=scene.map.get(e.target),proof=e.kind==='proof-use',shared=e.kind.startsWith('shared');
    const active=!graph.subset||(a.challengeUse&&b.challengeUse),count=Math.log1p(e.route_count);
    const overviewOpacity=proof?.19+count*.025:shared?.11:e.kind==='hierarchy'?.13:.12;
    const overviewWidth=proof?.60+count*.80:shared?.48+count*.32:e.kind==='hierarchy'?.55:.65;
    const base=state.graphBranch ? Math.max(.72,overviewOpacity) : overviewOpacity;
    const strokeWidth=state.graphBranch ? 1.15+Math.min(count,3)*.23 : overviewWidth;
    const group=svgEl('g',{class:'semantic-edge','data-source':e.source,'data-target':e.target,'data-edge':e.index,'data-kind':e.kind,'data-routes':e.route_count,'data-base-opacity':base,opacity:active?1:.07});
    const arc=networkArc(a,b,scene,e.kind);initialRouteCost+=arc.initialCost;routeCost+=arc.cost;
    const stroke=a.part===b.part?tintInk(partInk(a.part),.10):`url(#network-edge-${a.part}-${b.part})`;
    group.append(svgEl('path',{d:arc.d,fill:'none',stroke,'stroke-width':strokeWidth,'stroke-opacity':base,'stroke-linecap':'round','stroke-linejoin':'round',...(state.graphBranch?{'vector-effect':'non-scaling-stroke'}:{}),...(shared?{'stroke-dasharray':'3 5'}:e.kind==='hierarchy'?{'stroke-dasharray':'.7 4'}:{})}));
    group.append(svgEl('path',{d:arc.d,fill:'none',stroke:'transparent','stroke-width':9,style:'pointer-events:stroke;cursor:pointer'}));
    springs.push({a,b,paths:group.children,bend:arc.bend/Math.max(1,Math.hypot(a.x-b.x,a.y-b.y))});
    group.append(svgEl('title',{},RELATION_LABELS[e.kind]+': '+networkCaption(a)+' → '+networkCaption(b)));group.onclick=()=>inspectRelation(e);edges.append(group);
  }
  state.layoutReport.routingInitialCost=initialRouteCost;state.layoutReport.routingFinalCost=routeCost;
  for(const n of [...nodes].sort((a,b)=>b.depth-a.depth||a.id.localeCompare(b.id))){
    const active=!graph.subset||n.challengeUse;
    const g=svgEl('g',{class:'node topic-network-node semantic-topic'+(n.depth===1?' part-anchor':''),'data-id':n.id,'data-part':n.part,'data-depth':n.depth,'data-color':partInk(n.part),tabindex:0,role:'button','aria-label':networkCaption(n),opacity:active?1:.14});
    n.element=g;
    g.append(svgEl('circle',{cx:n.x,cy:n.y,r:n.radius,fill:'url(#network-dot-'+n.part+')',stroke:'#fffefa','stroke-width':n.depth===1?1.3:n.depth===2?.8:.4,...(n.depth===1?{filter:'url(#network-dot-shadow)'}:{})}));
    const activate=()=>{if(!state.graphBranch && state.labelDensity==='auto')select(n.id,'topics');else{inspect(n.id);highlight(n.id);highlightSupport(n.id)}};
    g.onclick=activate;g.ondblclick=()=>select(n.id,'topics');g.onmouseenter=()=>highlightSupport(n.id);g.onmouseleave=()=>highlightSupport(null);g.onkeydown=e=>{if(e.key==='Enter')activate()};layer.append(g);
  }
  for(const label of labels){
    const n=label.node,x=label.x,y=label.y-label.h/2;
    const g=svgEl('g',{class:'network-label'+(n.depth===1?' part-label':''),'data-topic':n.id,'data-part':n.part,'data-lines':label.lines.length,style:'cursor:pointer'});
    n.labelElement=g;n.labelOrigin=[n.x,n.y];
    const ink=partInk(n.part);
    g.append(svgEl('rect',{
      x:x-label.w/2, y, width:label.w, height:label.h, rx:label.font*.30,
      fill:'#fffdf7', 'fill-opacity':.66, stroke:ink, 'stroke-opacity':.44, 'stroke-width':1.1
    }));
    const text=svgEl('text',{x,y:y+label.font*.96+label.insetY,'text-anchor':'middle',fill:tintInk(ink,-.58),style:'font:500 '+label.font+'px "Segoe UI",Arial,sans-serif'});
    for(let i=0;i<label.lines.length;i++)text.append(svgEl('tspan',{x,dy:i?label.font*1.24:0},label.lines[i]));
    g.append(text);g.onclick=()=>{if(!state.graphBranch && state.labelDensity==='auto')select(n.id,'topics');else{inspect(n.id);highlightSupport(n.id)}};g.ondblclick=()=>select(n.id,'topics');layer.append(g);
  }
  drawFigureFrame(svg,scene,{});
  bindGraphInteraction(nodes,springs,(parts,links)=>{
    for(const {node:n} of parts){
      const circle=n.element.firstElementChild;
      circle.setAttribute('cx',coord(n.x));circle.setAttribute('cy',coord(n.y));
      if(n.labelElement)n.labelElement.setAttribute('transform','translate('+coord(n.x-n.labelOrigin[0])+' '+coord(n.y-n.labelOrigin[1])+')');
    }
    for(const {a,b,bend,paths} of links){
      const d=curvePath(a.x,a.y,b.x,b.y,bend);
      paths[0].setAttribute('d',d);paths[1].setAttribute('d',d);
    }
  },{bounds:[width,height]});
  $('#graph-title').textContent=graph.subset?'Challenge support within the five-part solution':'The five-part solution';
  $('#graph-count').textContent=nodes.length+' topics';
  $('#graph-hint').textContent='Drag to pull · double-click to expand · scroll to zoom';
  $('#layout-note').textContent=graph.subset?'Highlighted topics connect to the selected challenge passage.':'';
  $('#support-controls').style.display='';
  $('#legend').innerHTML=PRESENTATION.parts.map(p=>`<span class="legend-item"><i class="legend-dot" style="background:${p.color}"></i>Part ${p.id}</span>`).join('');
}
