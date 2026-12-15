/* Measured automatic labels, coupled collision forces and obstacle-aware arcs.
 * Layout constraints are graphical; they add no mathematical graph edges.
 */
function networkTitle(n){return n.kind==='part'?PRESENTATION.parts.find(p=>p.root===n.id).display_title:headingText(n.title)}
function networkCaption(n){return(n.kind==='part'?'Part '+n.part:n.number)+' · '+networkTitle(n)}
function balancedNetworkLines(text,ctx,singleWidth,wrapWidth,minFirst=2){
  if(ctx.measureText(text).width<=singleWidth)return[text];
  const words=text.split(/\s+/);let best=null,cost=Infinity;
  for(let a=minFirst;a<words.length-1;a++)for(let b=a+1;b<words.length;b++){
    const lines=[words.slice(0,a).join(' '),words.slice(a,b).join(' '),words.slice(b).join(' ')];
    const widths=lines.map(s=>ctx.measureText(s).width),mean=widths.reduce((a,b)=>a+b)/3;
    const score=widths.reduce((s,w)=>s+(w-mean)**2+Math.max(0,w-wrapWidth)**2*8,0)+(b===words.length-1?mean*mean:0);
    if(score<cost){best=lines;cost=score}
  }
  return best||[text];
}
function networkLabelNodes(scene){
  if(!state.labels)return[];
  if(state.graphBranch && state.labelDensity!=='all'){
    const focus=scene.map.get(state.graphBranch);
    return [focus,...scene.nodes.filter(n=>n!==focus)].filter(Boolean).slice(0,22);
  }
  if(state.labelDensity==='all')return scene.nodes;
  if(state.labelDensity!=='auto'||!scene.map.has(state.selected))return scene.nodes.filter(n=>n.depth===1);
  const selected=scene.map.get(state.selected),children=scene.nodes.filter(n=>n.parent===selected.id);
  return[selected,...children].slice(0,22);
}
function overlapsRect(a,b,pad=0){return Math.min(a.x+a.w/2,b.x+b.w/2)+pad>Math.max(a.x-a.w/2,b.x-b.w/2)&&Math.min(a.y+a.h/2,b.y+b.h/2)+pad>Math.max(a.y-a.h/2,b.y-b.h/2)}
function labelsForNetwork(scene){
  const ctx=document.createElement('canvas').getContext('2d'),labels=[];
  const all=state.labelDensity==='all';
  for(const n of networkLabelNodes(scene).sort((a,b)=>a.depth-b.depth||a.id.localeCompare(b.id))){
    const font=n.depth===1?25:all?15.5:n.depth===2?21:18.5;
    ctx.font='500 '+font+'px "Segoe UI",Arial,sans-serif';
    const lines=balancedNetworkLines(networkCaption(n),ctx,n.depth===1?660:all?310:400,n.depth===1?335:all?240:300,n.kind==='part'?4:2);
    const lineWidths=lines.map(s=>ctx.measureText(s).width);
    const insetX=all?6:12,insetY=all?3:6;
    const w=Math.max(...lineWidths)+2*insetX,h=font*1.24*lines.length+2*insetY;
    let best=null,bestCost=Infinity;
    for(const gap of [8,18,32,50,75,110])for(let k=0;k<24;k++){
      const angle=k*Math.PI/12,c=Math.cos(angle),s=Math.sin(angle);
      const border=Math.min(w/2/Math.max(.001,Math.abs(c)),h/2/Math.max(.001,Math.abs(s)));
      const distance=border+n.radius+gap;
      const candidate={x:n.x+c*distance,y:n.y+s*distance,w,h,font,lines,lineWidths,insetY,node:n};
      if(candidate.x-w/2<50||candidate.x+w/2>scene.width-50||candidate.y-h/2<50||candidate.y+h/2>scene.height-50)continue;
      const bands=labelInkBands(candidate);
      let hits=0;for(const p of scene.nodes)if(p.id!==n.id)for(const band of bands)if(Math.abs(p.x-band.x)<band.w/2+p.radius&&Math.abs(p.y-band.y)<band.h/2+p.radius)hits+=p.depth===1?9000:p.depth===2?3000:900;
      const intersections=labels.filter(l=>overlapsRect(l,candidate,14)).length;
      const cost=intersections*1e7+hits+distance*distance;
      if(cost<bestCost){best=candidate;bestCost=cost}
    }
    if(!best)best={x:n.x+80,y:n.y,w,h,font,lines,lineWidths,insetY,node:n};
    best.ox=best.x-n.x;best.oy=best.y-n.y;best.vx=0;best.vy=0;labels.push(best);
  }
  return labels;
}
function labelInkBands(label){return label.lines.map((line,i)=>({x:label.x,y:label.y-label.h/2+label.insetY+label.font*.52+i*label.font*1.24,w:label.lineWidths[i],h:label.font*.82}))}
function relaxNetwork(scene,labels){
  const nodes=scene.nodes;
  const labelGap=labels.length>30?24:10;
  for(const n of nodes){n.x0=n.x;n.y0=n.y;n.vx=0;n.vy=0}
  const links=scene.edges.map(e=>{const a=scene.map.get(e.source),b=scene.map.get(e.target);return{a,b,rest:Math.hypot(a.x-b.x,a.y-b.y),weight:e.kind==='hierarchy'?.0025:.0012}});
  // The input is already a converged, offline force layout. The browser's
  // short relaxation accounts for measured labels and the visible detail.
  const iterations=labels.length>30?100:48;
  for(let iteration=0;iteration<iterations;iteration++){
    for(const n of nodes){n.fx=(n.x0-n.x)*.035;n.fy=(n.y0-n.y)*.035}
    for(const l of labels){l.fx=(l.node.x+l.ox-l.x)*.08;l.fy=(l.node.y+l.oy-l.y)*.08}
    for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++){
      const a=nodes[i],b=nodes[j],dx=a.x-b.x,dy=a.y-b.y,d=Math.max(.01,Math.sqrt(dx*dx+dy*dy));
      const collision=a.radius+b.radius+6-d;
      const f=18/(d*d)+Math.max(0,collision)*.65;
      a.fx+=dx/d*f;a.fy+=dy/d*f;b.fx-=dx/d*f;b.fy-=dy/d*f;
    }
    for(const e of links){const dx=e.b.x-e.a.x,dy=e.b.y-e.a.y,d=Math.max(.01,Math.sqrt(dx*dx+dy*dy)),f=(d-e.rest)*e.weight;e.a.fx+=dx/d*f;e.a.fy+=dy/d*f;e.b.fx-=dx/d*f;e.b.fy-=dy/d*f}
    for(const l of labels)for(const band of labelInkBands(l))for(const n of nodes){
      const dx=n.x-band.x,dy=n.y-band.y,px=band.w/2+n.radius+1-Math.abs(dx),py=band.h/2+n.radius+1-Math.abs(dy);
      const strength=n.depth<=2?.20:.08;
      if(px>0&&py>0){if(px<py)l.fx-=(dx>=0?1:-1)*px*strength;else l.fy-=(dy>=0?1:-1)*py*strength}
    }
    for(let i=0;i<labels.length;i++)for(let j=0;j<i;j++){
      const a=labels[i],b=labels[j],dx=a.x-b.x,dy=a.y-b.y,px=(a.w+b.w)/2+labelGap-Math.abs(dx),py=(a.h+b.h)/2+labelGap-Math.abs(dy);
      if(px>0&&py>0){if(px<py){const f=(dx>=0?1:-1)*px*.26;a.fx+=f;b.fx-=f}else{const f=(dy>=0?1:-1)*py*.26;a.fy+=f;b.fy-=f}}
    }
    const step=.8*(1-.82*iteration/iterations);
    for(const n of nodes){n.vx=n.vx*.6+n.fx*step;n.vy=n.vy*.6+n.fy*step;n.x=Math.max(45,Math.min(scene.width-45,n.x+n.vx));n.y=Math.max(45,Math.min(scene.height-45,n.y+n.vy))}
    for(const l of labels){l.vx=l.vx*.6+l.fx*step;l.vy=l.vy*.6+l.fy*step;l.x=Math.max(48+l.w/2,Math.min(scene.width-48-l.w/2,l.x+l.vx));l.y=Math.max(48+l.h/2,Math.min(scene.height-48-l.h/2,l.y+l.vy))}
  }
  // Resolve circle-circle and text-text collisions. Transparent titles are
  // deliberately allowed over graph content; do not clear a rectangular hole
  // in the graph or displace its dots to accommodate a title background.
  for(let pass=0;pass<260;pass++){
    let moved=0;
    for(let i=0;i<labels.length;i++)for(let j=0;j<i;j++){
      const a=labels[i],b=labels[j],dx=a.x-b.x,dy=a.y-b.y,px=(a.w+b.w)/2+labelGap-Math.abs(dx),py=(a.h+b.h)/2+labelGap-Math.abs(dy);
      if(px>0&&py>0){if(px<py){const d=(dx>=0?1:-1)*(px+.1)*.51;a.x+=d;b.x-=d}else{const d=(dy>=0?1:-1)*(py+.1)*.51;a.y+=d;b.y-=d}moved++}
    }
    for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++){
      const a=nodes[i],b=nodes[j],dx=a.x-b.x,dy=a.y-b.y,d=Math.max(.01,Math.sqrt(dx*dx+dy*dy)),push=a.radius+b.radius+3-d;
      if(push>0){const f=(push+.1)*.51;a.x+=dx/d*f;a.y+=dy/d*f;b.x-=dx/d*f;b.y-=dy/d*f;moved++}
    }
    for(const l of labels){l.x=Math.max(48+l.w/2,Math.min(scene.width-48-l.w/2,l.x));l.y=Math.max(48+l.h/2,Math.min(scene.height-48-l.h/2,l.y))}
    if(!moved)break;
  }
  let labelOverlaps=0,dotsUnderTitleBounds=0,glyphIntersections=0,nodeOverlaps=0;
  for(let i=0;i<labels.length;i++){
    const l=labels[i];for(let j=0;j<i;j++)if(overlapsRect(l,labels[j]))labelOverlaps++;
    for(const n of nodes)if(Math.abs(n.x-l.x)<l.w/2+n.radius&&Math.abs(n.y-l.y)<l.h/2+n.radius)dotsUnderTitleBounds++;
    for(const band of labelInkBands(l))for(const n of nodes)if(Math.abs(n.x-band.x)<band.w/2+n.radius&&Math.abs(n.y-band.y)<band.h/2+n.radius)glyphIntersections++;
  }
  for(let i=0;i<nodes.length;i++)for(let j=0;j<i;j++)if(Math.hypot(nodes[i].x-nodes[j].x,nodes[i].y-nodes[j].y)<nodes[i].radius+nodes[j].radius)nodeOverlaps++;
  state.labelOverlapCount=labelOverlaps;state.layoutReport={labelOverlaps,dotsUnderTitleBounds,glyphIntersections,nodeOverlaps,jointForceIterations:iterations,transparentTitleOverlay:true};
}
// Bend is a signed fraction of chord length. Reciprocal dependencies form a
// shallow lens, and different relationship kinds have independent curvature.
function edgeCurvature(source, target, kind) {
  const key = source < target ? source + '|' + target : target + '|' + source;
  const sample = hash(key + '|' + kind);
  return (sample < .5 ? -1 : 1) * (.052 + .044 * Math.abs(2*sample-1));
}
function coord(x) { return Math.round(x*10)/10; }
function curvePath(ax,ay,bx,by,bend) {
  const cx = (ax+bx)/2-(by-ay)*bend, cy=(ay+by)/2+(bx-ax)*bend;
  return 'M'+coord(ax)+' '+coord(ay)+'Q'+coord(cx)+' '+coord(cy)+' '+coord(bx)+' '+coord(by);
}

function networkArc(a,b,scene,kind){
  const dx=b.x-a.x,dy=b.y-a.y,d=Math.max(1,Math.hypot(dx,dy)),ux=dx/d,uy=dy/d;
  const ax=a.x+ux*(a.radius+1),ay=a.y+uy*(a.radius+1),bx=b.x-ux*(b.radius+1),by=b.y-uy*(b.radius+1);
  const near=[];
  for(const n of scene.nodes){if(n.id===a.id||n.id===b.id)continue;const vx=n.x-ax,vy=n.y-ay,t=(vx*ux+vy*uy)/d,s=-vx*uy+vy*ux;if(t>.05&&t<.95&&Math.abs(s)<100)near.push({t,s,r:n.radius+5})}
  const preferred=Math.max(-64,Math.min(64,d*edgeCurvature(a.id,b.id,kind)));
  const cost=bend=>{
    let score=(bend-preferred)**2*.008;
    for(const p of near){const gap=p.r-Math.abs(p.s-2*p.t*(1-p.t)*bend);if(gap>0)score+=gap*gap*22}
    // Connections may continue behind transparent title text. Only dots are
    // routing obstacles; an annotation must not divert the network itself.
    return score;
  };
  let bend=preferred,best=cost(preferred);const initialCost=best;const limit=Math.min(110,d*.23);
  for(let k=-8;k<=8;k++){if(!k)continue;const v=k/8*limit,c=cost(v);if(c<best){best=c;bend=v}}
  return{d:`M${ax} ${ay}Q${(ax+bx)/2-uy*bend} ${(ay+by)/2+ux*bend} ${bx} ${by}`,bend,initialCost,cost:best};
}
