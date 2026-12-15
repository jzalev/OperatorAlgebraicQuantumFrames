/* Keep the branch shapes tied to document structure as the stars move. */
function headingBend(e, map, moving=false) {
  if(e.edge.kind!=='hierarchy') return 0;
  const {a,b}=e, parent=map.get(a.parent);
  const x=moving?'drawX':'x', y=moving?'drawY':'y';
  const dx=b[x]-a[x], dy=b[y]-a[y], length=Math.hypot(dx,dy);
  if(length<32) return 0;
  // Branches spread from the incoming direction. Document roots open inward.
  const ux=parent ? a[x]-parent[x] : a.kind==='challenge'?1:-1;
  const uy=parent ? a[y]-parent[y] : 0;
  const normal=(uy*dx-ux*dy)/(length*(Math.hypot(ux,uy)||1));
  if(Math.abs(normal)<.10) return 0;
  return Math.sign(normal)*Math.min(144/length,(parent ? .19 : .18)*Math.sqrt(Math.abs(normal)));
}

function headingMaterials(svg,edges) {
  const defs=svg.querySelector('defs');
  defs.querySelectorAll('.branch-gradient').forEach(gradient=>gradient.remove());
  if(!defs.querySelector('#atlas-paper')) {
    const paper=svgEl('radialGradient',{id:'atlas-paper',cx:'.5',cy:'.46',r:'.74'});
    const label=svgEl('linearGradient',{id:'atlas-caption',x2:'0%',y2:'100%'});
    for (const [gradient,stops] of [
      [paper,[[0,'#fffef9'],[.65,'#faf9f3'],[1,'#efeee6']]],
      [label,[[0,'#ffffff'],[1,'#fbfaf4']]]
    ]) {
      for(const [offset,color] of stops) gradient.append(svgEl('stop',{offset,'stop-color':color}));
      defs.append(gradient);
    }
  }
  svg.querySelector(':scope > rect').setAttribute('fill','url(#atlas-paper)');
  // Only the main stems change colour. A gradient in graph coordinates also
  // works on a perfectly horizontal or vertical branch (zero-area bounds).
  for(const e of edges) {
    if(e.edge.kind!=='hierarchy' || e.a.sourceKind!=='root')continue;
    const id='branch-'+e.b.order;
    e.gradient=svgEl('linearGradient',{id,class:'branch-gradient',gradientUnits:'userSpaceOnUse'});
    e.gradient.append(svgEl('stop',{offset:0,'stop-color':mixedColor(e.a)}),
      svgEl('stop',{offset:.8,'stop-color':mixedColor(e.b)}));
    defs.append(e.gradient);
    e.path.setAttribute('stroke','url(#'+id+')');
    e.style[0]='url(#'+id+')';
  }
}

// A shared middle curve for references from one Challenge section to one
// Solution part. Only the ink is shared. Each path still has its own endpoints,
// keyboard target and evidence, including after projection to a shallower depth.
function bookReferences(scene,edges) {
  const links=edges.filter(e=>e.edge.kind==='compiler route');
  const bundled=links.length>=16 && !scene.branch;
  const layer=svgEl('g',{class:'book-links',opacity:bundled ? .48 : .81});
  const groups=new Map(), byHeading=new Map();
  for(const e of links) {
    layer.append(e.path);
    for(const end of [e.a,e.b]) {
      for(let n=end;n && n.sourceKind!=='root';n=scene.map.get(n.parent)) {
        if(!byHeading.has(n.id))byHeading.set(n.id,[]);
        byHeading.get(n.id).push(e);
      }
    }
    const key=e.a.cluster+'-'+e.b.cluster;
    if(!groups.has(key))groups.set(key,[]);
    groups.get(key).push(e);
  }
  const bundles=bundled?[...groups.values()].filter(group=>group.length>=3):[];
  for(const group of bundles) for(const e of group)e.bundle=group;
  // A single group opacity caps the darkness even for coincident dots.
  function position() {
    for(const group of bundles) {
      let ax=0,ay=0,bx=0,by=0;
      for(const {a,b} of group) {
        ax+=a.drawX; ay+=a.drawY; bx+=b.drawX; by+=b.drawY;
      }
      const n=group.length;
      ax/=n;ay/=n;bx/=n;by/=n;
      const dx=bx-ax,dy=by-ay;
      // The two joins have matching tangents. A shallow S through the middle
      // keeps high and low destinations separated in the space between books.
      const x=ax+.34*dx,y=ay+.26*dy,u=bx-.34*dx,v=by-.26*dy;
      group.spine=[x,y,x+.125*dx,y+.125*dy,u-.125*dx,v-.125*dy,u,v];
    }
  }
  const none=[];
  let traced=none;
  const endpoints=new Set();
  function trace(next) {
    if(next===traced)return;
    for(const e of traced)e.path.classList.remove('traced');
    for(const n of endpoints)n.element.classList.remove('trace-end');
    endpoints.clear();
    traced=next;
    layer.classList.toggle('tracing',!!traced.length);
    for(const e of traced) {
      e.path.classList.add('traced');
      endpoints.add(e.a);endpoints.add(e.b);
    }
    // At a busy junction, leave the whole field of stars at its normal size.
    if(endpoints.size<=24)for(const n of endpoints)n.element.classList.add('trace-end');
  }
  function hover(node) {trace(byHeading.get(node?.id)||none);}
  for(const e of links) {
    e.path.onpointerenter=e.path.onfocus=()=>trace([e]);
    e.path.onpointerleave=e.path.onblur=()=>trace(none);
  }
  return {layer,position,hover};
}

function referencePath(e) {
  const ax=e.a.drawX,ay=e.a.drawY,bx=e.b.drawX,by=e.b.drawY;
  const dx=bx-ax,dy=by-ay;
  const p=e.curve || (e.curve=[]);
  p[0]=ax;p[1]=ay;
  if(e.bundle) {
    const [x,y,cx,cy,du,dv,u,v]=e.bundle.spine;
    p[2]=ax+.42*(x-ax);p[3]=ay+.07*(y-ay);
    p[4]=2*x-cx;p[5]=2*y-cy;p[6]=x;p[7]=y;
    p[8]=cx;p[9]=cy;p[10]=du;p[11]=dv;p[12]=u;p[13]=v;
    p[14]=2*u-du;p[15]=2*v-dv;
    p[16]=bx+.42*(u-bx);p[17]=by+.07*(v-by);
    p[18]=bx;p[19]=by;
  } else {
    // Short or focused views show individual curves with no shared section.
    const bow=Math.min(28,Math.abs(dx)*.07)*Math.sign(dy||1);
    p[2]=ax+.38*dx;p[3]=ay+.05*dy+bow;
    p[4]=bx-.38*dx;p[5]=by-.05*dy+bow;
    p[6]=bx;p[7]=by;
  }
  let d='M'+coord(ax)+' '+coord(ay);
  for(let i=2;i<p.length;i+=6) {
    // Restart the dot pattern at each join. Otherwise the different lengths
    // of the first arms fill one another's gaps along the entire shared path.
    if(i>2)d+='M'+coord(p[i-2])+' '+coord(p[i-1]);
    d+='C'+coord(p[i])+' '+coord(p[i+1])+' '+coord(p[i+2])+' '+coord(p[i+3])+' '+coord(p[i+4])+' '+coord(p[i+5]);
  }
  return d;
}

// Called only on a near miss, never on pointermove. Use the same control
// points as the SVG so clicks between dashes also select the curved link.
function referenceDistanceSquared(point,p) {
  let best=Infinity, x=p[0], y=p[1];
  for(let i=0;i<p.length-2;i+=6) {
    const steps=Math.max(6,Math.ceil((Math.abs(p[i+6]-x)+Math.abs(p[i+7]-y))/40));
    for(let j=1;j<=steps;j++) {
      const t=j/steps,s=1-t,a=s*s*s,b=3*t*s*s,c=3*t*t*s,d=t*t*t;
      const u=a*p[i]+b*p[i+2]+c*p[i+4]+d*p[i+6];
      const v=a*p[i+1]+b*p[i+3]+c*p[i+5]+d*p[i+7];
      const dx=u-x,dy=v-y;
      const f=Math.min(1,Math.max(0,((point.x-x)*dx+(point.y-y)*dy)/(dx*dx+dy*dy||1)));
      const ex=point.x-x-f*dx,ey=point.y-y-f*dy;
      best=Math.min(best,ex*ex+ey*ey);
      x=u;y=v;
    }
  }
  return best;
}
