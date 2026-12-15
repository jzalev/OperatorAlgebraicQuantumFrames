/* Proof edges prefer a straight chord. Heading branches can supply an
 * initial direction. Both adjust for symbols, captions and coincident edges. */
function routedPath(ax, ay, bx, by, bend) {
  if (!bend) return 'M'+coord(ax)+' '+coord(ay)+'L'+coord(bx)+' '+coord(by);
  return curvePath(ax, ay, bx, by, bend);
}

function routeGraphEdges(nodes, edges, width, height, labels = [], preferredBend = null) {
  if (!edges.length) return;
  const size = 48, stride = Math.ceil(width/size)+4;
  const grid = new Map();
  const add = (node, x, y, radius) => {
    const key = Math.floor(x/size) + stride * Math.floor(y/size);
    if (!grid.has(key)) grid.set(key, []);
    grid.get(key).push({node,x,y,radius});
  };
  const ordinal = new Map();
  nodes.forEach((n,i) => {
    ordinal.set(n,i);
    add(n,n.x,n.y,n.radius+1);
  });
  // Small, inscribed discs approximate the text area of a wide or tall label.
  for (const l of labels) {
    const r = Math.min(l.width,l.height)/2;
    if (!(r>0)) continue;
    const count = Math.ceil(Math.max(l.width,l.height)/(2*r));
    for (let i=0;i<count;i++) {
      const t = count===1 ? 0 : i/(count-1)-.5;
      add(l.node, l.node.x+l.dx+t*(l.width-2*r), l.node.y+l.dy+t*(l.height-2*r), r);
    }
  }

  const seen = new Map();
  for (const e of edges) {
    if(e.curve)continue; // Cross-document splines have their own control points.
    const {a,b} = e;
    e.bend = 0;
    const ai=ordinal.get(a), bi=ordinal.get(b);
    const pair=Math.min(ai,bi)*nodes.length+Math.max(ai,bi);
    const previous=seen.get(pair);
    const count=previous ? previous.length : 0;
    const family=previous || [];
    if (!previous) seen.set(pair,family);
    const dx=b.x-a.x, dy=b.y-a.y, length=Math.hypot(dx,dy);
    if (length<1) continue;
    const ux=dx/length, uy=dy/length;
    const desired=preferredBend ? preferredBend(e)*length/2 : 0;
    const maxLift=Math.max(Math.abs(desired),Math.min(24,length*.12));
    const obstacles=[];
    let blocked=false;
    // Visit a strip of grid cells along the segment once, without scanning
    // every dot in the document for every proof dependency.
    const alongX=Math.abs(dx)>=Math.abs(dy);
    const start=alongX?a.x:a.y, delta=alongX?dx:dy;
    const first=Math.floor(Math.min(start,start+delta)/size);
    const last=Math.floor(Math.max(start,start+delta)/size);
    for (let col=first;col<=last;col++) {
      const t=((col+.5)*size-start)/delta;
      const other=alongX ? a.y+t*dy : a.x+t*dx;
      const row=Math.floor(other/size);
      const band=1+Math.floor(maxLift/size);
      for (let k=row-band;k<=row+band;k++) {
        const cell=grid.get(alongX ? col+k*stride : k+col*stride);
        if (!cell) continue;
        for (const obstacle of cell) {
          if (obstacle.node===a || obstacle.node===b) continue;
          const x=obstacle.x-a.x, y=obstacle.y-a.y;
          const t=(x*ux+y*uy)/length;
          if (t<=0 || t>=1) continue;
          const offset=y*ux-x*uy;
          if (Math.abs(offset)>obstacle.radius+maxLift) continue;
          if (Math.abs(offset)<obstacle.radius) blocked=true;
          obstacles.push({offset,r:obstacle.radius,factor:4*t*(1-t)});
        }
      }
    }
    if (!blocked && !count && !desired) { family.push(0); continue; }
    // Lift is the signed midpoint offset in drawing units. Near the ends the
    // actual displacement falls as 4t(1-t), so keep endpoint tangents shallow.
    function cost(lift) {
      const x=(a.x+b.x)/2-2*uy*lift, y=(a.y+b.y)/2+2*ux*lift;
      if (x<0 || x>width || y<0 || y>height) return Infinity;
      let score=.032*(lift-desired)**2;
      for (const prior of family) {
        const clearance=Math.min(4,maxLift)-Math.abs(prior-lift*(ai<bi?1:-1));
        if (clearance>0) score+=10*clearance*clearance;
      }
      for (const item of obstacles) {
        const overlap=item.r-Math.abs(item.offset-item.factor*lift);
        if (overlap>0) score+=overlap*overlap;
      }
      return score;
    }
    let best=0, score=count?Infinity:cost(0);
    if(desired) {
      for(const offset of [desired,desired*.65,-desired]) {
        const value=cost(offset);
        if(value<score){score=value; best=offset;}
      }
    }
    const sign=(count%2===0?-1:1)*(ai<bi?1:-1);
    const gap=count ? 4*Math.ceil(count/2) : 0;
    for (const step of [4,8,14,24]) {
      const lift=Math.min(maxLift,Math.max(gap,step));
      for (const candidate of [lift*sign,-lift*sign]) {
        const value=cost(candidate);
        if (value<score) { score=value; best=candidate; }
      }
      if (lift>=maxLift) break;
    }
    e.bend=2*best/length;
    family.push(best*(ai<bi?1:-1));
  }
}
