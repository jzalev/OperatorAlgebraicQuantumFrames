/* Manipulate the actual graph coordinates. Each gesture warms just a small
 * connected neighbourhood; the original layout is its equilibrium shape. */
let graphInteraction = null;
let springRun = null, springFrame = 0, graphPointer = null, pendingTap = null;
const graphHistory = [];
let focusMotion = null, focusFrame = 0, renderingFocus = false;
const graphBack = document.createElement('button');
graphBack.id = 'graph-back';
graphBack.type = 'button';
graphBack.hidden = true;
($('#graph-surface') || $('#graph-card')).append(graphBack);

function updateGraphBack() {
  graphBack.hidden = !graphHistory.length;
  const nested = graphHistory.length > 1;
  const name = nested ? 'Return to previous branch' : 'Return to graph overview';
  graphBack.textContent = nested ? '← Back' : '← Overview';
  graphBack.setAttribute('aria-label', name);
  graphBack.title = name + ' (Escape)';
  if(!graphBack.hidden)requestAnimationFrame(()=>{
    if(graphBack.hidden || !graphBack.getClientRects().length)return;
    const pane=$('#graph-pane'), host=pane.getBoundingClientRect(), box=graphBack.getBoundingClientRect();
    if(box.top<host.top || box.bottom>host.bottom)pane.scrollTop+=box.top-host.top-8;
  });
}

// A single click changes the artwork and reader. It gets one return point.
// The second click in a double-click promotes it to the same branch entry.
function rememberGraphSelection() {
  if(state.graphBranch || graphHistory.length)return;
  graphHistory.push({...graphViewSettings(),preview:true});
  updateGraphBack();
}

function graphViewSettings() {
  return {branch:state.graphBranch || null, selected:state.selected, scope:state.scope, mode:state.mode, detail:state.headingDetail, depth:state.depth,
    pan:{...state.pan}, solution:$('#show-solution-headings').checked, lean:$('#show-lean-objects').checked,
    challenge:$('#show-challenge-headings').checked, mixedFocus, reader:rememberReaderPosition()};
}

function clearGraphBranch() {
  cancelGraphFocusMotion();
  if (graphHistory.length) {
    state.headingDetail = graphHistory[0].detail;
    state.depth = graphHistory[0].depth;
  }
  graphHistory.length = 0;
  state.graphBranch = null;
  graphBack.hidden = true;
}

function graphNodePoint(id) {
  const n = graphInteraction?.nodes.find(n => n.id === id);
  if (!n) return null;
  return new DOMPoint(n.drawX ?? n.x,n.drawY ?? n.y);
}

function captureFocusPosition(id) {
  const matrix = $('#viewport').getScreenCTM();
  if (!matrix || !graphInteraction) return null;
  const ids = [id,...ancestors(id).reverse().slice(1).map(n=>n.id),state.graphBranch];
  for (const candidate of ids) {
    const point = graphNodePoint(candidate);
    if (point) return point.matrixTransform(matrix);
  }
  return null;
}

function cancelGraphFocusMotion(interactive = false) {
  cancelAnimationFrame(focusFrame);
  if (focusMotion?.current && interactive) state.pan = {...focusMotion.current};
  if (focusMotion?.current) movePlot();
  focusMotion = null;
  focusFrame = 0;
  state.focusAnimating = false;
}

// Animate only the camera. The springs, edge routing and figure key keep their
// own coordinates, and a pointer gesture can take over the in-flight camera.
function startGraphFocusMotion() {
  if (!focusMotion || focusFrame || !graphInteraction) return;
  const motion = focusMotion;
  const target = {...state.pan};
  const plot = $('#figure-plot') || svg;
  const matrix = plot.getScreenCTM(), box = plot.getBoundingClientRect();
  if (!matrix || !box.width || !box.height || matchMedia('(prefers-reduced-motion:reduce)').matches) {
    cancelGraphFocusMotion();return;
  }
  const centre = new DOMPoint(box.left+box.width/2,box.top+box.height/2);
  const origin = motion.screen || centre;
  const from = new DOMPoint(Math.max(box.left,Math.min(box.right,origin.x)),
    Math.max(box.top,Math.min(box.bottom,origin.y))).matrixTransform(matrix.inverse());
  const localCentre = centre.matrixTransform(matrix.inverse());
  const point = graphNodePoint(motion.id) || new DOMPoint((localCentre.x-target.x)/target.k,(localCentre.y-target.y)/target.k);
  const k0 = target.k * (motion.returning ? 1.85 : .48);
  const x0 = from.x-point.x*k0, y0 = from.y-point.y*k0;
  const start = performance.now(), viewport = $('#viewport');
  state.focusAnimating = true;
  function tick(now) {
    if (focusMotion !== motion) return;
    const t = Math.min(1,Math.max(0,(now-start)/380));
    const ease = 1-(1-t)**3;
    const pan = {x:x0+(target.x-x0)*ease,y:y0+(target.y-y0)*ease,k:k0+(target.k-k0)*ease};
    motion.current = pan;
    viewport.setAttribute('transform','translate('+pan.x+' '+pan.y+') scale('+pan.k+')');
    if (t<1) focusFrame=requestAnimationFrame(tick);
    else cancelGraphFocusMotion();
  }
  tick(start);
}

function renderGraphFocus(id, screen, returning = false) {
  cancelGraphFocusMotion();
  focusMotion = {id,screen,returning};
  renderingFocus = true;
  try { render(); }
  finally { renderingFocus = false; }
  if (state.graphBranch) $('#graph-title').textContent=graphBranchTitle();
  if (!state.mixedAnimating) startGraphFocusMotion();
}

function expandGraphNode(id, fromReader = false, beforeTap) {
  if (!topics.has(id) && !DATA.declarations[id]) return;
  if (state.graphBranch === id) {
    if (fromReader) inspect(id);
    return;
  }
  const screen = captureFocusPosition(id);
  // Each deeper double-click gets a return point. Choosing another passage
  // from Contents replaces the focus while preserving the original overview.
  if (graphHistory.at(-1)?.preview) {
    // Return to the unhighlighted overview, with the reading position just
    // before the expansion. A separate earlier click may have moved it.
    const preview=graphHistory.pop();
    graphHistory.push({...(beforeTap || graphViewSettings()),mixedFocus:preview.mixedFocus});
  }
  else if (!fromReader || !graphHistory.length) graphHistory.push(beforeTap || graphViewSettings());
  else graphHistory.length = 1;
  const topic = topics.get(id);
  if (topic) {
    state.selected = id;
    state.scope = topic.scope;
    if (fromReader) {
      state.mode = 'topics';
      $('#show-' + topic.scope + '-headings').checked = true;
    }
  }
  mixedFocus = id;
  state.graphBranch = id;
  state.pan = {x:0,y:0,k:1};
  state.headingDetail = 'all';
  if (state.mode === 'proof' && !topic) state.depth = '1';
  updateGraphBack();
  renderGraphFocus(id,screen);
  if (topic && (fromReader || !$('#markdown-pane').hidden)) {
    inspect(id);
    const fragment = readerLocations.get(id)?.anchor;
    if (fragment) history.replaceState(null,'','#'+fragment);
  }
}

graphBack.onclick = event => {
  const previous = graphHistory.pop(), id = state.graphBranch || mixedFocus;
  if (!previous) return;
  const screen = captureFocusPosition(id);
  state.graphBranch = previous.branch;
  state.selected = previous.selected;
  state.scope = previous.scope;
  state.mode = previous.mode;
  state.pan = previous.pan;
  state.headingDetail = previous.detail;
  state.depth = previous.depth;
  mixedFocus = previous.mixedFocus;
  $('#show-solution-headings').checked = previous.solution;
  $('#show-lean-objects').checked = previous.lean;
  $('#show-challenge-headings').checked = previous.challenge;
  updateGraphBack();
  restoreReaderPosition(previous.reader);
  renderGraphFocus(id,screen,true);
  if (state.inspected) markGraphObject(state.inspected);
  if (!event.detail) graphInteraction?.nodes.find(n=>n.id===id)?.element?.focus({preventScroll:true});
};

function graphBranchTitle() {
  const topic = topics.get(state.graphBranch);
  if (topic?.kind === 'root') return topic.number;
  return topic ? topicSection(topic) + ' · ' + networkTitle(topic) : DATA.declarations[state.graphBranch]?.name;
}

function narrowGraph(graph) {
  if (graph.headingProjection) return graph;
  const id = state.graphBranch;
  if (!id) return graph;
  if (!graph.nodes.some(n => n.id === id)) return {...graph,nodes:[],edges:[],hiddenFocus:true};
  const ids = new Set([id]);
  const children = graph.nodes.filter(n => n.parent === id);
  for (const child of children) ids.add(child.id);
  for (const edge of graph.edges) {
    if ((!children.length || edge.kind === 'mapping' || edge.kind === 'compiler route') && (edge.source === id || edge.target === id)) {
      ids.add(edge.source); ids.add(edge.target);
    }
  }
  const nodes = graph.nodes.filter(n => ids.has(n.id));
  return {...graph, nodes,
    edges:graph.edges.filter(e=>ids.has(e.source)&&ids.has(e.target))};
}

function branchProofGraph(id) {
  const declaration = DATA.declarations[id];
  const graph = projectProof([{endpoints:[{profile:declaration.profile,declaration:declaration.name}]}],DATA.declarations,state.depth);
  graph.title = declaration.name;
  return graph;
}

// All three renderers give the node its full accessible name, including where
// the permanent caption has been shortened or omitted for space.
const graphHoverTitle = document.createElement('div');
graphHoverTitle.id = 'graph-hover-title';
graphHoverTitle.setAttribute('aria-hidden','true');
graphHoverTitle.hidden = true;
document.body.append(graphHoverTitle);
let hoverPlacement = null;
let vicinityFrame=0, vicinityX=0, vicinityY=0;

// Proximity changes only the background. Leave the tooltip and the edge
// highlight tied to direct hits, and coalesce movement at high pointer rates.
function previewVicinity(event) {
  vicinityX=event.clientX;vicinityY=event.clientY;
  if(vicinityFrame)return;
  vicinityFrame=requestAnimationFrame(()=>{
    vicinityFrame=0;
    const matrix=$('#viewport').getScreenCTM();
    if(!matrix || graphPointer || hoverPlacement)return;
    const point=new DOMPoint(vicinityX,vicinityY).matrixTransform(matrix.inverse());
    graphInteraction?.proximity?.(point.x,point.y);
  });
}

function hideGraphTitle() {
  if(vicinityFrame){cancelAnimationFrame(vicinityFrame);vicinityFrame=0;}
  if (!hoverPlacement) {graphInteraction?.proximity?.(null,null);return;}
  hoverPlacement.caption?.classList.remove('reading-caption');
  graphInteraction?.hover?.(null);
  graphHoverTitle.hidden = true;
  hoverPlacement = null;
}

function showGraphTitle(node, x, y, pointerHover=false) {
  if (!node) return hideGraphTitle();
  const caption=pointerHover && node.fullCaption?.isConnected ? node.fullCaption : null;
  if (hoverPlacement?.node !== node || hoverPlacement.caption!==caption) {
    hoverPlacement?.caption?.classList.remove('reading-caption');
    graphInteraction?.hover?.(node);
    const pane = $('#graph-pane').getBoundingClientRect();
    const box = svg.getBoundingClientRect();
    const left = Math.max(0, pane.left, box.left) + 5;
    const right = Math.min(innerWidth, pane.right, box.right) - 5;
    const top = Math.max(0, pane.top, box.top) + 5;
    const bottom = Math.min(innerHeight, pane.bottom, box.bottom) - 5;
    // Light up an already readable title in place. A clipped or abbreviated
    // caption, a keyboard focus or a drag still gets the full floating title.
    if (caption) {
      const bounds=caption.getBoundingClientRect();
      if (bounds.left>=left-5 && bounds.right<=right+5 && bounds.top>=top-5 && bounds.bottom<=bottom+5) {
        caption.classList.add('reading-caption');
        graphHoverTitle.hidden=true;
        hoverPlacement={node,caption,inline:true};
        return;
      }
    }
    graphHoverTitle.textContent = node.element.getAttribute('aria-label') || node.title;
    graphHoverTitle.style.maxWidth = Math.min(330, right-left) + 'px';
    graphHoverTitle.hidden = false;
    const {width,height} = graphHoverTitle.getBoundingClientRect();
    // Keep the highlighted formula visible. Measure once per heading so
    // moving the pointer or dragging a star still only moves the tooltip.
    const formula=$('#network-landscape .art-highlight .section-equation')?.getBoundingClientRect();
    let above=15,below=17;
    if(formula) {
      if(formula.bottom>y-height-above-5)above=Math.max(above,y-formula.top+5);
      if(formula.top<y+height+below+5)below=Math.max(below,formula.bottom-y+5);
    }
    hoverPlacement = {node,caption,left,right,top,bottom,width,height,above,below};
  }
  if(hoverPlacement.inline)return;
  // Moving the pointer only updates a transform. No layout reads during drag.
  const {left,right,top,bottom,width,height,above,below} = hoverPlacement;
  const tx = Math.max(left,Math.min(right-width,x-width/2));
  const up=y-height-above, down=y+below;
  const ty = up>=top && (above<=below || down+height>bottom) ? up : Math.min(bottom-height,down);
  graphHoverTitle.style.transform = 'translate('+Math.round(tx)+'px,'+Math.round(Math.max(top,ty))+'px)';
}

function stopGraphSprings() {
  cancelAnimationFrame(springFrame);
  springFrame = 0; springRun = null; state.graphSettling = false;
}

function resetGraphInteraction() {
  hideGraphTitle();
  if (!renderingFocus) cancelGraphFocusMotion();
  stopGraphSprings();
  if (pendingTap) clearTimeout(pendingTap.timer);
  if (graphPointer && svg.hasPointerCapture(graphPointer.pointerId)) svg.releasePointerCapture(graphPointer.pointerId);
  pendingTap = graphPointer = graphInteraction = null;
}

function bindGraphInteraction(nodes, edges, paint, options = {}) {
  const byId = new Map(nodes.map(node=>[node.id,node]));
  graphInteraction = {nodes,byId,edges,paint,...options};
}

function graphNeighbours(scene) {
  if (scene.neighbours) return scene.neighbours;
  const index = new Map(scene.nodes.map(n => [n.id, []]));
  // Document ancestry still applies when hierarchy strokes are switched off.
  const children = new Map();
  for (const node of scene.nodes) {
    let parent = node.parent || topics.get(node.id)?.parent;
    while (parent && !scene.byId.has(parent)) parent = topics.get(parent)?.parent;
    if (!parent) continue;
    if (!children.has(parent)) children.set(parent,[]);
    children.get(parent).push(node);
  }
  for (const edge of scene.edges) {
    const a = edge.a, b = edge.b;
    if (a === b) continue;
    index.get(a.id).push({node:b,edge});
    index.get(b.id).push({node:a,edge});
  }
  scene.neighbours = index;
  scene.children = children;
  return index;
}

function graphPlotBounds() {
  const plot = $('#figure-plot');
  if (!plot) return svg.getBoundingClientRect();
  // A nested SVG's DOM bounds follow the artwork as it pans and zooms.
  // Transform its fixed viewport through the enclosing artboard instead.
  const matrix = svg.getScreenCTM();
  const x = plot.x.baseVal.value, y = plot.y.baseVal.value;
  const start = new DOMPoint(x,y).matrixTransform(matrix);
  const end = new DOMPoint(x+plot.width.baseVal.value,y+plot.height.baseVal.value).matrixTransform(matrix);
  return {left:start.x,top:start.y,right:end.x,bottom:end.y};
}

function beginSpringDrag(pointer) {
  const scene = pointer.scene, centre = pointer.node;
  scene.interrupt?.(centre);
  pointer.caption = centre.labelElement || $('#nodes .mixed-label[data-id="'+CSS.escape(centre.id)+'"]');
  if (pointer.caption) pointer.caption.style.opacity = '0';
  const index = graphNeighbours(scene);
  const particles = new Map();
  const edges = new Set();
  const add = (node,follow = 0) => {
    if (!particles.has(node.id))
      particles.set(node.id,{node,follow,x:node.x,y:node.y,dx:0,dy:0,vx:0,vy:0,links:[]});
  };
  // Move the whole branch. A deeper heading lags slightly behind its parent.
  add(centre,1);
  for (const part of particles.values()) {
    for (const child of scene.children.get(part.node.id) || []) {
      add(child,part.follow*.92);
    }
  }
  // Limit incidental neighbours, never the descendants of the dragged topic.
  const budget = particles.size+31;
  let front = [centre];
  for (let hop = 0; hop < 2 && particles.size < budget; hop++) {
    const next = [];
    for (const n of front) {
      const near = [...index.get(n.id)].sort((a,b) =>
        Math.hypot(a.node.x-n.x,a.node.y-n.y) - Math.hypot(b.node.x-n.x,b.node.y-n.y));
      for (const {node} of near) {
        if (particles.has(node.id)) continue;
        add(node); next.push(node);
        if (particles.size >= budget) break;
      }
      if (particles.size >= budget) break;
    }
    front = next;
  }
  for (const part of particles.values()) {
    const linked = new Set();
    for (const {node,edge} of index.get(part.node.id)) {
      edges.add(edge);
      const neighbour = particles.get(node.id);
      if (neighbour) linked.add(neighbour);
    }
    part.links = [...linked];
  }
  const plot = graphPlotBounds();
  const min = new DOMPoint(plot.left,plot.top).matrixTransform(pointer.inverse);
  const max = new DOMPoint(plot.right,plot.bottom).matrixTransform(pointer.inverse);
  const obstacles = [graphKey, graphTips].map(mixedOverlayObstacle).filter(Boolean);
  if (!graphBack.hidden) {
    const box = graphBack.getBoundingClientRect();
    const a = new DOMPoint(box.left-4,box.top-4).matrixTransform(pointer.inverse);
    const b = new DOMPoint(box.right+4,box.bottom+4).matrixTransform(pointer.inverse);
    obstacles.push({x:a.x,y:a.y,width:b.x-a.x,height:b.y-a.y});
  }
  springRun = {scene, min, max, obstacles, particles:[...particles.values()], centre:particles.get(centre.id),
    edges:[...edges], targetX:0,targetY:0,held:true,steps:0,last:0, reduced:matchMedia('(prefers-reduced-motion:reduce)').matches};
  state.graphSettling = true;
}

function stepGraphSprings(run) {
  let residual = 0;
  for (const p of run.particles) {
    if (p === run.centre && run.held) {
      p.dx = run.targetX; p.dy = run.targetY; p.vx = p.vy = 0;
      continue;
    }
    const anchor = p === run.centre;
    const attract = p.follow ? .29 : .04;
    const targetX = anchor ? run.targetX : p.follow*run.centre.dx;
    const targetY = anchor ? run.targetY : p.follow*run.centre.dy;
    let fx = attract*(targetX-p.dx);
    let fy = attract*(targetY-p.dy);
    const k = (p.follow ? .08 : .13) / Math.max(1,p.links.length);
    for (const q of p.links) { fx += k*(q.dx-p.dx); fy += k*(q.dy-p.dy); }
    p.vx = .75*(p.vx+fx); p.vy = .75*(p.vy+fy);
    residual = Math.max(residual,Math.abs(fx),Math.abs(fy),Math.abs(p.vx),Math.abs(p.vy));
  }
  for (const p of run.particles) { p.dx += p.vx; p.dy += p.vy; }
  return residual;
}

function tickGraphSprings(now) {
  const run = springRun;
  springFrame = 0;
  if (!run || graphInteraction !== run.scene) return;
  // Fixed simulation steps at a 60 Hz reference rate; short catch-up after
  // a missed frame. Reduced motion computes equilibrium before each paint.
  const steps = run.reduced ? 65 : Math.max(1,Math.min(3,Math.round((now-run.last)/16.67)));
  run.last = now;
  let residual;
  for (let i=0;i<steps;i++) { residual=stepGraphSprings(run); run.steps++; }
  const {min,max} = run;
  for (const p of run.particles) {
    const r = p.node.radius || 5;
    // Zoom and pan change which graph coordinates reach the visible edges.
    // Offscreen neighbours must not jump to an edge when a drag begins.
    const xMin=Math.min(min.x+r,p.x), xMax=Math.max(max.x-r,p.x);
    const yMin=Math.min(min.y+r,p.y), yMax=Math.max(max.y-r,p.y);
    p.node.x = Math.max(xMin,Math.min(xMax,p.x+p.dx));
    p.node.y = Math.max(yMin,Math.min(yMax,p.y+p.dy));
    for (const key of run.obstacles) {
      const left=key.x-r, right=key.x+key.width+r, top=key.y-r, bottom=key.y+key.height+r;
      const {x,y} = p.node;
      if (x>left && x<right && y>top && y<bottom) {
        const nearest = Math.min(left>=xMin ? x-left : Infinity, right<=xMax ? right-x : Infinity,
          top>=yMin ? y-top : Infinity, bottom<=yMax ? bottom-y : Infinity);
        if (nearest===x-left) p.node.x=left;
        else if (nearest===right-x) p.node.x=right;
        else if (nearest===y-top) p.node.y=top;
        else if (nearest===bottom-y) p.node.y=bottom;
      }
    }
  }
  run.scene.paint(run.particles,run.edges);
  if (!run.reduced && residual>.035 && run.steps<160) springFrame=requestAnimationFrame(tickGraphSprings);
  else if (!run.held) {
    run.scene.settled?.();
    stopGraphSprings();
  }
}

function wakeGraphSprings() {
  if (!springRun) return;
  springRun.steps = 0;
  if (!springFrame) springFrame=requestAnimationFrame(tickGraphSprings);
}

function nodeUnderPointer(event, scene, inverse) {
  const labelled = event.target.closest('.node,.network-label,.mixed-label');
  if (labelled) {
    const id = labelled.dataset.id || labelled.dataset.topic;
    return scene.byId.get(id);
  }
  // A small visible dot still gets a practical hit radius at overview scale.
  if (event.target.closest('#figure-frame')) return;
  const bounds = graphPlotBounds();
  if(event.clientX<bounds.left||event.clientX>bounds.right||event.clientY<bounds.top||event.clientY>bounds.bottom)return;
  const point = new DOMPoint(event.clientX,event.clientY).matrixTransform(inverse);
  const scale = Math.hypot(inverse.a,inverse.b);
  let best=(event.pointerType==='touch'?12:5)*scale, nearest;
  for (const n of scene.nodes) {
    const x = n.drawX ?? n.x, y = n.drawY ?? n.y;
    const distance = Math.hypot(x-point.x,y-point.y)-(n.radius||3.7);
    if(distance<best){nearest=n;best=distance;}
  }
  return nearest;
}

function graphTap(pointer) {
  const {scene,node} = pointer;
  if(pointer.edge){
    pointer.edge.dispatchEvent(new MouseEvent('click',{bubbles:true}));
    return;
  }
  if (pendingTap) {
    clearTimeout(pendingTap.timer);
    if (pendingTap.id===node.id && performance.now()-pendingTap.time<365) {
      const beforeTap = pendingTap.beforeTap;
      pendingTap=null; expandGraphNode(node.id, false, beforeTap); return;
    }
  }
  const activate = () => {
    pendingTap=null;
    if (graphInteraction===scene) node.element?.dispatchEvent(new MouseEvent('click',{bubbles:true}));
  };
  if(!$('#markdown-pane').hidden){
    const beforeTap = graphViewSettings();
    activate();
    pendingTap={id:node.id,time:performance.now(),beforeTap};
  }else{
    node.element?.focus({preventScroll:true});
    pendingTap={id:node.id,time:performance.now(),timer:setTimeout(activate,285)};
  }
}

const onGraph = (name, callback) => svg.addEventListener(name,callback,true);
let ignoreNativeClick = false;
onGraph('wheel',()=>{hideGraphTitle();cancelGraphFocusMotion(true)});
svg.addEventListener('pointerleave',()=>{if(!graphPointer)hideGraphTitle()});
$('#graph-pane').addEventListener('scroll',hideGraphTitle);
window.addEventListener('resize',hideGraphTitle);
onGraph('focusin',event=>{
  const target=event.target.closest('.node');
  if(!target || !graphInteraction || graphPointer)return;
  const box=target.getBoundingClientRect();
  showGraphTitle(graphInteraction.byId.get(target.dataset.id),box.left+box.width/2,box.top);
});
onGraph('focusout',()=>{if(!graphPointer)hideGraphTitle()});
onGraph('pointerdown',event=>{
  cancelGraphFocusMotion(true);
  const scene=graphInteraction;
  ignoreNativeClick=false;
  if (!scene || !event.isPrimary || event.button!==0 || event.target.closest('#figure-frame')) return;
  const matrix=$('#viewport').getScreenCTM(); if(!matrix)return;
  const inverse=matrix.inverse(), node=nodeUnderPointer(event,scene,inverse);
  if(!node){hideGraphTitle();return}
  stopGraphSprings();
  const edge=event.target.closest('.semantic-edge,.mixed-edge');
  graphPointer={pointerId:event.pointerId,node,scene,inverse,x:event.clientX,y:event.clientY,
    startX:node.drawX ?? node.x,startY:node.drawY ?? node.y,dragged:false,edge};
  svg.setPointerCapture(event.pointerId);
  event.stopImmediatePropagation();
  event.preventDefault();
});
onGraph('pointermove',event=>{
  const p=graphPointer;
  if(!p) {
    if(!graphInteraction || event.buttons || event.pointerType==='touch')return;
    const hit=event.target.closest('.node,.network-label,.mixed-label');
    const node=hit && graphInteraction.byId.get(hit.dataset.id || hit.dataset.topic);
    if(node)showGraphTitle(node,event.clientX,event.clientY,true);
    else {
      if(hoverPlacement)hideGraphTitle();
      if(graphInteraction.proximity)previewVicinity(event);
    }
    return;
  }
  if(event.pointerId!==p.pointerId)return;
  event.stopImmediatePropagation();
  const dx=event.clientX-p.x,dy=event.clientY-p.y;
  if(!p.dragged && dx*dx+dy*dy<16)return;
  if(!p.dragged){p.dragged=true; if(pendingTap)clearTimeout(pendingTap.timer);pendingTap=null;beginSpringDrag(p);}
  showGraphTitle(p.node,event.clientX,event.clientY);
  const run=springRun;
  run.targetX=p.startX-run.centre.x+dx*p.inverse.a+dy*p.inverse.c;
  run.targetY=p.startY-run.centre.y+dx*p.inverse.b+dy*p.inverse.d;
  wakeGraphSprings();
});
function endGraphPointer(event) {
  const p=graphPointer;
  if(!p||event.pointerId!==p.pointerId)return;
  hideGraphTitle();
  if(p.caption)p.caption.style.removeProperty('opacity');
  graphPointer=null;ignoreNativeClick=true;
  if(svg.hasPointerCapture(p.pointerId))svg.releasePointerCapture(p.pointerId);
  event.stopImmediatePropagation();
  if(p.dragged && springRun) {
    const run=springRun;
    if(event.type!=='pointerup')run.targetX=run.targetY=0;
    run.held=false;
    wakeGraphSprings();
  } else if(event.type==='pointerup')graphTap(p);
}
for(const type of ['pointerup','pointercancel','lostpointercapture'])onGraph(type,endGraphPointer);
onGraph('click',event=>{
  if(ignoreNativeClick && event.detail){event.preventDefault();event.stopImmediatePropagation();}
});
onGraph('dblclick',event=>{
  const target=event.target.closest('.node,.network-label,.mixed-label');
  if(!target) return;
  // A touch double-tap may synthesize a second double-click on the topic
  // that occupies the same screen point after the branch has opened.
  event.stopImmediatePropagation();
  if(ignoreNativeClick && event.detail){event.preventDefault();return}
  expandGraphNode(target.dataset.id||target.dataset.topic);
});
onGraph('keydown',event=>{
  if(event.key==='Escape')hideGraphTitle();
  if(event.key==='Escape' && graphHistory.length){
    event.preventDefault(); graphBack.click();return;
  }
  const target=event.target.closest('.node');
  if(target && (event.key===' ' || event.key==='ArrowRight')){
    event.preventDefault();event.stopImmediatePropagation();expandGraphNode(target.dataset.id);
  }
});
