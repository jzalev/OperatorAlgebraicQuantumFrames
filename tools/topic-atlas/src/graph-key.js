/* The live key occupies graph space. The publication plate has its own static key. */
const graphSurface = $('#graph-surface'), graphKey = $('#graph-key');
const graphKeyToggle = $('#graph-key-toggle'), graphKeyBody = $('#graph-key-body');
let graphKeyPreference = null, graphKeySignature = '';
let mixedSurfaceSize = '';
const graphTips = $('#graph-tips'), restoreTips = $('#restore-graph-tips');
const tipsKey = 'oaqf.graphTips.dismissed';
let tipsDismissed = false;
try { tipsDismissed = localStorage.getItem(tipsKey) === '1'; } catch { /* Offline storage may be disabled. */ }

function showGraphTips(visible) {
  tipsDismissed = !visible;
  try { localStorage.setItem(tipsKey, visible ? '0' : '1'); } catch { /* Keep the in-memory preference. */ }
  if (visible && $('#graph-pane').hidden) setGraphOpen(true);
  render();
  if (visible) $('#close-graph-tips').focus({preventScroll:true});
}
$('#close-graph-tips').onclick = () => showGraphTips(false);
restoreTips.onclick = () => showGraphTips(true);

function updateGraphTips(scene) {
  const available = !state.graphBranch && scene?.nodes.some(n => n.kind !== 'lean');
  graphTips.hidden = !available || tipsDismissed;
  restoreTips.hidden = !available || !tipsDismissed;
  if (graphTips.hidden) return;
  const touch = matchMedia('(pointer:coarse)').matches;
  const [click, doubleClick] = graphTips.querySelectorAll('.tap-verb');
  click.textContent = touch ? 'Tap' : 'Click';
  doubleClick.textContent = touch ? 'Double-tap' : 'Double-click';
  // Keep a short plot usable, especially when the phone reader is stacked.
  graphTips.classList.toggle('below', graphSurface.clientHeight < 285 || graphSurface.clientWidth < 320 ||
    (!graphKeyBody.hidden && graphKey.offsetHeight + graphTips.offsetHeight + 36 > graphSurface.clientHeight));
}

function graphKeyRow(label, kind, color, dash) {
  const row = document.createElement('span');
  row.className = 'graph-key-row';
  const line = kind === 'line', width = line ? 22 : 12;
  const icon = svgEl('svg', {width, height:12,viewBox:'0 0 '+width+' 12','aria-hidden':'true'});
  const shape = kind === 'lean' ? svgEl('path',{d:'M6 1 11 6 6 11 1 6Z',fill:color})
    : line ? svgEl('path',{d:'M1 6H21',fill:'none',stroke:color,'stroke-width':1.55,
        'stroke-dasharray':dash||'none','stroke-linecap':'round'})
    : svgEl('g',{transform:'translate(6 6) scale(.42)'});
  if(!line && kind!=='lean') drawHeadingStar(shape,kind,color,11,true);
  icon.append(shape);
  row.append(icon, document.createTextNode(label));
  return row;
}

function updateGraphKey(scene) {
  graphKey.hidden = scene.nodes.length === 0;
  if (graphKey.hidden) return;
  const expanded = graphKeyPreference ?? (graphSurface.clientWidth >= 800 && graphSurface.clientHeight >= 340);
  graphKeyToggle.setAttribute('aria-expanded',String(expanded));
  graphKeyBody.hidden = !expanded;
  const kinds = new Set(scene.nodes.map(node=>node.kind));
  const parts = PRESENTATION.parts.filter(p => scene.nodes.some(node=>node.kind==='solution' && node.part===p.id));
  const edges = new Set(scene.edges.map(edge=>edge.kind));
  if (edges.has('shared-use')) edges.add('shared-support');
  const sig = [scene.nodes.length, scene.edges.length, ...kinds, ...parts.map(p=>p.id), ...edges].join('|');
  if (sig === graphKeySignature) return;
  graphKeySignature = sig;
  const fragment = document.createDocumentFragment();
  const heading = name => {
    const el = document.createElement('span');
    el.className = 'graph-key-heading'; el.textContent = name; fragment.append(el);
  };
  for (const kind of ['challenge','solution','lean']) {
    if (kinds.has(kind)) fragment.append(graphKeyRow(objectLegend[kind][0],kind,objectLegend[kind][1]));
  }
  if (kinds.has('solution') || kinds.has('challenge')) {
    const note = document.createElement('p');
    note.className = 'graph-key-note'; note.textContent = 'Larger marks are higher headings.';
    fragment.append(note);
  }
  if (parts.length) {
    heading('Solution parts');
    const entries = document.createElement('div'); entries.className='graph-key-parts';
    for (const p of parts) entries.append(graphKeyRow(p.id,'solution',solutionInks[p.id]));
    fragment.append(entries);
  }
  const links = linkLegend.filter(([kind])=>edges.has(kind));
  if (links.length) {
    heading('Connections');
    for (const [kind, label] of links) {
      const edge = scene.edges.find(e=>e.kind===kind || (kind==='shared-support' && e.kind==='shared-use'));
      const [color, dash] = mixedEdgeStyle(edge,scene.map.get(edge.source),scene.map.get(edge.target));
      fragment.append(graphKeyRow(label,'line',color,dash));
    }
  }
  const counts = document.createElement('p'); counts.className = 'graph-key-counts';
  counts.textContent = scene.nodes.length.toLocaleString()+(scene.nodes.length===1?' node':' nodes')
    +' · '+scene.edges.length.toLocaleString()+' links';
  fragment.append(counts);
  graphKeyBody.replaceChildren(fragment);
}

function mixedOverlayObstacle(overlay) {
  const plot = $('#figure-plot');
  if (overlay.hidden || overlay.classList.contains('below') || !plot) return null;
  const screen = plot.getScreenCTM();
  if (!screen || !screen.a || !screen.d) return null;
  const box = overlay.getBoundingClientRect(), inverse = screen.inverse();
  const min = new DOMPoint(box.left-5,box.top-5).matrixTransform(inverse);
  const max = new DOMPoint(box.right+5,box.bottom+5).matrixTransform(inverse);
  const {x,y,k} = state.pan;
  return {x:(min.x-x)/k, y:(min.y-y)/k, width:(max.x-min.x)/k, height:(max.y-min.y)/k};
}

graphKeyToggle.addEventListener('click', () => {
  graphKeyPreference = graphKeyToggle.getAttribute('aria-expanded') !== 'true';
  render();
});

function fitGraphSurface() {
  const pane = $('#graph-pane');
  if (pane.hidden || !pane.clientHeight) return;
  const inset = graphSurface.getBoundingClientRect().top - pane.getBoundingClientRect().top + pane.scrollTop;
  const footer = $('.graph-bottom').offsetHeight;
  const available = Math.floor(pane.clientHeight - inset - footer - 2) + 'px';
  if (graphSurface.style.getPropertyValue('--available-plot-space') !== available)
    graphSurface.style.setProperty('--available-plot-space', available);
}
const graphSpaceObserver = new ResizeObserver(fitGraphSurface);
// The disclosure can add several rows at once. Resize in the same input
// event so there is no frame with the graph extending below the pane.
$('#show-graph-settings').addEventListener('change',fitGraphSurface);
for (const region of ['#graph-pane','#graph-settings','.page-title','.graph-head','.graph-bottom'])
  graphSpaceObserver.observe($(region));

let pendingGraphResize;
new ResizeObserver(() => {
  clearTimeout(pendingGraphResize);
  pendingGraphResize = setTimeout(() => {
    if (!graphSurface.getClientRects().length || !graphSurface.clientWidth) return;
    const size = graphSurface.clientWidth+'x'+graphSurface.clientHeight;
    if (size !== (state.mode === 'proof' ? proofSurfaceSize : mixedSurfaceSize)) render();
  }, 100);
}).observe(graphSurface);
