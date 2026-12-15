function isMixedView() {
  return state.mode !== 'proof';
}

function updateObjectControls() {
  if (!isMixedView()) updateGraphTips(null);
  graphKey.hidden = state.mode === 'proof' || !isMixedView();
  $('#object-controls').hidden = state.mode === 'proof';
  $('#network-labels option[value="landmarks"]').textContent = isMixedView() ? 'Top headings' : 'Five part headings';
  const headings = $('#show-solution-headings').checked || $('#show-challenge-headings').checked;
  $('#mapping-control').hidden = !headings || !$('#show-lean-objects').checked;
  $('#cross-control').hidden = !$('#show-solution-headings').checked || !$('#show-challenge-headings').checked;
}

for (const input of document.querySelectorAll('#object-controls input')) {
  input.addEventListener('change', fitGraph);
}

$('#export-overview').addEventListener('click', async () => {
  const xml = JSON.parse($('#overview-master').textContent);
  const artboard = new DOMParser().parseFromString(xml, 'image/svg+xml').documentElement;
  const box = artboard.getAttribute('viewBox').split(/\s+/).map(Number);
  await downloadFigure(xml, box[2], box[3], 'png', 'quantum-frames-five-part-overview');
});

function setupMixedPlot(scene) {
  const svg = $('#graph');
  svg.setAttribute('data-figure','mixed-network');
  fitGraphSurface();
  // Measure the unconstrained surface before reserving the compact tip row.
  // The previous row must not decide whether the next one fits.
  graphTips.classList.remove('below');
  updateGraphKey(scene);
  updateGraphTips(scene);
  const pixelWidth = graphSurface.clientWidth || 460, pixelHeight = graphSurface.clientHeight || 480;
  mixedSurfaceSize = pixelWidth+'x'+pixelHeight;
  const width = 2*pixelWidth, height = 2*pixelHeight, viewBox = '0 0 '+width+' '+height;
  removeFigureFrame(svg);
  const viewport = $('#viewport');
  let plot = svg.querySelector('#figure-plot');
  if (!plot) {
    plot = svgEl('svg', {id:'figure-plot', overflow:'hidden'});
    viewport.replaceWith(plot);
    plot.append(viewport);
  }
  for (const [name,value] of Object.entries({
    x:0,y:0,width,height,viewBox
  })) plot.setAttribute(name,value);
  svg.setAttribute('viewBox',viewBox);
  svg.style.maxHeight='none';
  svg.style.minHeight='0';
  const background=[...svg.children].find(el=>el.localName==='rect');
  background.setAttribute('width',width);
  background.setAttribute('height',height);
  background.setAttribute('fill',svg.querySelector('#network-paper')?'url(#network-paper)':'#faf9f3');
  let landscape = viewport.querySelector('#network-landscape');
  if (!landscape) {
    landscape = svgEl('g',{id:'network-landscape'});
    viewport.prepend(landscape);
  }
  landscape.replaceChildren();
  movePlot();
  return {svg,plot,viewport,edges:$('#edges'),nodes:$('#nodes'),landscape,width,height};
}

const objectLegend = {
  solution: ['Solution headings',solutionInks.I],
  challenge: ['Challenge headings',mixedPalette.challenge],
  lean: ['Mapped Lean objects',mixedPalette.lean]
};
const linkLegend = [
  ['mapping','Heading to Lean object','#ad7950','7 4'],
  ['hierarchy','Heading hierarchy','#62786d',''],
  ['proof-use','Theorem use','#557d76',''],
  ['shared-support','Shared support','#557d76','4 5'],
  ['definition-use','Definition use','#557d76',''],
  ['compiler route','Challenge to Solution',mixedPalette.route,'.6 5.6'],
  ['lean-body','Lean body dependency','#496078',''],
  ['lean-type','Lean type dependency','#496078','2 3']
];

function drawMixedExportFrame(svg,scene) {
  svg.setAttribute('viewBox','0 0 2940 1780');
  const background = [...svg.children].find(el=>el.localName==='rect');
  background.setAttribute('width',2940);
  background.setAttribute('height',1780);
  const plot = svg.querySelector('#figure-plot');
  for (const [key,value] of Object.entries({x:65,y:210,width:2220,height:1425})) plot.setAttribute(key,value);
  drawFigureFrame(svg,{...scene,width:2400,height:1600});
  const frame=svg.querySelector('#figure-frame');
  const enabled = Object.keys(scene.settings || {}).filter(key => scene.settings[key]);
  const subtitles = {
    solution: 'Solution headings and their document hierarchy',
    challenge: 'The challenge headings and their document hierarchy',
    lean: 'Mapped Lean declarations and their direct dependencies',
    'solution,challenge': 'The challenge and solution headings with recorded support links'
  };
  frame.querySelectorAll(':scope > text')[1].textContent = subtitles[enabled.join(',')] || 'Document headings and their mapped Lean declarations';
  const key=frame.querySelector('#figure-key');
  key.replaceChildren();
  const left=2360,right=2806,ink='#334c48',quiet='#586e67';
  function textAt(x,y,content,size,attrs={}) {
    key.append(svgEl('text',{x,y,fill:ink,'font-size':size,...attrs},content));
  }
  function section(y,content) {
    textAt(left,y,content,20,{'font-weight':650,'letter-spacing':2.5,fill:quiet});
  }
  const counts=Object.fromEntries(Object.keys(objectLegend).map(kind=>[kind,0]));
  for (const node of scene.nodes) counts[node.kind]++;
  textAt(left,364,'Reading the graph',44,{'font-family':'Georgia,serif'});
  section(453,'OBJECTS IN VIEW');
  let y=522;
  for (const [kind,[name,colour]] of Object.entries(objectLegend)) {
    if (!counts[kind]) continue;
    const cx=left+13,cy=y-9;
    if (kind==='solution' || kind==='challenge') {
      const star=svgEl('g',{transform:'translate('+cx+' '+cy+')'});
      drawHeadingStar(star,kind,colour,12,true);
      key.append(star);
    }
    if (kind==='lean') key.append(svgEl('path',{d:`M ${cx} ${cy-12} l 12 12 -12 12 -12 -12 Z`,fill:colour}));
    textAt(left+45,y,name,26);
    textAt(right,y,counts[kind],26,{'text-anchor':'end'});
    y+=60;
  }
  if (counts.solution) {
    y+=34;
    section(y,'SOLUTION PARTS');
    y+=48;
    PRESENTATION.parts.forEach((part,i)=>{
      if (!scene.nodes.some(n=>n.kind==='solution' && n.part===part.id)) return;
      const x=left+4+i*86;
      key.append(svgEl('circle',{cx:x+9,cy:y-8,r:8,fill:solutionInks[part.id]}));
      textAt(x+25,y,part.id,24);
    });
  }
  const visibleKinds=new Set(scene.edges.map(edge=>edge.kind));
  if (visibleKinds.has('shared-use')) visibleKinds.add('shared-support');
  if (visibleKinds.size) {
    y+=62;
    section(y,'CONNECTIONS');
    for (const [kind,name] of linkLegend) {
      if (!visibleKinds.has(kind)) continue;
      const edge=scene.edges.find(e=>e.kind===kind || (kind==='shared-support' && e.kind==='shared-use'));
      const [colour,dash]=mixedEdgeStyle(edge,scene.map.get(edge.source),scene.map.get(edge.target));
      y+=61;
      key.append(svgEl('line',{x1:left,x2:left+59,y1:y-8,y2:y-8,stroke:colour,
        'stroke-width':kind==='mapping'?3.5:2.5,'stroke-linecap':'round','stroke-dasharray':dash||'none'}));
      textAt(left+82,y,name,25);
    }
  }
  key.append(svgEl('line',{x1:left,x2:right,y1:1433,y2:1433,stroke:'#c4cbc0'}));
  textAt(left,1490,scene.nodes.length.toLocaleString()+' objects',34,{'font-weight':600});
  textAt(left,1535,scene.edges.length.toLocaleString()+' displayed connections',24);
  if (scene.subset) textAt(left,1580,scene.nodes.filter(n=>n.challengeUse).length+' objects highlighted',24);
}

function mixedViewTitle() {
  const solution = $('#show-solution-headings').checked;
  const challenge = $('#show-challenge-headings').checked;
  const lean = $('#show-lean-objects').checked;
  if (solution && challenge) return lean ? 'Challenge, Solution and Lean' : 'Challenge and Solution';
  if (!solution && !challenge) return lean ? 'Lean declarations' : 'Heading network';
  return (solution ? 'Solution' : 'Challenge') + (lean ? ' and Lean' : '');
}

function finishMixedFrame(scene) {
  const title = $('#graph-title');
  title.textContent = state.graphBranch ? graphBranchTitle() : mixedViewTitle();
  title.closest('.graph-head').classList.toggle('repeated-title', title.textContent === $('#selection-title').textContent);
  $('#graph-count').textContent=scene.nodes.length.toLocaleString()+(scene.nodes.length===1 ? ' node' : ' nodes');
  $('#layout-note').textContent = scene.edges.some(e => e.kind === 'mapping') ? 'Dashed gold lines link headings to Lean.' : '';
  $('#legend').replaceChildren();
  $('#graph-hint').textContent='Drag to pull · double-click to expand · drag the background to pan';
}
