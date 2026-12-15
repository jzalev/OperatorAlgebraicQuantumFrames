/* Reader-facing graph: exact document titles, explicit category clusters.
 * Code identifiers never label a node in this view.
 */
function headingText(text) {
  const formula = (_, parens, dollars) => (parens ?? dollars)
    .replace(/\^(?:\{\\dagger\}|\\dagger)\s*/g, '†')
    .replace(/\\times\s*/g, '×')
    .replace(/\\(?:mathrm|mathbf|mathbb|mathcal)\s*\{([^}]+)\}/g, '$1');
  return String(text).replace(/\\\((.*?)\\\)|\$([^$\n]+)\$/g, formula);
}

function headingVisible(node) {
  if (node.kind === 'root') return true;
  if (node.scope === 'challenge') return state.headingDetail === 'all' || node.kind === 'heading';
  if (['part', 'setup', 'section'].includes(node.kind)) return true;
  if (state.headingDetail === 'subsections') return ['subsection', 'subitem', 'unnumbered_subheading'].includes(node.kind);
  if (state.headingDetail === 'all') return true;
  return node.parent === state.selected;
}

function headingTopicGraph() {
  const all = descendants(state.selected);
  const rows = all.filter(n => headingVisible(n) || n.id === state.selected);
  const ids = new Set(rows.map(n => n.id));
  const edges = DATA.edges.filter(e => e.kind === 'contains' && ids.has(e.source) && ids.has(e.target));
  return {
    nodes: rows.map(n => ({ ...n, graphKind: 'topic' })), edges,
    title: topics.get(state.selected).kind === 'root' ? 'Document headings, grouped by their source parts' : 'Headings and topics within the selected section',
    note: 'Colours and enclosing clusters follow the existing document parts. Lines show heading hierarchy; they do not assert mathematical dependence.'
  };
}

function headingChallengeGraph() {
  const raw = challengeGraph();
  if (state.headingDetail === 'all') return raw;
  const included = new Map();
  const reduced = new Map();
  function sectionNode(id) {
    let node = topics.get(id);
    while (node && !['root', 'part', 'setup', 'section', 'heading'].includes(node.kind)) node = topics.get(node.parent);
    return node;
  }
  for (const node of raw.nodes) {
    if (['root', 'part', 'setup', 'section', 'heading'].includes(node.kind)) included.set(node.id, node);
  }
  for (const route of raw.edges.filter(e => e.kind === 'compiler route')) {
    const source = sectionNode(route.source), target = sectionNode(route.target);
    if (!source || !target) continue;
    included.set(source.id, source); included.set(target.id, target);
    const key = source.id + '|' + target.id;
    if (!reduced.has(key)) reduced.set(key, { source: source.id, target: target.id, kind: 'compiler route', routes: 0 });
    reduced.get(key).routes += 1;
  }
  const edges = DATA.edges.filter(e => e.kind === 'contains' && included.has(e.source) && included.has(e.target));
  edges.push(...reduced.values());
  return { nodes: [...included.values()], edges,
    title: 'Challenge headings and their recorded supporting solution sections',
    note: 'Dashed links aggregate the existing annotated compiler routes at heading level. They are supporting routes, not complete coverage judgments.' };
}

function headingCategory(node) {
  const key = node.scope === 'challenge' ? (node.part || 'Outline') : (node.part || 'Setup');
  const source = DATA.nodes.find(n => n.scope === node.scope &&
    (node.scope === 'solution' ? ['part', 'setup'].includes(n.kind) && n.number === key : n.kind === 'heading' && n.number === key));
  return { key: node.scope + ':' + key, source, number: source ? displayNumber(source) : key,
    title: source ? source.title : 'Document outline', color: colors[key] || '#8b9b90', scope: node.scope };
}

function wrapHeading(text, width, fontSize) {
  const words = headingText(text).split(/\s+/), lines = [];
  const max = Math.max(18, Math.floor(width / (fontSize * 0.51)));
  let current = '';
  for (const word of words) {
    if (current && current.length + word.length + 1 > max) { lines.push(current); current = ''; }
    current += (current ? ' ' : '') + word;
  }
  if (current) lines.push(current);
  return lines.length ? lines : [''];
}

function headingSvgText(parent, lines, x, y, fontSize, fill, weight = 400, family = 'Segoe UI,Arial,sans-serif') {
  const text = svgEl('text', { x, y, style: `font:${weight} ${fontSize}px ${family};fill:${fill};stroke:none` });
  lines.forEach((line, i) => text.append(svgEl('tspan', { x, dy: i ? fontSize * 1.33 : 0 }, line)));
  parent.append(text);
  return text;
}

function drawHeadingGraph(graph) {
  const svg = $('#graph'), edgeLayer = $('#edges'), nodeLayer = $('#nodes');
  edgeLayer.replaceChildren(); nodeLayer.replaceChildren();
  const clusters = new Map();
  for (const node of graph.nodes) {
    if (node.kind === 'root') continue;
    const category = headingCategory(node);
    if (!clusters.has(category.key)) clusters.set(category.key, { ...category, items: [] });
    if (!category.source || node.id !== category.source.id) clusters.get(category.key).items.push(node);
  }
  if (!clusters.size) {
    for (const n of graph.nodes.filter(n => n.kind !== 'root')) clusters.set(n.id, { ...headingCategory(n), items: [n] });
  }
  const groups = [...clusters.values()];
  const columns = groups.length === 1 ? 1 : 2;
  const width = 1600, margin = 40, gap = 40;
  const panelWidth = (width - margin * 2 - gap * (columns - 1)) / columns;
  const positions = new Map();
  for (const group of groups) {
    group.titleLines = wrapHeading(group.title, panelWidth - 84, 25);
    group.headerHeight = 58 + group.titleLines.length * 34;
    let cursor = group.headerHeight + 16;
    for (const n of group.items) {
      const depth = Math.min(3, ancestors(n.id).filter(a => a.scope === n.scope).length - 2);
      const indent = Math.max(0, depth - 1) * 18;
      const lines = wrapHeading(n.title, panelWidth - 154 - indent, 19);
      const height = 44 + lines.length * 26;
      n.headingBox = { top: cursor, height, indent, lines };
      cursor += height + 12;
    }
    group.height = Math.max(cursor + 14, group.headerHeight + 70);
  }
  let rowY = 100;
  for (let i = 0; i < groups.length; i += columns) {
    const row = groups.slice(i, i + columns);
    row.forEach((group, col) => { group.x = margin + col * (panelWidth + gap); group.y = rowY; });
    rowY += Math.max(...row.map(g => g.height)) + gap;
  }
  const height = Math.max(850, rowY + 52);
  svg.setAttribute('viewBox', `0 0 ${width} ${height}`);
  svg.style.maxHeight = 'none'; svg.style.minHeight = '0';
  const background = [...svg.children].find(e => e.tagName === 'rect');
  if (background) { background.setAttribute('width', width); background.setAttribute('height', height); }
  $('#viewport').setAttribute('transform', `translate(${state.pan.x},${state.pan.y}) scale(${state.pan.k})`);
  for (const group of groups) {
    const x = group.x, y = group.y;
    edgeLayer.append(svgEl('rect', { x, y, width: panelWidth, height: group.height, rx: 18, fill: '#ffffff', 'fill-opacity': .82, stroke: group.color, 'stroke-opacity': .35, 'stroke-width': 1.6 }));
    edgeLayer.append(svgEl('rect', { x, y, width: panelWidth, height: group.headerHeight, rx: 18, fill: group.color, 'fill-opacity': .09 }));
    edgeLayer.append(svgEl('rect', { x: x + 1, y: y + group.headerHeight - 14, width: panelWidth - 2, height: 14, fill: group.color, 'fill-opacity': .09 }));
    const head = svgEl('g', { class: 'node heading-topic category-node', 'data-id': group.source?.id || '', tabindex: 0, role: 'button' });
    headingSvgText(head, [group.number], x + 32, y + 32, 15, group.color, 650);
    headingSvgText(head, group.titleLines, x + 32, y + 66, 25, '#253a39', 400, 'Georgia,serif');
    head.append(svgEl('circle', { cx: x + panelWidth - 33, cy: y + 33, r: 7, fill: group.color }));
    nodeLayer.append(head);
    const hub = { x: x + 25, y: y + group.headerHeight + 6 };
    if (group.source) positions.set(group.source.id, hub);
    if (group.source) { head.onclick = () => inspect(group.source.id); head.ondblclick = () => select(group.source.id, 'topics'); }
    for (const node of group.items) {
      const box = node.headingBox, bx = x + 54 + box.indent, by = y + box.top;
      const bw = panelWidth - 82 - box.indent;
      const anchor = { x: bx - 13, y: by + 27, right: bx + bw, boxX: bx, boxY: by, boxWidth: bw };
      positions.set(node.id, anchor);
      const g = svgEl('g', { class: 'node heading-topic' + (node.id === state.selected ? ' active' : ''), 'data-id': node.id, tabindex: 0, role: 'button', 'aria-label': displayNumber(node) + ': ' + headingText(node.title) });
      g.append(svgEl('rect', { x: bx, y: by, width: bw, height: box.height, rx: 8, fill: '#fffefa', stroke: node.id === state.selected ? group.color : '#e1e6df', 'stroke-width': node.id === state.selected ? 2.5 : 1 }));
      g.append(svgEl('circle', { cx: anchor.x, cy: anchor.y, r: 4.5, fill: group.color }));
      headingSvgText(g, [displayNumber(node)], bx + 16, by + 23, 13, group.color, 650);
      headingSvgText(g, box.lines, bx + 16, by + 49, 19, '#253a39');
      g.append(svgEl('title', {}, displayNumber(node) + ' · ' + headingText(node.title)));
      g.onclick = () => { inspect(node.id); highlight(node.id); };
      g.ondblclick = () => select(node.id, 'topics');
      g.onkeydown = e => { if (e.key === 'Enter') select(node.id, 'topics'); };
      nodeLayer.append(g);
    }
  }
  // Hierarchy connectors stay within their category cluster. Cross-document
  // support routes are a separate dashed layer and never become hierarchy links.
  for (const edge of graph.edges) {
    const a = positions.get(edge.source), b = positions.get(edge.target);
    if (!a || !b) continue;
    if (edge.kind === 'contains') {
      const group = headingCategory(topics.get(edge.target));
      const bend = Math.min(a.x, b.x) - 7;
      edgeLayer.append(svgEl('path', { d: `M${a.x} ${a.y}H${bend}V${b.y}H${b.x}`, fill: 'none', stroke: group.color, 'stroke-opacity': .48, 'stroke-width': 1.5 }));
    } else {
      const ax = a.right || a.x, bx = b.boxX || b.x;
      edgeLayer.append(svgEl('path', { d: `M${ax} ${a.y}C${ax + 80} ${a.y},${bx - 80} ${b.y},${bx} ${b.y}`, fill: 'none', stroke: '#b48c54', 'stroke-width': 2, 'stroke-opacity': .55, 'stroke-dasharray': '7 5' }));
    }
  }
  $('#graph-hint').textContent = 'Full heading titles · click to inspect · double-click to expand a section';
  $('#layout-note').textContent = 'Clustered by existing document parts';
}

async function exportCurrentGraph(format = 'svg') {
  const original = $('#graph'), clone = original.cloneNode(true);
  clone.setAttribute('xmlns', NS);
  if (original.dataset.figure === 'mixed-network') drawMixedExportFrame(clone,state.mixedScene);
  const box = clone.viewBox.baseVal;
  if (state.mode==='proof') {
    const {width,height}=box;
    clone.style.removeProperty('opacity');
    box.width=Math.max(width+48,860);
    box.height=height+138;
    const background=clone.querySelector(':scope > rect');
    background.setAttribute('width',box.width);
    background.setAttribute('height',box.height);
    background.setAttribute('fill','#faf9f5');
    const plot=svgEl('svg',{x:(box.width-width)/2,y:86,width,height,overflow:'hidden'});
    const viewport=clone.querySelector('#viewport');
    viewport.replaceWith(plot);
    plot.append(viewport);
  }
  clone.setAttribute('width', box.width); clone.setAttribute('height', box.height);
  clone.querySelector('defs').append(svgEl('style', {}, '.edge{stroke:#aebdb7;stroke-opacity:.35;stroke-width:1;fill:none}.route{stroke:#b58f58;stroke-dasharray:4 4}.body{stroke:#5d9796}.type{stroke-dasharray:2 3;stroke:#9a8aaf}.node:not(.heading-topic) text{font:11px Arial;fill:#344a46;paint-order:stroke;stroke:#fdfcf8;stroke-width:4}.key-label{font-weight:bold}'));
  if(state.mode==='proof'){
    const selected=topics.get(state.selected);
    const label=state.graphBranch ? graphBranchTitle() : selected.kind==='root'
      ? (selected.scope==='solution' ? 'Solution' : 'Challenge') : displayNumber(selected)+' · '+headingText(selected.title);
    const measure=document.createElement('canvas').getContext('2d');
    measure.font='27px Georgia,serif';
    headingSvgText(clone,[fitMixedLine(label,measure,box.width-80)],40,35,27,'#253a39',400,'Georgia,serif');
    headingSvgText(clone,['Lean implementation · '+$('#depth').selectedOptions[0].text],40,65,16,'#75817f');
    headingSvgText(clone,['Topic & proof atlas · '+new Date(DATA.meta.built_at_utc).toISOString().slice(0,10)+
      ' · Compiler type and proof-body dependencies.'],40,box.height-20,14,'#75817f');
  }
  const xml = new XMLSerializer().serializeToString(clone);
  const filename = state.selected.replace(/[^a-z0-9]/gi, '-') + '-' + (state.mode === 'topics' ? 'headings' : state.mode);
  return downloadFigure(xml, box.width, box.height, format, filename);
}

async function downloadFigure(xml, width, height, format, filename) {
  const svgBlob = new Blob([xml], { type: 'image/svg+xml' });
  let output = svgBlob;
  if (format === 'png') {
    const source = URL.createObjectURL(svgBlob);
    try {
      const image = new Image();
      image.src = source; await image.decode();
      const scale = Math.min(2, Math.sqrt(24000000 / (width * height)));
      const canvas = document.createElement('canvas');
      canvas.width = Math.round(width * scale); canvas.height = Math.round(height * scale);
      const context = canvas.getContext('2d');
      context.fillStyle = '#faf9f5'; context.fillRect(0, 0, canvas.width, canvas.height);
      context.drawImage(image, 0, 0, canvas.width, canvas.height);
      output = await new Promise(resolve => canvas.toBlob(resolve, 'image/png'));
      if (!output) throw new Error('PNG export failed');
    } finally { URL.revokeObjectURL(source); }
  }
  const url = URL.createObjectURL(output);
  const link = document.createElement('a'); link.href = url;
  link.download = filename + '.' + format;
  link.click(); setTimeout(() => URL.revokeObjectURL(url), 3000);
}
