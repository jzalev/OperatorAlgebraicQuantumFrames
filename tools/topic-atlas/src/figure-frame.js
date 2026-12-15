/* Fixed editorial furniture for the exported figure and the live graph. The
 * viewport can pan independently. Counts reflect the active depth and layers.
 */
function removeFigureFrame(svg) {
  svg.querySelector('#figure-frame')?.remove();
}

function drawFigureFrame(svg, scene, options = {}) {
  removeFigureFrame(svg);
  const face = '"Segoe UI", Arial, sans-serif';
  const ink = '#233b39';
  const bodyInk = '#3f5451';
  const quietInk = '#596d68';
  const ruleInk = '#c4cbc0';
  const parts = options.parts || PRESENTATION.parts;
  const topicCount = scene.nodes.length;
  const counts = new Map();
  for (const node of scene.nodes) {
    counts.set(node.part, (counts.get(node.part) || 0) + 1);
  }

  const frame = svgEl('g', {
    id: 'figure-frame',
    role: 'group',
    'aria-label': 'Figure title, reading key and displayed topic counts',
    transform: 'scale(' + scene.width / 2400 + ' ' + scene.height / 1600 + ')',
    'font-family': face,
    fill: ink,
    'pointer-events': 'none'
  });
  svg.append(frame);

  function label(parent, x, y, value, size, attrs = {}) {
    parent.append(svgEl('text', { x, y, 'font-size': size, ...attrs }, value));
  }
  function rule(parent, x1, x2, y) {
    parent.append(svgEl('line', { x1, x2, y1: y, y2: y, stroke: ruleInk, 'stroke-width': 1.4 }));
  }
  function section(parent, x, y, value) {
    label(parent, x, y, value, 20, {
      'font-weight': 650, 'letter-spacing': 2.5, fill: quietInk
    });
  }

  const serif = 'Georgia, "Times New Roman", serif';
  label(frame, 130, 111, 'Operator-algebraic quantum frames', 73, {
    'font-family': serif, 'letter-spacing': -1.2
  });
  label(frame, 134, 166,
    scene.subset ? 'Challenge support across the five-part solution' : 'The five-part solution and its recorded Lean dependencies',
    32, { fill: bodyInk });
  rule(frame, 134, 2806, 213);

  const key = svgEl('g', { id: 'figure-key', role: 'group', 'aria-label': 'Reading the graph' });
  frame.append(key);
  // Room on either side of the rule lets the graph and key read as two scales
  // of information, while the page retains a continuous paper background.
  key.append(svgEl('line', {
    x1: 2308, x2: 2308, y1: 324, y2: 1588, stroke: ruleInk, 'stroke-width': 1.2
  }));
  const left = 2360;
  const right = 2806;
  label(key, left, 364, 'Reading the graph', 44, { 'font-family': serif });

  section(key, left, 453, 'SOLUTION PARTS');
  label(key, right, 453, 'Topics', 22, { 'text-anchor': 'end', fill: quietInk });
  rule(key, left, right, 474);
  parts.forEach((part, i) => {
    const y = 523 + 52 * i;
    key.append(svgEl('circle', { cx: left + 12, cy: y - 9, r: 10, fill: part.color }));
    label(key, left + 42, y, 'Part ' + part.id, 28, { fill: bodyInk });
    label(key, right, y, counts.get(part.id) || 0, 27, {
      'text-anchor': 'end', fill: bodyInk, style: 'font-variant-numeric:tabular-nums'
    });
  });

  section(key, left, 829, 'HEADING DEPTH');
  // This legend reproduces the actual radii, including when a presentation
  // changes its radius scale. The caption clarifies which end is the part.
  for (let depth = 1; depth <= 5; depth++) {
    const x = left + 14 + (depth - 1) * 84;
    key.append(svgEl('circle', {
      cx: x, cy: 886, r: PRESENTATION.radii[depth], fill: bodyInk
    }));
    label(key, x, 932, String(depth), 23, { 'text-anchor': 'middle', fill: quietInk });
  }
  label(key, left, 986, 'Part headings have the largest dots.', 23, { fill: bodyInk });

  section(key, left, 1090, 'CONNECTIONS');
  const kinds = new Set(scene.edges.map(edge => edge.kind));
  const samples = [];
  if (kinds.has('proof-use')) samples.push(['Theorem use', '', 3]);
  if (kinds.has('definition-use')) samples.push(['Definition use', '', 1.4]);
  if (kinds.has('shared-support') || kinds.has('shared-use')) samples.push(['Shared formal support', '7 8', 2.2]);
  if (kinds.has('hierarchy')) samples.push(['Heading hierarchy', '1 7', 2.2]);
  let y = 1150;
  for (const [name, dash, width] of samples) {
    key.append(svgEl('path', {
      d: 'M' + left + ' ' + (y - 8) + 'h62', fill: 'none',
      stroke: bodyInk, 'stroke-width': width, 'stroke-linecap': 'round',
      'stroke-dasharray': dash || 'none'
    }));
    label(key, left + 84, y, name, 26, { fill: bodyInk });
    y += 50;
  }
  if (!samples.length) {
    label(key, left, y, 'All connection layers are hidden.', 23, { fill: quietInk });
  } else if (kinds.has('proof-use') || kinds.has('shared-use') || kinds.has('shared-support')) {
    label(key, left, y + 14, 'Thicker links collect more', 23, { fill: quietInk });
    label(key, left, y + 47, 'recorded support routes.', 23, { fill: quietInk });
  }

  rule(key, left, right, 1488);
  label(key, left, 1541, topicCount.toLocaleString('en-US') + ' topics', 33, { 'font-weight': 600 });
  label(key, left, 1585, scene.edges.length.toLocaleString('en-US') + ' displayed connections', 24, { fill: bodyInk });
  if (scene.subset) {
    const highlighted = scene.nodes.filter(node => node.challengeUse).length;
    label(key, left, 1629, highlighted + ' topics highlighted', 24, { fill: bodyInk });
  }
}
