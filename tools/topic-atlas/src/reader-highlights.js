// Fixed for this edition. IDs link directly to manuscript passages.
const readingHighlights=Object.freeze([
  ["c:C2.1.2","How can a pure joint record give definite local outcomes and consistent probabilities at every earlier step?"],
  ["c:G013","Two inverse actions connect a difference of paths to a loop defect. Why must their ranges agree?"],
  ["s:I.1(ii):subitem","An arbitrarily small rotation can double the support. The key is that every old matrix acts identically on both copies."],
  ["s:I.2(vi):subitem","Compare the corner, its history and the underlying support. Their ranks grow as 1, k + 1 and 2ᵏ."],
  ["s:II.2(iii):subsection","Cancelling the aligned parent leaves four conjugates of one direction. The identity branch recovers it."],
  ["s:III.2:section","Follow curvature from several leaves to one event. Its conditional value is unique wherever the event has positive probability."],
  ["s:III.3(i):subsection","Orthogonality turns the overlap of a realized outcome with its predecessor into a positive squared norm. This fixes the polar phase."],
  ["s:IV.4(viii)(e) / Theorem:theorem","Two ways of contracting one operator product explain why the sector quadratics add up exactly."],
  ["s:IV.4(viii)(f) / Theorem:theorem","Vary one angle to turn five sectors into three while preserving every branch value and the total quadratic."],
  ["s:V.5(iv) / Theorem:theorem","A conservation law becomes a graph test. The weights must agree across every nonzero comparison block."]
].map(Object.freeze));

// Include the path to a highlighted theorem in the overview even when
// its last few levels would otherwise be folded into a parent heading.
const readingHighlightPath=new Set(readingHighlights.flatMap(([id])=>ancestors(id).map(n=>n.id)));

// The glow rides on the same SVG transform as the star, including during
// dragging. No added force, hit area or per-frame work.
function paintReadingHighlights() {
  const nodes=$('#nodes');
  nodes.querySelectorAll('.reading-glow').forEach(el=>el.remove());
  if(!$('#show-highlights').checked)return;
  const defs=$('#graph defs');
  if(!defs.querySelector('#reading-gold')) {
    const glow=svgEl('radialGradient',{id:'reading-gold'});
    for(const [offset,alpha] of [[0,1],[.35,.96],[.65,.57],[1,0]])
      glow.append(svgEl('stop',{offset,'stop-color':'#ffce22','stop-opacity':alpha}));
    defs.append(glow);
  }
  for(const [id] of readingHighlights) {
    const node=nodes.querySelector('.mixed-node[data-id="'+CSS.escape(id)+'"]');
    if(!node)continue;
    const r=Number(node.dataset.radius);
    const halo=svgEl('g',{class:'reading-glow','aria-hidden':true,'pointer-events':'none'});
    halo.append(svgEl('circle',{r:Math.max(32,r*3.7),fill:'url(#reading-gold)'}),
      svgEl('circle',{r:r+5,fill:'none',stroke:'#c58e12','stroke-opacity':.78,'stroke-width':1.6}));
    node.prepend(halo);
  }
}
