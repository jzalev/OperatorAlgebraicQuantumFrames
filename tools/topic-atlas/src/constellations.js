/* Each curated entry is [diagram, TeX excerpt, reading cue], indexed by its
 * existing manuscript anchor. No per-view keyword matching or font requests. */
const artData=JSON.parse($('#constellation-data').textContent);
const artMode=$('#art-mode');
const artCache=new Map();
const artPalettes={
  '#ce7932':['#9a5221','#926e41'], '#b65a25':['#9d4126','#bf772b'], '#a04120':['#823647','#c28b46'],
  '#147f86':['#14696c','#294679'], '#6751a3':['#463783','#a64b79'], '#3487b3':['#195787','#17958a'],
  '#168062':['#146250','#74a144'], '#38599c':['#24387c','#7161ad']
};
function artColours(node) {
  const color=mixedColor(node);
  return artPalettes[color] || [color,node.kind==='solution'?'#2c8d99':'#cb983e'];
}

// A six-ray compass for the Challenge and a four-ray star for the Solution.
// The single circle is a gradient halo and a generous pointer target.
function drawHeadingStar(group, kind, ink, r, key=false) {
  const warm=kind==='challenge', spokes=warm ? 6 : 4;
  const gradient='pole-'+ink.slice(1);
  if(!key) {
    if (!document.getElementById(gradient)) {
      const grad=svgEl('radialGradient',{id:gradient});
      for(const [offset,color,opacity] of [['0%','#fffef8',1],['44%','#fffef8',.95],['66%',ink,.15],['100%',ink,0]])
        grad.append(svgEl('stop',{offset,'stop-color':color,'stop-opacity':opacity}));
      $('#graph defs').append(grad);
    }
    group.append(svgEl('circle',{r:r*1.25,fill:'url(#'+gradient+')','pointer-events':'all'}));
  }
  const large=r>=10;
  const p=(i,k)=>{
    const angle=i*2*Math.PI/spokes-Math.PI/2;
    const length=k*r*(!warm && Number.isInteger(i) && i%2===0 ? 1.09 : 1);
    return coord(Math.cos(angle)*length)+' '+coord(Math.sin(angle)*length);
  };
  let star='M'+p(0,1);
  for(let i=0;i<spokes;i++) {
    const t=warm?.48:.31;
    star+='C'+p(i,t)+' '+p(i+1,t)+' '+p(i+1,1);
  }
  const weight=large ? Math.max(1.85,.154*r) : Math.max(1.6,r*.29);
  if (large && !key) {
    const rr=coord(.79*r);
    const arc=svgEl('path',{d:'M-'+rr+' 0A'+rr+' '+rr+' 0 1 0 '+rr+' 0A'+rr+' '+rr+' 0 1 0 -'+rr+' 0',
      stroke:ink,fill:'#fffef8','fill-opacity':.64,'stroke-width':1.05,'stroke-opacity':.72});
    group.append(arc);
  }
  group.append(svgEl('path',{class:'atlas-star',d:star+'Z',fill:'#fffef7',stroke:ink,'stroke-linejoin':'round','stroke-width':weight}));
  if(large) group.append(svgEl('path',{d:'M0 -2.7L2.2 0 0 2.7 -2.2 0Z',fill:ink,stroke:'none'}));
}

function artDrawing(motif,ink,accent) {
  const key=motif+ink+accent;
  if(!artCache.has(key)) artCache.set(key,constellationArt(motif,ink,accent));
  return artCache.get(key);
}

// Keep glyph paths shared by all currently visible equations. The paths are
// part of the actual SVG and survive export, even without math fonts installed.
function artEquation(tex, colour, prefix, glyphs) {
  const [[x,y,w,h],inner]=artData.equations[tex];
  const markup=inner.replaceAll(/#cag-([\w-]+)/g,(_,name)=>{
    glyphs.add(name);return '#'+prefix+name;
  });
  const g=svgEl('g',{color:colour,transform:'translate('+coord(-x-w/2)+' '+coord(-y-h/2)+')'});
  g.innerHTML=markup;
  return {g,w,h};
}
function defineArtGlyphs(defs,glyphs,prefix) {
  for (const name of glyphs) defs.append(svgEl('path',{id:prefix+name,d:artData.shapes[name]}));
}
function artField(defs, prefix, primary, secondary) {
  for(const [suffix,color] of [['a',primary],['b',secondary]]) {
    const grad=svgEl('radialGradient',{id:prefix+suffix});
    for (const [at,a] of [[0,.085],[.56,.045],[1,0]])
      grad.append(svgEl('stop',{offset:at,'stop-color':color,'stop-opacity':a}));
    defs.append(grad);
  }
  const wash=svgEl('g',{'pointer-events':'none'});
  wash.append(svgEl('ellipse',{cx:92,cy:92,rx:145,ry:109,fill:'url(#'+prefix+'a)'}),
    svgEl('ellipse',{cx:161,cy:80,rx:108,ry:102,fill:'url(#'+prefix+'b)'}));
  return wash;
}

function constellationLayer(scene,layers) {
  const {landscape, width:w, height:h}=layers;
  landscape.setAttribute('pointer-events','none');
  landscape.setAttribute('aria-hidden','true');
  landscape.removeAttribute('opacity');
  landscape.classList.remove('art-hover');
  // Follow the document tree even if the hierarchy lines have been switched
  // off. Contextual links across books never become children of the focus.
  const headings=scene.nodes.filter(n=>n.kind!=='lean');
  const byId=new Map(headings.map(n=>[n.id,n]));
  const roots=headings.filter(n=>n.sourceKind==='root');
  const visibleChildren=new Map(headings.map(n=>[n.id,[]]));
  for(const n of headings)visibleChildren.get(n.parent)?.push(n);
  const defs=svgEl('defs',{}), prefix='plate-glyph-';
  const records=[], byHeading=new Map(), targets=new Map(), none=[];
  let currentLabels=[],currentFocus,active=none,hovered=null,previewOnly=false;
  const clamp=(v,low,high)=>Math.max(low,Math.min(high,v));
  const overlap=(a,b)=>Math.max(0,Math.min(a.x+a.w/2,b.x+b.w/2)-Math.max(a.x-a.w/2,b.x-b.w/2))*
    Math.max(0,Math.min(a.y+a.h/2,b.y+b.h/2)-Math.max(a.y-a.h/2,b.y-b.h/2));

  function register(node,layer,box) {
    const record={node,layer,box};
    records.push(record);
    if(!byHeading.has(node.id))byHeading.set(node.id,[]);
    byHeading.get(node.id).push(record);
  }
  function place({node,layer}) {
    const transform='translate('+coord(node.drawX??node.x)+' '+coord(node.drawY??node.y)+')';
    if(layer.getAttribute('transform')!==transform)layer.setAttribute('transform',transform);
  }
  function position() {
    for(const record of previewOnly ? active : records)place(record);
  }
  function drawing(node,width,leaf=false) {
    const [motif,,meaning]=artData.items[node.id];
    const [ink,accent]=artColours(node);
    const layer=svgEl('g',{class:'section-art','data-for':node.id,'data-motif':motif,
      'data-level':leaf ? 0 : 1,opacity:leaf ? .24 : .088});
    const picture=svgEl('g',{class:'section-drawing',transform:'scale('+width/240+') translate(-120 -90)'});
    const artwork=artDrawing(motif,ink,accent);
    const pen=Math.min(1,(510/width)**.65);
    picture.innerHTML=pen===1 ? artwork : artwork.replace(/stroke-width="([\d.]+)"/g,
      (_,size)=>'stroke-width="'+(Number(size)*pen).toFixed(2)+'"');
    picture.prepend(artField(defs,'bloom-'+records.length+'-',ink,accent));
    layer.append(svgEl('title',{},meaning),picture);
    register(node,layer);
  }

  // Size each child illustration by the spread of its visible branch.
  function drawChildren(first,primary) {
    const span=Math.min(w*.95,h*1.22,Math.sqrt(w*h));
    const twoBooks=roots.length>1 || headings.some(n=>n.kind!==headings[0].kind);
    const cap=span*(primary ? (twoBooks ? .63 : .78) : roots.length===1 ? .68 : .56);
    const nominal=cap*(primary ? .45 : .56);
    for(const node of first) {
      if(!artData.items[node.id])continue;
      const descendants=[...visibleChildren.get(node.id)];
      for(const n of descendants)descendants.push(...visibleChildren.get(n.id));
      const distances=descendants.map(n=>Math.hypot(n.x-node.x,(n.y-node.y)*4/3)).sort((a,b)=>a-b);
      const reach=distances[Math.floor(distances.length*.70)] || 0;
      const share=Math.sqrt((distances.length+1)/headings.length);
      const ceiling=Math.min(nominal*1.24,nominal*.86+share*span*.7);
      drawing(node,clamp(.36*nominal+1.28*reach,nominal*.44,ceiling));
    }
  }

  // Use cached SVG bounds. Choose a nearby blank space for each equation
  // once at layout time. Its offset follows its star during an animation.
  function drawEquations(second,labels,subject,leafWidth) {
    const glyphs=new Set();
    const avoid=labels.map(l=>({x:l.node.x+l.dx,y:l.node.y+l.dy,w:l.width+8,h:l.height+8}));
    for(const {x,y,width,height} of scene.overlays) {
      avoid.push({x:x+width/2,y:y+height/2,w:width,h:height});
    }
    if(!graphBack.hidden)avoid.push({x:95,y:38,w:190,h:76});
    const branches=scene.edges.filter(e=>e.kind==='hierarchy').map(e=>[scene.map.get(e.source),scene.map.get(e.target)]);
    const baseEm=clamp(Math.sqrt(w*h/Math.max(16,second.length))*.116,16,34);
    const items=[];
    for(const node of subject ? [subject,...second] : second) {
      const tex=artData.items[node.id]?.[1];
      if(!tex || !artData.equations[tex])continue;
      const eq=artEquation(tex,artColours(node)[0],prefix,glyphs);
      const featured=node===subject;
      const em=featured ? (leafWidth ? clamp(Math.min(w,h)*.07,36,68) : clamp(baseEm*1.45,32,48)) : baseEm;
      const maxWidth=featured ? w*(leafWidth ? .76 : .52) : Math.min(w*.25,em*8.1);
      const scale=Math.min(em/1000,maxWidth/eq.w,em*1.6/eq.h);
      items.push({node,tex,eq,scale,em,featured});
    }
    // Reserve the focus equation's space before arranging the grandchildren.
    items.sort((a,b)=>Number(b.featured)-Number(a.featured)||b.eq.w*b.scale-a.eq.w*a.scale);
    for(const {node,tex,eq,scale,em,featured} of items) {
      const radius=em*6;
      const near=p=>Math.abs(p.x-node.x)<radius+eq.w*scale && Math.abs(p.y-node.y)<radius+eq.h*scale;
      const dots=scene.nodes.filter(near);
      const lines=branches.filter(([a,b])=>near(a)||near(b));
      let best,cost=Infinity;
      function trySize(factor,search) {
        const size=scale*factor;
        const bw=eq.w*size+Math.min(12,em*.4),bh=eq.h*size+Math.min(10,em*.34);
        const smaller=(1-factor)*4;
        if(smaller>=cost)return;
        const clearance=featured && leafWidth ? leafWidth*.375+bh/2+em*.34 : 0;
        function test(dx,dy) {
          const x=clamp(node.x+dx,bw/2+6,w-bw/2-6);
          const y=clamp(node.y+dy,bh/2+6,h-bh/2-6);
          const box={x,y,w:bw,h:bh};
          let score=smaller+Math.hypot(x-node.x,Math.abs(y-node.y)-clearance)/(em*2.7)+(dy<0 ? .08 : 0);
          if(score>=cost)return;
          for(const other of avoid)if(overlap(box,other)>0)return;
          for(const p of dots) {
            if(Math.abs(x-p.x)<bw/2+p.radius && Math.abs(y-p.y)<bh/2+p.radius)
              score+=p===node ? 6 : .7+p.radius*.07;
            if(score>=cost)return;
          }
          for(const [a,b] of lines) {
            if(Math.abs(a.x+b.x-2*x)>bw+Math.abs(b.x-a.x) ||
               Math.abs(a.y+b.y-2*y)>bh+Math.abs(b.y-a.y))continue;
            const vx=b.x-a.x,vy=b.y-a.y;
            if(2*Math.abs(vx*(y-a.y)-vy*(x-a.x))<=bh*Math.abs(vx)+bw*Math.abs(vy))score+=.46;
            if(score>=cost)return;
          }
          cost=score;best={...box,size};
        }
        if(search) {
          // Crowded panes may have just a narrow opening between labels.
          // Scan from the star outward only if all the nearby positions failed.
          const step=em*.48;
          for(let r=step;r<=em*16 && r/(em*2.7)<cost;r+=step) {
            for(let i=-r;i<=r;i+=step) {
              test(i,-r);test(i,r);test(-r,i);test(r,i);
            }
          }
        } else {
          if(clearance) {test(0,clearance);test(0,-clearance);}
          for(const lift of [0,em,em*2.15,em*3.65,em*5]) {
            for(const side of [1,-1,0]) for(const shift of [0,-.55,.55,-1,1]) {
              if(!side && Math.abs(shift)!==1)continue;
              test(shift*(bw/2+node.radius+5+lift*.72),side*(bh/2+node.radius+5+lift));
            }
          }
        }
      }
      trySize(1,false);
      trySize(.84,false);
      trySize(.72,false);
      if(!best)trySize(.72,true);
      if(!best)trySize(.60,true);
      if(!best)continue;
      avoid.push(best);
      const opacity=featured ? (leafWidth ? .80 : .56) : h<550 ? .20 : .255;
      const layer=svgEl('g',{class:'section-art','data-for':node.id,'data-level':featured?0:2,opacity});
      const dx=coord(best.x-node.x),dy=coord(best.y-node.y);
      const placement=svgEl('g',{class:'section-equation',
        transform:'translate('+dx+' '+dy+') scale('+best.size+')'});
      placement.append(eq.g);
      layer.append(svgEl('title',{},tex),placement);
      register(node,layer,{dx,dy,rx:eq.w*best.size/2,ry:eq.h*best.size/2});
    }
    defineArtGlyphs(defs,glyphs,prefix);
  }

  function indexBranch(node,inherited,root=false) {
    const own=byHeading.get(node.id);
    const layers=own ? [...inherited,...own] : inherited;
    if(layers.length)targets.set(node.id,{node,layers,box:own?.find(r=>r.box)?.box});
    // Only the child and grandchild layers light up through descendants.
    for(const child of visibleChildren.get(node.id))indexBranch(child,root ? none : layers);
  }
  function hover(target) {
    hovered=target;
    const next=targets.get(target?.id)?.layers || none;
    if(next===active)return;
    for(const record of active) {
      if(next.includes(record))continue;
      record.layer.classList.remove('art-highlight');
      if(record.layer.classList.contains('preview-only'))record.layer.remove();
    }
    landscape.classList.toggle('art-hover',next.length>0);
    for(const record of next) {
      if(active.includes(record))continue;
      if(previewOnly) {
        place(record);
        record.layer.classList.add('preview-only');
        landscape.append(record.layer);
      }
      record.layer.classList.add('art-highlight');
    }
    active=next;
  }

  // The graph uses two plot units per CSS pixel at fit. Use current animated
  // coordinates and cached equation offsets, with no DOM reads or re-layout.
  function proximity(x,y) {
    if(!targets.size)return;
    if(!Number.isFinite(x) || !Number.isFinite(y))return hover(null);
    const halo=32/(state.pan.k || 1);
    let nearest=null,distance=halo;
    for(const {node,layers,box} of targets.values()) {
      const dx=x-(node.drawX??node.x),dy=y-(node.drawY??node.y);
      const r=node.radius*1.25;
      if(Math.abs(dx)<r+distance && Math.abs(dy)<r+distance) {
        const gap=Math.max(0,Math.sqrt(dx*dx+dy*dy)-r);
        if(gap<distance){nearest=node;distance=gap;}
      }
      if(!box || (previewOnly && layers!==active))continue;
      const gap=Math.max(Math.abs(dx-box.dx)-box.rx,Math.abs(dy-box.dy)-box.ry);
      if(gap<=0){hover(node);return;}
      if(gap<distance && gap<halo*.38){nearest=node;distance=gap;}
    }
    hover(nearest);
  }
  function compose(labels,focus) {
    currentLabels=labels;currentFocus=focus;
    const previous=hovered;
    hover(null);
    targets.clear();
    records.length=0;
    byHeading.clear();
    landscape.replaceChildren();
    defs.replaceChildren();
    const mode=artMode.value;
    previewOnly=mode==='hover';
    if(mode==='off' || !headings.length)return;
    const primary=byId.get(focus) || byId.get(scene.branch);
    const subject=primary && primary.sourceKind!=='root' && artData.items[primary.id] ? primary : null;
    const leaf=isHeadingLeaf(subject);
    const leafWidth=leaf ? Math.min(w*.74,h*.78,1020)*(scene.nodes.length===1?1:.63) : 0;
    const first=(primary?[primary]:roots).flatMap(n=>visibleChildren.get(n.id));
    const second=first.flatMap(n=>visibleChildren.get(n.id));
    if(mode!=='equations') {
      if(leaf)drawing(subject,leafWidth,true);
      drawChildren(first,primary);
    }
    if(mode!=='art')drawEquations(second,labels,subject,leafWidth);
    if(subject)indexBranch(subject,none,true);
    else for(const node of first)indexBranch(node,none);
    landscape.append(defs);
    if(!previewOnly)for(const record of records)landscape.append(record.layer);
    position();
    hover(previous);
  }
  artMode.onchange=()=>{compose(currentLabels,currentFocus);};
  return {position,compose,hover,proximity};
}

function illustrationTopic(topic) {
  const root=topic.kind==='root';
  const name=topic.scope==='challenge'?'Challenge':'Solution';
  return {id:topic.id,kind:topic.scope,sourceKind:topic.kind,
    cluster:topic.part,part:PRESENTATION.nodes[topic.id]?.part,
    title:root?name:networkTitle(topic),number:root?'':topic.number};
}

function illustrationSvg(node,prefix) {
  const [motif,tex,description]=artData.items[node.id];
  const [ink,accent]=artColours(node);
  const svg=svgEl('svg',{viewBox:'0 0 278 224',width:1112,height:896,role:'img','aria-label':mixedCaption(node)});
  const defs=svgEl('defs',{});
  const glyphs=new Set(), eq=artEquation(tex,ink,prefix+'g-',glyphs);
  defineArtGlyphs(defs,glyphs,prefix+'g-');
  const body=svgEl('g',{transform:'translate(19 0)'});
  const drawing=svgEl('g',{});
  drawing.innerHTML=artDrawing(motif,ink,accent);
  body.append(artField(defs,prefix+'t-',ink,accent),drawing);
  const scale=Math.min(.023,246/eq.w,34/eq.h);
  const formula=svgEl('g',{transform:'translate(139 200) scale('+scale+')'});
  formula.append(eq.g);
  svg.append(svgEl('title',{},mixedCaption(node)),svgEl('desc',{},description+' '+tex),
    defs,body,formula);
  return svg;
}

// Render only the current plate. Selecting a preview never moves the reading
// position until the reader explicitly asks to open that passage.
const gallery=$('#illustrations'), choosePlate=$('#plate-choose');
function showPlate(id) {
  if (!artData.items[id] || !topics.has(id)) return;
  choosePlate.value=id;
  const i=choosePlate.selectedIndex, count=choosePlate.options.length;
  const node=illustrationTopic(topics.get(id));
  const book=node.kind==='solution'?'Solution':'Challenge';
  const section=node.sourceKind==='part'?'Part '+node.part:node.number;
  $('#plate-number').textContent=section ? book+'  ·  '+section : 'Operator-algebraic quantum frames';
  $('#plate-number').style.color=artColours(node)[0];
  $('#plate-title').textContent=node.sourceKind==='part'?PRESENTATION.parts.find(p=>p.root===id).display_title:headingText(node.title);
  $('#plate-figure').replaceChildren(illustrationSvg(node,'illustration-'));
  $('#plate-meaning').textContent=artData.items[id][2];
  $('#plate-count').textContent=(i+1)+' / '+count;
  $('#plate-prev').disabled=i<=0;
  $('#plate-next').disabled=i===count-1;
}
function openPlates() {
  if(!choosePlate.options.length) {
    for(const scope of ['challenge','solution']) {
      const group=document.createElement('optgroup');
      group.label=scope==='challenge'?'Challenge':'Solution';
      for(const topic of DATA.nodes) if(topic.scope===scope && isGraphTopic(topic) && artData.items[topic.id]) {
        const node=illustrationTopic(topic);
        group.append(new Option(mixedCaption(node),topic.id));
      }
      choosePlate.append(group);
    }
  }
  const selected=[state.inspected,state.graphBranch,mixedFocus,reader.marked?.dataset.topicId,'s:I:part']
    .find(id=>id && artData.items[id] && topics.has(id)) || choosePlate.value;
  showPlate(selected);
  gallery.showModal();
}
$('#art-gallery').onclick=openPlates;
$('#plate-close').onclick=()=>gallery.close();
choosePlate.onchange=()=>showPlate(choosePlate.value);
$('#plate-prev').onclick=()=>showPlate(choosePlate.options[choosePlate.selectedIndex-1]?.value);
$('#plate-next').onclick=()=>showPlate(choosePlate.options[choosePlate.selectedIndex+1]?.value);
gallery.addEventListener('keydown',event=>{
  if(event.target===choosePlate || event.ctrlKey || event.metaKey || event.altKey)return;
  if(event.key==='ArrowRight')$('#plate-next').click();
  if(event.key==='ArrowLeft')$('#plate-prev').click();
});
$('#plate-go').onclick=()=>{gallery.close();focusReaderTopic(choosePlate.value);};
$('#plate-save').onclick=()=>{
  const xml=new XMLSerializer().serializeToString($('#plate-figure svg'));
  downloadFigure(xml,1112,896,'svg',choosePlate.value.replace(/[^a-z0-9]+/gi,'-')+'-illustration');
};
