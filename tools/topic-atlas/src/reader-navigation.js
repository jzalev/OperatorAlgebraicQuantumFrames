/* Local reading tools. The browser history and graph's branch stack remain
 * independent of the positions visited in the manuscript. */
const readerNavigation=(()=>{
  const back=$('#reading-back'), forward=$('#reading-forward');
  const panel=$('#reading-panel'), note=$('#reading-note'), list=$('#reading-list');
  const triggers=[...document.querySelectorAll('[data-reading-tool]')];
  const input=$('#reading-query'), add=$('#reading-add');
  const glow=$('#show-highlights'), search=createReaderSearch();
  const matchBar=$('#reading-match');
  const past=[], future=[];
  let tool='', ready=false, replay=false, pending=null, currentHit=null;
  let hits=[], query='', hitIndex=-1, delay=0, address=location.href;
  const pageTitle=key=>readerData.documents[key]?.title || '';
  const storageKey='oaqf.reader.library.v1';
  let stored={}, persistent=true;
  try { stored=JSON.parse(localStorage.getItem(storageKey)) || {}; }
  catch { persistent=false; }
  const marks=Array.isArray(stored.marks) ? stored.marks.filter(m=>
    m && Object.hasOwn(readerData.documents,m.key) && typeof m.label==='string' &&
    typeof m.fragment==='string' && typeof m.topic==='string' && Number.isFinite(m.scroll)) : [];
  // Old locally edited highlight lists do not override this edition's selections.
  function persist() {
    try {
      localStorage.setItem(storageKey,JSON.stringify({marks}));
      persistent=true;
    } catch { persistent=false; }
  }

  function capture() {
    const saved=rememberReaderPosition();
    saved.address=address;
    if(currentHit)saved.match={query,index:hitIndex};
    return saved;
  }
  function updateArrows() {
    back.disabled=!past.length;
    forward.disabled=!future.length;
    for(const [button,stack,verb] of [[back,past,'Back'],[forward,future,'Forward']])
      button.title=stack.length ? verb+' · '+(pageTitle(stack.at(-1).document)||'Linked passages') : verb+' in reading history';
  }
  function before() {
    if(!ready || replay || pending)return;
    pending=capture();
    clearMatch();
    // A single reader action can pass through document, topic and equation
    // handlers. Commit its origin once, after the last synchronous handler.
    queueMicrotask(()=>{
      const old=pending;
      pending=null;
      address=location.href;
      if(!old.document && !old.owners.length)return;
      if(old.document===reader.loaded && old.anchor===reader.marked?.id &&
         old.tree.selected===documentTree.remember().selected &&
         old.match?.index===(currentHit ? hitIndex : undefined) && old.match?.query===(currentHit ? query : undefined) &&
         Math.abs(old.scroll-reader.content.scrollTop)<3)return;
      past.push(old);
      if(past.length>100)past.shift();
      future.length=0;
      updateArrows();
    });
  }
  function go(from,to) {
    if(!from.length || pending)return;
    const dest=from.pop();
    to.push(capture());
    replay=true;
    try {
      dismiss();
      clearMatch();
      if(dest.match) {
        input.value=dest.match.query;
        results();
        showMatch(dest.match.index);
      }
      restoreReaderPosition({...dest,open:true});
      address=location.href;
      if(currentHit) {
        const y=reader.content.scrollTop;
        search.reveal(currentHit);
        reader.content.scrollTop=y;
      }
      markGraphObject(dest.inspected || dest.tree.selected);
      documentTree.dismissOverlay();
    } finally { replay=false;updateArrows(); }
  }

  // Save only a stable passage anchor and a position relative to that passage,
  // without browser paths, the search terms or a serialized contents tree.
  const anchors='.reader-topic-link[id],h1[id],h2[id],h3[id],h4[id],h5[id],h6[id]';
  function blockOf(el) {
    while(el && !el.parentElement?.matches('.reader-manuscript'))el=el.parentElement;
    return el;
  }
  function blockSample(block) {
    return (block?.textContent||'').trim().replace(/\s+/g,' ').slice(0,85);
  }
  function currentPosition() {
    const key=reader.loaded;
    if(!key)return null;
    const pane=reader.content, top=pane.getBoundingClientRect().top;
    const article=pane.querySelector('.reader-manuscript');
    let anchor=null;
    for(const el of article.querySelectorAll(anchors)) {
      if(el.getBoundingClientRect().top>top+52)break;
      if(el.dataset.topicId || readerGuideOwners.has(el.id))anchor=el;
    }
    // Near the end of a document the selected heading cannot scroll to
    // the top. Retain its ID while the heading itself is still in view.
    const target=reader.marked;
    if(target?.dataset.topicId && pane.scrollTop+pane.clientHeight>=pane.scrollHeight-1 &&
        target.getBoundingClientRect().bottom>=top)anchor=target;
    const topic=anchor?.dataset.topicId || anchor?.id || (key.startsWith('part-')?'s:'+key.slice(5).toUpperCase()+':part':key);
    const fragment=anchor?.id || (readerGuideOwners.has(key)?key:'page-'+key);
    const mark=readerBookmark(), block=article.children[mark?.index||0];
    const base=blockOf(anchor)||article.firstElementChild;
    const label=topic===key ? pageTitle(key) : topics.has(topic) ? headingTitle(topic) :
      anchor?.textContent.trim() || pageTitle(key);
    const equation=block?.querySelector('.reader-equation-number');
    const excerpt=equation ? 'Equation '+equation.textContent :
      /^H[1-6]$/.test(block?.tagName) ? pageTitle(key) : blockSample(block);
    return {key,fragment,topic,label,scroll:pane.scrollTop,mark,excerpt:excerpt!==label?excerpt:'',
      delta:mark ? mark.index-Array.prototype.indexOf.call(article.children,base) : 0,
      sample:blockSample(block)};
  }
  function headingTitle(id) {
    const topic=topics.get(id);
    return [topic.number,networkTitle(topic)].filter(Boolean).join(' · ');
  }
  function restoreMark(m) {
    dismiss();
    documentTree.dismissOverlay();
    showReaderDocument(m.key,m.topic);
    const pane=reader.content, article=pane.querySelector('.reader-manuscript');
    const anchor=document.getElementById(readerLocations.get(m.topic)?.anchor||m.fragment);
    const target=article.contains(anchor)?anchor:null;
    const base=blockOf(target)||article.firstElementChild;
    const index=Array.prototype.indexOf.call(article.children,base)+m.delta;
    if(m.mark && article.children[index] && blockSample(article.children[index])===m.sample) {
      alignReaderBookmark({...m.mark,index},m.scroll);
    } else if(target) {
      pane.scrollTop+=target.getBoundingClientRect().top-pane.getBoundingClientRect().top-28;
    } else pane.scrollTop=m.scroll;
    history.replaceState(null,'','#'+encodeURIComponent(target?.id||m.fragment));
    markGraphObject(m.topic);
    reader.content.focus({preventScroll:true});
  }

  function dismiss(refocus=false) {
    if(!tool)return;
    const opener=triggers.find(b=>b.dataset.readingTool===tool);
    opener.setAttribute('aria-expanded','false');
    panel.hidden=true;
    tool='';
    if(refocus)opener.focus({preventScroll:true});
  }
  function show(name) {
    const closing=tool===name;
    dismiss();
    if(closing)return;
    setReaderOpen(true);
    documentTree.dismissOverlay();
    tool=name;
    const trigger=triggers.find(b=>b.dataset.readingTool===name);
    trigger.setAttribute('aria-expanded','true');
    panel.hidden=false;
    $('#reading-heading').textContent=name==='search'?'Search the reader':trigger.title;
    $('#reading-find').hidden=name!=='search';
    $('#reading-save').hidden=name!=='bookmarks';
    $('#reading-glow').hidden=name!=='highlights';
    if(name==='search') {
      results();
      input.focus({preventScroll:true});
      input.select();
    } else if(name==='bookmarks') {
      bookmarks();
      (add.disabled ? $('#reading-dismiss') : add).focus({preventScroll:true});
    } else {
      highlights();
      glow.focus({preventScroll:true});
    }
  }
  function row(title,text,open,remove) {
    const line=document.createElement('div'), button=document.createElement('button');
    line.className='reading-row';
    const head=document.createElement('strong');
    head.textContent=title;
    button.append(head);
    if(text) {
      const body=document.createElement('span');
      body.append(text);
      button.append(body);
    }
    button.onclick=open;
    line.append(button);
    if(remove) {
      const del=document.createElement('button');
      del.className='reading-remove';
      del.textContent='×';
      del.setAttribute('aria-label','Remove '+title);
      del.title='Remove';
      del.onclick=remove;
      line.append(del);
    }
    list.append(line);
    return button;
  }

  function bookmarks() {
    const pos=currentPosition();
    list.replaceChildren();
    const exists=pos && marks.some(m=>m.key===pos.key && m.fragment===pos.fragment &&
      m.sample===pos.sample && Math.abs(m.scroll-pos.scroll)<4);
    add.disabled=!pos || exists;
    add.textContent=exists?'Position saved':'Bookmark this position';
    add.onclick=()=>{marks.unshift(pos);persist();bookmarks();};
    note.textContent=!persistent ? 'Storage unavailable. Changes last for this visit.' :
      marks.length ? 'Saved in this browser.' : 'Save a place to return to while reading.';
    for(const m of marks) {
      row(m.label,m.excerpt,()=>restoreMark(m),()=>{marks.splice(marks.indexOf(m),1);persist();bookmarks();});
    }
  }
  function highlights() {
    list.replaceChildren();
    note.textContent='Choose a passage to read it and focus its branch.';
    for(const [id,description] of readingHighlights) {
      const title=headingTitle(id).replace(' / Theorem · Theorem — ',' · ');
      row(title,description,()=>{
        dismiss();
        focusReaderTopic(id);
        reader.content.focus({preventScroll:true});
      });
    }
    list.scrollTop=0;
  }
  function displayMore(start) {
    const end=Math.min(start+40,hits.length);
    for(let i=start;i<end;i++) {
      const hit=hits[i], text=document.createDocumentFragment(), mark=document.createElement('mark');
      mark.textContent=hit.snippet.slice(hit.start,hit.end);
      text.append(hit.snippet.slice(0,hit.start),mark,hit.snippet.slice(hit.end));
      const caption=[...new Set([pageTitle(hit.key),hit.title])].join(' · ');
      const entry=row(caption,text,()=>visit(i));
      if(i===hitIndex)entry.setAttribute('aria-current','location');
    }
    if(end<hits.length) {
      const more=document.createElement('button');
      more.textContent='More results';
      more.onclick=()=>{more.remove();displayMore(end);list.children[end]?.firstElementChild.focus();};
      list.append(more);
    }
  }
  function clearMatch() {
    search.clear();
    currentHit=null;
    matchBar.hidden=true;
  }
  function showMatch(index) {
    hitIndex=index;
    currentHit=hits[index];
    $('#match-query').textContent=query;
    $('#match-position').textContent=(index+1).toLocaleString()+' of '+hits.length.toLocaleString();
    matchBar.hidden=false;
  }
  function results() {
    clearTimeout(delay);
    if(input.value.trim()!==query) {
      query=input.value.trim();
      hits=search.find(query);
      hitIndex=-1;
      clearMatch();
    }
    if(tool!=='search')return;
    list.replaceChildren();
    $('#reading-down').disabled=$('#reading-up').disabled=!hits.length;
    note.textContent=!query ? 'Search the main text and all companions. Try “boundary window” or “SI.0-1”.' :
      !hits.length ? 'No matches. Try a shorter phrase.' :
      (hitIndex>=0 ? (hitIndex+1).toLocaleString()+' of ' : '')+
      hits.length.toLocaleString()+(hits.length===1?' match':' matches');
    displayMore(0);
    list.scrollTop=0;
  }
  function visit(index) {
    const hit=hits[index];
    if(!hit)return;
    dismiss();
    documentTree.dismissOverlay();
    showReaderDocument(hit.key,hit.topic);
    showMatch(index);
    search.reveal(hit);
    const fragment=readerLocations.get(hit.topic)?.anchor ||
      (readerGuideOwners.has(hit.topic)?hit.topic:'page-'+hit.key);
    history.replaceState(null,'','#'+encodeURIComponent(fragment));
    markGraphObject(hit.topic);
    reader.content.focus({preventScroll:true});
  }
  function step(dir) {
    if(input.value.trim()!==query)results();
    if(hits.length)visit(((hitIndex<0 && dir<0?0:hitIndex)+dir+hits.length)%hits.length);
  }
  function initialize() {
    panel.hidden=true;
    glow.checked=false;
    window.addEventListener('pageshow',()=>{if(tool==='highlights')dismiss();});
    reader.content.addEventListener('scrollend',()=>{
      if(tool==='bookmarks')bookmarks();
    });
    queueMicrotask(()=>{address=location.href;ready=true;});
    back.onclick=()=>go(past,future);
    forward.onclick=()=>go(future,past);
    for(const button of triggers)button.onclick=()=>show(button.dataset.readingTool);
    $('#reading-dismiss').onclick=()=>dismiss(true);
    $('#match-query').onclick=()=>show('search');
    $('#match-prev').onclick=()=>step(-1);
    $('#match-next').onclick=()=>step(1);
    $('#match-clear').onclick=()=>{clearMatch();reader.content.focus({preventScroll:true});};
    glow.onchange=()=>{
      if(!state.graphBranch && state.mode!=='proof')render();
      else paintReadingHighlights();
    };
    input.oninput=()=>{
      clearTimeout(delay);
      list.replaceChildren();
      note.textContent='Searching…';
      delay=setTimeout(results,110);
    };
    $('#reading-find').onsubmit=event=>{event.preventDefault();step(1);};
    $('#reading-up').onclick=()=>step(-1);
    document.addEventListener('pointerdown',e=>{
      if(!panel.contains(e.target) && !e.target.closest('[data-reading-tool]'))dismiss();
    },true);
    document.addEventListener('keydown',event=>{
      if(event.defaultPrevented || event.isComposing || document.querySelector('dialog[open]'))return;
      if(event.key==='Escape' && tool) {
        event.preventDefault();
        event.stopPropagation();
        dismiss(true);
      } else if(event.key==='Enter' && event.target===input) {
        event.preventDefault();
        step(event.shiftKey?-1:1);
      } else if(event.key==='/' && !event.ctrlKey && !event.metaKey && !event.altKey &&
        !event.target.closest('input,textarea,select,[contenteditable]')) {
        event.preventDefault();
        if(tool!=='search')show('search');
        else input.focus();
      } else if(event.key==='F3' && (currentHit || tool==='search') && hits.length && !reader.pane.hidden) {
        event.preventDefault();
        step(event.shiftKey?-1:1);
      }
    },true);
  }
  return {initialize,before,dismiss};
})();
