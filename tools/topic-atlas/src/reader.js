/* An address identifies a source item even when several items share a paragraph. */
const readerData = JSON.parse(document.getElementById('reader-data').textContent);
const readerLocations = new Map();
const readerFragments = new Map();
const readerEquations = new Map();
const readerBookRoots = ['challenge','solution'];
const readerGuideOwners = new Map();
for (const [documentKey, doc] of Object.entries(readerData.documents)) {
  if (doc.guideHeadings) {
    if (documentKey === 'introduction') readerBookRoots.unshift(documentKey);
    else readerBookRoots.push(documentKey);
    readerGuideOwners.set(documentKey,documentKey);
    for (const heading of doc.guideHeadings) readerGuideOwners.set(heading.id,documentKey);
  }
  for (const [id, anchor, line] of doc.locations) {
    readerLocations.set(id, {documentKey, anchor, line});
    readerFragments.set(anchor, id);
  }
  for (const [alias, anchor] of Object.entries(doc.topicAliases || {}))
    readerFragments.set(alias, readerFragments.get(anchor));
  for (const equation of doc.equations || []) {
    const record = {documentKey, ...equation};
    readerEquations.set(equation.fragment, record);
    readerEquations.set('eq-' + equation.number, record);
    for (const alias of equation.aliases || []) readerEquations.set(alias, record);
    if (equation.legacy_number && !readerEquations.has('eq-' + equation.legacy_number))
      readerEquations.set('eq-' + equation.legacy_number, record);
  }
}

function openReaderEquation(fragment) {
  const record = readerEquations.get(fragment);
  if (!record) return false;
  readerNavigation.before();
  setReaderOpen(true);
  showReaderDocument(record.documentKey);
  if (record.topic) documentTree?.reveal(record.topic);
  const target = document.getElementById(record.fragment);
  if (target) markReaderElement(target, 'Equation (' + record.number + ') · source line ' + record.line.toLocaleString());
  return true;
}

const reader = {
  pane: $('#markdown-pane'),
  content: $('#reader-content'),
  documents: $('#reader-doc'),
  owners: $('#reader-owners'),
  status: $('#reader-status'),
  toggle: $('#reader-toggle'),
  loaded: null,
  panes: null,
  marked: null,
  savedScroll: 0
};

// A page is re-created when returning from another document. Keep a block
// index, not a DOM reference, so a new type size can reflow the saved page.
function readerBookmark() {
  const pane = reader.content, blocks = pane.querySelector('.reader-manuscript')?.children;
  if (!blocks?.length || reader.pane.hidden || pane.scrollTop <= 0) return null;
  const top = pane.getBoundingClientRect().top;
  let lo = 0, hi = blocks.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (blocks[mid].getBoundingClientRect().bottom < top) lo = mid + 1;
    else hi = mid;
  }
  if (lo === blocks.length) return null;
  const box = blocks[lo].getBoundingClientRect();
  return {index:lo, offset:box.top - top, height:box.height};
}

function alignReaderBookmark(mark, fallback) {
  const pane = reader.content;
  const block = mark && pane.querySelector('.reader-manuscript')?.children[mark.index];
  if (!block || reader.pane.hidden) { pane.scrollTop = fallback; return; }
  const box = block.getBoundingClientRect();
  // For a long paragraph or table, retain the fraction already read.
  const offset = mark.offset < 0 && mark.height ? mark.offset * box.height / mark.height : mark.offset;
  pane.scrollTop += box.top - pane.getBoundingClientRect().top - offset;
}

function initializeReaderSize() {
  const key = 'oaqf.reader.textSize', minimum = 80, maximum = 200, step = 10;
  const smaller = $('#reader-smaller'), larger = $('#reader-larger'), reset = $('#reader-size-reset');
  let size = 100;
  try {
    const saved = Number(localStorage.getItem(key));
    if (saved >= minimum && saved <= maximum && saved % step === 0) size = saved;
  } catch { /* Local files and private browsing may restrict storage. */ }

  function applySize() {
    reader.content.style.fontSize = size / 100 + 'rem';
    smaller.disabled = size <= minimum;
    larger.disabled = size >= maximum;
    reset.firstElementChild.textContent = size + '%';
    reset.setAttribute('aria-label', 'Reader text size ' + size + '%. Reset to 100%');
  }
  function changeSize(next) {
    if (next === size) return;
    const mark = readerBookmark(), scroll = reader.content.scrollTop;
    size = next;
    applySize();
    alignReaderBookmark(mark, scroll);
    try { localStorage.setItem(key, String(size)); } catch { /* Still works for this visit. */ }
  }
  smaller.onclick = () => changeSize(size - step);
  larger.onclick = () => changeSize(size + step);
  reset.onclick = () => changeSize(100);
  applySize();
}

function setReaderOpen(open) {
  if (open === !reader.pane.hidden) return;
  if (!open) readerNavigation.dismiss();
  const graph = $('#graph-pane');
  if (!open && graph.hidden) setGraphOpen(true);
  const graphScroll = graph.scrollTop;
  if (!open) reader.savedScroll = reader.content.scrollTop;
  reader.pane.hidden = !open;
  reader.toggle.setAttribute('aria-expanded', String(open));
  reader.panes.setOpen(open && !graph.hidden);
  documentTree?.sync();
  graph.scrollTop = graphScroll;
  if (open) reader.content.scrollTop = reader.savedScroll;
}

function setGraphOpen(open) {
  const graph = $('#graph-pane');
  if (open === !graph.hidden) return;
  if (!open && reader.pane.hidden) reader.toggle.click();
  const scroll = reader.content.scrollTop, mark = readerBookmark();
  if (!open) {
    hideGraphTitle();
    resetGraphInteraction();
    stopMixedAnimation();
    stopProofTransition();
    reader.panes.setOpen(false);
  }
  graph.hidden = !open;
  $('#graph-rail').hidden = open;
  $('#graph-toggle').setAttribute('aria-expanded',String(open));
  if (open) {
    reader.panes.setOpen(!reader.pane.hidden);
    render();
    if (state.inspected) markGraphObject(state.inspected);
  }
  documentTree.sync();
  alignReaderBookmark(mark, scroll);
}

function clearPassageMark() {
  reader.marked?.classList.remove('reader-target');
  reader.marked?.removeAttribute('aria-current');
  reader.marked = null;
}

function clearOwnerChoices() {
  $('#reader-owner-field').hidden = true;
  reader.owners.replaceChildren();
}

function rememberReaderPosition() {
  return {
    open:!reader.pane.hidden, document:reader.loaded, anchor:reader.marked?.id,
    scroll:reader.pane.hidden ? reader.savedScroll : reader.content.scrollTop,
    bookmark:readerBookmark(), fontSize:reader.content.style.fontSize,
    tree:documentTree.remember(), status:reader.status.textContent,
    owners:[...reader.owners.options].map(option => [option.text,option.value]),
    owner:reader.owners.value, source:$('#reader-lean-source').dataset.leanSourceId,
    address:location.href, inspected:state.inspected
  };
}

function restoreReaderPosition(saved) {
  readerNavigation.before();
  setReaderOpen(saved.open);
  clearPassageMark();
  clearOwnerChoices();
  if (saved.document) loadReaderDocument(saved.document);
  else clearReaderDocument();
  if (saved.owners.length) {
    for (const [label,id] of saved.owners) reader.owners.add(new Option(label,id));
    reader.owners.value = saved.owner;
    $('#reader-owner-field').hidden = false;
  }
  updateReaderLeanSource(saved.source);
  reader.status.textContent = saved.status;
  if (saved.anchor) {
    reader.marked = document.getElementById(saved.anchor);
    reader.marked?.classList.add('reader-target');
    reader.marked?.setAttribute('aria-current','location');
  }
  documentTree.restore(saved.tree);
  reader.savedScroll = saved.scroll;
  alignReaderBookmark(saved.fontSize !== reader.content.style.fontSize && saved.bookmark, saved.scroll);
  state.inspected = saved.inspected;
  history.replaceState(null,'',saved.address);
}

function clearReaderDocument() {
  reader.content.replaceChildren();
  reader.loaded = null;
  reader.documents.selectedIndex = -1;
  for (const button of [$('#reader-prev'),$('#reader-next')]) {
    button.disabled = true;
    button.onclick = null;
    button.title = button.id === 'reader-prev' ? 'Previous document' : 'Next document';
    button.setAttribute('aria-label',button.title);
  }
}

function loadReaderDocument(key) {
  const doc = readerData.documents[key];
  if (!doc) return;
  reader.documents.value = key;
  if (reader.loaded === key) return;
  clearPassageMark();
  const article = document.createElement('div');
  article.className = 'reader-manuscript';
  article.dataset.document = key;
  article.innerHTML = doc.articleElement
    ? JSON.parse(document.getElementById(doc.articleElement).textContent)
    : doc.html;
  reader.content.replaceChildren(article);
  const footer = document.createElement('nav');
  footer.className = 'reader-page-navigation';
  footer.setAttribute('aria-label','Next and previous documents');
  reader.content.append(footer);
  for (const step of [-1,1]) {
    const top = step < 0 ? $('#reader-prev') : $('#reader-next');
    const adjacent = reader.documents.options[reader.documents.selectedIndex + step];
    const name = adjacent?.text || (step < 0 ? 'Previous' : 'Next');
    const label = (step < 0 ? 'Previous document' : 'Next document') + (adjacent ? ' · ' + name : '');
    const bottom = document.createElement('button');
    bottom.textContent = step < 0 ? '← ' + name : name + ' →';
    for (const button of [top,bottom]) {
      button.title = label;
      button.setAttribute('aria-label',label);
      button.disabled = !adjacent;
      button.onclick = adjacent ? () => switchReaderPage(adjacent.value) : null;
    }
    footer.append(bottom);
  }
  bindReaderLeanLinks(reader.content);
  reader.loaded = key;
  reader.content.scrollTop = 0;
}

function switchReaderPage(key) {
  if (!readerData.documents[key]) return;
  showReaderDocument(key);
  history.replaceState(null,'','#' + encodeURIComponent(readerGuideOwners.has(key) ? key : 'page-' + key));
  reader.content.focus({preventScroll:true});
}

function openPassage(id) {
  const location = readerLocations.get(id);
  if (!location) return;
  readerNavigation.before();
  setReaderOpen(true);
  loadReaderDocument(location.documentKey);
  documentTree?.reveal(id);
  markReaderElement(document.getElementById(location.anchor),'Source line ' + location.line.toLocaleString());
}

function markReaderElement(target,status) {
  clearPassageMark();
  if (!target) return;
  target.classList.add('reader-target');
  target.setAttribute('aria-current', 'location');
  reader.marked = target;
  reader.status.textContent = status;
  // Restrict scrolling to the manuscript. Browser fragment navigation would
  // also move the graph pane when the reader and graph are stacked.
  const alignPassage = () => {
    if (reader.marked !== target || reader.pane.hidden) return;
    const top = target.getBoundingClientRect().top - reader.content.getBoundingClientRect().top;
    reader.content.scrollTop += top - 28;
  };
  alignPassage();
  requestAnimationFrame(alignPassage);
}

function showReaderDocument(key,treeId) {
  readerNavigation.before();
  updateReaderLeanSource(null);
  clearOwnerChoices();
  clearPassageMark();
  loadReaderDocument(key);
  reader.content.scrollTop = 0;
  reader.status.textContent = '';
  const root = key.startsWith('part-') ? 's:' + key.slice(5).toUpperCase() + ':part' : key;
  documentTree?.reveal(treeId || root);
}

function openReaderGuide(id, updateAddress) {
  const key = readerGuideOwners.get(id);
  if (!key) return false;
  setReaderOpen(true);
  showReaderDocument(key,id);
  if (id !== key) markReaderElement(document.getElementById(id),'');
  if (updateAddress) history.replaceState(null,'','#' + encodeURIComponent(id));
  return true;
}

function markGraphObject(id) {
  $('#nodes').querySelector('.reader-graph-target')?.classList.remove('reader-graph-target');
  const node = $('#nodes').querySelector('.node[data-id="' + CSS.escape(id) + '"]');
  node?.classList.add('reader-graph-target');
  return node;
}

function followReaderObject(id) {
  readerNavigation.before();
  updateReaderLeanSource(id);
  clearOwnerChoices();
  markGraphObject(id);
  const topic = topics.get(id);
  if (readerLocations.has(id)) {
    openPassage(id);
    return;
  }
  if (topic?.kind === 'root') {
    setReaderOpen(true);
    showReaderDocument(Object.hasOwn(readerData.documents,id) ? id : 'part-i',id);
    return;
  }
  const declaration = DATA.declarations[id];
  if (!declaration) return;
  const owners = readerData.owners[id] || [];
  if (owners.length === 1) {
    openPassage(owners[0]);
    return;
  }
  setReaderOpen(true);
  clearPassageMark();
  clearReaderDocument();
  if (!owners.length) {
    reader.status.textContent = 'No passage is linked to this declaration.';
    return;
  }
  for (const id of owners) {
    const owner = topics.get(id);
    const label = readerData.documents[owner.document].title + ' · ' + displayNumber(owner) + ' · ' + owner.title;
    reader.owners.add(new Option(label, id));
  }
  reader.owners.add(new Option('Choose a passage…', ''), 0);
  reader.owners.value = '';
  $('#reader-owner-field').hidden = false;
  reader.status.textContent = 'Choose one of the passages linked to this declaration.';
}

function focusReaderTopic(id) {
  const topic = topics.get(id);
  if (!topic) return;
  if (!isGraphTopic(topic)) {
    openPassage(id);
    const anchor = readerLocations.get(id)?.anchor;
    if (anchor) history.replaceState(null,'','#'+encodeURIComponent(anchor));
    return;
  }
  expandGraphNode(id, true);
  const graphNode = $('#nodes').querySelector('.reader-graph-target');
  if (graphNode) {
    const graphPane = $('#graph-pane'), plot = $('#graph-card');
    if (plot.getBoundingClientRect().top >= graphPane.getBoundingClientRect().bottom ||
        plot.getBoundingClientRect().bottom <= graphPane.getBoundingClientRect().top) {
      graphPane.scrollTop += plot.getBoundingClientRect().top - graphPane.getBoundingClientRect().top - 12;
    }
  }
}

function initializeReader() {
  initializeReaderSize();
  reader.panes = window.mountReaderPanes({
    host: $('#pane-host'), graph: $('#graph-pane'), reader: reader.pane
  });
  documentTree = mountDocumentTree();
  readerNavigation.initialize();
  $('#graph-toggle').onclick = () => setGraphOpen($('#graph-pane').hidden);
  $('#graph-collapse').onclick = () => {
    setGraphOpen(false);
    $('#graph-rail').focus({preventScroll:true});
  };
  $('#graph-rail').onclick = () => {
    setGraphOpen(true);
    $('#graph-collapse').focus({preventScroll:true});
  };
  const title = $('.reader-title');
  for (const [id,glyph] of [['reader-prev','←'],['reader-next','→']]) {
    const button = document.createElement('button');
    button.id = id;
    button.textContent = glyph;
    button.className = 'reader-page-arrow';
    button.disabled = true;
    title.insertBefore(button, id==='reader-prev' ? reader.documents : $('#reader-size'));
  }
  const parts = Object.keys(readerData.documents).filter(key => key.startsWith('part-'));
  for (const root of readerBookRoots) {
    const pages = root === 'solution' ? (readerData.documents.solution ? [root,...parts] : parts) : [root];
    for (const key of pages) {
      reader.documents.add(new Option(readerData.documents[key].title, key));
    }
  }
  // Keep the part number visible when the selector is narrow.
  new ResizeObserver(([entry]) => {
    for (const option of reader.documents.options) {
      const label = entry.contentRect.width < 114 ? option.text.replace(/^Solution · /, '') : option.text;
      if (option.label !== label) option.label = label;
    }
  }).observe(reader.documents);
  reader.toggle.onclick = () => {
    if (!reader.pane.hidden) { setReaderOpen(false); return; }
    setReaderOpen(true);
    if (!reader.loaded && !reader.status.textContent) {
      followReaderObject(state.inspected || state.selected);
    }
  };
  $('#reader-close').onclick = () => {
    setReaderOpen(false);
    reader.toggle.focus({preventScroll:true});
  };
  reader.documents.onchange = () => switchReaderPage(reader.documents.value);
  reader.owners.onchange = () => {
    if (reader.owners.value) openPassage(reader.owners.value);
    else followReaderObject(state.inspected);
  };
  reader.content.addEventListener('click', event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    const equation = event.target.closest('[data-reader-equation]');
    if (equation) {
      event.preventDefault();
      const fragment = equation.dataset.readerEquation;
      openReaderEquation(fragment);
      history.replaceState(null,'','#' + encodeURIComponent(fragment));
      return;
    }
    const source = event.target.closest('[data-reader-doc]');
    if (source) {
      event.preventDefault();
      if (source.dataset.readerTopic) focusReaderTopic(source.dataset.readerTopic);
      else if (readerGuideOwners.has(source.dataset.readerDoc)) {
        const heading = source.dataset.readerAnchor;
        openReaderGuide(readerGuideOwners.has(heading) ? heading : source.dataset.readerDoc,true);
      } else {
        switchReaderPage(source.dataset.readerDoc);
        const heading = document.getElementById(source.dataset.readerAnchor);
        if (heading) reader.content.scrollTop += heading.getBoundingClientRect().top - reader.content.getBoundingClientRect().top - 28;
      }
      return;
    }
    const link = event.target.closest('[data-focus-topic]');
    if (!link) return;
    event.preventDefault();
    focusReaderTopic(link.dataset.focusTopic);
  });
}

function startReaderAtlas() {
  initializeReader();
  $('#atlas-actions').addEventListener('click', event => {
    if (event.target.closest('button,a')) $('#atlas-actions').hidePopover();
  });
  const readFragment = () => {
    try { return decodeURIComponent(location.hash.slice(1)); }
    catch { return ''; }
  };
  function navigateFragment(id) {
    if (!id) return false;
    if (id.startsWith('page-') && Object.hasOwn(readerData.documents,id.slice(5))) {
      setReaderOpen(true);
      showReaderDocument(id.slice(5));
      return true;
    }
    const topic = readerFragments.get(id);
    if (topic) {
      focusReaderTopic(topic);
      history.replaceState(null,'','#' + encodeURIComponent(id));
      return true;
    }
    return openReaderGuide(id,false) || openReaderEquation(id);
  }
  window.addEventListener('hashchange',()=>navigateFragment(readFragment()));
  const fragment = readFragment();
  if (!fragment) {
    if (!openReaderGuide('introduction',false)) {
      setReaderOpen(true);
      showReaderDocument('challenge');
    }
    render();
    return;
  }
  if (readerFragments.has(fragment) || readerGuideOwners.has(fragment) || readerEquations.has(fragment)) {
    setReaderOpen(true);
    if (readerFragments.has(fragment)) {
      openReaderGuide('introduction',false);
      history.replaceState(null,'',location.href.split('#')[0]);
    }
  } else nav();
  render();
  if (!navigateFragment(fragment)) inspect(state.selected, readerLocations.has(state.selected));
}
