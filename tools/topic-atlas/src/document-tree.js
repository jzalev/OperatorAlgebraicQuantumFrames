/* The same contents pane can live beside the manuscript, in the left dock,
   or in a separate window. Keep its DOM and tree state when changing docks. */
let documentTree;
function nav() { documentTree?.reveal(state.selected); }

function mountDocumentTree() {
  const pane = $('#document-structure'), tree = $('#navigation'), search = $('#search');
  const dock = $('#reader-dock'), left = $('#left-dock'), readerPane = $('#markdown-pane');
  const topToggle = $('#structure-toggle'), readerToggle = $('#reader-contents-toggle');
  const position = $('#structure-position'), close = $('#structure-close');
  const tabs = {solution:$('#solution-tab'), challenge:$('#challenge-tab')};
  const status = $('#structure-status');
  const divider = $('#contents-resize');
  let placement = 'reader', preferredOpen = null, popup, returnTo = 'reader';
  let scope = 'solution', selected = 'solution', focused = 'solution', dirty = true;
  const roots = readerBookRoots;
  const entries = new Map(topics), branches = new Map(children);
  for (const book of roots) {
    if (!readerGuideOwners.has(book)) continue;
    const doc = readerData.documents[book];
    entries.set(book,{id:book,scope:book,kind:'root',title:doc.title});
    const parents = [{id:book,level:0}];
    for (const {id,title,level} of doc.guideHeadings) {
      while (parents.length > 1 && parents.at(-1).level >= level) parents.pop();
      const parent = parents.at(-1).id;
      entries.set(id,{id,title,parent,scope:book,kind:'guide'});
      if (!branches.has(parent)) branches.set(parent,[]);
      branches.get(parent).push(id);
      parents.push({id,level});
    }
  }
  const expanded = new Set(['solution']), lastSelected = new Map();
  function lineage(id) {
    const path = [];
    for (let n = entries.get(id); n; n = entries.get(n.parent)) path.unshift(n);
    return path;
  }
  const number = n => readerGuideOwners.has(n.scope) ? '' : n.kind === 'part' ? 'Part ' + n.number :
    n.number === 'Setup' || n.number === 'Outline' || n.number === n.title || n.kind === 'root' ? '' : n.number;
  const title = n => readerGuideOwners.has(n.scope) ? n.title : n.kind === 'root' ?
    (n.scope === 'solution' ? 'Solution' : 'Challenge') : networkTitle(n);
  const caption = n => [number(n), title(n)].filter(Boolean).join(' · ');
  const isCompact = () => readerPane.clientWidth <= 520;
  const rowFor = id => tree.querySelector('[data-tree-id="' + CSS.escape(id) + '"]');
  const visible = () => placement === 'window' || (placement === 'left' ? preferredOpen !== false :
    !readerPane.hidden && (preferredOpen ?? !isCompact()));
  const paneWidth = () => (placement === 'left' ? left : dock).getBoundingClientRect().width;
  function widthLimits() {
    const max = placement === 'left' ? Math.min(480, window.innerWidth * .42) :
      Math.min(480, readerPane.clientWidth - 245, readerPane.clientWidth * .56);
    return [155, Math.max(155, Math.floor(max))];
  }
  function setPaneWidth(width) {
    const [min,max] = widthLimits();
    const value = Math.max(min, Math.min(max, width));
    (placement === 'left' ? left : dock).style.setProperty('--contents-width', value + 'px');
    divider.setAttribute('aria-valuenow',String(Math.round(paneWidth())));
  }
  let widthDrag;
  divider.onpointerdown = event => {
    if (!event.isPrimary || event.button !== 0) return;
    event.preventDefault();
    widthDrag = {pointer:event.pointerId, x:event.clientX, width:paneWidth()};
    divider.setPointerCapture(event.pointerId);
  };
  divider.onpointermove = event => {
    if (widthDrag?.pointer === event.pointerId) setPaneWidth(widthDrag.width + event.clientX - widthDrag.x);
  };
  divider.onpointerup = divider.onlostpointercapture = divider.onpointercancel = () => {widthDrag = null;};
  divider.onkeydown = event => {
    const [min,max] = widthLimits(), current = paneWidth(), step = event.shiftKey ? 64 : 16;
    const width = {ArrowLeft:current-step,ArrowRight:current+step,Home:min,End:max}[event.key];
    if (!Number.isFinite(width)) return;
    event.preventDefault();
    setPaneWidth(width);
  };

  function renderTree() {
    if (pane.hidden || !dirty) return;
    dirty = false;
    const doc = pane.ownerDocument, hadFocus = tree.contains(doc.activeElement);
    const query = search.value.toLocaleLowerCase().trim();
    const matches = new Set();
    if (query) {
      for (const topic of entries.values()) {
        if (caption(topic).toLocaleLowerCase().includes(query)) {
          for (const ancestor of lineage(topic.id)) matches.add(ancestor.id);
        }
      }
    }
    tree.replaceChildren();
    function add(parent, n, depth) {
      const ids = (branches.get(n.id) || []).filter(id => !query || matches.has(id));
      const isOpen = ids.length && (query || expanded.has(n.id));
      const item = doc.createElement('div');
      item.className = 'tree-item';
      item.setAttribute('role','treeitem');
      item.setAttribute('aria-label',caption(n));
      item.setAttribute('aria-level',String(depth));
      item.setAttribute('aria-selected',String(selected === n.id));
      if (ids.length) item.setAttribute('aria-expanded',String(Boolean(isOpen)));
      item.tabIndex = -1;
      item.dataset.treeId = n.id;
      const row = doc.createElement('div');
      row.className = 'tree-row';
      row.style.setProperty('--tree-depth',String(depth-1));
      const toggle = doc.createElement(ids.length ? 'button' : 'span');
      toggle.className = 'tree-chevron';
      if (ids.length) {
        toggle.type = 'button';
        toggle.tabIndex = -1;
        toggle.dataset.branch = n.id;
        toggle.setAttribute('aria-label',(isOpen ? 'Collapse ' : 'Expand ') + caption(n));
        toggle.textContent = isOpen ? '▾' : '▸';
        if (query) toggle.disabled = true;
      }
      const label = doc.createElement('button');
      label.tabIndex = -1;
      label.type = 'button';
      label.dataset.id = n.id;
      label.className = 'tree-label';
      label.title = caption(n);
      const num = number(n);
      if (num) {
        const tag = doc.createElement('span');
        tag.className = 'tree-number';
        tag.textContent = num;
        label.append(tag,' ');
      }
      label.append(title(n));
      row.append(toggle,label);
      item.append(row);
      if (isOpen) {
        const group = doc.createElement('div');
        group.setAttribute('role','group');
        for (const id of ids) add(group,entries.get(id),depth + 1);
        item.append(group);
      }
      parent.append(item);
    }
    for (const id of roots) if (!query || matches.has(id)) add(tree,entries.get(id),1);
    const current = rowFor(focused) || rowFor(selected) || tree.firstElementChild;
    if (current) {
      current.tabIndex = 0;
      focused = current.dataset.treeId;
      if (hadFocus) current.focus({preventScroll:true});
    }
    status.hidden = tree.childElementCount > 0;
    status.textContent = status.hidden ? '' : 'No matching topics.';
    for (const [key, tab] of Object.entries(tabs)) {
      tab.classList.toggle('active',key === scope);
      tab.setAttribute('aria-pressed',String(key === scope));
    }
  }

  function sync() {
    const open = visible();
    left.hidden = placement !== 'left' || !open;
    dock.hidden = placement !== 'reader' || !open;
    pane.hidden = !open;
    divider.hidden = !open || placement === 'window' ||
      (placement === 'reader' ? isCompact() : matchMedia('(max-width:690px)').matches);
    if (!divider.hidden) {
      const [min,max] = widthLimits();
      divider.setAttribute('aria-valuemin',String(min));
      divider.setAttribute('aria-valuemax',String(max));
      divider.setAttribute('aria-valuenow',String(Math.round(paneWidth())));
    }
    for (const toggle of [topToggle, readerToggle]) toggle.setAttribute('aria-expanded',String(open));
    position.value = placement;
    renderTree();
  }

  function reveal(id) {
    const n = entries.get(id);
    if (!n) return;
    if (scope !== n.scope) search.value = '';
    scope = n.scope;
    lastSelected.set(scope,id);
    const path = lineage(id).slice(0,-1);
    if (id !== selected || dirty || path.some(ancestor => !expanded.has(ancestor.id))) {
      const previous = selected;
      selected = focused = id;
      for (const ancestor of path) expanded.add(ancestor.id);
      // Moving to a new graph topic must reveal its location even after a search.
      if (previous !== id && search.value && !caption(n).toLocaleLowerCase().includes(search.value.toLocaleLowerCase().trim())) search.value = '';
      dirty = true;
      renderTree();
    }
    const line = rowFor(id)?.firstElementChild;
    if (line && !pane.hidden) {
      const box = line.getBoundingClientRect(), view = tree.getBoundingClientRect();
      if (box.top < view.top) tree.scrollTop += box.top-view.top;
      if (box.bottom > view.bottom) tree.scrollTop += box.bottom-view.bottom;
    }
  }

  function selectTopic(id, closeOverlay = true) {
    const n = entries.get(id);
    if (!n) return;
    if (n.kind === 'root') {
      expanded.add(id);
      dirty = true;
    }
    if (readerGuideOwners.has(n.scope)) openReaderGuide(id,true);
    else if (n.kind==='root' && !closeOverlay && !state.graphBranch) {
      // A document tab opens the book in the overview. Activating a tree
      // row, including a document root, deliberately focuses that heading.
      setReaderOpen(true);
      select(id,n.scope==='challenge'?'challenge':'topics');
    }
    else focusReaderTopic(id);
    if (closeOverlay && dismissOverlay()) readerToggle.focus({preventScroll:true});
  }

  function dismissOverlay() {
    if (placement !== 'reader' || !isCompact() || !visible()) return false;
    preferredOpen = false;
    sync();
    return true;
  }

  function setBranch(id, open) {
    if (open) expanded.add(id);
    else expanded.delete(id);
    focused = id;
    dirty = true;
    renderTree();
    rowFor(id)?.focus({preventScroll:true});
  }

  function focusRow(item) {
    if (!item) return;
    const old = rowFor(focused);
    if (old) old.tabIndex = -1;
    focused = item.dataset.treeId;
    item.tabIndex = 0;
    item.focus({preventScroll:true});
    item.firstElementChild.scrollIntoView({block:'nearest',inline:'nearest'});
  }

  search.addEventListener('input',() => {dirty = true; renderTree();});
  for (const [key, tab] of Object.entries(tabs)) {
    tab.onclick = () => {
      search.value = '';
      for (const root of roots) {
        if (root === key) expanded.add(root);
        else expanded.delete(root);
      }
      dirty = true;
      // Preserve any branches the reader explicitly folded before switching books.
      const path = lineage(lastSelected.get(key) || key);
      const target = path.find(n => n.kind !== 'root' && branches.has(n.id) && !expanded.has(n.id));
      selectTopic((target || path.at(-1)).id,false);
    };
  }
  tree.addEventListener('click',event => {
    const branch = event.target.closest('[data-branch]');
    if (branch) {setBranch(branch.dataset.branch,!expanded.has(branch.dataset.branch));return;}
    const item = event.target.closest('button[data-id]');
    if (item) selectTopic(item.dataset.id);
  });
  tree.addEventListener('keydown',event => {
    if (event.altKey || event.ctrlKey || event.metaKey) return;
    const row = event.target.closest('[data-tree-id]');
    if (!row) return;
    const id = row.dataset.treeId, rows = [...tree.querySelectorAll('[data-tree-id]')];
    const index = rows.indexOf(row), isOpen = row.getAttribute('aria-expanded') === 'true';
    switch (event.key) {
      case 'ArrowDown': focusRow(rows[index + 1]); break;
      case 'ArrowUp': focusRow(rows[index - 1]); break;
      case 'Home': focusRow(rows[0]); break;
      case 'End': focusRow(rows.at(-1)); break;
      case 'ArrowRight':
        if (!isOpen && row.hasAttribute('aria-expanded') && !search.value) setBranch(id,true);
        else if (isOpen) focusRow(rows[index + 1]);
        break;
      case 'ArrowLeft':
        if (isOpen && !search.value) setBranch(id,false);
        else if (entries.get(id).parent) focusRow(rowFor(entries.get(id).parent));
        break;
      case ' ': case 'Enter': selectTopic(id); break;
      default: return;
    }
    event.preventDefault();
  });

  function place(destination, show = true) {
    if (destination === 'window' && popup && !popup.closed) {popup.focus();return;}
    const scroll = tree.scrollTop;
    if (destination === 'window') {
      const child = window.open('about:blank','_blank','popup,width=350,height=680');
      if (!child) {
        sync();
        status.textContent = 'Allow pop-ups to open Contents in a separate window.';
        status.hidden = false;
        return;
      }
      returnTo = placement;
      popup = child;
      const doc = child.document;
      doc.title = 'Contents · Topic & proof atlas';
      doc.documentElement.lang = 'en';
      doc.head.append(document.querySelector('style').cloneNode(true));
      doc.body.className = 'contents-window';
      doc.body.append(pane);
      child.addEventListener('pagehide',() => {
        if (popup !== child) return;
        popup = null;
        place(returnTo,returnTo === 'left' || !readerPane.hidden);
      },{once:true});
    } else {
      const old = popup;
      popup = null;
      (destination === 'left' ? left : dock).append(pane);
      if (old && !old.closed) old.close();
    }
    placement = destination;
    preferredOpen = show;
    if (placement === 'reader' && show) setReaderOpen(true);
    sync();
    tree.scrollTop = scroll;
    if (show) position.focus({preventScroll:true});
  }

  function toggle() {
    if (placement === 'window') {popup?.focus();return;}
    if (placement === 'reader' && readerPane.hidden) {
      preferredOpen = true;
      reader.toggle.click();
    } else preferredOpen = !visible();
    sync();
    if (visible()) (rowFor(focused) || search).focus({preventScroll:true});
  }
  position.onchange = () => place(position.value);
  topToggle.onclick = readerToggle.onclick = toggle;
  close.onclick = () => {
    if (placement === 'window') place(returnTo,false);
    else {preferredOpen = false;sync();}
    (placement === 'reader' && !readerPane.hidden ? readerToggle : topToggle).focus({preventScroll:true});
  };
  const grip = $('#structure-grip');
  let dragging = false;
  grip.ondragstart = event => {
    if (placement === 'window') {event.preventDefault();return;}
    dragging = true;
    event.dataTransfer.setData('text/plain','Document contents');
    event.dataTransfer.effectAllowed = 'move';
    document.body.classList.add('moving-contents');
  };
  function stopDrag() {
    dragging = false;
    document.body.classList.remove('moving-contents','drop-left','drop-reader');
  }
  grip.ondragend = stopDrag;
  const targetDock = event => {
    if (event.target.closest('#markdown-pane')) return 'reader';
    return event.clientX <= Math.max(72,window.innerWidth*.14) ? 'left' : null;
  };
  document.addEventListener('dragover',event => {
    if (!dragging) return;
    const dest = targetDock(event);
    document.body.classList.toggle('drop-left',dest === 'left');
    document.body.classList.toggle('drop-reader',dest === 'reader');
    if (dest) {event.preventDefault();event.dataTransfer.dropEffect = 'move';}
  });
  document.addEventListener('drop',event => {
    if (!dragging) return;
    const dest = targetDock(event);
    stopDrag();
    if (dest) {event.preventDefault();place(dest);}
  });
  const widths = new ResizeObserver(sync);
  widths.observe(readerPane);
  widths.observe(left);
  widths.observe(dock);
  window.addEventListener('pagehide',() => {
    const child = popup; popup = null;
    if (child && !child.closed) {
      dock.append(pane); placement = 'reader'; preferredOpen = null; child.close(); sync();
    }
  });
  sync();
  function remember() {
    return {scope,selected,focused,expanded:[...expanded],query:search.value,scroll:tree.scrollTop};
  }

  function restore(saved) {
    ({scope,selected,focused} = saved);
    expanded.clear();
    for (const id of saved.expanded) expanded.add(id);
    lastSelected.set(scope,selected);
    search.value = saved.query;
    dirty = true;
    renderTree();
    tree.scrollTop = saved.scroll;
  }
  return {sync,reveal,remember,restore,dismissOverlay};
}
