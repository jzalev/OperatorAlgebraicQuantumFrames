/* A companion is a reading context;
   the reader, graph camera, document identities and proof table stay shared. */
(() => {
  'use strict';
  const books = readerData.companions;
  const bookByKey = new Map(books.map(book => [book.key,book]));
  const owners = new Map(), items = new Map(), origins = new Map(), sourceIds = new Map();
  const main = {nodes:DATA.nodes, edges:DATA.edges, children:children.get('challenge'),
    ink:objectLegend.challenge[1]};
  const $el = (tag, cls, value) => {
    const element = document.createElement(tag);
    if (cls) element.className=cls;
    if (value) element.textContent=value;
    return element;
  };
  const modes = ['Context','Relevant','Complete'];
  let active=null, visibility=modes[0], activePath=new Set();
  const currentKey = () => active?.key || 'main';
  // Reveal a match before the native reader measures its scroll offset.
  const makeSearch=createReaderSearch, markPassage=markReaderElement;
  createReaderSearch=function(){
    const search=makeSearch();
    return {...search,reveal(hit){
      if(bookByKey.has(hit.key)){
        const article=reader.content.querySelector('.reader-manuscript');
        const block=article?.querySelectorAll(':scope > :not(.reader-table-scroll,ol,ul), tr, li')[hit.block];
        const details=block?.closest('details');
        if(details)details.open=true;
      }
      return search.reveal(hit);
    }};
  };
  markReaderElement=function(target,status){
    const details=target?.closest('details');
    if(details)details.open=true;
    markPassage(target,status);
  };
  const native = {openReaderGuide,showReaderDocument,focusReaderTopic,followReaderObject,
    initializeReader,rememberReaderPosition,restoreReaderPosition,readerBookmark,
    alignReaderBookmark,projectHeadingGraph,challengeSelection,mixedColor,mixedEdgeStyle,
    mixedViewTitle,inspectMixedEdge,placeMixedLabels,markGraphObject,branchMembers,
    switchReaderPage,mixedAnchors};

  // Resolve companion citations by module and line. The problem and the proof
  // can intentionally share a declaration name in different Lean modules.
  const lean=embeddedLeanSources();
  const known=new Map();
  for (const [id,offset] of Object.entries(lean.byId)) {
    if (DATA.declarations[id]) known.set(lean.locations[offset].join(':'), id);
  }
  function endpoint([path,line,label],owner) {
    const index=lean.paths[path], location=index+':'+line;
    let id=known.get(location);
    if (!id) {
      id='companion:'+path.replaceAll('/','.').slice(0,-5)+'.'+label;
      DATA.declarations[id]={id,profile:'companion',name:label,module:path.slice(0,-5),
        deps:[],value_deps:[],type_deps:[],sourceOnly:true};
      lean.byId[id]=lean.locations.push([index,line])-1;
      known.set(location,id);
      readerData.owners[id]=[];
      sourceIds.set(id,path);
    }
    if (sourceIds.has(id) && !readerData.owners[id].includes(owner)) readerData.owners[id].push(owner);
    const [profile,...rest]=id.split(':');
    return {profile,declaration:rest.join(':'),kind:'declaration'};
  }
  const challengeRoot=topics.get('challenge');
  for (const book of books) {
    owners.set(book.key,book);
    const order=new Map();
    book.branches=new Map();
    book.nodes=book.items.map(item=>{
      owners.set(item.key,book);
      items.set(item.key,item);
      const i=(order.get(item.parent)||0)+1;
      order.set(item.parent,i);
      const number=item.parent==='challenge'?String(i):topics.get(item.parent).number+'.'+i;
      const node={id:item.key,scope:'challenge',kind:'section',parent:item.parent,part:item.part,
        number,title:item.title,document:book.key,line:item.line,
        endpoints:item.lean.map(record=>endpoint(record,item.key))};
      topics.set(node.id,node);
      if(item.parent!=='challenge'){
        if(!book.branches.has(item.parent))book.branches.set(item.parent,[]);
        book.branches.get(item.parent).push(node.id);
      }
      const art=artData.items[item.links[0]];
      if(art)artData.items[node.id]=[art[0],art[1],item.title];
      return node;
    });
    book.root={...challengeRoot,endpoints:book.lean.map(record=>endpoint(record,'challenge'))};
    // Links before the first subheading belong to the root of this README.
    book.links=[{key:'challenge',links:book.links},...book.items].flatMap(item=>
      item.links.filter(id=>topics.get(id)?.scope==='solution')
        .map(target=>({kind:'reading reference',source:item.key,target,route_count:1,
                     tooltip:'Read '+topicSection(topics.get(target))+' in the shared Solution', evidence:[]})));
    book.support=new Set(['solution',...book.links.flatMap(l=>ancestors(l.target).map(n=>n.id))]);
  }
  linkLegend.push(['reading reference','Shared Solution reference','#537f81','2 6']);

  // The full list lives at the end of Contents. A deep link still identifies
  // the active companion when the graph or the Contents pane is closed.
  const context=$el('nav','cc-context');
  context.id='cc-context';
  context.setAttribute('aria-label','Current challenge');
  const home=$el('a','','Main challenge');
  home.href='#introduction';
  home.dataset.visit='main';
  const current=$el('a','cc-current');
  const number=$el('strong'), name=$el('span');
  current.append(number,name);
  current.setAttribute('aria-current','page');
  context.append(home,current);
  $('body > header h1').after(context);
  const mainTitle=document.title;
  const controls=$el('div','cc-controls');
  controls.setAttribute('role','group');
  controls.setAttribute('aria-label','Shared solution visibility');
  controls.append($el('span','','Solution'));
  for (const [i,mode] of modes.entries()) {
    const btn=$el('button','',mode);
    btn.title=['Emphasize linked sections in their surroundings','Keep linked sections and their ancestors','Show the whole Solution'][i];
    btn.onclick=()=>{
      if(visibility===mode)return;
      visibility=mode;
      refreshChrome();
      render();
    };
    controls.append(btn);
  }
  $('.page-title').after(controls);
  const returnButton=$el('button','cc-return');
  returnButton.onclick=()=>{
    const origin=origins.get(active.key);
    if(origin)restoreReaderPosition(origin);
    else visit(active.key);
  };
  $('#reader-content').before(returnButton);
  function refreshChrome() {
    document.body.dataset.companion=active?.key || '';
    document.body.style.setProperty('--accent',active?.colour||'#285f59');
    context.hidden=!active;
    if(active && current.dataset.visit!==active.key){
      current.href='#'+active.key;
      current.dataset.visit=active.key;
      number.textContent='Challenge '+active.number;
      name.textContent=' – '+active.title;
      current.title=readerData.documents[active.key].title;
    }
    document.title=active?current.title+' | OAQF':mainTitle;
    controls.hidden=!active || !!state.graphBranch || state.mode==='proof';
    for(const btn of controls.querySelectorAll('button'))btn.setAttribute('aria-pressed',String(btn.textContent===visibility));
    const shared=active && reader.loaded && !owners.has(reader.loaded) && reader.loaded!=='companions';
    returnButton.hidden=!shared;
    if(shared) returnButton.textContent='← '+readerData.documents[active.key].title;
    objectLegend.challenge[1]=active?.colour||main.ink;
    const overview=$('#export-overview');
    overview.textContent=active?'Main overview PNG':'Overview PNG';
    graphKeySignature='';
  }

  // Replace only the question side. Readers still have the main text and
  // its original Contents tree. Nothing is added to compiler dependencies.
  function activate(book,force=false) {
    if(book===active&&!force)return;
    readerNavigation.before();
    clearGraphBranch();
    // Keep the graph's child arrays independent from the mounted contents tree.
    if(active)for(const id of active.branches.keys())children.delete(id);
    active=book;
    mixedFocus=null;
    state.selected=state.scope=book?'challenge':'solution';state.inspected=null;
    state.mode='topics';state.pan={x:0,y:0,k:1};
    if(book) {
      topics.set('challenge',book.root);
      for(const [id,ids] of book.branches)children.set(id,ids);
      DATA.nodes=main.nodes.filter(n=>n.scope!=='challenge').concat(book.root,book.nodes);
      DATA.edges=main.edges.filter(e=>topics.get(e.source)?.scope!=='challenge'&&topics.get(e.target)?.scope!=='challenge')
        .concat(book.nodes.map(n=>({source:n.parent,target:n.id,kind:'contains'})));
      children.set('challenge',book.nodes.filter(n=>n.parent==='challenge').map(n=>n.id));
      activePath=book.support;
    } else {
      topics.set('challenge',challengeRoot);
      DATA.nodes=main.nodes; DATA.edges=main.edges;children.set('challenge',main.children);
      activePath=new Set();
    }
    // The existing renderer animates surviving nodes from their old coordinates.
    $('#nodes .mixed-node[data-id="challenge"]')?.remove();
    choosePlate.replaceChildren();
    refreshChrome();
    render();
  }
  challengeSelection=function() {
    if(!active)return native.challengeSelection();
    return {routes:active.links,expanded:activePath,direct:activePath,used:activePath};
  };
  branchMembers=function(graph,branch){
    const context=native.branchMembers(graph,branch);
    if(active)for(const edge of graph.edges){
      if(edge.kind!=='reading reference')continue;
      if(context.family.has(edge.source))context.members.add(edge.target);
      if(context.family.has(edge.target))context.members.add(edge.source);
    }
    return context;
  };
  projectHeadingGraph=function(graph) {
    if(!active)return native.projectHeadingGraph(graph);
    const all=visibility==='Complete';
    const filter=visibility==='Relevant' && !state.graphBranch;
    const used=n=>n.kind==='solution'?activePath.has(n.id):
      n.kind!=='lean'||n.ownerIds.some(id=>items.has(id)||activePath.has(id));
    const nodes=graph.nodes.filter(n=>!filter||used(n));
    const ids=new Set(nodes.map(n=>n.id));
    const valid=e=>ids.has(e.source)&&ids.has(e.target);
    const edges=graph.edges.filter(valid);
    if(state.supportLayers.cross!==false)edges.unshift(...active.links.filter(valid));
    for(const n of nodes) {
      if(n.id==='challenge')n.title='Challenge '+active.number;
      n.challengeUse=used(n);
    }
    const view=native.projectHeadingGraph({...graph,nodes,edges,subset:null});
    if(!state.graphBranch && (!all||state.mode==='challenge'))view.subset={expanded:activePath};
    return view;
  };
  mixedColor=function(node) {
    if(active&&node.kind==='challenge')return active.colour;
    return native.mixedColor(node);
  };
  mixedAnchors=function(scene){
    native.mixedAnchors(scene);
    if(!active||state.graphBranch||scene.width<720||scene.height<620)return;
    // Fan the questions around the left hub in reading order.
    const qs=scene.nodes.filter(n=>items.has(n.id)&&items.get(n.id).parent==='challenge');
    for(const [i,q] of qs.entries()){
      const t=i/Math.max(1,qs.length-1);
      q.ax+=scene.width*(.095*Math.sin(Math.PI*t)-.017);
    }
  };
  mixedEdgeStyle=function(edge,a,b) {
    if(edge.kind==='reading reference')return [active?.colour||'#537f81','2.2 7',2.35,.63];
    return native.mixedEdgeStyle(edge,a,b);
  };
  inspectMixedEdge=function(edge) {
    if(edge.kind==='reading reference')visit(edge.target);
    else native.inspectMixedEdge(edge);
  };
  mixedViewTitle=function(){return active?active.title:native.mixedViewTitle();};
  placeMixedLabels=function(...args){
    const result=native.placeMixedLabels(...args);
    if(active && !state.graphBranch && visibility==='Context'){
      for(const {node,group} of result)if(!node.challengeUse)group.setAttribute('opacity','.47');
    }
    return result;
  };
  const originalRender=render;
  render=function(){refreshChrome();originalRender();};
  // The unnumbered Challenge in Contents always opens the main manuscript.
  const selectTopic=select;
  select=function(id,mode){
    if(active && id==='challenge' && mode==='challenge')activate(null);
    selectTopic(id,mode);
  };
  // Each tree branch is an outline of a single README.
  function revealBook(id) {
    const saved=documentTree.remember(), expanded=new Set(saved.expanded);
    expanded.add('companions');
    if (id==='companions') {
      for (const key of ['challenge','solution',...bookByKey.keys()])expanded.delete(key);
    } else if (active) {
      for (const key of ['challenge','solution',...bookByKey.keys()])expanded.delete(key);
      expanded.add(active.key);
    }
    documentTree.restore({...saved,expanded:[...expanded],query:''});
    documentTree.reveal(id);
  }
  function addressFor(id) {
    const anchor=readerLocations.get(id)?.anchor||id;
    return active&&!owners.has(id)&&topics.has(id)?active.key+'--'+anchor:anchor;
  }
  function visit(id,write=true) {
    const book=owners.get(id);
    if (id==='main'||id==='companions'||book) {
      readerNavigation.before();
      documentTree.dismissOverlay();
      setReaderOpen(true);
      if(id==='main'){
        activate(null,true);
        native.openReaderGuide('introduction',true);
        const saved=documentTree.remember();
        documentTree.restore({...saved,expanded:['solution'],scroll:0});
        refreshChrome();
        return;
      }
      if(id==='companions'){
        activate(null,true);
        native.showReaderDocument(id);
        revealBook(id);
      } else {
        activate(book);
        if(items.has(id)) {
          focusReaderTopic(id);
          refreshChrome();
          return;
        }
        if(state.graphBranch||graphHistory.length)activate(book,true);
        native.showReaderDocument(book.key,id);
        revealBook(id);
      }
      if(write)history.replaceState(null,'','#'+id);
    } else if(topics.has(id)){
      readerNavigation.before();
      if(active&&reader.loaded===active.key)origins.set(active.key,rememberReaderPosition());
      if(id==='solution'||id==='challenge') {
        setReaderOpen(true);
        native.showReaderDocument(id);
        history.replaceState(null,'','#'+(active?active.key+'--':'')+'page-'+id);
      } else if(active && topics.get(id).scope==='challenge'){
        // A definition such as C3.1 belongs to the original manuscript.
        // Consult it without replacing the companion's challenge tree.
        openPassage(id);
        history.replaceState(null,'','#'+addressFor(id));
      } else focusReaderTopic(id);
    }
    refreshChrome();
  }
  const splitContext = id => {
    const parts=id.split('--');
    if(parts.length===2&&bookByKey.has(parts[0]))return [bookByKey.get(parts[0]),parts[1]];
    return [null,id];
  };
  openReaderGuide=function(id,write) {
    const [book,fragment]=splitContext(id);
    if(book){
      const target=readerFragments.get(fragment);
      if(target||fragment==='page-solution'||fragment==='page-challenge'||(fragment.startsWith('page-part-')&&Object.hasOwn(readerData.documents,fragment.slice(5)))){
        activate(book);
        if(target)visit(target,false);
        else if(fragment==='page-challenge')visit('challenge',false);
        else switchReaderPage(fragment.slice(5));
        return true;
      }
    }
    if(id==='companions'||owners.has(id)){visit(id,write);return true;}
    if(id==='introduction'&&active)activate(null);
    return native.openReaderGuide(id,write);
  };
  showReaderDocument=function(key,treeId){
    const book=owners.get(key);
    if(book||key==='companions'||key==='introduction'||key==='challenge')activate(book||null);
    native.showReaderDocument(key,treeId);
    if(book)revealBook(treeId||key);
    refreshChrome();
  };
  focusReaderTopic=function(id){
    if(active||owners.has(id))readerNavigation.before();
    if(bookByKey.has(id))return visit(id);
    if(owners.has(id)){
      const entering=active!==owners.get(id);
      activate(owners.get(id));
      if(entering)revealBook(id);
    }
    else if(topics.get(id)?.scope==='challenge'&&active)activate(null);
    native.focusReaderTopic(id);
    if(active && !owners.has(id))history.replaceState(null,'','#'+addressFor(id));
    refreshChrome();
  };
  followReaderObject=function(id) {
    if(active&&['challenge','solution'].includes(id)){
      if(id==='solution')visit(id);
      else {
        setReaderOpen(true);
        native.showReaderDocument(active.key);
        revealBook(active.key);
        history.replaceState(null,'','#'+active.key);
      }
    }else if(active&&sourceIds.has(id)){
      openLeanSource(id);
    }else{
      native.followReaderObject(id);
      if(active && readerLocations.has(id)){
        history.replaceState(null,'','#'+addressFor(id));
        // A double click writes its plain anchor after inspect().
        queueMicrotask(()=>{
          if(active&&state.inspected===id&&location.hash.slice(1)===readerLocations.get(id).anchor)
            history.replaceState(null,'','#'+addressFor(id));
        });
      }
    }
    refreshChrome();
  };
  rememberReaderPosition=function(){
    return {...native.rememberReaderPosition(),companion:currentKey(),visibility,
      camera:{branch:state.graphBranch,selected:state.selected,scope:state.scope,
        mode:state.mode,detail:state.headingDetail,focus:mixedFocus,stack:graphHistory.slice()}};
  };
  restoreReaderPosition=function(saved){
    const book=bookByKey.get(saved.companion)||null;
    const camera=saved.camera;
    if(book!==active || (book && (state.graphBranch!==camera?.branch||visibility!==saved.visibility))){
      visibility=saved.visibility||modes[0];
      activate(book,true);
      if(camera) {
        state.graphBranch=camera.branch;
        state.selected=camera.selected;
        state.scope=camera.scope;
        state.mode=camera.mode;
        state.headingDetail=camera.detail;
        mixedFocus=camera.focus;
        graphHistory.splice(0,graphHistory.length,...camera.stack);
        updateGraphBack();
        render();
      }
    }
    native.restoreReaderPosition(saved);
    restoreDisclosures(saved.bookmark);
    if(saved.bookmark?.disclosures)native.alignReaderBookmark(saved.bookmark,saved.scroll);
    refreshChrome();
  };
  // Reader bookmarks already serialize their scroll anchor. Carry context
  // along with it when a bookmark belongs to a shared Solution page.
  function restoreDisclosures(mark) {
    if(mark?.disclosures) reader.content.querySelectorAll('details').forEach((el,i)=>el.open=mark.disclosures.includes(i));
  }
  readerBookmark=function() {
    const mark=native.readerBookmark();
    if(!reader.loaded||reader.pane.hidden)return mark;
    return {...(mark||{index:0,offset:0,height:0}),companion:currentKey(),top:!mark,
      disclosures:bookByKey.has(reader.loaded)?[...reader.content.querySelectorAll('details')].flatMap((el,i)=>el.open?[i]:[]):undefined};
  };
  alignReaderBookmark=function(mark,fallback) {
    if(mark?.companion && currentKey()!==mark.companion)activate(bookByKey.get(mark.companion)||null);
    restoreDisclosures(mark);
    native.alignReaderBookmark(mark?.top?null:mark,fallback);
    refreshChrome();
  };
  markGraphObject=function(id){
    native.markGraphObject(id);
    if(active && topics.has(id) && !owners.has(id) && readerLocations.has(id)
        && location.hash.slice(1)===readerLocations.get(id).anchor)
      history.replaceState(null,'','#'+addressFor(id));
  };
  switchReaderPage=function(key){
    if(owners.has(key)||key==='companions')return visit(key);
    native.switchReaderPage(key);
    if(active && (key==='solution'||key.startsWith('part-')))
      history.replaceState(null,'','#'+active.key+'--page-'+key);
  };
  initializeReader=function() {
    native.initializeReader();
    for(const book of books)reader.documents.add(new Option(readerData.documents[book.key].title,book.key));
    const open=e=>{
      const target=e.target.closest('[data-visit]');
      if(!target || e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;
      e.preventDefault();
      visit(target.dataset.visit);
    };
    context.addEventListener('click',open);
    reader.content.addEventListener('click',open);
    reader.content.addEventListener('click',e=>{
      if(e.target.closest('[data-main-excerpt]')&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey){
        e.preventDefault();
        const dlg=$el('dialog','cc-enlarge cc-excerpt');
        const close=$el('button','','Close ×');
        close.onclick=()=>dlg.close();
        dlg.innerHTML=readerData.mainExcerpt;
        dlg.prepend(close);
        document.body.append(dlg);
        dlg.onclose=()=>dlg.remove();
        dlg.showModal();
        return;
      }
      const btn=e.target.closest('[data-zoom]');
      if(!btn)return;
      const dlg=$el('dialog','cc-enlarge');
      const image=btn.querySelector('img').cloneNode();
      const close=$el('button','','Close ×');
      close.onclick=()=>dlg.close();
      dlg.append(close,image,$el('p','',image.alt));
      document.body.append(dlg);
      dlg.onclose=()=>dlg.remove();
      dlg.onclick=e=>{if(e.target===dlg)dlg.close();};
      dlg.showModal();
    });
    for(const [scope,button] of [['challenge',$('#challenge-tab')],['solution',$('#solution-tab')]]) {
      button.addEventListener('click',e=>{
        if(!active)return;
        e.stopImmediatePropagation();
        visit(scope==='challenge'?active.key:scope);
      },true);
    }
    refreshChrome();
  };
  // Preserve a companion context when opening a shared passage offline.
  const initialId=location.hash.slice(1);
  if(splitContext(initialId)[0])readerGuideOwners.set(initialId,'companions');
  refreshChrome();
})();
