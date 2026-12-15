/* Open a verified embedded Lean module from the reader. */
let cachedLeanSources;
function embeddedLeanSources() {
  if (cachedLeanSources === undefined) {
    const source = document.getElementById('lean-source-data');
    cachedLeanSources = source ? JSON.parse(source.textContent) : null;
  }
  return cachedLeanSources;
}
function updateReaderLeanSource(id) {
  const button = document.getElementById('reader-lean-source');
  const declaration = id && DATA.declarations[id];
  const available = declaration && Object.hasOwn(embeddedLeanSources()?.byId || {}, id);
  button.hidden = !available;
  if (available) {
    button.dataset.leanSourceId = id;
    button.title = declaration.name;
  } else {
    delete button.dataset.leanSourceId;
    button.removeAttribute('title');
  }
}
function makeLeanSourceDialog() {
  const dialog = document.createElement('dialog');
  dialog.id = 'lean-source-dialog';
  dialog.setAttribute('aria-labelledby','lean-source-heading');
  dialog.style.cssText = 'width:min(85vw,1050px);max-width:95vw;padding:20px 24px;background:#fcfbf8;color:#233b35';
  dialog.innerHTML = '<div style="display:flex;align-items:center;gap:16px;justify-content:space-between"><h2 id="lean-source-heading" style="margin:0;font-size:1.35rem"></h2><button type="button" data-close-lean-source>Close</button></div><p id="lean-source-position"></p><pre id="lean-source-text" tabindex="0" aria-label="Lean module source" style="overflow:auto;max-height:68vh;white-space:pre;line-height:1.5;font-family:Consolas,monospace;font-size:13px;padding:14px;background:#f4f5f0"></pre>';
  dialog.querySelector('[data-close-lean-source]').addEventListener('click',()=>dialog.close());
  document.body.append(dialog); addLeanFilePicker(dialog);
  return dialog;
}
function openLeanSource(id) {
  const sources = embeddedLeanSources();
  if (!sources || !Object.hasOwn(sources.byId, id)) return;
  const [moduleIndex,line] = sources.locations[sources.byId[id]];
  const declaration = DATA.declarations[id] || SEMANTIC.constants[id];
  if (!declaration) return;
  displayEmbeddedLeanModule(moduleIndex,line,declaration.module+'.lean',declaration.name);
}
function displayEmbeddedLeanModule(moduleIndex,line,heading,label) {
  const sources = embeddedLeanSources();
  const dialog = document.getElementById('lean-source-dialog') || makeLeanSourceDialog();
  selectLeanFile(dialog, moduleIndex); dialog.querySelector('#lean-source-heading').textContent = heading; dialog.querySelector('#lean-source-heading').style.overflowWrap = 'anywhere';
  dialog.querySelector('#lean-source-position').textContent = line ? label + ' · line ' + line : label + ' · module source';
  const pre = dialog.querySelector('#lean-source-text');
  const source = sources.modules[moduleIndex];
  pre.replaceChildren();
  let target;
  if (line) {
    const rows = source.split(/\r\n|\r|\n/);
    target = document.createElement('mark');
    target.style.cssText = 'background:#dce8ca;color:inherit';
    target.dataset.line = String(line);
    target.textContent = rows[line-1];
    pre.append(document.createTextNode(line>1 ? rows.slice(0,line-1).join('\n')+'\n' : ''), target,
      document.createTextNode(line<rows.length ? '\n'+rows.slice(line).join('\n') : ''));
  } else {
    pre.textContent=source;
  }
  if (!dialog.open) dialog.showModal();
  pre.scrollTo(0,0);
  if (target) target.scrollIntoView({block:'center',inline:'nearest'});
}
function bindReaderLeanLinks(content) {
  const sources = embeddedLeanSources();
  for (const link of content.querySelectorAll('a[href]')) {
    const href = link.getAttribute('href');
    if (!/\.lean(?:#|$)/i.test(href) || /^(?:https?:|mailto:)/i.test(href)) continue;
    const [rawPath,fragment=''] = href.split('#');
    let modulePath;
    try { modulePath = decodeURIComponent(rawPath).replace(/^\.\//,''); }
    catch { modulePath = ''; }
    const hasModule = !!sources && Object.hasOwn(sources.paths,modulePath);
    const index = hasModule ? sources.paths[modulePath] : -1;
    const line = fragment ? Number(/^L(\d+)$/.exec(fragment)?.[1]) : 0;
    const available = hasModule && (!fragment || (Number.isSafeInteger(line) && line>0 && line<=sources.modules[index].split(/\r\n|\r|\n/).length));
    if (!available) {
      const fallback = document.createElement('span');
      fallback.title = href;
      fallback.append(...link.childNodes, ' (source unavailable in this snapshot)');
      link.replaceWith(fallback);
      continue;
    }
    link.title = href;
    link.setAttribute('href','#lean-source-dialog');
    link.dataset.leanReaderPath = modulePath;
    link.dataset.leanReaderLine = String(line);
    link.addEventListener('click',event=>{
      event.preventDefault();
      displayEmbeddedLeanModule(index,line,modulePath,link.textContent.trim());
    });
  }
}
document.addEventListener('click',event=>{
  const button=event.target.closest?.('[data-lean-source-id]');
  if (button) openLeanSource(button.dataset.leanSourceId);
});

// Direct access to every source in the accompanying Lean package.
function selectLeanFile(dialog, index) {
  const sources = embeddedLeanSources();
  const select = dialog.querySelector('#lean-file-picker');
  if (select) select.value = String(index);
}
function addLeanFilePicker(dialog) {
  const select = document.createElement('select');
  select.id = 'lean-file-picker';
  select.setAttribute('aria-label', 'Lean source file');
  select.style.cssText = 'display:block;width:100%;padding:6px 9px;background:white;border:1px solid #9cad9e;color:inherit;font:inherit;margin-top:12px';
  const sources = embeddedLeanSources();
  const files = Object.entries(sources.paths);
  const order = path => path === 'Challenge.lean' ? 0 : path === 'Solution.lean' ? 1 : 2;
  files.sort(([a],[b]) => order(a)-order(b) || a.localeCompare(b));
  for (const [file,index] of files) select.add(new Option(file, String(index)));
  select.addEventListener('change', () => {
    displayEmbeddedLeanModule(Number(select.value),0,select.selectedOptions[0].text,'Lean');
  });
  dialog.querySelector('#lean-source-position').before(select);
}
document.getElementById('all-lean-files').addEventListener('click', () => {
  const pop = document.getElementById('atlas-actions');
  if (pop && pop.hidePopover) pop.hidePopover();
  const sources = embeddedLeanSources();
  displayEmbeddedLeanModule(sources.paths['Challenge.lean'],0,'Challenge.lean','Lean');
});

// The Solution overview also links to two source folders and the instructions
// in the README. Both the local reader and the hosted copy work offline.
document.getElementById('reader-content').addEventListener('click', event => {
  const link = event.target.closest('a[href]');
  if (!link || reader.loaded !== 'solution') return;
  const href = link.getAttribute('href');
  if (href === 'README.md#check-the-lean-proof') {
    event.preventDefault();
    const dialog = document.createElement('dialog');
    dialog.className = 'reader-verification';
    dialog.setAttribute('aria-label','Verification instructions');
    dialog.innerHTML = '<button type="button">Close</button>' + readerData.documents.solution.verification;
    dialog.querySelector('button').onclick = () => dialog.close();
    dialog.addEventListener('close', () => dialog.remove(), {once:true});
    document.body.append(dialog);
    dialog.showModal();
  } else if (href === 'Solution/Original/' || href === 'SolutionExtensions/') {
    event.preventDefault();
    const sources = embeddedLeanSources();
    const first = Object.keys(sources.paths).filter(path => path.startsWith(href)).sort()[0];
    displayEmbeddedLeanModule(sources.paths[first],0,first,'Lean');
    const picker = document.getElementById('lean-file-picker');
    const options = Array.from(picker.options);
    for (const option of options) option.hidden = !option.text.startsWith(href);
    picker.closest('dialog').addEventListener('close', () => {
      for (const option of options) option.hidden = false;
    }, {once:true});
    picker.focus();
  }
});
