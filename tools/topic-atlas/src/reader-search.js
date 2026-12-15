// A result is a stable block and text offset. No detached article or live
// DOM node is retained by the index when the reader changes documents.
function createReaderSearch() {
  const blocks = ':scope > :not(.reader-table-scroll,ol,ul), tr, li';
  const fold = s => s.replace(/[‐‑‒–—−]/g,'-').replace(/[’‘]/g,"'").toLowerCase();
  let index, fallback;
  function extract(block, tex, spans, links) {
    let text = '';
    function visit(el) {
      const math = el.nodeType === 1 && el.classList.contains('katex');
      if (math || el.nodeType === 3) {
        const formula = math && (tex ? el.querySelector('annotation') :
          el.querySelector('.formula-text') || el.querySelector('semantics')?.firstElementChild);
        const part = math ? formula?.textContent : el.data;
        if (!part) return;
        const start = text.length;
        text += part.replace(/\s/g,' ');
        if (spans) spans.push({el,math,start,end:text.length});
        return;
      }
      if (el.nodeType !== 1) return;
      if (links && el.dataset.topicId) links.push({offset:text.length,topic:el.dataset.topicId});
      if (el.matches('td,th,.reader-equation-number,.reader-equation')) text += ' ';
      el.childNodes.forEach(visit);
      if (el.classList.contains('reader-equation')) text += ' ';
    }
    visit(block);
    return text;
  }
  function build() {
    const rows = [], host = document.createElement('div');
    for (const {value:key} of reader.documents.options) {
      const doc = readerData.documents[key];
      const html = doc.articleElement ? JSON.parse(document.getElementById(doc.articleElement).textContent) : doc.html;
      // Retain both searchable spellings, without constructing the full
      // MathML layout tree for every book or duplicating any search hit.
      host.innerHTML = html.replace(/<math\b[^>]*><semantics>([\s\S]*?)<annotation [^>]*>([\s\S]*?)<\/annotation><\/semantics><\/math>/g,
        (_,math,tex) => '<span class="formula-text">'+math.replace(/<[^>]*>/g,'')+'</span><annotation>'+tex+'</annotation>');
      let topic = key.startsWith('part-') ? 's:'+key.slice(5).toUpperCase()+':part' : key;
      let title = doc.title;
      host.querySelectorAll(blocks).forEach((block,i) => {
        if (readerGuideOwners.has(block.id)) topic = block.id;
        // Several numbered items can share a paragraph. Keep the offsets
        // of their links in both spellings so Contents can select the item.
        const links = [], texLinks = [];
        const text = extract(block,false,null,links);
        if (links.length) topic = links[0].topic;
        if (/^H[2-6]$/.test(block.tagName)) title = text.trim();
        if (text.trim()) {
          const source = block.querySelector('.katex') ? extract(block,true,null,texLinks) : text;
          rows.push({key,block:i,topic,title,text,source,plain:fold(text),tex:fold(source),
            links,texLinks:texLinks.length ? texLinks : links});
        }
        if (links.length) topic = links[links.length-1].topic;
      });
    }
    return rows;
  }
  function find(query) {
    const needle = fold(query.trim().replace(/\s+/g,' '));
    if (!needle) return [];
    index ??= build();
    const hits = [], tex = /[\\_^]/.test(needle);
    for (const row of index) {
      const body = tex ? row.tex : row.plain, text = tex ? row.source : row.text;
      let offset = 0;
      while ((offset = body.indexOf(needle,offset)) !== -1) {
        const length = needle.length;
        const left = Math.max(0,offset-54), right = Math.min(text.length,offset+length+68);
        const start = offset-left+(left ? 1 : 0);
        const snippet = (left ? '…' : '') + text.slice(left,right) + (right < text.length ? '…' : '');
        let topic = row.topic;
        for (const link of tex ? row.texLinks : row.links) {
          if (link.offset >= offset+length) break;
          topic = link.topic;
        }
        hits.push({key:row.key,block:row.block,topic,title:row.title,
          snippet,start,end:start+length,offset,length,tex});
        offset += length;
      }
    }
    return hits;
  }
  function clear() {
    CSS.highlights?.delete('reader-find');
    fallback?.classList.remove('reader-find-math');
    fallback = null;
  }
  function reveal(hit) {
    clear();
    const pane = reader.content;
    const block = pane.querySelector('.reader-manuscript')?.querySelectorAll(blocks)[hit.block];
    if (!block || reader.loaded !== hit.key) return false;
    const spans = [];
    extract(block,hit.tex,spans);
    const from = spans.find(s=>s.end>hit.offset);
    const to = spans.find(s=>s.end>=hit.offset+hit.length);
    if (!from || !to) return false;
    const range = new Range();
    if (from.math) range.setStartBefore(from.el);
    else range.setStart(from.el,Math.max(0,hit.offset-from.start));
    if (to.math) range.setEndAfter(to.el);
    else range.setEnd(to.el,Math.max(0,hit.offset+hit.length-to.start));
    if (from === to && from.math || !CSS.highlights || !window.Highlight) {
      fallback = from.math ? from.el : block;
      fallback.classList.add('reader-find-math');
    } else CSS.highlights.set('reader-find',new Highlight(range));
    const box = range.getBoundingClientRect();
    pane.scrollTop += box.top-pane.getBoundingClientRect().top-pane.clientHeight*.32;
    const scroll = block.closest('.reader-table-scroll') || from.el.parentElement.closest('.reader-display-math');
    if (scroll && scroll.scrollWidth>scroll.clientWidth)
      scroll.scrollLeft += box.left-scroll.getBoundingClientRect().left - 12;
    return true;
  }
  return {find,reveal,clear};
}
