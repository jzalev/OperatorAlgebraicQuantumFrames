// Offline article renderer. The workbench's Milkdown pipeline uses remark/GFM and KaTeX.
// Math is tokenized before GFM so a TeX restriction bar cannot split a table cell.
import {existsSync, readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import path from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const require = createRequire(import.meta.url);
const vendor = path.join(here, 'reader-vendor');
const versions = JSON.parse(readFileSync(path.join(vendor, 'package.json'), 'utf8')).dependencies;
const moduleRoots = [path.join(vendor, 'node_modules'), process.env.PALOMAR_READER_NODE_MODULES];
for (let dir = here; dir !== path.dirname(dir); dir = path.dirname(dir)) {
  if (existsSync(path.join(dir, 'docker', 'src', 'editors.ts'))) {
    moduleRoots.push(path.join(dir, 'docker', 'node_modules'));
    break;
  }
}

async function loadPackage(name) {
  const version = versions[name];
  for (const root of moduleRoots.filter(Boolean)) {
    const directories = [
      path.join(root, name),
      path.join(root, '.pnpm', name + '@' + version, 'node_modules', name),
    ];
    for (const dir of directories) {
      const manifest = path.join(dir, 'package.json');
      if (existsSync(manifest) && JSON.parse(readFileSync(manifest, 'utf8')).version === version) {
        return import(pathToFileURL(require.resolve(dir)).href);
      }
    }
  }
  throw Error('Install the reader build dependencies with npm install --prefix "' + vendor + '" (missing ' + name + '@' + version + ').');
}

const [{remark}, {default: gfm}, {default: katex}] = await Promise.all([
  loadPackage('remark'), loadPackage('remark-gfm'), loadPackage('katex'),
]);
const parser = remark().use(gfm);
const escapeHtml = s => String(s).replace(/[&<>"']/g, c => ({
  '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;',
})[c]);
const token = (kind, index) => '\uE000' + kind + index + '\uE001';
const tokenPattern = /\uE000([TM])(\d+)\uE001/g;
const safeUrl = url => /^(?:https?:|mailto:)/i.test(url) || !/^(?:[a-z][a-z0-9+.-]*:|\/\/|\\)/i.test(url) ? escapeHtml(url) : '';

// MathML Core gives presentation meaning to mathvariant="normal". Encode the
// other alphabets as Unicode mathematical symbols so screen and print agree.
const latinLetters = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz';
const greekLetters = 'ΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡϴΣΤΥΦΧΨΩ∇αβγδεζηθικλμνξοπρςστυφχψω∂ϵϑϰϕϱϖ';
function mathAlphabet(latinStart, digitStart, greekStart, exceptions = {}) {
  const map = new Map();
  for (const [letters, start] of [[latinLetters, latinStart], ['0123456789', digitStart], [greekLetters, greekStart]]) {
    if (start) Array.from(letters).forEach((letter, i) => map.set(letter, String.fromCodePoint(start + i)));
  }
  for (const [letter, symbol] of Object.entries(exceptions)) map.set(letter, symbol);
  return map;
}
const mathAlphabets = new Map([
  ['bold', mathAlphabet(0x1d400, 0x1d7ce, 0x1d6a8, {Ϝ:'𝟊', ϝ:'𝟋'})],
  ['italic', mathAlphabet(0x1d434, 0, 0x1d6e2, {h:'ℎ', ı:'𝚤', ȷ:'𝚥'})],
  ['bold-italic', mathAlphabet(0x1d468, 0, 0x1d71c)],
  ['script', mathAlphabet(0x1d49c, 0, 0, {B:'ℬ', E:'ℰ', F:'ℱ', H:'ℋ', I:'ℐ', L:'ℒ', M:'ℳ', R:'ℛ', e:'ℯ', g:'ℊ', o:'ℴ'})],
  ['bold-script', mathAlphabet(0x1d4d0)],
  ['fraktur', mathAlphabet(0x1d504, 0, 0, {C:'ℭ', H:'ℌ', I:'ℑ', R:'ℜ', Z:'ℨ'})],
  ['double-struck', mathAlphabet(0x1d538, 0x1d7d8, 0, {C:'ℂ', H:'ℍ', N:'ℕ', P:'ℙ', Q:'ℚ', R:'ℝ', Z:'ℤ', Γ:'ℾ', γ:'ℽ', Π:'ℿ', π:'ℼ', '∑':'⅀'})],
  ['bold-fraktur', mathAlphabet(0x1d56c)],
  ['sans-serif', mathAlphabet(0x1d5a0, 0x1d7e2)],
  ['bold-sans-serif', mathAlphabet(0x1d5d4, 0x1d7ec, 0x1d756)],
  ['sans-serif-italic', mathAlphabet(0x1d608)],
  ['sans-serif-bold-italic', mathAlphabet(0x1d63c, 0, 0x1d790)],
  ['monospace', mathAlphabet(0x1d670, 0x1d7f6)],
]);

function materializeMathAlphabets(mathml) {
  const leaf = /<(mi|mo|mn|mtext)\b([^<>]*?) mathvariant="([^"]+)"([^<>]*)>([^<]+)<\/\1>/g;
  return mathml.replace(leaf, (original, tag, before, variant, after, value) => {
    const alphabet = mathAlphabets.get(variant);
    if (!alphabet) return original;
    const encoded = value.replace(/&(?:#\d+|#x[\da-fA-F]+|\w+);|./gsu, char => alphabet.get(char) ?? char);
    if (encoded === value) return original;
    return '<' + tag + before + ' mathvariant="normal"' + after + '>' + encoded + '</' + tag + '>';
  });
}

function markSource(doc) {
  const lines = doc.markdown.replace(/\r\n?/g, '\n').split('\n');
  const labels = new Map();
  for (let i = doc.anchors.length - 1; i >= 0; i--) {
    const a = doc.anchors[i];
    const n = a.line - 1;
    const col = a.column;
    const line = lines[n];
    if (a.inline) {
      // Replace just the source designation. Its punctuation and any bold styling survive.
      if (!line.startsWith(a.marker, col)) throw Error('Stale passage marker ' + a.id);
      const bold = a.marker.startsWith('**') ? 2 : 0;
      labels.set(i, a.marker.slice(bold));
      lines[n] = line.slice(0, col + bold) + token('T', i) + line.slice(col + a.marker.length);
    } else {
      const prefix = line.slice(col).match(/^(?:#{1,6}[ \t]+|\*\*)/);
      const insert = col + (prefix ? prefix[0].length : 0);
      lines[n] = line.slice(0, insert) + token('T', i) + line.slice(insert);
    }
  }
  return {source: lines.join('\n'), labels};
}

function extractMath(markdown) {
  const math = [];
  const lineStarts = [0];
  for (const match of markdown.matchAll(/\n/g)) lineStarts.push(match.index + 1);
  const removedLines = new Set();
  function lineAt(offset) {
    let lo = 0, hi = lineStarts.length;
    while (lo + 1 < hi) {
      const mid = (lo + hi) >>> 1;
      if (lineStarts[mid] <= offset) lo = mid;
      else hi = mid;
    }
    return lo + 1;
  }
  // Skip code spans and fenced samples. Both TeX delimiter families occur in the sources.
  const expression = /(^ {0,3}(\x60{3,}|~{3,})[^\n]*\n[\s\S]*?^ {0,3}\2[ \t]*(?=\n|$))|(\x60+)([^\n]*?)\3|\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)|(?<!\\)\$\$([\s\S]*?)(?<!\\)\$\$|(?<![\\$])\$(?![\s$])((?:\\.|[^\\$\n])+?)(?<!\\)\$/gm;
  const source = markdown.replace(expression, (whole, fence, fenceMark, ticks, code, bracket, paren, dollars, dollar, offset) => {
    if (fence || ticks) return whole;
    const line = lineAt(offset), end = offset + whole.length, endLine = lineAt(end - 1);
    for (let absorbed = line + 1; absorbed <= endLine; absorbed++) removedLines.add(absorbed);
    const prefix = markdown.slice(lineStarts[line - 1], offset);
    const suffix = markdown.slice(end, (lineStarts[endLine] ?? markdown.length + 1) - 1);
    const standalone = !prefix.trim() && !suffix.trim();
    const displayMode = bracket !== undefined || dollars !== undefined || standalone;
    const tex = (bracket ?? paren ?? dollars ?? dollar).trim();
    const index = math.push({tex, displayMode, line, endLine}) - 1;
    return token('M', index);
  });
  const sourceLines = lineStarts.map((_, index) => index + 1).filter(line => !removedLines.has(line));
  return {source, math, sourceLines};
}

// A printed counter belongs to the first numbered section in the part.
// Retain the original, more specific scope for expression permalinks.
const supplementaryPrefixes = new Map([['notation', 'N'], ['introduction', 'Intro']]);

function equationSeries(scope) {
  if (/^S\.Setup\b/.test(scope))return 'S.0';
  const part=/^S\.([IVXLCDM]+)(?:\.(\d+))?/.exec(scope);
  if (part)return 'S'+part[1]+'.'+(part[2] ?? '0');
  return /^(?:C\d+|N|Intro)\.\d+/.exec(scope)?.[0] ?? scope;
}

function numberEquations(key, doc, math, guideHeadings) {
  const scopes = [];
  const initial = supplementaryPrefixes.get(key) ?? (key === 'challenge' ? 'C' : 'S.' + key.slice(5).toUpperCase());
  if (supplementaryPrefixes.has(key)) {
    const levels = [];
    for (const heading of guideHeadings) {
      levels.length = heading.level - 1;
      const index = heading.level - 2;
      levels[index] = (levels[index] || 0) + 1;
      scopes.push({line: heading.line, scope: initial + '.' + Array.from(levels, n => n || 1).join('.'), topic: null});
    }
  } else {
    for (const a of doc.anchors) {
      if (key === 'challenge' ? a.kind !== 'heading' : !['setup','part','section','subsection','subitem'].includes(a.kind)) continue;
      const scope = key === 'challenge' ? (a.number === 'Outline' ? 'C.Outline' : a.number) : 'S.' + a.number;
      scopes.push({line: a.line, scope, topic: a.id});
    }
  }
  let cursor = 0, current = {scope: initial, topic: null};
  const counts = new Map(), formerCounts = new Map(), repeats = new Map(), equations = [];
  function next(counters, key) {
    const ordinal = (counters.get(key) || 0) + 1;
    counters.set(key, ordinal);
    return key + '-' + ordinal;
  }
  for (const item of math) {
    if (!item.displayMode) continue;
    while (cursor < scopes.length && scopes[cursor].line <= item.line) current = scopes[cursor++];
    const scope = current.scope;
    const number = next(counts, equationSeries(scope));
    const former = next(formerCounts, scope);
    // An earlier insertion can renumber a formula. Link the printed number to
    // its source expression, and also accept the current human-readable number.
    const digest = createHash('sha256').update(item.tex).digest('hex').slice(0, 20);
    const base = 'eq-' + scope + '-m' + digest;
    const repeat = (repeats.get(base) || 0) + 1;
    repeats.set(base, repeat);
    const fragment = base + (repeat === 1 ? '' : '-' + repeat);
    item.equation = {fragment, number, line: item.line, end_line: item.endLine, topic: current.topic};
    if (former !== number) item.equation.legacy_number = former;
    if (key === 'part-i' && number.startsWith('SI.0-')) {
      // The original Setup used one shared expression namespace. Count
      // repeated TeX across both subheadings just as that edition did.
      const oldBase = 'eq-S.Setup-m' + digest;
      const copy = (repeats.get(oldBase) || 0) + 1;
      repeats.set(oldBase, copy);
      const ordinal = number.slice('SI.0-'.length);
      item.equation.aliases = ['eq-S.0-' + ordinal, 'eq-S.Setup-' + ordinal,
        oldBase + (copy > 1 ? '-' + copy : '')];
    }
    equations.push(item.equation);
  }
  return equations;
}

// GitHub-style fragments retain alphabetics, hyphens, and connector punctuation.
// Suffix collisions are checked against every heading already used in this document.
function headingSlugger() {
  const used = new Set();
  return title => {
    const stripped = /[\p{No}\p{Pe}\p{Pf}\p{Pi}\p{Ps}\p{Po}\p{Pd}\p{S}\p{C}\p{Z}]/gu;
    const base = title.toLowerCase().replace(stripped, c =>
      c === ' ' ? '-' : c === '-' || /\p{Alphabetic}/u.test(c) ? c : '');
    let slug = base;
    for (let n = 1; used.has(slug); n++) slug = base + '-' + n;
    used.add(slug);
    return slug;
  };
}

function prepareDocument(key, doc) {
  if (/[\uE000\uE001]/.test(doc.markdown)) throw Error('Source collides with reserved reader markers');
  const marked = markSource(doc);
  const {source, math, sourceLines} = extractMath(marked.source);
  const ast = parser.parse(source);
  const nextSlug = headingSlugger();
  const headings = new Map(), fragments = new Map();
  const guideHeadings = [];
  function titleText(node) {
    if (node.type === 'html') return '';
    if (node.type === 'image' || node.type === 'imageReference') return node.alt || '';
    if (node.value !== undefined) return node.value.replace(tokenPattern, (_, type, i) =>
      type === 'M' ? math[Number(i)].tex : marked.labels.get(Number(i)) || '');
    return (node.children || []).map(titleText).join('');
  }
  function indexHeadings(node) {
    if (node.type === 'heading') {
      const title = titleText(node), slug = nextSlug(title);
      const m = node.children[0]?.type === 'text' && /^\uE000T(\d+)\uE001/.exec(node.children[0].value);
      const topic = m ? doc.anchors[Number(m[1])] : null;
      const target = {id: topic ? topic.anchor : 'reader-' + key + '--' + slug, topic: topic?.id, slug};
      headings.set(node, target);
      fragments.set(slug, target);
      if (supplementaryPrefixes.has(key) && node.depth >= 2) {
        guideHeadings.push({id: target.id, title, level: node.depth, line: sourceLines[node.position.start.line - 1]});
      }
    }
    for (const child of node.children || []) indexHeadings(child);
  }
  indexHeadings(ast);
  const equations = numberEquations(key, doc, math, guideHeadings);
  return {key, doc, marked, math, ast, headings, fragments, guideHeadings, equations};
}

function renderDocument(prepared, sourceDocs, topicTargets, equationTargets) {
  const {doc, marked, math, ast, headings} = prepared;
  const references = new Map();
  const emitted = new Set();
  const mathCache = new Map();

  function indexReferences(node) {
    if (node.type === 'definition') references.set(node.identifier, node);
    for (const child of node.children || []) indexReferences(child);
  }
  indexReferences(ast);

  function topicLink(index, content) {
    const a = doc.anchors[index];
    if (emitted.has(index)) throw Error('Duplicate rendered anchor ' + a.id);
    emitted.add(index);
    const attrs = 'id="' + escapeHtml(a.anchor) + '" href="#' + escapeHtml(a.anchor)
      + '" data-topic-id="' + escapeHtml(a.id) + '" data-focus-topic="' + escapeHtml(a.id)
      + '" title="' + escapeHtml(a.number === 'Outline' ? a.title : 'Locate ' + (a.number || a.title) + ' in the graph') + '"';
    return '<a class="reader-topic-link' + (a.inline ? ' reader-inline-topic' : '') + '" ' + attrs + '>' + content + '</a>';
  }

  function mathMarkup(index) {
    const item = math[index];
    const key = (item.displayMode ? 'D' : 'I') + item.tex;
    let result = mathCache.get(key);
    if (result === undefined) {
      try {
        result = materializeMathAlphabets(katex.renderToString(item.tex, {
          displayMode: item.displayMode, output: 'mathml', trust: false, strict: 'ignore', throwOnError: true,
        }));
      } catch (err) {
        if (!(err instanceof katex.ParseError)) throw err;
        // Preserve any unsupported expression verbatim and expose the reason to the reader.
        result = '<code class="reader-math-source" title="' + escapeHtml(err.message) + '">' + escapeHtml(item.tex) + '</code>';
      }
      mathCache.set(key, result);
    }
    if (!item.equation) return result;
    const {number, fragment} = item.equation;
    const ref = escapeHtml(fragment), label = escapeHtml(number);
    return '<span class="reader-equation" id="' + ref + '"><span class="reader-display-math">' + result
      + '</span><a class="reader-equation-number" id="eq-' + label + '" href="#' + ref
      + '" data-reader-equation="' + ref + '" aria-label="Equation ' + label + '">(' + label + ')</a></span>';
  }

  function contentText(text) {
    return escapeHtml(text).replace(tokenPattern, (_, kind, n) => {
      const i = Number(n);
      return kind === 'M' ? mathMarkup(i) : topicLink(i, escapeHtml(marked.labels.get(i) ?? '§'));
    });
  }

  function headingOrStrong(node) {
    const tag = node.type === 'strong' ? 'strong' : 'h' + node.depth;
    const [first, ...rest] = node.children;
    const marker = first?.type === 'text' && /^\uE000T(\d+)\uE001/.exec(first.value);
    let content;
    if (marker && !doc.anchors[Number(marker[1])].inline) {
      const without = [{...first, value: first.value.slice(marker[0].length)}, ...rest];
      // If a future heading itself contains a source link, keep its original destination clickable.
      const hasLink = node => node.type.startsWith('link') || (node.children || []).some(hasLink);
      const title = without.map(render).join('');
      content = without.some(hasLink)
        ? topicLink(Number(marker[1]), '§') + ' ' + title
        : topicLink(Number(marker[1]), title);
    } else {
      content = children(node);
    }
    const target = headings.get(node);
    const attrs = target && !target.topic ? ' id="' + escapeHtml(target.id) + '"' : '';
    return '<' + tag + attrs + '>' + content + '</' + tag + '>';
  }

  function sourceLink(url, caption) {
    const equationLink = fragment => '<a href="#' + escapeHtml(fragment)
      + '" data-reader-equation="' + escapeHtml(fragment) + '">' + caption + '</a>';
    const eqMatch = /^(?:(?:atlas\/)?index\.html)?#(eq-.+)$/.exec(url);
    if (eqMatch) {
      const equation = equationTargets.get(eqMatch[1]);
      if (!equation) throw Error('Unknown atlas equation in ' + prepared.key + ': ' + url);
      return equationLink(equation.fragment);
    }
    const atlasFragment = /^(?:(?:atlas\/)?index\.html)?#(topic-.+)$/.exec(url);
    if (atlasFragment) {
      const topic = topicTargets.get(atlasFragment[1]);
      if (!topic) throw Error('Unknown atlas passage in ' + prepared.key + ': ' + url);
      return '<a href="#' + escapeHtml(topic.fragment || atlasFragment[1]) + '" data-reader-doc="' + escapeHtml(topic.key)
        + '" data-reader-topic="' + escapeHtml(topic.id) + '">' + caption + '</a>';
    }
    // Resolve author-provided fragments against the captured Markdown's original location.
    if (/^(?:#|[^:?#]+\.md(?:#|$))/i.test(url)) {
      const resolved = new URL(url, doc.sourceUri);
      const fragment = decodeURIComponent(resolved.hash.slice(1));
      resolved.hash = '';
      const document = sourceDocs.get(resolved.href);
      if (document) {
        const eq = equationTargets.get(fragment);
        if (eq?.key === document.key) return equationLink(eq.fragment);
        const dest = fragment ? document.fragments.get(fragment) : [...document.headings.values()][0];
        if (!dest) throw Error('Missing Markdown heading in ' + document.key + ': ' + url);
        return '<a href="#' + escapeHtml(dest.id) + '" data-reader-doc="' + escapeHtml(document.key)
          + '" data-reader-anchor="' + escapeHtml(dest.id) + '"'
          + (dest.topic ? ' data-reader-topic="' + escapeHtml(dest.topic) + '"' : '') + '>' + caption + '</a>';
      }
    }
    if (/^(?:\.\.\/)+archive\/.*\.tex(?:#|$)/i.test(url)) {
      return '<span title="Archived source. The linked LaTeX draft is outside this reader.">' + caption + '</span>';
    }
    const href = safeUrl(url);
    return href ? '<a href="' + href + '">' + caption + '</a>' : caption;
  }

  const children = node => (node.children || []).map(render).join('');
  function render(node) {
    switch (node.type) {
      case 'root': return node.children.map(render).join('\n');
      case 'heading': case 'strong': return headingOrStrong(node);
      case 'text': return contentText(node.value);
      case 'paragraph': return '<p>' + children(node) + '</p>';
      case 'emphasis': return '<em>' + children(node) + '</em>';
      case 'delete': return '<del>' + children(node) + '</del>';
      case 'break': return '<br>';
      case 'thematicBreak': return '<hr>';
      case 'blockquote': return '<blockquote>' + children(node) + '</blockquote>';
      case 'inlineCode': return '<code>' + escapeHtml(node.value) + '</code>';
      case 'code': return '<pre><code>' + escapeHtml(node.value) + '</code></pre>';
      case 'html': return escapeHtml(node.value);
      case 'definition': return '';
      case 'link': case 'linkReference': {
        const dest = node.type === 'link' ? node : references.get(node.identifier);
        return dest ? sourceLink(dest.url, children(node)) : children(node);
      }
      case 'image': case 'imageReference': {
        const dest = node.type === 'image' ? node : references.get(node.identifier);
        const href = dest && safeUrl(dest.url);
        return href ? '<img src="' + href + '" alt="' + escapeHtml(node.alt || '') + '">' : escapeHtml(node.alt || '');
      }
      case 'list':
        return node.ordered
          ? '<ol' + (node.start === 1 ? '' : ' start="' + Number(node.start) + '"') + '>' + children(node) + '</ol>'
          : '<ul>' + children(node) + '</ul>';
      case 'listItem': {
        const checked = typeof node.checked === 'boolean' ? '<input type="checkbox" disabled' + (node.checked ? ' checked' : '') + '> ' : '';
        return '<li>' + checked + children(node) + '</li>';
      }
      case 'table': {
        const rows = node.children.map((row, i) => {
          const tag = i === 0 ? 'th' : 'td';
          return '<tr>' + row.children.map((cell, j) => {
            const align = node.align?.[j];
            return '<' + tag + (align ? ' style="text-align:' + align + '"' : '') + '>' + children(cell) + '</' + tag + '>';
          }).join('') + '</tr>';
        });
        return '<div class="reader-table-scroll"><table><thead>' + rows[0] + '</thead><tbody>' + rows.slice(1).join('') + '</tbody></table></div>';
      }
      default: throw Error('Unsupported Markdown structure ' + node.type);
    }
  }
  const html = render(ast);
  if (emitted.size !== doc.anchors.length) {
    throw Error('Missing rendered anchors: ' + doc.anchors.filter((_, i) => !emitted.has(i)).map(a => a.id).join(', '));
  }
  return html;
}

const input = JSON.parse(readFileSync(0, 'utf8'));
const useReferences = process.argv.includes('--with-references');
const documents = Object.entries(useReferences ? input.documents : input).map(([key, doc]) => prepareDocument(key, doc));
const sourceDocs = new Map(documents.map(document => [new URL(document.doc.sourceUri).href, document]));
const topicTargets = new Map(Object.entries(useReferences ? input.references.topics : {}));
const equationTargets = new Map(Object.entries(useReferences ? input.references.equations : {}));
for (const {key, doc, equations} of documents) {
  for (const a of doc.anchors) {
    const target = {key, id: a.id, fragment:a.anchor};
    topicTargets.set(a.anchor, target);
    if (a.previous) topicTargets.set(a.previous, target);
  }
  for (const {fragment, number, legacy_number, aliases} of equations) {
    const target = {key, fragment};
    for (const alias of aliases || []) equationTargets.set(alias, target);
    if (legacy_number && !equationTargets.has('eq-' + legacy_number))
      equationTargets.set('eq-' + legacy_number, target);
    equationTargets.set('eq-' + number, target);
    equationTargets.set(fragment, target);
  }
}
const withLocations = process.argv.includes('--locations');
const result = {};
for (const doc of documents) {
  const html = renderDocument(doc, sourceDocs, topicTargets, equationTargets);
  result[doc.key] = withLocations ? {html, equations: doc.equations} : html;
  const renamed = doc.doc.anchors.filter(a => a.previous);
  if (withLocations && renamed.length)
    result[doc.key].topicAliases = Object.fromEntries(renamed.map(a => [a.previous, a.anchor]));
  if (withLocations && supplementaryPrefixes.has(doc.key)) result[doc.key].guideHeadings = doc.guideHeadings;
}
process.stdout.write(JSON.stringify(result));
