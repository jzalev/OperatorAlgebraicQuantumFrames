/* Compile reviewed math excerpts to SVG once. The offline site needs no TeX engine. */
'use strict';
const path = require('node:path');
const fs = require('node:fs');
const args = process.argv.slice(2);
const from = dir => name => path.join(dir,name);
const here = from(args[0] || __dirname);
const load = name => JSON.parse(fs.readFileSync(here(name),'utf8'));
const content = ['challenge','solution'].map(scope=>load('constellation-'+scope+'.json'));
const mathjax = require(args[1] ? path.resolve(args[1],'es5/node-main.js') : 'mathjax');

async function run() {
  const engine = await mathjax.init({loader:{load:['input/tex-full','output/svg']},
    svg:{fontCache:'local'},tex:{packages:{'[-]':['noerrors','noundefined','html','require','autoload']}}});
  const shapes = {}, equations = {}, failures=[];
  for(const [id,[,tex]] of content.flatMap(Object.entries)) {
    if(Object.hasOwn(equations,tex)) continue;
    if (!tex || /\\(href|url|style|class|require|cssId|html\w*|includegraphics|color|def|newcommand)\b/.test(tex)) {
      failures.push({id,tex});continue;
    }
    const svg=engine.startup.adaptor.outerHTML(engine.tex2svg(tex,{display:true}));
    if (/merror|<m?text\b|<a\b|fill="red"/.test(svg)) {
      failures.push({id,tex,error:svg.match(/data-mjx-error="([^"]+)"/)?.[1] || 'non-vector glyph'});continue;
    }
    const box=svg.match(/viewBox="([^"]+)"/)[1].split(' ').map(Number);
    for (const [,code,d] of svg.matchAll(/<path id="MJX-\d+-TEX-([^"]+)" d="([^"]*)"/g)) {
      if(shapes[code] && shapes[code]!==d) throw Error('Inconsistent glyph '+code);
      shapes[code]=d;
    }
    const body=svg.slice(0,svg.lastIndexOf('</svg>')).split('</defs>')[1]
      .replace(/ data-[\w-]+="[^"]*"/g,'').replace(/xlink:href="#MJX-\d+-TEX-/g,'href="#cag-')
      .replace(/<g>(<use [^>]+><\/use>)<\/g>/g,'$1');
    if(!body || /<(?!\/?(?:svg|g|use|path|rect|line|polygon|polyline|circle)\b)| on\w+=|url\(|(?:href="(?!#cag-))/.test(body))
      throw Error('Unexpected SVG content '+id);
    for(const [,code] of body.matchAll(/href="#cag-([^"]+)"/g)) {
      if(!Object.hasOwn(shapes,code)) throw Error('Missing glyph '+code);
    }
    equations[tex]=[box,body];
  }
  if(failures.length) {
    console.error(JSON.stringify(failures,null,1));
    process.exitCode=1;
    return;
  }
  fs.writeFileSync(here('constellation-equations.json'),JSON.stringify({shapes,equations})+'\n','utf8');
  console.log(Object.keys(equations).length+' mathematical expressions, '+Object.keys(shapes).length+' shared glyphs.');
}
run().catch(error=>{console.error(error.message);process.exitCode=1});
