"""Append the reader's companion articles to the main manuscript."""
import base64
from hashlib import sha256
import re
import shutil
from pathlib import Path
from urllib.parse import quote

from manuscript import Article, Element, command, ident, literal, latex_source

import manuscript
import hashlib
REPO_URL = "https://github.com/jzalev/OperatorAlgebraicQuantumFrames"


class Companion(Article):
    def __init__(self, doc, book, figures):
        self.book, self.figures = book, figures
        self.prefix = f'Challenge {book["number"]} – '
        super().__init__(doc)

    def inline(self, node):
        if isinstance(node, Element):
            if node.tag == "button" and "data-zoom" in node.attrs:
                image, = node.walk("img")
                data = base64.b64decode(image.attrs["src"].split(",",1)[1], validate=True)
                name = "figures/"+self.book["key"]+"-"+sha256(data).hexdigest()[:12]+".png"
                self.figures[name] = data
                return (r"\par\begingroup\centering\includegraphics"
                        r"[width=.96\linewidth,height=.47\textheight,keepaspectratio]{"+name+r"}\par\endgroup")
            if node.tag in ("summary", "details"):
                value = "".join(map(self.inline,node.items)).strip()
                if node.tag == "summary":
                    return command("atlasLead",r"\textbf{\color{Jade}"+value+"}")+"\n\n"
                return value
            if node.tag == "code":
                # Permit a break within a long Lean identifier without inserting
                # hyphens or changing the spelling of the declaration.
                parts = re.split(r"(?<=[._])|(?<=[a-z])(?=[A-Z])",node.text())
                return command("texttt",r"\small "+r"\allowbreak{}".join(map(literal,parts)))
            if node.tag == "a" and "data-original-href" in node.attrs:
                text = "".join(map(self.inline,node.items))
                ref = node.attrs["href"]
                if ref.startswith("#"):
                    target = ref[1:].split("--",1)[-1]
                    if target.startswith("page-"):
                        target = "book-"+target[5:]
                    elif target.startswith("cc-"):
                        target = "book-"+target
                    return command("hyperlink",ident(target),text)
                if "data-main-excerpt" in node.attrs:
                    url = REPO_URL+"#why-this-matters"
                else:
                    path, _, _ = ref.removeprefix("../").partition("#")
                    url = REPO_URL+"/blob/main/"+quote(path)
                    if "#" in node.attrs["data-original-href"]:
                        url += "#"+node.attrs["data-original-href"].split("#",1)[1]
                return command("href",literal(url),text)
        return super().inline(node)

    def table(self, table, notation):
        return super().table(table, next(table.walk("th")).text() == "Symbol")

    def heading(self, node, key):
        if node.tag == "h1":
            node = Element(node.tag, node.attrs, [self.prefix, *node.items])
        if node.tag == "h2" and node.text() == "Notation":
            return r"\Needspace{.45\textheight}"+super().heading(node,key)
        return super().heading(node,key)

    def print_article(self):
        key = self.book["key"]
        running = self.prefix + self.book["title"]
        return self.body(key).replace(command("atlasBook",key.title()),
                                      command("atlasBook",literal(running)),1)



def front_page(tex):
    def once(before,after):
        nonlocal tex
        assert tex.count(before)==1, before
        tex=tex.replace(before,after,1)
    # Keep the title and abstract at their original sizes. Suppress the
    # extra list spacing of stacked LaTeX center environments.
    once(r'\put(.5\paperwidth,-.85in)',r'\put(.5\paperwidth,-.65in)')
    once(r""" \begin{center}
 \vspace*{9pt}
 {\color{Pine}\fontsize{25}{30}""",r""" \begingroup\centering\setlength{\parskip}{0pt}
 \vspace*{-5pt}
 {\color{Pine}\fontsize{25}{30}""")
    once(r"""  \vspace{10pt}
 {\Large Jason Zalev\par}
 {\small\color{Quiet}December 2026\par}
  \vspace{3pt}
 {\color{Mist}\rule{.30\linewidth}{.55pt}}
 \end{center}""",r"""  \vspace{9pt}
 {\Large Jason Zalev\par}
 \vspace{2pt}
 {\small\color{Quiet}December 2026\par}
 \vspace{2pt}
 {\color{Mist}\rule{.30\linewidth}{.55pt}\par}
 \endgroup""")
    once(r'\begin{center}\large\bfseries\color{Pine}Abstract\end{center}\smallskip',
         r'\par\vspace{5pt}{\centering\large\bfseries\color{Pine}Abstract\par}\vspace{3pt}')
    assert r'\par\endgroup\vfill' in tex
    assert '\\atlasRepository\n\\end{minipage}\\par\n\\clearpage' in tex
    return tex

def full_source(edition, assets, *, build_day=None):
    reader = edition["reader"]
    docs = dict(reader["documents"])
    intro = dict(docs["introduction"])
    for label in (manuscript.SUBTITLE, manuscript.AUTHOR+' · '+manuscript.DATE):
        intro["html"] = intro["html"].replace('<p><strong>'+label+'</strong></p>', '', 1)
    docs["introduction"] = intro
    edition = {**edition, "reader": {**reader, "documents": docs}}
    figures = {}
    sections = [r"\clearpage\phantomsection\addcontentsline{toc}{part}{Companion Challenges}"]
    for book in reader["companions"]:
        article = Companion(reader["documents"][book["key"]],book,figures)
        sections.append(article.print_article())
    tex = latex_source(edition,assets,build_day=build_day)
    tex = tex.replace(r"\end{document}", "\n\n".join(sections)+"\n"+r"\end{document}")
    # Drop spacing before display blocks, preserving explicit TeX control spaces.
    tex = re.sub(r"(?m)(?<!\\)[ \t]+$", "", tex)
    # Fingerprint the main edition plus the additional text, links and figure hashes.
    hash_input = re.sub(r"\\newcommand\{\\atlasBuildDay\}\{[^}]+\}","",tex)
    version = sha256(hash_input.encode()).hexdigest()[:8].upper()
    tex = re.sub(r"(\\newcommand\{\\atlasVersion\}\{)[A-F0-9]+",lambda m:m[1]+version,tex,count=1)
    # An authored tag is part of the surrounding equation, never the math box.
    # Apply the same size used by the citation, only to the abstract.
    tex=tex.replace(r'\end{center}\smallskip',r'\end{center}\smallskip\begingroup\small\linespread{0.97}\selectfont',1)
    tex=tex.replace(r'\par\vfill',r'\par\endgroup\vfill',1)
    assert r'\textbackslash{}begin' not in tex
    tex=front_page(tex)
    # Keep the illustrative opening with its question. Allow the methodology to flow.
    first=tex.index('{From measurement outcomes to events}{From measurement outcomes to events}')
    start_opening=tex.rindex(r'\atlasHeading{subsection}',0,first)
    end_opening=tex.index(r'\atlasHeading{subsection}',tex.index('{From measurement outcomes to events}{From measurement outcomes to events}'))
    assert '{Methodology}{Methodology}' in tex[end_opening:].splitlines()[0]
    tex=(tex[:start_opening]+r'\begingroup\setlength{\parskip}{2pt plus .5pt minus .5pt}\linespread{0.975}\selectfont'+'\n'
         +tex[start_opening:end_opening]+r'\par\endgroup'+'\n'+tex[end_opening:])
    # Print-only hierarchy. The body headings in Outline are distinct from
    # the full Challenge and Solution whose title pages follow the contents.
    lead,rest=tex.split('\n\\atlasContents\n',1)
    for title in ('Challenge','Solution','Companion challenges'):
        pat=r'(\\atlasHeading\{subsubsection\}\{[^}]+\})\{'+title+r'\}\{'+title+r'\}'
        lead,count=re.subn(pat,lambda mt:mt[1]+r'{\itshape '+title+'}{'+title+'}',lead)
        assert count==1
    # All three subheadings and their paragraphs share one indentation.
    # The next sibling of Outline restores the main margin.
    start=lead.index(r'\atlasHeading{subsubsection}',lead.index('{Outline}{Outline}'))
    stop=lead.index(r'\atlasHeading{subsection}',start)
    assert lead[start:stop].count(r'\atlasHeading{subsubsection}')==3
    assert '{Relation to other work}' in lead[stop:].splitlines()[0]
    lead=lead[:start]+r'\begingroup\advance\leftskip by 1.8em\relax\setlength{\parskip}{1.8pt plus .5pt minus .5pt}\linespread{0.965}\selectfont'+'\n'+lead[start:stop]+r'\par\endgroup'+'\n\n'+lead[stop:]
    for key in ['mixed','circuit','recursive','cosmology']:
        assert '\\hyperlink{'+manuscript.ident('book-cc-'+key)+'}' in lead[start:],key
    assert '127.0.0.1' not in tex
    # Make the three contents levels visibly distinct at normal reading size.
    for lev,old,new in [(2,'1.0','1.35'),(3,'2.35','3.15'),(4,'3.7','4.95')]:
        def indent(n):return r'\@dottedtocline{'+str(lev)+'}{'+n+'em}{0pt}'
        assert lead.count(indent(old))==1
        lead=lead.replace(indent(old),indent(new))
    tex=lead+'\n\\clearpage\n\\atlasContents\n'+rest
    # Avoid a stranded final entry. Reserve space for a coherent group
    # only where it is needed, instead of forcing a new page in the TOC.
    forced=r'\addtocontents{toc}{\protect\newpage}'
    assert tex.count(forced)==1
    def room(pts):
        return r'\addtocontents{toc}{\protect\Needspace{'+str(pts)+'pt}}'
    tex=tex.replace(forced,room(165))
    for label,pts in [('Notation',158),('Challenge 5 – Recursive boundary',346),('Challenge 6 – Cosmological constant',327)]:
        mark=r'\atlasBook{'+label+'}'
        assert tex.count(mark)==1, label
        tex=tex.replace(mark,mark+'\n'+room(pts))
    # Keep the short author section together and the four outcomes under one header.
    def keep_heading(title,lines):
        nonlocal tex
        anchor=next(t for t in tex.splitlines() if t.startswith(r'\atlasHeading') and t.endswith('{'+title+'}{'+title+'}'))
        assert tex.count(anchor)==1
        tex=tex.replace(anchor,r'\Needspace{'+str(lines)+r'\baselineskip}'+anchor)
    keep_heading("About the author",13)
    keep_heading("The submitted example has four child windows",15)
    keep_heading("6. Lean verification",28)
    tags=[]
    def tagged(mt):
        head,tag,math,n=mt.groups()
        tags.append([tag,n])
        return head+'{'+tag+r')\quad\textcolor{Pine}{('+n+'}}{'+math.rstrip()+'}'
    tex=re.sub(r'(?ms)^(\\atlasDisplay\{[a-z0-9]+\})\{(C5-\d+)\}\{((?:(?!^\\atlasDisplay).)*?)\s*\\tag\{(\d+)\}\}$',tagged,tex)
    assert [n for t,n in tags]==list(map(str,range(1,11)))
    assert r'\tag{' not in tex
    tex=re.sub(r'(\\newcommand\{\\atlasVersion\}\{)[A-F0-9]+',lambda q:q[1]+hashlib.sha256(tex.encode()).hexdigest()[:8].upper(),tex,count=1)
    return tex, figures

def prepare_figures(work,figures):
    work.mkdir(exist_ok=True,parents=True)
    # The isolated MiKTeX build cannot read the installed user's metric cache.
    engine = shutil.which("pdflatex")
    if engine and "miktex" in engine.lower():
        cache = Path(engine).parents[5]/"MiKTeX/fonts/tfm/public/rsfs"
        for size in (5,7,10):
            metric = cache/f"rsfs{size}.tfm"
            if metric.is_file():
                (work/metric.name).write_bytes(metric.read_bytes())
    for name,data in figures.items():
        (work/name).parent.mkdir(exist_ok=True,parents=True)
        (work/name).write_bytes(data)
