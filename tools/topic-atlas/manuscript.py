"""Typeset the exact Markdown edition used by the reader. Only reviewed snapshots are build inputs."""
from __future__ import annotations

from dataclasses import dataclass, field
from datetime import date
from hashlib import sha256
from html import unescape
from html.parser import HTMLParser
import os
from pathlib import Path
import re
import shutil
import subprocess

TITLE = "Operator-Algebraic Quantum Frames"
SUBTITLE = "Unifying particles and gravity with relational quantum frames from algebraic first principles"
AUTHOR = "Jason Zalev"
DATE = "December 2026"
BASENAME = "operator-algebraic-quantum-frames"
ORDER = ("introduction", "challenge", "solution", "part-i", "part-ii", "part-iii", "part-iv", "part-v", "notation", "references")

# The reader already resolved standalone delimiters, Markdown links, split
# lines, and the exact equation counters. Use its original TeX annotations,
# never the typeset MathML text and never a second pass over dollar signs.
MATH = re.compile(r'<math\b.*?</math>', re.S)
ANNOTATION = re.compile(r'<annotation encoding="application/x-tex">(.*?)</annotation>', re.S)
SPECIAL = {"\\":r"\textbackslash{}", "^":r"\textasciicircum{}", "~":r"\textasciitilde{}",
           "−":r"\ensuremath{-}",
           **{ch:"\\"+ch for ch in "#$%&_{}"}}

def literal(s):
    return "".join(SPECIAL.get(c,c) for c in re.sub(r"\s+"," ",s))

def ident(s):
    return "a"+sha256(s.encode()).hexdigest()[:22]

def command(cmd, *parts):
    return "\\"+cmd+"".join("{"+p+"}" for p in parts)

def math_source(s):
    # A newline can be a control-space, but a pair of slashes is a row break.
    s = re.sub(r"(?<!\\)\\\r?\n",lambda _:r"\ ",s.strip())
    # A commutator at the start of an aligned row is not optional row spacing.
    s = re.sub(r"(\\\\\s*\n\s*)(?=\[[A-Za-z][^]]*,)",r"\1{}",s)
    if re.search(r"\\(?:input|include|openin|openout|read|write|catcode|def|edef|csname|special|directlua|pdf\w+)\b",s):
        raise ValueError("Unexpected document command in math")
    if any(env not in {"aligned","alignedat","cases","gathered","array","matrix","pmatrix","bmatrix","vmatrix","smallmatrix"}
           for env in re.findall(r"\\(?:begin|end)\{([^}]+)\}",s)):
        raise ValueError("Unexpected math environment: "+s[:90])
    return s

@dataclass
class Element:
    tag: str
    attrs: dict = field(default_factory=dict)
    items: list = field(default_factory=list)

    def walk(self, tag):
        if self.tag == tag:
            yield self
        for child in self.items:
            if isinstance(child, Element):
                yield from child.walk(tag)

    def text(self):
        return "".join(ch if isinstance(ch,str) else ch.text() for ch in self.items)

    def anchor(self):
        return self.attrs.get("id") or next((a.attrs["id"] for a in self.walk("a") if "id" in a.attrs),"")

class Article(HTMLParser):
    def __init__(self, doc):
        super().__init__(convert_charrefs=True)
        self.root=Element("article")
        self.stack=[self.root]
        self.math=[]
        self.labels={eq["fragment"]:eq["number"] for eq in doc["equations"]}
        self.seen=set()
        self.used=0

        def formula(match):
            annotation=ANNOTATION.search(match.group())
            if not annotation:
                raise ValueError("Math with no original TeX")
            self.math.append(unescape(annotation.group(1)))
            return '<tex ref="'+str(len(self.math)-1)+'"></tex>'
        self.feed(MATH.sub(formula,doc["html"]))
        self.close()
        if len(self.stack)!=1:
            raise ValueError("Unclosed article elements")

    def handle_starttag(self, tag, attrs):
        item=Element(tag,dict(attrs))
        self.stack[-1].items.append(item)
        if tag not in ("hr","img","br","wbr","col"):self.stack.append(item)

    def handle_endtag(self, tag):
        if self.stack.pop().tag!=tag:raise ValueError("Unexpected closing "+tag)

    def handle_data(self, text):
        self.stack[-1].items.append(text)

    def inline(self,node):
        if isinstance(node,str):return literal(node)
        tag=node.tag
        if tag=="tex":
            self.used+=1
            return r"\("+math_source(self.math[int(node.attrs["ref"])])+r"\)"
        if node.attrs.get("class")=="reader-equation":
            key=node.attrs["id"]
            formula,=node.walk("tex")
            if key in self.seen:raise ValueError("Repeated display "+key)
            self.seen.add(key)
            self.used+=1
            source=math_source(self.math[int(formula.attrs["ref"])])
            return "\n"+command("atlasDisplay",ident(key),self.labels[key],source)+"\n"
        value="".join(map(self.inline,node.items))
        if tag=="a":
            if "id" in node.attrs:
                return command("hypertarget",ident(node.attrs["id"]),value)
            ref=node.attrs.get("href","")
            if ref.startswith("https://") and not ref.startswith(("https://github.com/","https://jzalev.github.io/")):
                if re.search(r"[{}\\\s]",ref):raise ValueError("Invalid publication link")
                return command("href",literal(ref),value)
            if ref.startswith("../CompanionChallenges/CosmologicalConstant/README.md"):
                slug=ref.partition("#")[2]
                target="passage-cc-cosmology-"+slug if slug else "book-cc-cosmology"
                return command("hyperlink",ident(target),value)
            if ref.startswith("#"):return command("hyperlink",ident(ref[1:]),value)
            return value
        if tag=="strong":return command("textbf",value)
        if tag in ("em","i"):return command("emph",value)
        if tag in ("pre","code"):return command("texttt",value)
        if tag=="br":return r"\newline{}"
        if tag=="hr":return r"\medskip"
        if tag=="ul" or tag=="ol":
            mode="itemize" if tag=="ul" else "enumerate"
            return command("begin",mode)+"\n"+value+command("end",mode)
        if tag=="li":return r"\item "+value+"\n"
        if tag=="blockquote":return r"\begin{quote}"+value+r"\end{quote}"
        if tag=="p":
            # The later parts also use standalone bold theorem and definition
            # labels. Keep them with the statement that follows.
            if len(node.items)==1 and isinstance(node.items[0],Element) and node.items[0].tag=="strong":
                return command("atlasLead",value.strip())+"\n\n"
            return value.strip()+"\n\n"
        if tag not in {"div","span","th","td","sub","sup"}:raise ValueError("Unsupported manuscript element "+tag)
        return value

    def table(self,table,notation):
        rows=list(table.walk("tr"))
        head=list(rows[0].walk("th"))
        if not head:raise ValueError("Missing manuscript table header")
        widths={2:(.32,.68),3:(.28,.32,.40),4:(.33,.26,.13,.28)}
        fractions=widths.get(len(head),(1/len(head),)*len(head))
        cols=[]
        for i,frac in enumerate(fractions):
            align=r"\centering" if notation and i==0 else r"\raggedright"
            if "text-align:right" in head[i].attrs.get("style",""):
                align=r"\raggedleft"
            cols.append(">{"+align+r"\arraybackslash}p{\dimexpr "+str(frac)+r"\linewidth-2\tabcolsep\relax}")
        def row(cells,header=False):
            if len(cells)!=len(head):raise ValueError("Inconsistent manuscript table row")
            parts=[self.inline(cell).strip() for cell in cells]
            if header:parts=[command("textbf",txt) for txt in parts]
            return " & ".join(parts)+r"\\"
        title=row(head,True)
        lines=[r"\begingroup\small\renewcommand{\arraystretch}{1.2}\setlength{\tabcolsep}{5pt}",
               r"\begin{longtable}{"+"".join(cols)+"}",r"\toprule",title,r"\midrule\endhead",r"\bottomrule\endfoot"]
        for tr in rows[1:]:
            lines.append(row(list(tr.walk("td"))))
        return "\n".join(lines+[r"\end{longtable}\endgroup"])

    def heading(self, node, key):
        depth=int(node.tag[1])
        anchor=node.anchor()
        content="".join(self.inline(child) for child in node.items)
        # A heading's link in the interactive reader is a named PDF target.
        if any(node.walk("a")):
            link=next(node.walk("a"))
            if link.attrs.get("id")==anchor:
                prefix=command("hypertarget",ident(anchor))
                if content.startswith(prefix+"{"):content=content[len(prefix)+1:-1]
        text=node.text()
        if key=="introduction" and depth==1 and text=="Introduction":
            return command("atlasHeading","section",ident(anchor),content,content)
        if key=="introduction" and text=="Abstract":
            return (r"\phantomsection\addcontentsline{toc}{section}{Abstract}"+
                    command("hypertarget",ident(anchor),"")+
                    r"\begin{center}\large\bfseries\color{Pine}Abstract\end{center}\smallskip")
        # Explicit decimal subheadings are part of the printed outline.
        # Short internal Roman-numeral items retain their in-text treatment.
        if depth>3 and not (depth==4 and re.match(r"S\.[IVX]+\.\d+\.\d+\b",text)):
            return command("atlasMinor",ident(anchor),content)
        title=content
        for tex in node.walk("tex"):
            raw=math_source(self.math[int(tex.attrs["ref"])])
            title=title.replace(r"\("+raw+r"\)",command("texorpdfstring",r"\("+raw+r"\)",literal(raw)))
        kind=("section","subsection","subsubsection","paragraph")[depth-1]
        return command("atlasHeading",kind,ident(anchor),content,title)

    def body(self, key, *, has_solution=False):
        items=[node for node in self.root.items if not isinstance(node,str) or node.strip()]
        lines=[]
        if key=="introduction":lines.append(command("hypertarget",ident("book-"+key),""))
        else:
            book=("Solution · Part "+key[5:].upper()) if key.startswith("part-") else key.title()
            lines.append(command("atlasBook",literal(book)))
            if key=="solution" or (key=="part-i" and not has_solution):
                lines.append(r"\addtocontents{toc}{\protect\newpage}")
            if key=="challenge" or (key=="part-i" and not has_solution):
                heading="Challenge" if key=="challenge" else "Solution"
                lines.append(command("atlasHeading","section",ident("book-"+key),heading,heading))
            else:lines.append(command("hypertarget",ident("book-"+key),""))
        in_abstract=False
        for node in items:
            if isinstance(node,str):raise ValueError("Unexpected bare article text")
            if node.tag.startswith("h") and node.tag[1:].isdigit():
                if in_abstract and node.tag in ("h1", "h2"):
                    lines.append(r"\clearpage")
                    in_abstract=False
                if key=="introduction" and node.tag=="h2" and node.text()=="Abstract":in_abstract=True
                lines.append(self.heading(node,key))
            elif node.tag=="table" or node.tag=="div" and node.attrs.get("class")=="reader-table-scroll":
                lines.append(self.table(node,key=="notation"))
            else:
                lines.append(self.inline(node).strip())
        # Keep the opening page for the title and abstract even when the
        # Introduction ends there, without another section before Contents.
        if in_abstract:
            lines.append(r"\clearpage")
        if self.used!=len(self.math) or self.seen!=self.labels.keys():
            raise ValueError(f"Math coverage changed in {key}")
        return "\n\n".join(lines)

def logo_pdf(path, width=60):
    """Translate the atlas mark into PDF paths for the standalone pdfLaTeX source.

    Only the absolute path commands, quarter circles and transforms used by
    oaqf.svg are needed. Keep the public build free of external SVG tools.
    """
    from xml.etree import ElementTree
    root=ElementTree.parse(path).getroot()
    left,top,w,h=map(float,root.attrib["viewBox"].split())
    scale=width/w
    ops=[]
    def emit(op,*values):
        def number(v):
            return f"{v:.7f}".rstrip("0").rstrip(".")
        ops.append(" ".join([*(number(v) for v in values),op]))

    def curve(a,b,c):
        emit("c",a.real,a.imag,b.real,b.imag,c.real,c.imag)

    def outline(d):
        point=control=0j
        tokens=iter(re.findall(r"[A-Za-z]|-?(?:\d*\.?\d+)",d))
        def scalar():return float(next(tokens))
        def pair():return complex(scalar(),scalar())
        for cmd in tokens:
            if cmd in ("M","L","H","V"):
                if cmd=="H":point=complex(scalar(),point.imag)
                elif cmd=="V":point=complex(point.real,scalar())
                else:point=pair()
                emit("m" if cmd=="M" else "l",point.real,point.imag)
            elif cmd in ("Q","T"):
                # PDF has cubic curves. Degree elevation preserves the outline.
                control=pair() if cmd=="Q" else 2*point-control
                end=pair()
                curve((point+2*control)/3,(end+2*control)/3,end)
                point=end
            elif cmd=="A":
                rx,ry,angle,large,sweep=[scalar() for _ in range(5)]
                end=pair()
                delta=end-point
                if (rx,ry,angle,large,sweep)!=(abs(delta.real),abs(delta.imag),0,0,1):
                    raise ValueError("Expected a clockwise quarter circle in the logo")
                k=2*(2**.5-1)/3
                curve(point+delta*(1-1j)*k,end-delta*(1+1j)*k,end)
                point=end
            elif cmd=="Z":emit("h")
            else:raise ValueError(f"Unsupported logo path command {cmd}")
            if cmd not in ("Q","T"):control=point

    def draw(elem,fill="black",stroke="none"):
        emit("q")
        tag=elem.tag.split("}")[-1]
        transform=elem.get("transform","")
        while transform:
            m=re.match(r"(translate|scale)\(([^)]+)\)\s*",transform)
            if not m:raise ValueError(f"Unsupported logo transform {transform}")
            a,b=map(float,m[2].split())
            if m[1]=="translate":emit("cm",1,0,0,1,a,b)
            else:emit("cm",a,0,0,b,0,0)
            transform=transform[m.end():]
        for name,op in [("fill","rg"),("stroke","RG")]:
            color=elem.get(name,"none")
            if color!="none":
                emit(op,*(v/255 for v in bytes.fromhex(color.removeprefix("#"))))
        fill,stroke=elem.get("fill",fill),elem.get("stroke",stroke)
        if "stroke-width" in elem.attrib:emit("w",float(elem.attrib["stroke-width"]))
        if elem.get("stroke-linejoin")=="round":emit("j",1)
        if tag in ("svg","g"):
            for child in elem:draw(child,fill,stroke)
        else:
            if tag=="rect":
                x,y,bw,bh,r=(float(elem.attrib[k]) for k in ("x","y","width","height","rx"))
                a=f"A{r} {r} 0 0 1 "
                outline(f"M{x+r} {y}H{x+bw-r}{a}{x+bw} {y+r}V{y+bh-r}{a}{x+bw-r} {y+bh}"
                        f"H{x+r}{a}{x} {y+bh-r}V{y+r}{a}{x+r} {y}Z")
            elif tag=="path":outline(elem.attrib["d"])
            else:raise ValueError(f"Unsupported logo element {tag}")
            emit("S" if fill=="none" else "f*" if stroke=="none" else "B*")
        emit("Q")

    emit("q")
    emit("cm",scale,0,0,-scale,-scale*(left+w/2),scale*(top+h/2))
    draw(root)
    emit("Q")
    return "\n".join(ops)

def print_body(key, source):
    return source

def latex_source(snapshot,assets,*,build_day=None):
    documents=snapshot["reader"]["documents"]
    bodies=[]
    for key in ORDER:
        if key in documents:
            doc=documents[key]
            article=Article({**doc,"html":print_body(key,doc["html"])})
            section = article.body(key, has_solution="solution" in documents)
            if key == "introduction":
                from citation import citation_tex
                abstract, page_break, rest = section.partition(r"\clearpage")
                if not page_break:
                    raise ValueError("Expected a page break after the abstract")
                section = abstract + citation_tex(snapshot["readme_citation"]) + "\n" + page_break + rest
            bodies.append(section)
        if key=="introduction":bodies.append(r"\atlasContents")
    template=(Path(assets)/"manuscript-template.tex").read_text(encoding="utf-8")
    template=template.replace("@@OAQF_MARK@@",logo_pdf(Path(assets)/"oaqf.svg"))
    for key,value in (("TITLE",TITLE),("AUTHOR",AUTHOR),("SUBTITLE",SUBTITLE),("DATE",DATE)):
        template=template.replace("@@"+key+"@@",literal(value))
    body = "\n\n".join(bodies)
    # Fingerprint the exact article and print design with the stamp still
    # blank. A different build day alone must not change the version.
    unsigned = template.replace("@@BODY@@",body)
    version = sha256(unsigned.encode("utf-8")).hexdigest()[:8].upper()
    template = template.replace("@@BUILD_DAY@@",(build_day or date.today()).isoformat())
    return template.replace("@@VERSION@@",version).replace("@@BODY@@",body)

def compile_pdf(source,work):
    """Use a private working directory and rebuild until page references settle."""
    work=Path(work).resolve()
    work.mkdir(exist_ok=True,parents=True)
    tex=work/(BASENAME+".tex")
    tex.write_text(source,encoding="utf-8")
    engine=shutil.which("pdflatex")
    if not engine:raise RuntimeError("Install pdfLaTeX to rebuild the atlas and manuscript together")
    env=os.environ.copy()
    opts=["-interaction=nonstopmode","-halt-on-error","-no-shell-escape","-file-line-error"]
    if os.name=="nt" and "miktex" in engine.lower():
        opts[:0]=["--disable-installer","--miktex-disable-maintenance","--miktex-disable-diagnose"]
        install=Path(engine).parents[3]
        for key in ("TEMP","TMP","TMPDIR","MIKTEX_USERCONFIG","MIKTEX_USERDATA","MIKTEX_LOG_DIR","LOCALAPPDATA","APPDATA"):
            directory=work/key
            directory.mkdir(exist_ok=True)
            env[key]=str(directory)
        env["MIKTEX_USERINSTALL"]=str(install)
        cache=install.parents[1]/"MiKTeX"
        for name in ("miktex/data/le/pdftex/pdflatex.fmt","fonts/map/pdftex/pdftex.map"):
            target=work/"MIKTEX_USERDATA"/name
            original=cache/name
            if original.is_file() and (not target.exists() or original.stat().st_mtime>target.stat().st_mtime):
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copy2(original,target)
    previous=None
    for _ in range(5):
        result=subprocess.run([engine,*opts,tex.name],cwd=work,env=env,capture_output=True,timeout=180)
        if result.returncode:
            raise RuntimeError((result.stdout+result.stderr).decode("utf8","replace")[-1700:])
        state=tuple(tex.with_suffix(ext).read_bytes() for ext in (".toc",".aux",".out"))
        if state==previous:
            log=tex.with_suffix(".log").read_text(encoding="utf-8",errors="replace")
            issues=re.findall(r"^(?:Missing character:|.*has been referenced but does not exist|Overfull \\[hv]box).*",log,re.M)
            if issues:
                raise RuntimeError("Review PDF typesetting before replacing the published file:\n"+"\n".join(issues[:8]))
            return tex.with_suffix(".pdf").read_bytes()
        previous=state
    raise RuntimeError("LaTeX references did not settle after five passes")
