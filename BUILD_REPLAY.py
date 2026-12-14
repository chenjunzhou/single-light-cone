"""Clean-room compile and pixel/text check against bundled main.pdf.
Usage: python -I -B BUILD_REPLAY.py /absolute/path/to/extracted_bundle /absolute/path/outside/bundle/build-work
"""
import sys, re, hashlib, shutil, subprocess as s, json
from pathlib import Path
from xml.etree import ElementTree as ET
if len(sys.argv)!=3: raise SystemExit(__doc__)
src,work=map(Path,sys.argv[1:]);src=src.resolve();work=work.resolve()
if work.is_relative_to(src): raise SystemExit("work directory must be outside the extracted bundle")
work.mkdir(parents=True,exist_ok=False); dst=work/"build"; shutil.copytree(src/"manuscript",dst); (dst/"main.pdf").unlink()
for i in range(3):
 with (work/f"pass{i+1}.log").open("wb") as log: s.run(["pdflatex","-interaction=nonstopmode","-halt-on-error","-no-shell-escape","main.tex"],cwd=dst,stdout=log,stderr=s.STDOUT,check=True)
log=(dst/"main.log").read_text(errors="replace");bad=re.findall(r"^.*(?:Overfull|undefined references|Citation .+ undefined|Reference .+ undefined|multiply defined|Rerun to get|There were undefined).*$",log,re.M|re.I);assert not bad,bad
ref=src/"manuscript/main.pdf";new=dst/"main.pdf";call=s.check_output
rt=call(["pdftotext","-layout",ref,"-"]);nt=call(["pdftotext","-layout",new,"-"]);assert rt==nt,"rebuilt PDF extracted text differs";assert b"??" not in nt
pages=int(re.search(r"^Pages:\s+(\d+)",call(["pdfinfo",ref],text=True),re.M)[1]);assert pages>2
bbox=ET.fromstring(re.sub(rb"[\x00-\x08\x0b\x0c\x0e-\x1f]",b"",call(["pdftotext","-bbox",new,"-"])));sheets=bbox.findall(".//{*}page");assert len(sheets)==pages
for p in sheets:
 words=p.findall(".//{*}word");assert words and all(float(w.get("xMin"))>=0 and float(w.get("xMax"))<=float(p.get("width")) and float(w.get("yMin"))>=0 and float(w.get("yMax"))<=float(p.get("height")) for w in words)
for pdf,prefix in [(ref,"original"),(new,"rebuild")]:s.run(["pdftoppm","-r","144","-png",str(pdf),str(work/prefix)],check=True)
def hashes(prefix):return [hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(work.glob(prefix+"-*.png"))]
h=hashes("original");assert len(h)==pages and h==hashes("rebuild");print(json.dumps({"pages":pages,"clean_tex_passes":3,"extracted_text_identical":True,"matched_page_rasters_144dpi":len(h),"bbox_pages_checked":len(sheets),"page_render_sha256":h},indent=2))
