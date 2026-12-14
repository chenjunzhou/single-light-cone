"""Compare the printed index against a fresh LaTeX build and resolve local links."""
from pathlib import Path
import re, subprocess, sys

root = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2 or not __debug__:
    raise SystemExit("usage: python3 -I -B code/check_navigation.py /path/to/main.aux (no -O)")
aux = Path(sys.argv[1]).read_text()
labels = {k: (n, page) for k, n, page in re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux, re.M)}
pages = subprocess.check_output(["pdftotext", "-layout", root/"manuscript/main.pdf", "-"], text=True).split("\f")
index = (root/"CLAIM_EVIDENCE_MAP.md").read_text()
entries = re.findall(r"^\| \[(\w+) ([0-9.]+), p\. (\d+)\]\(manuscript/main.pdf#page=(\d+)\) `([^`]+)`", index, re.M)
kinds = {}
for file in (root/"manuscript").glob("*.tex"):
    source = file.read_text()
    for kind, key in re.findall(r"\\begin\{(definition|remark|theorem|lemma|proposition)\}(?:\[[^]]+\])?\s*\\label\{([^}]+)\}", source):
        kinds[key] = kind.title()
    assert len(re.findall(r"\\begin\{(?:definition|remark|theorem|lemma|proposition)\}", source)) == len([k for k in kinds if "\\label{"+k+"}" in source]), file
assert len(entries) == len(kinds) > 0 and set(kinds) == {row[-1] for row in entries}, set(kinds)
for kind, number, page, target, key in entries:
    assert kinds[key] == kind and page == target and labels[key] == (number,page), key
    assert f"{kind} {number} (" in pages[int(page)-1], key
count = 0
for file in root.rglob("*.md"):
    body = file.read_text()
    for url in re.findall(r"\]\(([^)]+)\)", body):
        if url.startswith(("https:", "http:", "mailto:", "#")):
            continue
        dest = (file.parent/url.split("#")[0]).resolve()
        assert dest.is_relative_to(root) and dest.exists(), (file,url)
        count += 1
    for anchor in re.findall(r"`((?:app|sec|eq|fig|tab|thm|lem|prop|def|rem):[A-Za-z0-9_-]+)`", body):
        if file.name == "CERTIFICATES.md" and anchor in {"prop:2d-obstructions", "eq:2d-isothermal", "app:2d-jt"}:
            continue
        assert anchor in labels, (file,anchor)
for f in (root/"submission/arxiv-source").rglob("*"):
    if f.is_file():
        assert f.read_bytes() == (root/"manuscript"/f.relative_to(root/"submission/arxiv-source")).read_bytes(), f
print(f"PASS: {len(labels)} labels, {len(entries)} numbered entries, {count} local links, matching submission files")
