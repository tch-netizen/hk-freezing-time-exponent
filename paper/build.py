"""Join the manuscript, typeset, audit BibTeX, and optionally test an arXiv archive."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

paper = Path(__file__).resolve().parent
root = paper.parent
out = paper / "out"
out.mkdir(exist_ok=True)
parts = "opening chainproof geometry waits finish upper highdim closing".split()
args = argparse.ArgumentParser()
args.add_argument("--package", action="store_true", help="make a clean arXiv archive and test it")
opts = args.parse_args()
tex = "\n\n".join((paper / (s + ".tex")).read_text(encoding="utf-8-sig").strip()
                  for s in parts) + "\n"
(paper / "main.tex").write_text(tex, encoding="utf-8", newline="\n")
bib = (paper / "references.bib").read_text(encoding="utf-8-sig")
keys = re.findall(r"(?im)^@\w+\s*\{\s*([^,\s]+)", bib)
cited = {k.strip() for c in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", tex)
         for k in c.split(",")}
assert len(keys) == len(set(keys)) and cited == set(keys), (keys, cited)
print("Unique references and cited keys agree:", len(keys))

def run(cmd, base):
    proc = subprocess.run(cmd, cwd=base, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(proc.stdout[-1600:].decode(errors="replace"))
        raise SystemExit(proc.returncode)

pdf = ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
       "-file-line-error"]
def typeset(folder, target):
    cmd = pdf + ["-output-directory=" + target, "main.tex"]
    run(cmd, folder)
    run(cmd, folder)
    log = (folder / target / "main.log").read_text(errors="replace")
    warnings = [x for x in log.splitlines() if re.search(
        r"(Warning:|Overfull|Underfull|undefined references|Rerun to get|^Output written)", x)]
    print("\n".join(warnings))
    if re.search(r"(?i)(\bwarning[: (]|undefined references|undefined citations|Overfull|Underfull|Rerun to get|Missing character:)",log):
        raise RuntimeError("Resolve build warnings before packaging")

editorial = Path(tempfile.mkdtemp(prefix="editorial-", dir=out))
for filename in ("main.tex", "chain.pdf", "references.bib"):
    shutil.copyfile(paper/filename, editorial/filename)
run(pdf + ["main.tex"], editorial)
run(["bibtex", "main"], editorial)
if re.search(r"Warning--|error message", (editorial/"main.blg").read_text(errors="replace")):
    raise RuntimeError("Check the BibTeX log")
typeset(editorial, ".")
bbl = (editorial/"main.bbl").read_text(encoding="utf-8")
assert set(re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", bbl)) == cited
# Keep the packaged bibliography byte-identical to the Git source on Windows.
(paper/"main.bbl").write_text(bbl, encoding="utf-8", newline="\n")
shutil.copyfile(editorial/"main.pdf", paper/"main.pdf")
print("Clean editorial build passed:", editorial.name)

if opts.package:
    files = ("main.tex", "main.bbl", "chain.pdf")
    submission = root / "arxiv"
    submission.mkdir(exist_ok=True)
    if any(f.name not in files for f in submission.iterdir()):
        raise ValueError("Unrecognized submission file")
    for f in files:
        assert re.fullmatch(r"[a-z0-9.]+", f)
        if f.endswith((".bbl",".tex")):
            source = (paper/f).read_text(encoding="utf-8")
            assert not re.search(r"(?i)([a-z]:[/\\]users|/home/|/users/|/mnt/|\\write18)", source)
        shutil.copyfile(paper/f, submission/f)
    test = Path(tempfile.mkdtemp(prefix="arxiv-", dir=out))
    with zipfile.ZipFile(test/"arxiv.zip", "w", compression=zipfile.ZIP_DEFLATED) as archive:
        for f in files:
            archive.write(submission/f, f)
    clean = test / "clean"
    with zipfile.ZipFile(test/"arxiv.zip") as archive:
        assert set(archive.namelist()) == set(files)
        archive.extractall(clean)
    typeset(clean, ".")
    for suffix in (".aux",".out"):
        assert (editorial/("main"+suffix)).read_bytes() == (clean/("main"+suffix)).read_bytes()
    shutil.copyfile(test/"arxiv.zip", root/"arxiv.zip")
    print("Clean zip test passed:", test.name)
