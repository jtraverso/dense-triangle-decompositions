"""Check the Paper C edition and its binding to the recorded Lean build."""
from hashlib import sha256
import json
from pathlib import Path
import re


root = Path(__file__).resolve().parents[1]
manifest = root / "04_integrity/SHA256SUMS"
formal = root / "05_formalization"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


expected = {name: value for value, name in (
    line.split("  ", 1) for line in manifest.read_text(encoding="utf8").splitlines()
)}
files = {p.relative_to(root).as_posix(): p for p in root.rglob("*")
         if p.is_file() and p != manifest}
if files.keys() != expected.keys():
    raise SystemExit(f"Inventory mismatch: {files.keys() ^ expected.keys()}")
for name, path in files.items():
    if digest(path) != expected[name]:
        raise SystemExit(f"Digest mismatch: {name}")

receipt = json.loads((formal / "evidence/source-receipt.json").read_text(encoding="utf8"))
for name, expected_digest in receipt["source_sha256"].items():
    if digest(formal / "lean" / name) != expected_digest:
        raise SystemExit(f"Lean source differs from the recorded build: {name}")

log = (formal / "evidence/rebuild.log").read_text(encoding="utf8")
attempts = re.split(r"^error: build failed\s*$", log, flags=re.M)
if len(attempts) != 7:
    raise SystemExit("Expected six failed attempts before the recorded success")
final = attempts[-1]
success = "Build completed successfully (358 jobs)."
if not final.rstrip().endswith(success) or log.count(success) != 1:
    raise SystemExit("Missing final successful build")
axioms = re.findall(r"PaperCAxiomAudit\.lean:\d+:\d+: '([^']+)' depends on axioms: \[([^\]]+)\]", final)
allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = (formal / "lean/PaperCAxiomAudit.lean").read_text(encoding="utf8")
if [name for name, _ in axioms] != re.findall(r"^#print axioms (\S+)", audit, re.M) or len(axioms) != 16 or any(
    set(map(str.strip, items.split(","))) != allowed for _, items in axioms
):
    raise SystemExit("Unexpected aggregate axiom report")

print(f"PASS. {len(files)} edition files and {len(receipt['source_sha256'])} recorded Lean sources verified.")
print("PASS. All 16 aggregate axiom reports match the recorded foundational axioms.")

manuscripts = root / "01_manuscript"
english, spanish = (manuscripts / f"rigidity_{language}.md" for language in ("en", "es"))
en = english.read_text(encoding="utf8")
es = spanish.read_text(encoding="utf8")
labels = {
    r"\text{ presente}": r"\text{ present}",
    r"\text{ posterior}": r"\text{ later}",
    r"\text{o}": r"\text{or}",
    r"\text{ con soporte en }": r"\text{ supported on }",
    r"\text{ y }": r"\text{ with }",
}
normalize = es
for translated, original in labels.items():
    normalize = normalize.replace(translated, original)
en_displays, es_displays = [re.findall(r"\$\$(.*?)\$\$", text, re.S)
                            for text in (en, normalize)]
if len(en_displays) != 37 or en_displays != es_displays:
    raise SystemExit("Mismatch in the bilingual displayed formulas")
for text in (en, es):
    if text.count(r"$\square$") != 12 or len(re.findall(r"^\[\d+\]", text, re.M)) != 8:
        raise SystemExit("Mismatch in proof endings or references")
print("PASS. Both manuscripts match on all 37 displays, 12 proof endings and eight references.")
