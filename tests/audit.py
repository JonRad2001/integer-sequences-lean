"""Re-query Lean, using the compiled proof modules. Run after lake build.
For an already prepared environment use python3 tests/audit.py --lean-path.
"""
from pathlib import Path
import re
import subprocess
import sys
import tomllib

root = Path(__file__).resolve().parents[1]
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
claims = (root/'provenance/declarations.txt').read_text(encoding="utf-8").splitlines()
if not claims or len(set(claims)) != len(claims):
    raise SystemExit("Empty or duplicate declaration list")
if not all(re.fullmatch(r"[a-zA-Z0-9._]+", s) for s in claims):
    raise SystemExit("Unexpected declaration name")
modules = tomllib.loads((root/'lakefile.toml').read_text(encoding="utf-8"))["lean_lib"][0]["roots"]
# Extra source guard. Dependency checking below and kernel replay are decisive.
for name in modules:
    text = (root/(name + ".lean")).read_text(encoding="utf-8")
    text = re.sub(r"\bset_option maxRecDepth (?:5000|4096) in\b", "", text)
    match = re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|elab|extern|partial|implemented_by|opaque|set_option)\b", text)
    if match:
        raise SystemExit(f"Review {match.group(0)!r} in {name}")
query = "import IntegerSequences\n" + "".join("#print axioms " + c + "\n" for c in claims)
cmd = [] if sys.argv[1:] == ["--lean-path"] else ["lake", "env"]
p = subprocess.run(cmd + ["lean", "--stdin"], cwd=root, input=query.encode(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out = p.stdout.decode("utf-8", errors="replace")
print(out, end="")
if p.returncode:
    raise SystemExit(p.returncode)
results = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.MULTILINE)
seen = set()
for c, deps in results:
    found = {d.strip() for d in deps.split(",") if d.strip()}
    if not found.issubset(permitted):
        raise SystemExit(f"Unapproved axiom for {c}: {found - permitted}")
    seen.add(c)
seen.update(re.findall(r"^'([^']+)' does not depend on any axioms", out, re.MULTILINE))
if seen != set(claims):
    raise SystemExit(f"Unexpected declaration difference: {seen ^ set(claims)}")
print(f"{len(claims)} declarations checked against the three permitted axioms.")
