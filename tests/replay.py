"""Replay every local proof module in the kernel after lake build."""
from pathlib import Path
import subprocess
import tomllib

root = Path(__file__).resolve().parents[1]
modules = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))["lean_lib"][0]["roots"]
sources = {p.stem for p in root.glob("*.lean")}
if sources != set(modules) or len(modules) != len(sources):
    raise SystemExit("List every Lean file exactly once in lakefile.toml")
subprocess.run(["lake", "env", "leanchecker", "-v", *modules[1:], modules[0]],
               cwd=root, check=True)
