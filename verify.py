"""Run a clean Lean build, replay and audit. Only the Python standard library is used."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
proofs = [Path("Tri.lean"), *sorted(Path("Tri").glob("*.lean"))]
inputs = [*proofs, Path("Audit.lean"), Path("Statements.lean"), Path("lean-toolchain"),
          Path("lake-manifest.json"), Path("lakefile.toml"), Path("verify.py")]
if json.loads(Path("lake-manifest.json").read_text())["packages"]:
    sys.exit("Unexpected external packages")
claims = []
for f in proofs:
    src = f.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|run_tac|skipKernelTC|trustCompiler)\b", src):
        sys.exit(f"Prohibited token in {f}")
    claims += re.findall(r"^theorem ([^ {]+)", src, re.M)
checks = re.findall(r"^#print axioms Tri\.([^\s]+)", Path("Statements.lean").read_text(), re.M)
if not claims or sorted(claims) != sorted(checks):
    sys.exit("Mismatch between public theorems and axiom checks")

logs = {}
with tempfile.TemporaryDirectory(dir=root, prefix=".verify-") as tmp:
    for f in inputs:
        target = Path(tmp) / f
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(f.read_bytes().replace(b"\r\n", b"\n"))
    def run(args, expected):
        print("+", *args, flush=True)
        proc = subprocess.run(args, cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace")
        s = proc.stdout
        if proc.returncode or expected not in s or "warning:" in s or "sorryAx" in s:
            sys.exit(s + "\nFailed verification")
        return "$ " + " ".join(args) + "\n" + s.rstrip() + "\nexit 0\n"
    logs["build.txt"] = (run(["lean", "--version"], "4.36.0") +
                         run(["lake", "--version"], "4.36.0") +
                         run(["lake", "build"], "Build completed successfully"))
    logs["statements.txt"] = run(["lake", "env", "lean", "Statements.lean"], "Tri.multi_bounds")
    logs["axioms.txt"] = run(["lake", "env", "lean", "--run", "Audit.lean"], "PASS  11 modules")
    logs["replay.txt"] = run(["lake", "env", "leanchecker", "--fresh", "--verbose", "Tri"],
                             "replaying Tri with --fresh")
    logs["sha256.txt"] = "".join(
        hashlib.sha256((Path(tmp)/f).read_bytes()).hexdigest() + "  " + f.as_posix() + "\n"
        for f in inputs)
print("PASS", len(claims), "public theorems and all project declarations")
if "--record" in sys.argv:
    out = root / "verification"
    out.mkdir(exist_ok=True)
    for name, contents in logs.items():
        (out/name).write_bytes(contents.encode("utf-8"))
