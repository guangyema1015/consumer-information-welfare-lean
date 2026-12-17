"""Clean audit. Run with: lake env python verify.py [--log PATH]."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = ("Equilibrium", "Laws", "Support", "Pressure", "Welfare", "Consequences", "Exchange", "MarginalCut", "MinimumMoments", "PriceTheory")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|trustCompiler)\b")
PIN = "4.28.0-rc1"
MATHLIB = "5352afccd6866369be9de43f5b7ec47203555f44"


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL: " + msg)


def run(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    require(result.returncode == 0 and "warning:" not in result.stdout and
            "error:" not in result.stdout, " ".join(command) + "\n" + result.stdout)
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, help="Write a transcript only on success")
    args = parser.parse_args()
    env = os.environ.copy()
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    require(paths, "Run under lake env after fetching the pinned dependencies.")
    lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = {entry["name"]: entry["rev"] for entry in lock["packages"]}
    require(packages.get("mathlib") == MATHLIB, "unexpected Mathlib pin")
    prefix = run(["lean", "--print-prefix"], ROOT, env)
    lean = str(Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    version = run([lean, "--version"], ROOT, env)
    require("version " + PIN + "," in version, "unexpected toolchain: " + version)
    log = []

    def report(message):
        log.append(message)
        print(message, flush=True)

    report(version)
    for name, rev in sorted(packages.items()):
        dirs = [p for p in paths if p.name == "lean" and len(p.parents) >= 4
                and p.parents[3].name == name and p.parents[3].is_dir()]
        require(len(dirs) <= 1, "duplicate Lake dependency path for " + name)
        path = dirs[0].parents[3] if dirs else ROOT / ".lake" / "packages" / name
        require((path / ".git").exists(), "missing pinned checkout for " + name)
        head = run(["git", "rev-parse", "HEAD"], path, env)
        require(head == rev, name + " commit does not match manifest")
        report(name + " " + rev)

    names = []
    with TemporaryDirectory(prefix="price-theory-") as tmp:
        work = Path(tmp)
        # Never use precompiled results for this project, even on a second run.
        deps = [p for p in paths if len(p.parents) >= 4 and p.parents[3].name in packages]
        env["LEAN_PATH"] = os.pathsep.join([str(work)] + [str(p) for p in deps])
        for mod in MODULES:
            src = ROOT / (mod + ".lean")
            code = src.read_text(encoding="utf-8")
            require(not FORBIDDEN.search(code), "prohibited token in " + src.name)
            names.extend(re.findall(r"^(?:theorem|lemma)\s+([\w.]+)", code, re.M))
            shutil.copyfile(src, work / src.name)
            out = run([lean, "-j4", "-o", mod + ".olean", src.name], work, env)
            report("PASS " + src.name + " sha256=" + sha256(src.read_bytes()).hexdigest())
        # Lean reports transitive axiom dependencies, not just direct ones.
        found = re.findall(r"'PriceTheory\.([\w.]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]"
                           r"|does not depend on any axioms)", out)
        require(len(found) == len(names) == len(set(names)) and
                {n for n, _ in found} == set(names),
                "missing, repeated or unexpected audit target:\n" + out)
        for name, raw in found:
            axioms = {a.strip() for a in raw.split(",") if a.strip()}
            require(axioms <= ALLOWED, name + ": " + str(axioms - ALLOWED))
            report(name + ": " + (", ".join(sorted(axioms)) or "none"))
    report("PASS: " + str(len(names)) + " named theorems and lemmas; "
           "no warnings, proof placeholders or nonstandard axiom dependencies.")
    if args.log:
        args.log.write_text("\n".join(log) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
