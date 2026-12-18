"""Recheck the manuscript statements in the pinned Lake environment."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "checks"
RECORDS = ROOT / "extensions/structured/records"


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(path):
    result = {}
    for line in read(path).splitlines():
        h, name = line.split("  ", 1)
        require(name == Path(name).name and name not in result, "Invalid entry " + name)
        result[name] = h
    return result


def main(build):
    recorded = inventory(RECORDS / "objects-and-sources.sha256")
    local = inventory(build / "objects-and-sources.sha256")
    require(local.keys() == recorded.keys(), "Expected the combined build")
    for name, h in local.items():
        require(digest(build / name) == h, "Local hash mismatch for " + name)
        if name.endswith(".lean"):
            require(h == recorded[name], "Source mismatch for " + name)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), env.get("LEAN_PATH", "")])
    compiler = subprocess.check_output(["lean", "--version"], env=env, text=True).strip()
    print(compiler, flush=True)
    require("version 4.36.0," in compiler, "Use the pinned Lean toolchain")
    source = CHECKS / "ManuscriptCheck.lean"
    result = subprocess.run(
        ["lean", "-t0", "-s65536", str(source)], env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding="utf-8"
    )
    output = result.stdout
    if result.returncode or output != read(CHECKS / "ManuscriptCheck.txt"):
        print(output)
        raise SystemExit("Lean failed or the statement transcript changed")
    queries = re.findall(r"^#print axioms (\S+)$", read(source), re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", output, re.M)
    require(len(set(queries)) == 35 and queries == [n for n, _ in reports], "Axiom queries")
    require(all(set(row.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
                for _, row in reports), "Unexpected axiom")
    lines = read(CHECKS / "ManuscriptAxioms.txt").splitlines()[1:]
    require(lines == [name + "   " + deps for name, deps in reports], "Axiom summary")
    previous = {"T|" + n for n in queries if not n.startswith("BodyCheck.")}
    require(len(previous) == 31, "Expected 31 earlier theorems")
    for ledger in ("CheckNative.txt", "CheckSecond.txt"):
        require(previous <= set(read(build / ledger).splitlines()), "Missing theorem in " + ledger)
    print("Statements match. 31 replayed theorems and 4 separate native proofs checked.")
    print("All 35 axiom reports match the recorded list.")


if __name__ == "__main__":
    require(len(sys.argv) == 2, "Pass the combined build directory as the only argument")
    main(Path(sys.argv[1]).resolve())
