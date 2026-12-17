"""Run in a Lake environment. Exit 0 for a match, 1 for failure, 2 for differences."""
import argparse
import collections
import difflib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from ledger import ADDED, HIST, MAIN, need, read, sha, verify

VERIFY = Path(__file__).resolve().parent
ROOT = VERIFY.parent
MAIN_FILE = ROOT / "lean/WeightedGrowth.lean"
FURTHER = ROOT / "lean/Further.lean"
HISTORY = ROOT / "lean/History.lean"
SCAN = ROOT / "checks/ScanExamples.lean"
EXPECTED = ROOT / "checks/ScanExamples.txt"
JOINT = VERIFY / "joint/KernelCheck.lean"
BODY = VERIFY / "replay.txt"
GUIDE = ROOT / "checks/MainResults.lean"
PRINTED = ROOT / "checks/MainResults.txt"


def write(path, text):
    path.write_text(text, encoding="utf-8", newline="\n")


def manifest(path):
    entries = {}
    for line in read(path).splitlines():
        digest, name = line.split(None, 1)
        need(name not in entries and re.fullmatch("[0-9a-f]{64}", digest), line)
        entries[name] = digest
    return entries


def inputs(output):
    digests = {}
    for name, files in [("History", [HISTORY]), ("WeightedGrowth", [MAIN_FILE]),
                        ("joint", [MAIN_FILE, FURTHER, JOINT])]:
        entries = manifest(VERIFY / name / "source.sha256")
        for f in files:
            n = f.name if name == "joint" else f.relative_to(ROOT).as_posix()
            need(entries.get(n) == sha(f), f"source digest mismatch: {name}/{n}")
    for f in (MAIN_FILE, FURTHER, HISTORY, SCAN, EXPECTED, BODY, JOINT, GUIDE, PRINTED):
        digests[f.relative_to(ROOT).as_posix()] = sha(f)
    package = ROOT / "SHA256SUMS"
    if package.is_file():
        entries = manifest(package)
        for n, digest in digests.items():
            need(entries.get(n) == digest, f"package digest mismatch: {n}")
    else:
        print("No package SHA256SUMS. Only the module and joint probe hashes are pinned.")
    write(output / "inputs.sha256", "".join(f"{d}  {n}\n" for n, d in digests.items()))
    need(len(read(EXPECTED).splitlines()) == 5, "expected five scan results")
    return digests


def command(args, work, log):
    # Lake may supply relative paths. Resolve these before changing directories.
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        paths = [str(Path(p).resolve()) for p in env.get(key, "").split(os.pathsep) if p]
        if key == "LEAN_PATH":
            paths.insert(0, str(work))
        if paths:
            env[key] = os.pathsep.join(paths)
    print("Running", log.name, flush=True)
    with log.open("wb") as stream:
        proc = subprocess.run(args, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
    text = read(log)
    if proc.returncode or re.search(r"\berror(?:\([^)]*\))?:|sorryAx|\bPANIC\b", text):
        raise RuntimeError(f"Lean failed ({proc.returncode}). See complete output in {log}")
    return text


def references(raw):
    return sorted(set(line[2:] for line in raw.splitlines() if line.startswith("E|")))


def diff(output, name, old, new):
    if old == new:
        return False
    path = output / (name + ".diff")
    delta = difflib.unified_diff([s + "\n" for s in old], [s + "\n" for s in new],
                                 "archive", "current", n=2)
    write(path, "".join(delta))
    print(f"Archive difference: {path.name}", flush=True)
    return True


def inspect(output, name, src, ax, raw, roots):
    table, _, declarations, reports = verify(src, ax, raw, roots)
    archived = VERIFY / name
    old_raw = read(archived / "kernel.txt")
    rows = ["kind\tname"] + sorted(kind + "\t" + n for n, kind in declarations.items())
    edges = references(raw)
    for pair in edges:
        _, target = pair.split("\t")
        need(declarations[target] in "DT", f"excluded reference: {pair}")
    write(output / f"{name}-dependencies.tsv", table)
    write(output / f"{name}-replayed.tsv", "\n".join(rows) + "\n")
    old_rows = read(archived / "replayed.tsv").splitlines()
    old_targets = sorted(line for line in read(archived / "axioms.txt").splitlines()
                         if line.startswith("'") and "axioms" in line)
    new_targets = sorted(line for line in ax.splitlines() if line.startswith("'") and "axioms" in line)
    checks = [
        ("declarations", old_rows, rows),
        ("references", references(old_raw), edges),
        ("dependencies", read(archived / "dependencies.tsv").splitlines(), table.splitlines()),
        ("axiom-reports", old_targets, new_targets),
        ("compiler-output", read(archived / "axioms.txt").strip().splitlines(), ax.strip().splitlines()),
    ]
    changes = [k for k, old, new in checks if diff(output, name + "-" + k, old, new)]
    kinds = collections.Counter(declarations.values())
    return dict(module=name, total=len(declarations), replayed=kinds["D"] + kinds["T"],
                kinds=dict(kinds), references=len(edges), roots=len(roots),
                axiom_queries=len(reports), axiom_free=sum(not a for _, a in reports),
                archive_differences=changes)


def run(output, keep):
    hashes = inputs(output)
    lean = shutil.which("lean")
    need(lean, "no lean executable in this environment")
    version = command([lean, "--version"], ROOT, output / "version.txt").strip()
    print(version, flush=True)
    opts = [lean, "-t0", "-s65536"]
    expected_version = read(ROOT / "lean-toolchain").strip().split(":")[-1].removeprefix("v")
    changed = not re.search(r"\bversion " + re.escape(expected_version) + r"[, )]", version)
    if changed:
        print(f"Compiler version differs from {expected_version}.")
    results = []
    objects = []

    for name, file, roots in [("WeightedGrowth", MAIN_FILE, MAIN), ("History", HISTORY, HIST)]:
        with TemporaryDirectory(prefix="replay_", dir=output) as folder:
            tmp = Path(folder).resolve()

            def stage(source, target):
                path = tmp / target
                shutil.copyfile(source, path)
                need(sha(path) == hashes[source.relative_to(ROOT).as_posix()], f"changed {source}")
                return read(path)

            def compile_source(source, module, label):
                src = stage(source, module + ".lean")
                obj = tmp / (module + ".olean")
                need(not obj.exists(), f"unexpected existing object: {obj}")
                text = command(opts + ["-o", obj.name, module + ".lean"], tmp,
                               output / (label + "-axioms.txt"))
                need(obj.stat().st_size > 0, f"empty object: {obj}")
                digest = sha(obj)
                rel = Path("objects", "History" if name == "History" else "joint", obj.name)
                objects.append(f"{digest}  {rel.as_posix()}\n")
                write(output / "objects.sha256", "".join(objects))
                if keep:
                    copy = output / rel
                    copy.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(obj, copy)
                    need(sha(copy) == digest, f"object copy mismatch: {rel}")
                return src, text

            def replay(label, src, ax, body, targets):
                probe = body.replace('"/orig/', '"')
                need(not re.search(r"^import (WeightedGrowth|Further)\b", probe, re.M),
                     "project module imported into replay base")
                write(tmp / "KernelCheck.lean", probe)
                write(output / (label + "-probe.lean"), probe)
                raw = command(opts + ["KernelCheck.lean"], tmp, output / (label + "-kernel.txt"))
                results.append(inspect(output, label, src, ax, raw, targets))

            src, ax = compile_source(file, "WeightedGrowth", name)
            imports = "".join(line + "\n" for line in src.splitlines() if line.startswith("import "))
            replay(name, src, ax, imports + "import Lean.Elab.Command\nimport Lean.Replay\n" +
                   read(BODY), roots)
            if name == "WeightedGrowth":
                ext, extra = compile_source(FURTHER, "Further", "Further")
                combined = ax + "\n" + extra
                write(output / "joint-axioms.txt", combined)
                replay("joint", src + "\n" + ext, combined, read(JOINT), MAIN + ADDED)
                stage(SCAN, SCAN.name)
                scans = command(opts + [SCAN.name], tmp, output / EXPECTED.name)
                need(scans.splitlines() == read(EXPECTED).splitlines(), "scan examples differ")
                stage(GUIDE, GUIDE.name)
                statements = command(opts + [GUIDE.name], tmp, output / PRINTED.name)
                need(statements.strip() == read(PRINTED).strip(), "principal statements differ")
                reports = [x for x in statements.splitlines() if x.startswith("'") and "axioms" in x]
                need(len(reports) == read(GUIDE).count("#print axioms ") > 0, "missing axiom results")
                recorded = set(combined.splitlines())
                need(all(x in recorded for x in reports), "axiom reports disagree with main build")

    changed = changed or any(item["archive_differences"] for item in results)
    write(output / "summary.json", json.dumps(
        dict(compiler=version, groups=results, scans=5, archive_match=not changed), indent=2) + "\n")
    print("Compilation, calibrated replay and all example and statement checks passed.", flush=True)
    if changed:
        print("The recorded evidence differs. Inspect summary.json and any .diff files.")
        return 2
    print("Archive comparison passed.")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", default="native-results", type=Path,
                        help="fresh result directory")
    parser.add_argument("--keep-olean", action="store_true",
                        help="copy all three compiled objects to the output directory")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    return run(output, args.keep_olean)


if __name__ == "__main__":
    sys.exit(main())
