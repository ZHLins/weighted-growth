"""Additional native replay of local objects produced by native.py --keep-olean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import urllib.request

HERE = Path(__file__).resolve().parent
LOCK = HERE / "lean4lean-lock.json"
LOCK_SHA = "ededdf3131db2a6e8366b38b5c1c2c9ac12f81c78fc3e53b795fb0ae40ff4bf3"
JOBS = {"joint": ("WeightedGrowth.olean", "Further.olean"), "History": ("WeightedGrowth.olean",)}


def need(value, message):
    if not value:
        raise RuntimeError(message)


def read(p):
    return p.read_text(encoding="utf-8-sig")


def write(p, s):
    p.write_text(s, encoding="utf-8", newline="\n")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_sources(source, folder):
    need(sha(read(LOCK).encode()) == LOCK_SHA, "checker lock mismatch")
    lock = json.loads(read(LOCK))
    rev = lock["commit"]
    print("Lean4Lean", rev, flush=True)
    files = lock["files"]
    need(len(files) == 18, "incomplete source lock")
    for name, digest in files.items():
        if source:
            data = (source / name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/digama0/lean4lean/{rev}/{name}"
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
        need(sha(data) == digest, f"source mismatch: {name}")
        dst = folder / name
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    return files


def build(lean, env, folder, files, output):
    built = set()

    def go(name):
        if name in built:
            return
        need(name in files, f"unlocked module {name}")
        code = read(folder / name)
        for dep in re.findall(r"^import (Lean4Lean\.[A-Za-z0-9_.]+)", code, re.M):
            go(dep.replace(".", "/") + ".lean")
        obj = name.removesuffix(".lean") + ".olean"
        subprocess.run([*lean, "-o", obj, name], cwd=folder, env=env, check=True)
        need((folder / obj).is_file(), f"missing {obj}")
        built.add(name)

    go("Lean4Lean/Replay.lean")
    need(built == set(files), "checker source set mismatch")
    write(output / "sources.sha256", "".join(f"{files[n]}  {n}\n" for n in sorted(built)))
    print("Compiled all 18 hash-checked Lean4Lean modules.", flush=True)


def rows(text):
    pairs = sorted(re.findall(r"^([DTUP])\|(.+)$", text, re.M))
    need(len(pairs) == len({n for k, n in pairs}) > 0, "duplicate or missing declarations")
    n = sum(k in "DT" for k, _ in pairs)
    t = sum(k == "T" for k, _ in pairs)
    for line in ["control: accepted True.intro, rejected Nat.zero at target True, trust 0",
                 f"module: {len(pairs)} constants, {t} theorems, {len(pairs) - n} skipped",
                 f"kernel replay OK: {n} verified"]:
        need(line in text.splitlines(), line)
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path, help="result directory from native.py --keep-olean")
    parser.add_argument("--output", type=Path, default=Path("secondary-results"))
    parser.add_argument("--source", type=Path, help="local pinned Lean4Lean source tree")
    args = parser.parse_args()
    native, output = args.native.resolve(), args.output.resolve()
    command = shutil.which("lean")
    need(command, "run this command inside lake env")
    version = subprocess.check_output([command, "--version"]).decode().strip()
    need("version 4.36.0," in version and version == read(native / "version.txt").strip(),
         "native run and checker must use the same Lean 4.36.0 toolchain")
    pairs = [line.split("  ", 1) for line in read(native / "objects.sha256").splitlines()]
    objects = {n: h for h, n in pairs}
    need(len(pairs) == 3 and set(objects) == {f"objects/{k}/{f}" for k in JOBS for f in JOBS[k]},
         "expected exactly three compiled objects")
    output.mkdir(parents=True, exist_ok=False)
    write(output / "version.txt", version + "\n")
    write(output / "objects.sha256", read(native / "objects.sha256"))
    opts = [command, "-t0", "-s65536"]
    with TemporaryDirectory(prefix="replay_", dir=output) as tmp:
        wd = Path(tmp)
        checker = wd / "src"
        files = load_sources(args.source, checker)
        env = dict(os.environ)
        for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
            paths = [str(Path(p).resolve()) for p in env.get(key, "").split(os.pathsep) if p]
            if key == "LEAN_PATH":
                paths.insert(0, str(checker))
            if paths:
                env[key] = os.pathsep.join(paths)
        build(opts, env, checker, files, output)

        def replay(label):
            folder = wd / label
            folder.mkdir()
            for name in JOBS[label]:
                key = f"objects/{label}/{name}"
                shutil.copyfile(native / key, folder / name)
                need(sha((folder / name).read_bytes()) == objects[key], f"changed object {key}")
            probe = HERE / (label + ".lean")
            need(not re.search(r"^import (WeightedGrowth|Further)\b", read(probe), re.M), "preload")
            shutil.copyfile(probe, folder / "Verify.lean")
            log = output / (label + ".txt")
            with log.open("wb") as f:
                result = subprocess.run([*opts, "Verify.lean"], cwd=folder, env=env,
                                        stdout=f, stderr=subprocess.STDOUT)
            raw = read(log)
            need(not result.returncode and not re.search(r"error:|sorryAx|PANIC|warning:", raw),
                 f"inspect {log.name}")
            for name in JOBS[label]:
                need(sha((folder / name).read_bytes()) == objects[f"objects/{label}/{name}"], name)
            got = rows(raw)
            need(got == rows(read(native / (label + "-kernel.txt"))), "standard ledger mismatch")
            ledger = ["kind\tname"] + [f"{k}\t{n}" for k, n in got]
            need(ledger == read(native / (label + "-replayed.tsv")).splitlines(), "TSV mismatch")
            data = dict(module=label, total=len(got), verified=sum(k in "DT" for k, n in got),
                        theorems=sum(k == "T" for k, n in got), standard_ledger_match=True)
            print(data, flush=True)
            return data

        with ThreadPoolExecutor(max_workers=2) as pool:
            results = list(pool.map(replay, JOBS))
        write(output / "summary.json", json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
