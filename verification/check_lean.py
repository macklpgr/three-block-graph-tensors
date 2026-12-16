"""Rebuild all included proofs with Lean and an existing pinned Mathlib cache."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SRC = HERE / "lean"
ENGINE = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "Dominant.Graph.maximum", "Dominant.Graph.rigidity",
    "Dominant.Graph.parameters", "Dominant.Graph.Free.sharp_bound",
    "Dominant.Graph.bipartite", "Dominant.Example.nonzero",
    "SignedEnergy.energy_bound", "SignedEnergy.Pattern.odd_rigid",
    "SignedEnergy.Pattern.Null.paired",
    "MassComparison.two_site_precise", "MassComparison.two_site",
    "MassComparison.pair_cross", "MassComparison.pair_high",
    "MassComparison.pair_near", "MassComparison.pair_far",
}
FORBIDDEN = re.compile(
    r"\b(axiom|admit|sorry|sorryAx|unsafe|native_decide|implemented_by|implementedBy"
    r"|ofReduceBool|extern|run_cmd|compile_inductive)\b|debug\.skipKernelTC"
)


def require(test, message):
    if not test:
        raise RuntimeError(message)


def pin(path, revision):
    def git(*cmd):
        return subprocess.check_output(["git", *cmd], cwd=path, text=True).strip()
    require(git("rev-parse", "HEAD") == revision, "Wrong dependency: " + path.name)
    require(not git("status", "--porcelain", "--untracked-files=no"),
            "Tracked changes: " + path.name)
    print("dependency", path.name, revision, flush=True)


def sources():
    ordered, active = {}, set()
    paths = {p.stem: p for p in SRC.glob("*.lean")}
    require(len(paths) == 33, "Missing or unexpected project sources")

    def visit(name):
        if name in ordered:
            return
        require(name in paths and name not in active, "Unresolved import: " + name)
        active.add(name)
        data = paths[name].read_bytes()
        body = data.decode("utf-8")
        require(not FORBIDDEN.search(body), "Source review required: " + name)
        for dep in re.findall(r"^import\s+(\S+)", body, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        ordered[name] = data
        active.remove(name)
    for name in sorted(paths):
        visit(name)
    return ordered


def main():
    root = Path(os.environ["MATHLIB_ROOT"]).resolve()
    engine = Path(os.environ["LEAN4_ROOT"]).resolve()
    lean = engine / "bin/lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require("version 4.24.0," in version and ENGINE in version, version)
    print("Lean 4.24.0", ENGINE)
    pin(root, MATHLIB)
    manifest = (root / "lake-manifest.json").read_bytes()
    print("lake-manifest.json", sha256(manifest).hexdigest())
    packages = []
    for item in json.loads(manifest)["packages"]:
        path = root / ".lake/packages" / item["name"]
        pin(path, item["rev"])
        packages.append(path)
    deps = [p / ".lake/build/lib/lean" for p in [*reversed(packages), root]]
    deps.append(engine / "lib/lean")
    data = sources()
    checked = []
    with tempfile.TemporaryDirectory(prefix="metric-rank-") as fresh:
        tmp = Path(fresh)
        objects = tmp / "objects"
        objects.mkdir()
        env = dict(os.environ, LEAN_NUM_THREADS="1",
                   LEAN_PATH=os.pathsep.join(map(str, [objects, *deps])))
        for name, raw in data.items():
            print(sha256(raw).hexdigest(), name + ".lean", flush=True)
            local = tmp / (name + ".lean")
            local.write_bytes(raw)
            out = objects / (name + ".olean")
            require(not out.exists(), "Non-fresh target")
            run = subprocess.run(
                [lean, "-j", "1", "-o", str(out.relative_to(tmp)), local.name],
                env=env, cwd=tmp, text=True, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            require(run.returncode == 0 and out.is_file(), "Failed: " + name)
            require(local.read_bytes() == raw, "Staged source changed: " + name)
            expected = re.findall(r"^#print axioms\s+(\S+)", raw.decode(), re.M)
            lines = run.stdout.splitlines()
            require(len(lines) == len(expected), "Unexpected diagnostics: " + name)
            for line, short in zip(lines, expected):
                match = re.fullmatch(
                    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                    r"does not depend on any axioms)", line)
                require(match is not None, line)
                theorem, axioms = match.groups()
                require(("." + theorem).endswith("." + short), line)
                used = set(axioms.split(", ")) if axioms else set()
                require(used <= ALLOWED, line)
                checked.append(theorem)
    require(data == sources(), "Project sources changed during verification")
    require(REQUIRED <= set(checked), str(REQUIRED - set(checked)))
    require(len(checked) == 77 and len(set(checked)) == 77, "Unexpected reports")
    print(f"PASS: {len(data)} modules, {len(checked)} dependency reports, no warnings.")


if __name__ == "__main__":
    main()
