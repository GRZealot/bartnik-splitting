"""Rebuild the local library, inspect every declared theorem and replay modules."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

os.chdir(Path(__file__).resolve().parent)
record = Path("verification.json")
record.write_text('{"status":"incomplete"}\n')
runs = {}

def run(name, command):
    p = subprocess.run(command.split(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    Path(name + ".log").write_text(p.stdout)
    runs[name] = dict(command=command, exit=p.returncode)
    if p.returncode:
        sys.exit(p.stdout[-2000:] + "\nFailed: " + command)
    return p.stdout

def check(ok, msg):
    if not ok:
        sys.exit(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

sources = sorted(Path("BartnikCheck").glob("*.lean"))
inputs = sources + [Path(p) for p in ["BartnikCheck.lean", "Check.lean", "lean-toolchain",
          "lakefile.toml", "lake-manifest.json", "Dependencies.lean", "Interfaces.lean", "Boundary.lean", "verify.py"]]
hashes = {str(p): sha(p) for p in inputs}
def inventory(p):
    ns = []
    for line in p.read_text().splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns:
            assert ns.pop() == line.split()[1]
        elif line.startswith("theorem "):
            assert ns[0] == "BartnikCheck"
            yield ".".join(ns[1:] + [line.split()[1]])

decls = [d for p in sources for d in inventory(p)]
check(len(decls) == len(set(decls)) == 284, "Check theorem inventory")
for p in sources + [Path("BartnikCheck.lean"), Path("Check.lean")]:
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", p.read_text()), str(p))
version = run("version", "lake env lean --version").strip()
rev = subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],text=True).strip()
pin = next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"]
           if p["name"] == "mathlib")
check(rev == pin, "mathlib revision mismatch")
run("build", "lake --no-cache build BartnikCheck")
ax = run("axioms", "lake env lean -DwarningAsError=true Check.lean")
pairs = re.findall(r"'BartnikCheck\.([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", ax)
pairs += [(n, "") for n in re.findall(r"'BartnikCheck\.([\w.]+)' does not depend on any axioms", ax)]
check(sorted(n for n, _ in pairs) == sorted(decls), "Incomplete #print axioms coverage")
axioms = {n: [a.strip() for a in items.split(",") if a.strip()] for n, items in pairs}
for n, items in axioms.items():
    check(set(items) <= {"propext","Classical.choice","Quot.sound"}, "Unexpected axiom for " + n)
run("interfaces", "lake env lean -DwarningAsError=true Interfaces.lean")
run("boundary", "lake env lean -DwarningAsError=true Boundary.lean")
graph = run("dependencies", "lake env lean -DwarningAsError=true Dependencies.lean")
names = set(graph.split())
used = sorted(n for n in decls if "BartnikCheck." + n in names)
check({"maximizing_pair", "Hyp.recover", "joint_support", "interior_contact", "attain",
       "sequence_contact", "finite_excess", "slide_excludes", "Tube.shift", "Step.transport",
       "Alternatives.slide", "positive_slide", "CutTest.energy", "TubeEnergy.compare",
       "closed_zero_sets", "WeakMean.propagate", "OriginData.build", "OriginData.quadratic",
       "Initial.first", "Bilateral.dependence", "finite_remainder", "exclude_critical_tail", "simple_turns", "lower_strip", "upper_strip", "realize_strips",
       "tracked_descent", "mixed_error", "touch_of_local", "exhausted_order",
       "exclusion_from_cylinder", "Centre.kernel", "Centre.jet_deriv", "Centre.solves",
       "Centre.chart", "CylinderLaw.local_eq", "CylinderLaw.translate", "Signs.tests",
       "CylinderData.regular", "exclusion_from_regular", "reduce_from_regular", "RegularData.local_data",
       "Centre.make_patch", "Centre.slope", "Centre.build_geometry", "ScalarFlow.flat_near",
       "StripTrace.weighted", "Background.residual", "CylinderLaw.equation_exists",
       "CylinderLaw.even_kills", "CylinderLaw.split_linear", "CylinderLaw.linearized",
       "uniform_second", "Equation.first", "Equation.second", "lift_values", "reduce_from_local", "LocalData.raw_proved",
       "LocalData.actual_jet", "LocalData.kernel_bound", "Geometry.AtBottom.single",
       "Geometry.AtBottom.delta_pos", "Stability.kick", "Stability.growth", "Fibre.square",
       "PhaseBox.positive_branch", "PhaseBox.negative_branch", "PhaseBox.overshoot",
       "return_arc", "flight_flip", "compare_minus", "compare_plus",
       "descend_to", "no_infinite_descent", "reduce_proved", "reduce_from_estimates", "build_tracked",
       "corrected_centre", "tracking_correction", "window_lip", "window_sum", "Rates.jet_test", "Rates.linear_bump", "Rates.unsigned_patch", "ScalarFlow.invariant",
       "build_shooting", "rectangle_bound", "lift_exact", "assemble"} <= set(used),
      "Incomplete traversal")
modules = {"BartnikCheck"} | {"BartnikCheck." + p.stem for p in sources}
for name, flags in [("replay", "")] + ([("fresh", "--fresh ")] if "--fresh" in sys.argv else []):
    out = run(name, "lake env leanchecker " + flags + "--verbose BartnikCheck")
    seen = set(re.findall(r"replaying (BartnikCheck(?:\.\w+)*)\b", out))
    if name == "fresh":
        check("replaying BartnikCheck with --fresh" in out, "Fresh replay did not run")
    else:
        check(modules <= seen, "Missing modules: " + str(modules - seen))
check(hashes == {str(p): sha(p) for p in inputs}, "Inputs changed during verification")
record.write_text(json.dumps(dict(status="passed", scope="N192 selected inferences and conditional maximizing equalities, no formal spacetime conclusion",
    lean=version, mathlib=rev, runs=runs, modules=sorted(modules), axioms=axioms,
    maximizing_dependencies_including_root=used,
    sha256=hashes, log_sha256={n: sha(Path(n+".log")) for n in runs}), indent=2) + "\n")
print(version, rev, len(decls), "theorems,", len(modules), "modules, passed", sep="\n")
