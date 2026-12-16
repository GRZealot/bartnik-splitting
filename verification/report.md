# Verification report

The reference run used Lean 4.30.0 on arm64 macOS and mathlib revision c5ea00351c28e24afc9f0f84379aa41082b1188f. Both project builds started without local build outputs and reused the installed dependency cache. This run did not test downloading dependencies on a new host.

| Project | Named theorems | Project modules including entry point | Checks |
|---|---:|---:|---|
| [Main](main.json) | 284 | 78 | Build, axiom checks, interfaces, input inspection, dependency traversal, ordinary and fresh replay |
| [Supplement](supplement.json) | 8 | 4 | Independent build, axiom checks, ordinary replay |

The new run passed both sets of checks. The JSON files record the commands, inputs and log hashes. Both inventories report only subsets of propext, Classical.choice and Quot.sound. The [main traversal](../lean/main/Dependencies.lean) follows project declarations starting at maximizing_pair. It reaches 241 named project theorems including the root. The other 43 main theorems and the eight supplementary theorems are separately checked. These counts describe dependencies and say nothing about the fraction of a spacetime proof that has been formalized.

## Reproduction

Run the [wrapper](../scripts/verify.sh) from the repository root. The same project checks can be run individually once the pinned dependencies are available.

    (cd lean/main && python3 verify.py --fresh)
    (cd lean/supplement && python3 verify.py)
    python3 scripts/check.py --replay

Use the normal Python interpreter with assertions enabled. An interrupted run can leave a receipt marked incomplete. The verification scripts overwrite their own logs and receipts on each run. To fetch a partial mathlib cache after a failed download, run the cache command used by the wrapper from the affected project or use the full cache with lake exe cache get. Keep the supplied manifests and pinned revision.

The comparison tests the exact local inputs, mathlib revision, Lean release, declarations, axioms and dependency set. Local log hashes are checked against the local receipt. Timings, build messages and machine-specific version strings can vary. The paper build independently checks the bibliography, auxiliary files and, with Poppler available, the extracted page text. A manuscript-to-code link records an editorial judgment about the mathematics. The script checks that it resolves to the indicated declaration or source line.

## Inspect a result

After a build, read [the theorem](../lean/main/BartnikCheck/DistanceLine.lean#L42) alongside its hypotheses. To print the elaborated statement and its axioms, run these commands in lean/main.

    printf 'import BartnikCheck\n#check BartnikCheck.maximizing_pair\n#print axioms BartnikCheck.maximizing_pair\n' > Inspect.lean
    lake env lean Inspect.lean

The [scope notes](assumptions.md) explain the geometry required before these equalities can be used. The paper and the comments in some source files use different numbering. The [crosswalk](groups.md) relates them.
