# Reading the conditional result

A timelike line maximizes between every pair of its points. The [paper](../paper/Bartnik_proof_note.pdf) must construct such a line in a spacetime. The last implication in the main Lean library concerns functions and two curves on a metric space. Its precise scope matters because the quantities in the paper can have poor regularity near the horizon.

## What is supplied

Read [maximizing_pair](../lean/main/BartnikCheck/DistanceLine.lean#L42) from its hypotheses down to the existential conclusion.

| Input | Meaning in the proposed application | Where the paper supplies it |
|---|---|---|
| Continuous b and d | Future Busemann function and time separation on the relevant domain | §2.1 |
| [SliceMove](../lean/main/BartnikCheck/Attainment.lean#L11) | The two ways to transport an estimate to the chosen slice. The operation is required when the unnormalized distance is positive. | §4.5 |
| [SliceBound](../lean/main/BartnikCheck/Envelope.lean#L92) | A uniform upper bound in the limiting sense on the slice, with local neighborhoods and thresholds | §§4.1–4.4 |
| Compact K, normalization and definition of E | Points witnessing a lower bound in one compact set and the supremum of the attainable levels | §§4.4–4.5 |
| [EscapingTubes](../lean/main/BartnikCheck/Attainment.lean) | An escaping sequence gives a tube with crossings and comparison data | §§2.4, 5–7 |
| Ray extraction, calibration and inequalities | A single pair of curves with maximizing subsegments and inequalities across their junction | Proposition 4.5 |

In particular, [Tube.pde](../lean/main/BartnikCheck/Crossing.lean#L56) provides the two analytic alternatives when the graphs are strictly ordered. Supplying it requires the actual weak inequalities, spectral information, estimates and solution constructions. A proof about those abstract alternatives does not produce geometric data from a Lorentzian metric.

## What follows

There is a contact point y and a pair of curves α, β satisfying the supplied predicate RayPair. The [joint upper-limit condition](../lean/main/BartnikCheck/Envelope.lean#L15) holds there at height E + b(y). The same pair satisfies, for all s,t > 0,

    b(y) − b(α(s)) = d(α(s), y)
    d(α(s), β(t)) = d(α(s), y) + t.

Subsequences used to prove a particular equality may depend on s. The curves cannot depend on s or t. RayPair is a parameter and could even be the constant true predicate. The geometry of the limiting geodesics, removal of a corner, completeness, and the final splitting theorem therefore require the paper. Neither Theorem 1.1 nor Theorem 8.1 is a Lean theorem here.

## Three tests for hidden assumptions

A useful test is to assume the desired conclusion and ask whether that alone would let one manufacture the proposed input. The following examples motivated a second Lean project.

1. **Boundary divergence.** If divergence already holds, there is no bounded bad sequence to which a conditional extraction rule must respond. [Key.ray_boundary](../lean/supplement/Ray.lean) instead takes simultaneous convergence on fixed levels along a common subsequence, independently of the deficit. The geometric compactness giving those levels remains an input.
2. **Energy.** If the positive part is already zero, an abstract test with no mass can conceal the comparison step. [Key.vanishing](../lean/supplement/Energy.lean) uses a single measure, a concrete cutoff and a band-volume bound. The weak test and coercive integral inequalities still have to hold for the actual fields.
3. **Strictness.** Local mean data chosen after seeing the zero set can encode its openness. [Key.strict_tail](../lean/supplement/Mean.lean) uses quantitative weak Harnack control for a fixed measure. Establishing that estimate for the three differences is an elliptic argument.

The supplement imports no main-library module. Its eight declarations have separate proofs. They do not discharge assumptions inside maximizing_pair automatically.

## The returning orbit

In [§7.1](../paper/Bartnik_proof_note.tex#L1817) the paper chooses regular values of the shooting function using Sard's theorem and takes the largest root. In [Turning.lean](../lean/main/BartnikCheck/Turning.lean#L8), minimizing a small linear tilt selects a point with positive derivative and larger shooting values to its right. Given the shooting identities and signs, [simple_turns](../lean/main/BartnikCheck/Turning.lean#L57) produces a sequence of such simple outer roots. Simplicity of every other root is unnecessary for this construction. The result does not formalize Sard's theorem.

Two further choices differ in §7. For the faster orbit, the [manuscript](../paper/Bartnik_proof_note.tex#L1801) continues for one unit of time after crossing zero. The [formal construction](../lean/main/BartnikCheck/Single.lean#L54) instead ends at a prescribed negative position, minus the square root of the perturbation. The [terminal bound](../lean/main/BartnikCheck/PhaseBox.lean#L66) gives the sign needed for the lower barrier.

For growth estimates, the [paper](../paper/Bartnik_proof_note.tex#L1719) chooses 0 < μ < κ/4. The [formal rates](../lean/main/BartnikCheck/Realization.lean#L20) use μ = κ/4 and σ = κ/2. These values satisfy the [two rate bounds](../lean/main/BartnikCheck/JetPaths.lean#L68) σ ≤ κ − μ and 2μ ≤ κ with room to spare for κ > 0. This calculation concerns the rate conditions in that formal argument.

## Limits of the comparison

The 72 groups come from the earlier four-dimensional proof. Some checked arguments are auxiliary or use different hypotheses. No group count measures the proportion of the manuscript verified. In particular, the later extension in §8, including the finite chain of exponents and the two-dimensional product argument, has no corresponding end-to-end formalization. The [statement map](proof-map.md) distinguishes the local comparisons from the statements of the paper.
