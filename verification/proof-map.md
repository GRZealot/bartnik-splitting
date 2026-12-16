# From the paper to Lean

These links identify local arguments in the [56-page manuscript](../paper/Bartnik_proof_note.pdf). Click the statement for TeX, the declaration for its exact hypotheses, and the group number for the earlier audit. The page number is the printed page on which the statement starts. The map records mathematical correspondences read from the two texts. Lean checks the declarations themselves.

Start with [the scope of the final implication](assumptions.md), then follow [all 72 groups](groups.md) or [all 292 declarations](declarations.md).

## Section 1

### [Theorem 1.1](../paper/Bartnik_proof_note.tex#L89) · p. 3

The two distance identities for one pair of curves, conditional on the input data.

[maximizing_pair](../lean/main/BartnikCheck/DistanceLine.lean#L42), [attain](../lean/main/BartnikCheck/Attainment.lean#L36), [slide_excludes](../lean/main/BartnikCheck/Slide.lean#L74).

**Paper argument.** The spacetime construction, geodesic extension and application of the splitting theorem.

Related groups — [G01](groups.md#g01), [G06](groups.md#g06), [G07](groups.md#g07), [G08](groups.md#g08), [G65](groups.md#g65), [G71](groups.md#g71), [G72](groups.md#g72).

## Section 2

### [Lemma 2.1](../paper/Bartnik_proof_note.tex#L433) · p. 11

Uniform late bounds and a contradiction from a bounded deficit. See also the separate fixed-level argument.

[boundary_deficit](../lean/main/BartnikCheck/NullBoundary.lean#L41), [uniform_late](../lean/main/BartnikCheck/Escape.lean#L50), [null_prefix](../lean/main/BartnikCheck/NullBoundary.lean#L30), [Key.ray_boundary](../lean/supplement/Ray.lean#L21).

**Paper argument.** Minimality, extraction of rays, compactness, calibration and local uniform convergence.

Related groups — [G02](groups.md#g02), [G21](groups.md#g21), [G22](groups.md#g22), [G23](groups.md#g23), [G24](groups.md#g24), [G25](groups.md#g25), [G26](groups.md#g26).

### [Lemma 2.2](../paper/Bartnik_proof_note.tex#L499) · p. 13

Scalar escape and short-support comparison.

[supported_drop](../lean/main/BartnikCheck/Escape.lean#L8), [escape_contradiction](../lean/main/BartnikCheck/Escape.lean#L31).

**Paper argument.** Producing short supports and compact sets of velocities via geodesic flow.

Related groups — [G09](groups.md#g09), [G10](groups.md#g10).

### [Lemma 2.3](../paper/Bartnik_proof_note.tex#L524) · p. 13

Finite-cone bounds, a gradient estimate and strictness on an annulus.

[finite_cone_lower](../lean/main/BartnikCheck/Focusing.lean#L8), [finite_cone_upper](../lean/main/BartnikCheck/Focusing.lean#L47), [contact_gradient](../lean/main/BartnikCheck/NullBoundary.lean#L9), [strict_annulus](../lean/main/BartnikCheck/NullBoundary.lean#L15).

**Paper argument.** Product lifts, the tensor inequality, viscosity limits, contact, regularity and null rigidity.

Related groups — [G14](groups.md#g14), [G15](groups.md#g15), [G16](groups.md#g16), [G17](groups.md#g17), [G18](groups.md#g18), [G19](groups.md#g19), [G20](groups.md#g20).

### [Proposition 2.4](../paper/Bartnik_proof_note.tex#L714) · p. 18

No direct formalization.

**Paper argument.** Selecting the components and extending local rigidity on the horizon.

Related groups — [G03](groups.md#g03), [G11](groups.md#g11), [G12](groups.md#g12), [G13](groups.md#g13).

## Section 3

### [Proposition 3.1](../paper/Bartnik_proof_note.tex#L745) · p. 19

Abstract contraction, dependence on the data, tangency and translation of the reduced solutions.

[window_sum](../lean/main/BartnikCheck/Windows.lean#L49), [window_lip](../lean/main/BartnikCheck/Windows.lean#L105), [Bilateral.contraction](../lean/main/BartnikCheck/Weighted.lean#L53), [Bilateral.dependence](../lean/main/BartnikCheck/Weighted.lean#L82), [Initial.origin](../lean/main/BartnikCheck/Initial.lean#L39), [Initial.size](../lean/main/BartnikCheck/Initial.lean#L43), [Initial.first](../lean/main/BartnikCheck/Initial.lean#L50), [Bilateral.reversible](../lean/main/BartnikCheck/Weighted.lean#L108), [Bilateral.centre_ode](../lean/main/BartnikCheck/Weighted.lean#L128), [Centre.chart](../lean/main/BartnikCheck/Germ.lean#L74).

**Paper argument.** The two inverses on actual function spaces, cutoff estimates, higher differentiability and removal of the cutoff.

Related groups — [G27](groups.md#g27), [G28](groups.md#g28), [G29](groups.md#g29), [G30](groups.md#g30), [G31](groups.md#g31), [G32](groups.md#g32), [G33](groups.md#g33).

**The even extension at zero speed.** [G34](groups.md#g34).

## Section 4

### [Lemma 4.1](../paper/Bartnik_proof_note.tex#L936) · p. 25

Consequences of an integrated positive-part inequality in the two directions.

[Travel.affine](../lean/main/BartnikCheck/Travel.lean#L18), [Travel.envelope](../lean/main/BartnikCheck/Travel.lean#L54), [Travel.backward](../lean/main/BartnikCheck/Travel.lean#L71).

**Paper argument.** The BV chain rule, signs of singular derivatives, traces and stopping intervals.

Related groups — [G36](groups.md#g36), [G37](groups.md#g37).

### [Lemma 4.2](../paper/Bartnik_proof_note.tex#L974) · p. 26

Contradiction from the integrated estimate on a stopped interval.

[Stopped.bound](../lean/main/BartnikCheck/Spectrum.lean#L23), [Stopped.impossible](../lean/main/BartnikCheck/Spectrum.lean#L41), [positive_leaf](../lean/main/BartnikCheck/Travel.lean#L91).

**Paper argument.** The geometric expansion and the choice of starting points and intervals.

Related groups — [G05](groups.md#g05), [G39](groups.md#g39), [G40](groups.md#g40).

### [Lemma 4.3](../paper/Bartnik_proof_note.tex#L997) · p. 27

Cubic bounds in the positive case and scalar comparisons for the critical case.

[mirror_coefficients](../lean/main/BartnikCheck/Leaf.lean#L7), [zero_leaf](../lean/main/BartnikCheck/Leaf.lean#L14), [negative_leaf](../lean/main/BartnikCheck/Leaf.lean#L28), [cubic_guards](../lean/main/BartnikCheck/Spectrum.lean#L58).

**Paper argument.** The actual foliation, smooth dependence, identification of its expansion and common parameter domain.

Related groups — [G34](groups.md#g34), [G35](groups.md#g35), [G38](groups.md#g38).

### [Lemma 4.4](../paper/Bartnik_proof_note.tex#L1020) · p. 27

Comparison of the moving and fixed leaf estimates, assuming both Lipschitz bounds.

[mirror_coefficients](../lean/main/BartnikCheck/Leaf.lean#L7), [zero_leaf](../lean/main/BartnikCheck/Leaf.lean#L14), [negative_leaf](../lean/main/BartnikCheck/Leaf.lean#L28).

**Paper argument.** Restarted flow, identification of second jets and the bounds from parameter regularity.

Related groups — [G34](groups.md#g34), [G35](groups.md#g35).

### [Proposition 4.5](../paper/Bartnik_proof_note.tex#L1158) · p. 30

Contact implies simultaneous distance equalities, given extraction and calibration data.

[Hyp.recover](../lean/main/BartnikCheck/DistanceLine.lean#L11), [joint_support](../lean/main/BartnikCheck/Attainment.lean#L52), [interior_contact](../lean/main/BartnikCheck/Contact.lean#L8), [maximizing_pair](../lean/main/BartnikCheck/DistanceLine.lean#L42).

**Paper argument.** Constructing both rays and proving that they join smoothly to give a complete line.

Related groups — [G64](groups.md#g64), [G65](groups.md#g65).

**Normalization, distance estimates and transfer.** [G60](groups.md#g60), [G61](groups.md#g61), [G62](groups.md#g62), [G63](groups.md#g63), [G64](groups.md#g64).

## Section 5

### [Lemma 5.1](../paper/Bartnik_proof_note.tex#L1330) · p. 34

Sign comparisons for tests and scalar consequences of short-segment estimates.

[no_interior_direction](../lean/main/BartnikCheck/NullBoundary.lean#L62), [short_segment_contradiction](../lean/main/BartnikCheck/NullBoundary.lean#L70), [Signs.tests](../lean/main/BartnikCheck/FromCylinder.lean#L29).

**Paper argument.** Constructing supports and passing to divergence inequalities with the actual volume density.

Related groups — [G41](groups.md#g41), [G42](groups.md#g42), [G69](groups.md#g69), [G70](groups.md#g70).

### [Proposition 5.2](../paper/Bartnik_proof_note.tex#L1366) · p. 35

Algebraic linearization from coefficient hypotheses and kernel identities.

[CylinderLaw.linearized](../lean/main/BartnikCheck/CylinderLaw.lean#L103), [Centre.kernel](../lean/main/BartnikCheck/Kernel.lean#L69).

**Paper argument.** The null variation and normalization that identify the operator with the geometric stability operator.

Related groups — [G04](groups.md#g04), [G43](groups.md#g43).

### [Lemma 5.3](../paper/Bartnik_proof_note.tex#L1398) · p. 36

Cutoff, absorption and disappearance of the positive part. A separate proof uses a fixed measure.

[CutForm.commute](../lean/main/BartnikCheck/Positive.lean#L22), [TubeEnergy.coercive](../lean/main/BartnikCheck/Positive.lean#L50), [Forms.nontrivial](../lean/main/BartnikCheck/OpenMass.lean#L81), [CutTest.energy](../lean/main/BartnikCheck/OpenMass.lean#L102), [TubeEnergy.compare](../lean/main/BartnikCheck/Positive.lean#L58), [positive_slide](../lean/main/BartnikCheck/Positive.lean#L91), [Key.commute](../lean/supplement/Energy.lean#L35), [Key.pointwise](../lean/supplement/Energy.lean#L41), [Key.annulus](../lean/supplement/Energy.lean#L70), [Key.mass_mono](../lean/supplement/Energy.lean#L86), [Key.vanishing](../lean/supplement/Energy.lean#L103).

**Paper argument.** The invariant density, coercivity, integration by parts and admissibility of weak tests.

Related groups — [G44](groups.md#g44), [G45](groups.md#g45).

**Escape and the two depth graphs.** [G66](groups.md#g66), [G67](groups.md#g67), [G68](groups.md#g68).

## Section 6

### [Lemma 6.1](../paper/Bartnik_proof_note.tex#L1458) · p. 38

No direct formalization.

**Paper argument.** Global flux and growth bounds for the modified operator.

Related groups — [G46](groups.md#g46).

### [Proposition 6.2](../paper/Bartnik_proof_note.tex#L1511) · p. 39

Ordered iteration, transfer of estimates, and strict separation from local mean data.

[absorb_mass](../lean/main/BartnikCheck/Cylinder.lean#L6), [riesz_step](../lean/main/BartnikCheck/Iteration.lean#L8), [ordered_iteration](../lean/main/BartnikCheck/Iteration.lean#L30), [finite_cylinder](../lean/main/BartnikCheck/Cylinder.lean#L13), [two_norm_transfer](../lean/main/BartnikCheck/Cylinder.lean#L64), [WeakMean.propagate](../lean/main/BartnikCheck/OpenMass.lean#L20), [closed_zero_sets](../lean/main/BartnikCheck/OpenMass.lean#L38), [exhausted_order](../lean/main/BartnikCheck/Limits.lean#L44), [strict_side](../lean/main/BartnikCheck/Iteration.lean#L57), [Key.all_or_none](../lean/supplement/Mean.lean#L17), [Key.strict_tail](../lean/supplement/Mean.lean#L45).

**Paper argument.** Trace spaces, regularity, exhaustion, withdrawal of the cutoff and the actual Harnack inequalities.

Related groups — [G47](groups.md#g47), [G48](groups.md#g48), [G49](groups.md#g49), [G50](groups.md#g50).

### [Proposition 6.3](../paper/Bartnik_proof_note.tex#L1597) · p. 41

Correction by contraction and weighted matching given inverse and local bounds.

[window_sum](../lean/main/BartnikCheck/Windows.lean#L49), [window_lip](../lean/main/BartnikCheck/Windows.lean#L105), [tracking_correction](../lean/main/BartnikCheck/Iteration.lean#L73), [corrected_centre](../lean/main/BartnikCheck/Weighted.lean#L166), [StripTrace.weighted](../lean/main/BartnikCheck/Trace.lean#L34), [OriginData.increment](../lean/main/BartnikCheck/Moment.lean#L52).

**Paper argument.** Construction of the inverse, compatibility of spaces and the actual residual estimate.

Related groups — [G51](groups.md#g51), [G52](groups.md#g52), [G53](groups.md#g53).

### [Lemma 6.4](../paper/Bartnik_proof_note.tex#L1650) · p. 43

Projection and scalar descent estimates with the supplied trajectory and jet bounds.

[finite_remainder](../lean/main/BartnikCheck/Remainder.lean#L12), [CylinderLaw.error_control](../lean/main/BartnikCheck/Remainder.lean#L40), [OriginData.positive](../lean/main/BartnikCheck/Moment.lean#L67), [OriginData.quadratic](../lean/main/BartnikCheck/Moment.lean#L75), [OriginData.build](../lean/main/BartnikCheck/Moment.lean#L93), [slow_tail](../lean/main/BartnikCheck/Decay.lean#L11), [centre_slow](../lean/main/BartnikCheck/Orbit.lean#L28), [tracked_descent](../lean/main/BartnikCheck/Synthesis.lean#L41), [velocity_sq_bound](../lean/main/BartnikCheck/Velocity.lean#L9).

**Paper argument.** Harnack and Schauder bounds, projection against the adjoint density and realization of the scalar flow.

Related groups — [G54](groups.md#g54), [G55](groups.md#g55).

## Section 7

### [Proposition 7.1](../paper/Bartnik_proof_note.tex#L1881) · p. 48

Turning orbits, mixed errors, strict barriers and finite-cylinder sliding given local data.

[simple_turns](../lean/main/BartnikCheck/Turning.lean#L57), [PhaseBox.negative_branch](../lean/main/BartnikCheck/Branches.lean#L57), [mixed_error](../lean/main/BartnikCheck/StripEstimates.lean#L42), [Rates.jet_test](../lean/main/BartnikCheck/LocalJet.lean#L86), [lower_slide](../lean/main/BartnikCheck/UniformSlide.lean#L70), [upper_slide](../lean/main/BartnikCheck/UniformSlide.lean#L92), [critical_slide](../lean/main/BartnikCheck/Synthesis.lean#L96), [Alternatives.slide](../lean/main/BartnikCheck/Dichotomy.lean#L56).

**Paper argument.** Uniform estimates in the geometric coordinates and the passage from weak inequalities to contact tests.

The proof in [§7.1](../paper/Bartnik_proof_note.tex#L1817) uses regular values. The [Lean construction](assumptions.md#the-returning-orbit) takes a different route to a simple turning point.

Related groups — [G56](groups.md#g56), [G57](groups.md#g57), [G58](groups.md#g58), [G59](groups.md#g59), [G71](groups.md#g71).

**From a fixed translation to attainment.** [G71](groups.md#g71), [G72](groups.md#g72).

## Section 8

### [Theorem 8.1](../paper/Bartnik_proof_note.tex#L1932) · p. 49

No direct formalization of the dimension extension.

**Paper argument.** Dimension-dependent geometry, weighted spaces, finite exponent iteration, endpoint Harnack estimates and the separate two-dimensional corollary.

