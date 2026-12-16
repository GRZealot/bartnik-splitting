# Crosswalk from the earlier audit

The audit divided fifteen working texts into 72 groups. A group can contain several arguments. The 44 groups with main-library checks and the 28 with only paper analysis count tasks in that audit, not fractions of the current proof. N numbers and line spans identify the earlier notes. Each manuscript link leads to a related passage in the current English source. Some earlier arguments had stronger hypotheses or different proofs. The links identify topics and do not assert equivalence.

See the [statement map](proof-map.md) for the final paper and the [declaration index](declarations.md) for downstream dependencies. The eight Key declarations supplement three groups without changing the original counts.

## G01

[Spacetime reduction](../paper/Bartnik_proof_note.tex#L80) · N192 L6-22

Main library — paper argument only.

**Paper input.** The Cauchy splitting, minimal past set and final splitting theorem are geometric inputs.

## G02

[One-sided distances](../paper/Bartnik_proof_note.tex#L433) · N192 L23-28

Main library — [boundary_deficit](../lean/main/BartnikCheck/NullBoundary.lean#L41).

**Paper input.** Ray selection, finiteness and locally uniform convergence require geometric arguments.

## G03

[Early boundary](../paper/Bartnik_proof_note.tex#L714) · N192 L30-37

Main library — paper argument only.

**Paper input.** Causal inextendibility alone gives no affine completeness.

## G04

[Stability on two slices](../paper/Bartnik_proof_note.tex#L890) · N192 L38-45

Main library — paper argument only.

**Paper input.** Construct the variations and principal eigenfunctions separately on each slice.

## G05

[Negative eigenvalue](../paper/Bartnik_proof_note.tex#L974) · N192 L46-50

Main library — [Stopped.bound](../lean/main/BartnikCheck/Spectrum.lean#L23), [Stopped.impossible](../lean/main/BartnikCheck/Spectrum.lean#L41).

**Paper input.** Supply the BV signs, continuation and a stopped family.

## G06

[Finite supremum](../paper/Bartnik_proof_note.tex#L1132) · N192 L52-63

Main library — [finite_excess](../lean/main/BartnikCheck/Envelope.lean#L150), [attain](../lean/main/BartnikCheck/Attainment.lean#L36).

**Paper input.** Supply the slice transfer, local bound, normalization and escape data.

## G07

[Closed levels and sign cases](../paper/Bartnik_proof_note.tex#L1177) · N192 L65-74

Main library — [Tube.shift](../lean/main/BartnikCheck/Crossing.lean#L76), [Alternatives.slide](../lean/main/BartnikCheck/Dichotomy.lean#L56), [sequence_contact](../lean/main/BartnikCheck/Sequence.lean#L9).

**Paper input.** Construct the tube and verify both sets of analytic hypotheses.

## G08

[Order contradiction and splitting](../paper/Bartnik_proof_note.tex#L1906) · N192 L75-80

Main library — [slide_excludes](../lean/main/BartnikCheck/Slide.lean#L74), [maximizing_pair](../lean/main/BartnikCheck/DistanceLine.lean#L42).

**Paper input.** Pass from equalities to a complete timelike line and then to an isometric product.

## G09

[Divergence of time separation](../paper/Bartnik_proof_note.tex#L499) · N178 L10-19

Main library — paper argument only.

**Paper input.** The earlier endpoint must lie strictly in the chronological past.

## G10

[Escaping velocity](../paper/Bartnik_proof_note.tex#L499) · N178 L29-41

Main library — [supported_drop](../lean/main/BartnikCheck/Escape.lean#L8), [escape_contradiction](../lean/main/BartnikCheck/Escape.lean#L31).

**Paper input.** Short supports and compactness of initial velocities are geometric inputs.

## G11

[Null branch](../paper/Bartnik_proof_note.tex#L714) · N179 L8-21

Main library — paper argument only.

**Paper input.** Establish disjointness in the required chronological direction.

## G12

[Contact of the lifts](../paper/Bartnik_proof_note.tex#L710) · N179 L25-40

Main library — paper argument only.

**Paper input.** Control the limiting order and continue the local coincidence.

## G13

[Early components](../paper/Bartnik_proof_note.tex#L714) · N179 L41-46

Main library — paper argument only.

**Paper input.** Use compact slices and local openness of boundary components.

## G14

[Causal order on the product](../paper/Bartnik_proof_note.tex#L524) · N131 L23-32

Main library — paper argument only.

**Paper input.** Identify the graphs and slopes without assuming order at finite levels.

## G15

[Finite cone supports](../paper/Bartnik_proof_note.tex#L524) · N131 L33-45

Main library — [finite_cone_lower](../lean/main/BartnikCheck/Focusing.lean#L8), [finite_cone_upper](../lean/main/BartnikCheck/Focusing.lean#L47).

**Paper input.** Construct the short and long supports and supply Raychaudhuri's inequality.

## G16

[Transverse ellipticity](../paper/Bartnik_proof_note.tex#L592) · N131 L46-57

Main library — paper argument only.

**Paper input.** Verify the common direction, screen and sign of the principal part.

## G17

[Viscosity passage](../paper/Bartnik_proof_note.tex#L592) · N131 L58-72

Main library — paper argument only.

**Paper input.** Justify strict contact limits and errors in the common principal matrix.

## G18

[Gradient at contact](../paper/Bartnik_proof_note.tex#L592) · N131 L73-78

Main library — [contact_gradient](../lean/main/BartnikCheck/NullBoundary.lean#L9).

**Paper input.** Justify the positive measure argument and limiting tests.

## G19

[Annular comparison](../paper/Bartnik_proof_note.tex#L592) · N131 L79-84

Main library — [strict_annulus](../lean/main/BartnikCheck/NullBoundary.lean#L15).

**Paper input.** Choose the interior ball, control the Pucci operator and obtain regularity.

## G20

[Totally geodesic patch](../paper/Bartnik_proof_note.tex#L710) · N131 L85-88

Main library — paper argument only.

**Paper input.** Rule out a corner in the correct time direction and continue the identity.

## G21

[Use of the ray argument](../paper/Bartnik_proof_note.tex#L404) · N182 L8-14

Main library — paper argument only.

**Paper input.** Only the minimal past set case is needed.

## G22

[Initial data](../paper/Bartnik_proof_note.tex#L425) · N182 L24-29

Main library — paper argument only.

**Paper input.** Distinguish normalization by time from unit proper speed.

## G23

[Uniform late estimates](../paper/Bartnik_proof_note.tex#L433) · N182 L45-52

Main library — [uniform_late](../lean/main/BartnikCheck/Escape.lean#L50).

**Paper input.** Exclude null limits and produce the calibrated ray geometrically.

## G24

[Relative deficit](../paper/Bartnik_proof_note.tex#L433) · N183 L8-22

Main library — paper argument only.

**Paper input.** Minimality rules out a proper terminal indecomposable past subset.

## G25

[Lipschitz control](../paper/Bartnik_proof_note.tex#L439) · N183 L41-46

Main library — paper argument only.

**Paper input.** Compact initial velocities give supports for a common limiting function.

## G26

[Boundary divergence](../paper/Bartnik_proof_note.tex#L433) · N183 L47-56

Main library — [boundary_deficit](../lean/main/BartnikCheck/NullBoundary.lean#L41), [null_prefix](../lean/main/BartnikCheck/NullBoundary.lean#L30).

Independent supplement — [Key.ray_boundary](../lean/supplement/Ray.lean#L21).

**Paper input.** Obtain the simultaneous fixed-level limits from compactness.

## G27

[Two reductions](../paper/Bartnik_proof_note.tex#L730) · N170 L6-36

Main library — paper argument only.

**Paper input.** Construct the spatial and timelike nonlinear operators separately.

## G28

[Scalar inverse](../paper/Bartnik_proof_note.tex#L785) · N170 L37-50

Main library — paper argument only.

**Paper input.** Supply the zero-data integration and weighted estimates.

## G29

[Complementary inverse](../paper/Bartnik_proof_note.tex#L785) · N170 L51-56

Main library — paper argument only.

**Paper input.** Construct the invariant density and the restricted inverse.

## G30

[Local cutoff](../paper/Bartnik_proof_note.tex#L805) · N170 L57-77

Main library — [window_sum](../lean/main/BartnikCheck/Windows.lean#L49), [window_lip](../lean/main/BartnikCheck/Windows.lean#L105).

**Paper input.** Prove local Sobolev product estimates in the chosen weights.

## G31

[Fixed point and tangency](../paper/Bartnik_proof_note.tex#L832) · N170 L78-85

Main library — [Bilateral.contraction](../lean/main/BartnikCheck/Weighted.lean#L53), [Bilateral.dependence](../lean/main/BartnikCheck/Weighted.lean#L82), [Initial.origin](../lean/main/BartnikCheck/Initial.lean#L39), [Initial.size](../lean/main/BartnikCheck/Initial.lean#L43), [Initial.first](../lean/main/BartnikCheck/Initial.lean#L50).

**Paper input.** Supply the actual inverse, trace estimate and quadratic bounds.

## G32

[Higher smoothness](../paper/Bartnik_proof_note.tex#L832) · N170 L86-92

Main library — paper argument only.

**Paper input.** Control difference quotients with loss of weight through order six.

## G33

[Moving origin](../paper/Bartnik_proof_note.tex#L768) · N170 L93-94

Main library — [Bilateral.reversible](../lean/main/BartnikCheck/Weighted.lean#L108), [Bilateral.centre_ode](../lean/main/BartnikCheck/Weighted.lean#L128), [Centre.chart](../lean/main/BartnikCheck/Germ.lean#L74).

**Paper input.** Verify smallness on windows and inclusion of constant solutions.

## G34

[Squared speed](../paper/Bartnik_proof_note.tex#L879) · N170 L95-103

Main library — [mirror_coefficients](../lean/main/BartnikCheck/Leaf.lean#L7), [zero_leaf](../lean/main/BartnikCheck/Leaf.lean#L14).

**Paper input.** Supply smooth even extension and the geometric formula on positive leaves.

## G35

[Negative continuation](../paper/Bartnik_proof_note.tex#L1020) · N171 L19-36

Main library — [negative_leaf](../lean/main/BartnikCheck/Leaf.lean#L28).

**Paper input.** Derive both Lipschitz bounds using the inverse foliation.

## G36

[Past denominator](../paper/Bartnik_proof_note.tex#L926) · N171 L70-85

Main library — [past_denominator](../lean/main/BartnikCheck/Leaf.lean#L44).

**Paper input.** Establish the distance cone estimates and identify the correct high-distance component.

## G37

[Directed BV comparison](../paper/Bartnik_proof_note.tex#L936) · N171 L86-90

Main library — [Travel.affine](../lean/main/BartnikCheck/Travel.lean#L18), [Travel.envelope](../lean/main/BartnikCheck/Travel.lean#L54), [Travel.backward](../lean/main/BartnikCheck/Travel.lean#L71).

**Paper input.** Prove the positive-part integral inequality with its traces.

## G38

[Positive eigenvalue](../paper/Bartnik_proof_note.tex#L997) · N185 L32-51

Main library — [cubic_guards](../lean/main/BartnikCheck/Spectrum.lean#L58).

**Paper input.** Provide the Taylor expansion on a common domain.

## G39

[Initial slope](../paper/Bartnik_proof_note.tex#L974) · N185 L52-65

Main library — paper argument only.

**Paper input.** Choose a differentiability point and then a long segment in the required order.

## G40

[Forward positivity](../paper/Bartnik_proof_note.tex#L1089) · N185 L66-80

Main library — [positive_leaf](../lean/main/BartnikCheck/Travel.lean#L91).

**Paper input.** Justify the stopping times and interior slope bound.

## G41

[Tube graph](../paper/Bartnik_proof_note.tex#L1282) · N186 L46-51

Main library — paper argument only.

**Paper input.** Compute null normals, orientation and normalization.

## G42

[Weak divergence form](../paper/Bartnik_proof_note.tex#L1330) · N186 L63-75

Main library — paper argument only.

**Paper input.** Control mollification and the singular Hessian on charts.

## G43

[Linearization](../paper/Bartnik_proof_note.tex#L1366) · N186 L76-83

Main library — [CylinderLaw.linearized](../lean/main/BartnikCheck/CylinderLaw.lean#L103), [Centre.kernel](../lean/main/BartnikCheck/Kernel.lean#L69).

**Paper input.** Identify the geometric operator and adjoint kernel.

## G44

[Positive energy](../paper/Bartnik_proof_note.tex#L1398) · N186 L84-94

Main library — [CutForm.commute](../lean/main/BartnikCheck/Positive.lean#L22), [TubeEnergy.coercive](../lean/main/BartnikCheck/Positive.lean#L50).

**Paper input.** Construct the actual density and small perturbation estimates.

## G45

[Positive part](../paper/Bartnik_proof_note.tex#L1411) · N186 L95-99

Main library — [Forms.nontrivial](../lean/main/BartnikCheck/OpenMass.lean#L81), [CutTest.energy](../lean/main/BartnikCheck/OpenMass.lean#L102), [TubeEnergy.compare](../lean/main/BartnikCheck/Positive.lean#L58), [positive_slide](../lean/main/BartnikCheck/Positive.lean#L91).

Independent supplement — [Key.commute](../lean/supplement/Energy.lean#L35), [Key.pointwise](../lean/supplement/Energy.lean#L41), [Key.annulus](../lean/supplement/Energy.lean#L70), [Key.mass_mono](../lean/supplement/Energy.lean#L86), [Key.vanishing](../lean/supplement/Energy.lean#L103).

**Paper input.** Realize the test fields and annular bounds from the same weak equation.

## G46

[Extension across zero](../paper/Bartnik_proof_note.tex#L1458) · N187 L10-28

Main library — paper argument only.

**Paper input.** Establish the actual cutoff bounds and compatibility with the weak inequalities.

## G47

[Finite cylinders](../paper/Bartnik_proof_note.tex#L1511) · N187 L29-38

Main library — [absorb_mass](../lean/main/BartnikCheck/Cylinder.lean#L6), [riesz_step](../lean/main/BartnikCheck/Iteration.lean#L8), [ordered_iteration](../lean/main/BartnikCheck/Iteration.lean#L30), [finite_cylinder](../lean/main/BartnikCheck/Cylinder.lean#L13).

**Paper input.** Justify traces, monotonicity and strong convergence for the PDE.

## G48

[Difference quotients](../paper/Bartnik_proof_note.tex#L1509) · N187 L39-48

Main library — paper argument only.

**Paper input.** Prove the uniform interior estimates and compactness.

## G49

[Removing the cutoff](../paper/Bartnik_proof_note.tex#L1509) · N187 L49-54

Main library — [two_norm_transfer](../lean/main/BartnikCheck/Cylinder.lean#L64).

**Paper input.** Show the solution lies in the region of agreement and take the limit.

## G50

[Strict separation](../paper/Bartnik_proof_note.tex#L1511) · N187 L55-57

Main library — [WeakMean.propagate](../lean/main/BartnikCheck/OpenMass.lean#L20), [closed_zero_sets](../lean/main/BartnikCheck/OpenMass.lean#L38), [exhausted_order](../lean/main/BartnikCheck/Limits.lean#L44), [strict_side](../lean/main/BartnikCheck/Iteration.lean#L57).

Independent supplement — [Key.all_or_none](../lean/supplement/Mean.lean#L17), [Key.strict_tail](../lean/supplement/Mean.lean#L45).

**Paper input.** Derive quantitative Harnack control from the PDE on a connected open tail.

## G51

[Scope of tracking](../paper/Bartnik_proof_note.tex#L1597) · N188 L6-34

Main library — paper argument only.

**Paper input.** Construct the splitting into kernel and complement and normalize the adjoint eigenfunction.

## G52

[Two weights](../paper/Bartnik_proof_note.tex#L1593) · N188 L35-50

Main library — [window_sum](../lean/main/BartnikCheck/Windows.lean#L49), [window_lip](../lean/main/BartnikCheck/Windows.lean#L105).

**Paper input.** Establish the weighted inverse and compatibility of solutions.

## G53

[Compactly supported residual](../paper/Bartnik_proof_note.tex#L1597) · N188 L51-60

Main library — [tracking_correction](../lean/main/BartnikCheck/Iteration.lean#L73), [corrected_centre](../lean/main/BartnikCheck/Weighted.lean#L166), [StripTrace.weighted](../lean/main/BartnikCheck/Trace.lean#L34), [OriginData.increment](../lean/main/BartnikCheck/Moment.lean#L52).

**Paper input.** Check the inverse and residual for the specific cutoff.

## G54

[Quadratic projection bound](../paper/Bartnik_proof_note.tex#L1648) · N188 L61-67

Main library — [finite_remainder](../lean/main/BartnikCheck/Remainder.lean#L12), [CylinderLaw.error_control](../lean/main/BartnikCheck/Remainder.lean#L40), [OriginData.positive](../lean/main/BartnikCheck/Moment.lean#L67), [OriginData.quadratic](../lean/main/BartnikCheck/Moment.lean#L75), [OriginData.build](../lean/main/BartnikCheck/Moment.lean#L93).

**Paper input.** Use Harnack and Schauder to control local jets by the scalar projection.

## G55

[Slow descent](../paper/Bartnik_proof_note.tex#L1650) · N188 L68-79

Main library — [slow_tail](../lean/main/BartnikCheck/Decay.lean#L11), [centre_slow](../lean/main/BartnikCheck/Orbit.lean#L28), [tracked_descent](../lean/main/BartnikCheck/Synthesis.lean#L41), [velocity_sq_bound](../lean/main/BartnikCheck/Velocity.lean#L9).

**Paper input.** Identify the physical trajectory, even extension and velocity equation.

## G56

[Critical translation](../paper/Bartnik_proof_note.tex#L1706) · N189 L8-12

Main library — paper argument only.

**Paper input.** Only the one-sided argument is relevant here.

## G57

[Perturbation of the orbit](../paper/Bartnik_proof_note.tex#L1731) · N189 L20-33

Main library — [simple_turns](../lean/main/BartnikCheck/Turning.lean#L57), [PhaseBox.positive_branch](../lean/main/BartnikCheck/Branches.lean#L12), [PhaseBox.negative_branch](../lean/main/BartnikCheck/Branches.lean#L57), [Geometry.AtBottom.single](../lean/main/BartnikCheck/Single.lean#L47).

The paper selects a regular value. The Lean construction selects a single outer simple root by minimizing a tilted function. See [the distinction](assumptions.md#the-returning-orbit).

**Paper input.** Supply the parameter dependence and the common phase domain.

## G58

[Strict barriers](../paper/Bartnik_proof_note.tex#L1839) · N189 L34-54

Main library — [mixed_error](../lean/main/BartnikCheck/StripEstimates.lean#L42), [Rates.jet_test](../lean/main/BartnikCheck/LocalJet.lean#L86), [LocalData.raw_proved](../lean/main/BartnikCheck/Raw.lean#L75).

**Paper input.** Provide the coordinate estimates for the background and the perturbations.

## G59

[Sliding in both directions](../paper/Bartnik_proof_note.tex#L1881) · N189 L55-68

Main library — [lower_slide](../lean/main/BartnikCheck/UniformSlide.lean#L70), [upper_slide](../lean/main/BartnikCheck/UniformSlide.lean#L92), [critical_slide](../lean/main/BartnikCheck/Synthesis.lean#L96).

**Paper input.** Verify how weak solutions and strict tests meet on the cylinder.

## G60

[One-sided normalization](../paper/Bartnik_proof_note.tex#L1132) · N190 L6-28

Main library — paper argument only.

**Paper input.** Choose the past endpoints and allow the joint upper limit to be minus infinity.

## G61

[Future lower bound](../paper/Bartnik_proof_note.tex#L1089) · N190 L29-39

Main library — [positive_leaf](../lean/main/BartnikCheck/Travel.lean#L91).

**Paper input.** Realize the leaves and the stopping conditions.

## G62

[Past upper bound](../paper/Bartnik_proof_note.tex#L1099) · N190 L40-56

Main library — [Travel.envelope](../lean/main/BartnikCheck/Travel.lean#L54), [cannot_approach_zero](../lean/main/BartnikCheck/Travel.lean#L79), [past_denominator](../lean/main/BartnikCheck/Leaf.lean#L44).

**Paper input.** Check the interval endpoints, one-sided traces and moving threshold.

## G63

[Bounded difference](../paper/Bartnik_proof_note.tex#L1117) · N190 L57-63

Main library — [endpoint_gap](../lean/main/BartnikCheck/Spectrum.lean#L72).

**Paper input.** Use the high-distance decomposition and local slice bounds.

## G64

[Transfer to the whole domain](../paper/Bartnik_proof_note.tex#L1144) · N190 L64-71

Main library — [slice_move_transfer](../lean/main/BartnikCheck/Attainment.lean#L18), [finite_excess](../lean/main/BartnikCheck/Envelope.lean#L150), [compact_all](../lean/main/BartnikCheck/Checks.lean#L21).

**Paper input.** Prove the chronological construction on the compact slice.

## G65

[Interior equality](../paper/Bartnik_proof_note.tex#L1158) · N190 L72-84

Main library — [Hyp.recover](../lean/main/BartnikCheck/DistanceLine.lean#L11), [joint_support](../lean/main/BartnikCheck/Attainment.lean#L52), [interior_contact](../lean/main/BartnikCheck/Contact.lean#L8), [maximizing_pair](../lean/main/BartnikCheck/DistanceLine.lean#L42), [escape_compact](../lean/main/BartnikCheck/Envelope.lean#L189).

**Paper input.** Construct the limits, calibrate the rays and rule out corners.

## G66

[Aim of the escape argument](../paper/Bartnik_proof_note.tex#L1177) · N191 L6-15

Main library — paper argument only.

**Paper input.** Use a single minimal past set and the same normalization as in Section 4.

## G67

[Transfer to one tube](../paper/Bartnik_proof_note.tex#L1192) · N191 L16-31

Main library — [Step.transport](../lean/main/BartnikCheck/Crossing.lean#L30).

**Paper input.** Obtain the crossings and choose one component from a finite family.

## G68

[Closed superlevels](../paper/Bartnik_proof_note.tex#L1201) · N191 L32-43

Main library — [hyp_closed](../lean/main/BartnikCheck/Envelope.lean#L24), [radii_closed](../lean/main/BartnikCheck/Slide.lean#L12), [strict_radii](../lean/main/BartnikCheck/Slide.lean#L53), [gain_of_increment](../lean/main/BartnikCheck/Contact.lean#L22), [inverse_limsup](../lean/main/BartnikCheck/Inverse.lean#L22), [past_order](../lean/main/BartnikCheck/Crossing.lean#L12), [Tube.tail](../lean/main/BartnikCheck/Crossing.lean#L62).

**Paper input.** Identify the geometric depth functions and prove their local regularity.

## G69

[Uniform decay of slopes](../paper/Bartnik_proof_note.tex#L1307) · N191 L44-50

Main library — [no_interior_direction](../lean/main/BartnikCheck/NullBoundary.lean#L62), [short_segment_contradiction](../lean/main/BartnikCheck/NullBoundary.lean#L70).

**Paper input.** Supply the cone chart, short segments and convergent directions.

## G70

[Sign of the tests](../paper/Bartnik_proof_note.tex#L1325) · N191 L51-58

Main library — [Signs.tests](../lean/main/BartnikCheck/FromCylinder.lean#L29).

**Paper input.** Verify the common operator and the nonnegative principal eigenvalue.

## G71

[Combining the two cases](../paper/Bartnik_proof_note.tex#L1906) · N191 L59-68

Main library — [near_of_no_slide](../lean/main/BartnikCheck/Dichotomy.lean#L12), [NearTop.high](../lean/main/BartnikCheck/Dichotomy.lean#L21), [Alternatives.slide](../lean/main/BartnikCheck/Dichotomy.lean#L56), [Tube.shift](../lean/main/BartnikCheck/Crossing.lean#L76).

**Paper input.** Supply the energy and critical-branch inputs only where needed.

## G72

[Attainment](../paper/Bartnik_proof_note.tex#L1906) · N191 L69-76

Main library — [slide_excludes](../lean/main/BartnikCheck/Slide.lean#L74), [sequence_contact](../lean/main/BartnikCheck/Sequence.lean#L9), [attain](../lean/main/BartnikCheck/Attainment.lean#L36).

**Paper input.** Realize the abstract data on the spacetime and invoke the splitting theorem.

