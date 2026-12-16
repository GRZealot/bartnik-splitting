import BartnikCheck.Decay

namespace BartnikCheck

/-- N131. Scalar Raychaudhuri barrier in a screen of dimension three.
No extension or regularity is assumed at the far endpoint L.
The proof uses an integrating polynomial, never division by the expansion. -/
theorem finite_cone_lower {L : ℝ} {θ q : ℝ → ℝ} (hL : 0 < L)
    (dθ : ∀ s ∈ Set.Ico 0 L, HasDerivAt θ (q s) s)
    (ray : ∀ s ∈ Set.Ico 0 L, q s ≤ -(θ s)^2 / 3) :
    -3 / L ≤ θ 0 := by
  by_contra! bad
  have h := (lt_div_iff₀ hL).mp bad
  have neg : 0 < -θ 0 := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ θ 0 by linarith) hL.le]
  have tL : 3 / (-θ 0) < L := (div_lt_iff₀ neg).2 (by linarith)
  obtain ⟨t, ht, hlt⟩ := exists_between tL
  have ht0 : 0 < t := lt_trans (div_pos (by norm_num) neg) ht
  have ht' := (div_lt_iff₀ neg).mp ht
  let g := fun s => ((t-s)*(t-s))*θ s + 3*(t-s)
  let dg := fun s => (t-s)^2*q s - 2*(t-s)*θ s - 3
  have derivG : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (dg s) s := by
    intro s hs
    have du : HasDerivAt (fun y : ℝ => t-y) (-1) s :=
      (hasDerivAt_id' s).const_sub t
    have D := ((du.mul du).mul (dθ s (Set.Icc_subset_Ico_right hlt hs))).add (du.const_mul 3)
    convert D using 1
    simp only [dg, Pi.mul_apply]
    ring
  have dec : AntitoneOn g (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun s hs => (derivG s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (derivG s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hi := interior_subset hs
      rw [(derivG s hi).deriv]
      have bound := mul_le_mul_of_nonneg_left (ray s (Set.Icc_subset_Ico_right hlt hi))
        (sq_nonneg (t-s))
      unfold dg
      linarith [sq_nonneg ((t-s)*θ s+3)]
  have step := dec (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0.le
  simp only [g,sub_self,sub_zero,mul_zero,zero_mul,add_zero] at step
  linarith [mul_lt_mul_of_pos_left ht' ht0]

/-- The past half-cone gets the opposite bound after orientation reversal. -/
theorem finite_cone_upper {L : ℝ} {θ q : ℝ → ℝ} (hL : 0 < L)
    (dθ : ∀ s ∈ Set.Ioc (-L) 0, HasDerivAt θ (q s) s)
    (ray : ∀ s ∈ Set.Ioc (-L) 0, q s ≤ -(θ s)^2 / 3) :
    θ 0 ≤ 3 / L := by
  have rev : ∀ s ∈ Set.Ico 0 L, -s ∈ Set.Ioc (-L) 0 :=
    fun _ hs => ⟨neg_lt_neg hs.2, neg_nonpos.mpr hs.1⟩
  have D : ∀ s ∈ Set.Ico 0 L, HasDerivAt (fun y => -θ (-y)) (q (-s)) s := by
    intro s hs
    have d : HasDerivAt (fun y : ℝ => -y) (-1) s := (hasDerivAt_id' s).neg
    have d' := ((dθ (-s) (rev s hs)).comp s d).neg
    simpa [Function.comp_def] using d'
  have b := finite_cone_lower hL D (by
    intro s hs
    simpa using ray _ (rev s hs))
  rw [neg_zero,neg_div] at b
  exact neg_le_neg_iff.mp b

end BartnikCheck
