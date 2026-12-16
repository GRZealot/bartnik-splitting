import BartnikCheck.Positive
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Type*} {S : Sections Γ E} {Q : Graph Γ → Graph Γ}

/-- Two scalar mean-value arguments along the finite coefficient segment.
Only the norm of the actual slot is used, not the full section triple. -/
theorem finite_remainder {q : V → ℝ} {x v : V} {r C : ℝ}
    (hv : ‖v‖ < r)
    (sm : ∀ y, dist y x < r → ContDiffAt ℝ 2 q y ∧ ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ C) :
    |q (x+v) - q x - fderiv ℝ q x v| ≤ C * ‖v‖^2 := by
  let l := fun t : ℝ => x+t • v
  have dl : ∀ t, HasDerivAt l v t := fun t => by
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have inside (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (l t) x < r := by
    rw [dist_eq_norm,show l t-x = t • v by simp [l],norm_smul, Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  obtain ⟨t,ht,h⟩ := unit_mvt (f:=q ∘ l) (g:=fun t => fderiv ℝ q (l t) v)
    (fun s hs => ((sm _ (inside s hs)).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (dl s))
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      ∃ a, HasDerivAt (fun u => fderiv ℝ q (l u) v) a s ∧ |a| ≤ C*‖v‖*‖v‖ := by
    obtain ⟨m,b⟩ := sm _ (inside s ⟨hs.1,hs.2.trans ht.2.le⟩)
    exact Equation.along_second (dl s) ((m.fderiv_right (m:=1) (by decide)).differentiableAt
      (by decide)) b
  choose! a ha using hd
  obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope (fun u => fderiv ℝ q (l u) v) a ht.1
    (fun u hu => (ha u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (ha u (Ioo_subset_Icc_self hu)).1)
  rw [eq_div_iff (sub_pos.mpr ht.1).ne',sub_zero] at hslope
  simp only [Function.comp_apply,show l 1 = x+v by simp [l],show l 0 = x by simp [l]] at h hslope
  rw [h,← hslope,abs_mul,abs_of_pos ht.1,sq ‖v‖,← mul_assoc]
  exact (mul_le_of_le_one_right (abs_nonneg _) ht.2.le).trans (ha s (Ioo_subset_Icc_self hs)).2

namespace CylinderLaw
variable (D : CylinderLaw S V Q)
theorem error_control :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ g z, S.good D.r g z → ∀ j, Q g j z = 0 →
      ‖D.slot j (S.data g z)‖ < r →
      |S.ev j (S.data g z).2.2 - D.L j (S.data g z).1| ≤ C * ‖D.slot j (S.data g z)‖^2 := by
  obtain ⟨r,hr,C,hc,h⟩ := uniform_second D.compact D.smooth_phi
  refine ⟨r,hr,C,hc,fun g z good j eq sm => ?_⟩
  have est := finite_remainder sm (h _ (D.mem j))
  have q : D.φ (D.origin j + D.slot j (S.data g z)) = 0 := (D.equation _ _ good j).symm.trans eq
  have b0 : D.φ (D.origin j) = 0 := by simp [φ,D.hess0,D.base0]
  rw [q,b0,D.normalize _ (D.mem j) (D.hess0 j) (D.base0 j)] at est
  change |0-0-D.total j (S.data g z)| ≤ _ at est
  rw [D.split_linear,show (0:ℝ)-0-(D.L j (S.data g z).1-S.ev j (S.data g z).2.2) =
    S.ev j (S.data g z).2.2-D.L j (S.data g z).1 by ring] at est
  exact est
end CylinderLaw
end BartnikCheck
