import BartnikCheck.Decay
open Filter Topology Set
namespace BartnikCheck

/-- N189 §1. Tilt the shooting function by a small linear function.
Its minimum is attained at an interior point below δ, and no point
to the right has the same shooting value. Only this root matters. -/
theorem tilted_min {X : ℝ → ℝ} {A δ : ℝ}
    (ha : 0 < A) (hd : 0 < δ) (hx : X 0 = 0)
    (flat : HasDerivAt X 0 0) (cont : ContinuousOn X (Icc 0 A))
    (pos : ∀ r ∈ Ioc 0 A, 0 < X r)
    (diff : ∀ r ∈ Ioo 0 A, DifferentiableAt ℝ X r) :
    ∃ r ∈ Ioo 0 A, r < δ ∧ 0 < X r ∧ X r < δ ∧ 0 < deriv X r ∧
      ∀ t ∈ Ioc r A, X r + deriv X r * (t-r) ≤ X t := by
  let b := min δ A
  have hb : 0 < b := lt_min hd ha
  have ba : b ≤ A := min_le_right _ _
  obtain ⟨m,hm,lower⟩ := (isCompact_Icc (a:=b) (b:=A)).exists_forall_le'
    (cont.mono (Icc_subset_Icc_left hb.le))
    (a:=0) (fun t ht => pos t ⟨hb.trans_le ht.1, ht.2⟩)
  obtain ⟨k,hk,hsmall⟩ := exists_between (div_pos (lt_min hm hd) ha)
  have km := (lt_div_iff₀ ha).mp hsmall
  let f := fun t => X t - k*t
  have cf : ContinuousOn f (Icc 0 A) := cont.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨r,hr,minim⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le) cf
  have lim : Tendsto (fun t => X t / t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [smul_eq_mul,hx,div_eq_mul_inv,mul_comm] using flat.tendsto_slope_zero_right
  obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)).and
    (lim.eventually (gt_mem_nhds hk))).exists
  have neg : X r - k*r < 0 :=
    (minim (show t ∈ Icc 0 A from ⟨ht.1.le,ht.2.le⟩)).trans_lt
      (sub_neg.mpr ((div_lt_iff₀ ht.1).mp h))
  have rp : 0 < r := lt_of_le_of_ne hr.1 (by
    intro e
    rw [← e,hx] at neg
    linarith)
  have small : X r < min m δ := (sub_neg.mp neg).trans_le
    ((mul_le_mul_of_nonneg_left hr.2 hk.le).trans km.le)
  have rb : r < b := lt_of_not_ge fun ge =>
    (lt_min_iff.mp small).1.not_ge (lower r ⟨ge,hr.2⟩)
  have ra := rb.trans_le ba
  have hloc := minim.isLocalMin (Icc_mem_nhds rp ra)
  have d : HasDerivAt (fun x : ℝ => k*x) k r := by
    simpa using (hasDerivAt_id' r).const_mul k
  have eq : deriv X r = k := sub_eq_zero.mp
    (hloc.hasDerivAt_eq_zero ((diff r ⟨rp,ra⟩).hasDerivAt.sub d))
  refine ⟨r,⟨rp,ra⟩,rb.trans_le (min_le_left _ _),pos r ⟨rp,ra.le⟩,
    (lt_min_iff.mp small).2,eq.symm ▸ hk,?_⟩
  intro y hy
  have comp : X r - k*r ≤ X y - k*y :=
    minim (show y ∈ Icc 0 A from ⟨(rp.trans hy.1).le,hy.2⟩)
  rw [eq]
  linarith

/-- P ξ t represents G_minus(t). Comparison of the scalar flow gives
sign and the positive multiplier J in the derivative at the shooting root. -/
theorem simple_turns {X : ℝ → ℝ} {A : ℝ} (P : ℝ → ℝ → ℝ)
    (ha : 0 < A) (hx : X 0 = 0) (flat : HasDerivAt X 0 0)
    (cont : ContinuousOn X (Icc 0 A)) (pos : ∀ r ∈ Ioc 0 A, 0 < X r)
    (diff : ∀ r ∈ Ioo 0 A, DifferentiableAt ℝ X r)
    (root : ∀ r ∈ Ioo 0 A, P (X r) r = 0 ∧
      ∃ J > (0:ℝ), deriv X r = J * deriv (P (X r)) r)
    (sign : ∀ t ∈ Ioc 0 A, ∀ ξ, 0 < ξ → ξ < X t → 0 < P ξ t) :
    ∃ r ξ : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ Tendsto ξ atTop (𝓝 0) ∧
      ∀ n, r n ∈ Ioo 0 A ∧ 0 < ξ n ∧ P (ξ n) (r n) = 0 ∧
        0 < deriv (P (ξ n)) (r n) ∧ ∀ t ∈ Ioc (r n) A, 0 < P (ξ n) t := by
  obtain ⟨δ,_,hd,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose r hr using fun n => tilted_min ha (hd n) hx flat cont pos diff
  refine ⟨r,fun n => X (r n),?_,?_,?_⟩
  · exact squeeze_zero (fun n => (hr n).1.1.le) (fun n => (hr n).2.1.le) hlim
  · exact squeeze_zero (fun n => (hr n).2.2.1.le) (fun n => (hr n).2.2.2.1.le) hlim
  intro n
  obtain ⟨hi,_,hp,_,hder,bnd⟩ := hr n
  obtain ⟨eq,J,hJ,mult⟩ := root _ hi
  refine ⟨hi,hp,eq,pos_of_mul_pos_right (mult ▸ hder) hJ.le,?_⟩
  intro t ht
  exact sign t ⟨hi.1.trans ht.1,ht.2⟩ _ hp
    (lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hder (sub_pos.mpr ht.1))) (bnd t ht))

end BartnikCheck
