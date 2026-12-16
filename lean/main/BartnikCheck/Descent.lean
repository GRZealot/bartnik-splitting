import BartnikCheck.FinalReduction
open Filter Topology Set
noncomputable section
namespace BartnikCheck

theorem bounded_slope {x v : ℝ → ℝ} {m : ℝ}
    (dx : ∀ z, HasDerivAt x (v z) z)
    (low : ∀ᶠ z in atTop, m ≤ x z) {l : ℝ} (lim : Tendsto v atTop (𝓝 l)) : 0 ≤ l := by
  by_contra! hn
  have half : l < l/2 := by linarith
  obtain ⟨T,h⟩ := eventually_atTop.mp (low.and (lim.eventually (gt_mem_nhds half)))
  let d := (x T-m+1)/(-(l/2))
  have den : 0 < -(l/2) := by linarith
  have hd : 0 < d := div_pos (by linarith [(h T le_rfl).1]) den
  have he : d * (-(l/2)) = x T-m+1 := div_mul_cancel₀ _ den.ne'
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope x v (show T < T+d by linarith)
    (fun z _ => (dx z).continuousAt.continuousWithinAt) (fun z _ => dx z)
  rw [show T+d-T=d by ring, eq_div_iff hd.ne'] at e
  linarith only [e,he,(h (T+d) (by linarith)).1,
    mul_lt_mul_of_pos_right (h t ht.1.le).2 hd]

/-- A descent cannot have infinite duration. At a simple zero the limiting
acceleration would be positive. No lower bound uniform in the zero is used. -/
theorem no_infinite_descent {x v : ℝ → ℝ} {F : PhasePair → ℝ}
    {P : ℝ → ℝ} {q A T : ℝ}
    (dx : ∀ z, HasDerivAt x (v z) z)
    (dv : ∀ z, HasDerivAt v (F (x z,v z)) z)
    (cp : Continuous P) (pos : ∀ y ∈ Ioc q A, 0 < P y)
    (simple : P q = 0 → 0 < F (q,0))
    (cf : ContinuousAt F (q,0))
    (h : ∀ z ≥ T, x z ∈ Icc q A ∧ v z ≤ 0 ∧ v z^2 = P (x z)) : False := by
  have anti : AntitoneOn x (Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z _ => (dx z).continuousAt.continuousWithinAt)
    (fun z _ => (dx z).differentiableAt.differentiableWithinAt)
    (fun z hz => (dx z).deriv.le.trans (h z (interior_subset hz)).2.1)
  let u := fun t => x (max T t)
  have au : Antitone u := fun i j le => anti (show max T i ∈ Ici T from le_max_left T i) (show max T j ∈ Ici T from le_max_left T j) (max_le_max_left T le)
  have hu : BddBelow (range u) := ⟨q,by rintro _ ⟨t,rfl⟩; exact (h _ (le_max_left T t)).1.1⟩
  let y := ⨅ t, u t
  have lim : Tendsto x atTop (𝓝 y) := (tendsto_atTop_ciInf au hu).congr'
    ((eventually_ge_atTop T).mono fun t ht => by simp [u,max_eq_right ht])
  have hv : Tendsto v atTop (𝓝 (-Real.sqrt (P y))) := by
    apply ((cp.continuousAt.tendsto.comp lim).sqrt.neg).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    change -Real.sqrt (P (x t)) = v t
    rw [← (h t ht).2.2,Real.sqrt_sq_eq_abs,abs_of_nonpos (h t ht).2.1,neg_neg]
  have z := bounded_slope dx ((eventually_ge_atTop T).mono fun t ht => (h t ht).1.1) hv
  have e : -Real.sqrt (P y) = 0 := le_antisymm (neg_nonpos.mpr (Real.sqrt_nonneg _)) z
  rw [e] at hv
  have py : P y = 0 := by
    have hh : Tendsto (fun t => v t ^ 2) atTop (𝓝 (P y)) :=
      ((cp.continuousAt.tendsto.comp lim).congr'
        ((eventually_ge_atTop T).mono fun t ht => (h t ht).2.2.symm))
    simpa using tendsto_nhds_unique hh (hv.pow 2)
  have yl := ge_of_tendsto lim ((eventually_ge_atTop T).mono fun t ht => (h t ht).1.1)
  have yu := le_of_tendsto lim ((eventually_ge_atTop T).mono fun t ht => (h t ht).1.2)
  have ey : y = q := le_antisymm (le_of_not_gt fun gt => (pos y ⟨gt,yu⟩).ne' py) yl
  rw [ey] at lim py
  have bad := bounded_slope (x:=fun z => -v z) (v:=fun z => -F (x z,v z))
    (fun z => (dv z).neg)
    ((eventually_ge_atTop T).mono fun t ht => neg_nonneg.mpr (h t ht).2.1)
    (cf.tendsto.comp (lim.prodMk_nhds hv)).neg
  exact (not_le_of_gt (simple py)) (neg_nonneg.mp bad)
end BartnikCheck
