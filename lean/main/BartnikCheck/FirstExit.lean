import BartnikCheck.Descent
open Filter Topology Set
noncomputable section
namespace BartnikCheck

def Down (g : ℝ → PhasePair) (P : ℝ → ℝ) (q A M t : ℝ) :=
  (g t).1 ∈ Icc q A ∧ (g t).2 ≤ 0 ∧ (g t).2^2 = P (g t).1 ∧ (g t).2^2 < M

theorem descend_to {g : ℝ → PhasePair} {F : PhasePair → ℝ}
    (f : ScalarFlow F) {q A M T y : ℝ} (qa : q < A)
    (ode : ∀ t, OrbitAt F g t) (st : g T = (A,-Real.sqrt y))
    (hy : 0 < y) (pos : ∀ u ∈ Ioc q A, 0 < f.Φ u A y)
    (bound : ∀ u ∈ Icc q A, f.Φ u A y < M)
    (link : ∀ u ∈ Icc q A, ∀ v : ℝ, v^2 ≤ M → f.H u (v^2) = 2*F (u,v))
    (cf : ContinuousAt F (q,0)) (simple : f.Φ q A y = 0 → 0 < F (q,0)) :
    ∃ R > T, (g R).1 = q ∧ ∀ z ∈ Icc T R, Down g (fun u => f.Φ u A y) q A M z := by
  let x := fun t => (g t).1
  let v := fun t => (g t).2
  let P := fun u => f.Φ u A y
  have dx : ∀ t, HasDerivAt x (v t) t := fun t => (ode t).1
  have dv : ∀ t, HasDerivAt v (F (x t,v t)) t := fun t => (ode t).2
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (dx t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun t => (dv t).continuousAt
  have xt : x T = A := by simp [x,st]
  have vt : v T = -Real.sqrt y := by simp [v,st]
  let ok := {t | q < x t ∧ v t < 0 ∧ v t^2 < M}
  have init : T ∈ ok := by
    have m := bound A ⟨qa.le,le_rfl⟩
    rw [f.start] at m
    change q < x T ∧ v T < 0 ∧ v T^2 < M
    rw [xt,vt,neg_sq,Real.sq_sqrt hy.le]
    exact ⟨qa,neg_neg_of_pos (Real.sqrt_pos.mpr hy),m⟩
  have run : ∀ R ≥ T, Ico T R ⊆ ok → ∀ z ∈ Icc T R, Down g P q A M z := by
    intro R hR keep
    have closed : ∀ t ∈ Icc T R, q ≤ x t ∧ v t ≤ 0 ∧ v t^2 ≤ M := by
      rcases hR.eq_or_lt with e|h
      · subst R
        intro t ht
        have et : t = T := le_antisymm ht.2 ht.1
        subst t
        exact ⟨init.1.le,init.2.1.le,init.2.2.le⟩
      have sub : Ico T R ⊆ {t | q ≤ x t ∧ v t ≤ 0 ∧ v t^2 ≤ M} :=
        fun t ht => ⟨(keep ht).1.le,(keep ht).2.1.le,(keep ht).2.2.le⟩
      have c := closure_minimal sub ((isClosed_le continuous_const cx).inter
        ((isClosed_le cv continuous_const).inter (isClosed_le (cv.pow 2) continuous_const)))
      rwa [closure_Ico h.ne] at c
    have anti : AntitoneOn x (Icc T R) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      cx.continuousOn (fun t _ => (dx t).differentiableAt.differentiableWithinAt)
      (fun t ht => (dx t).deriv.le.trans (closed t (interior_subset ht)).2.1)
    have rangeX : ∀ t ∈ Icc T R, x t ∈ Icc q A := fun t ht =>
      ⟨(closed t ht).1,(anti (left_mem_Icc.mpr hR) ht ht.1).trans_eq xt⟩
    let I := fun t => f.Φ A (x t) (v t^2)
    have di : ∀ t ∈ Icc T R, HasDerivAt I 0 t := by
      intro t ht
      have sq : HasDerivAt (fun u => v u^2) (F (x t,v t)*v t+v t*F (x t,v t)) t := by
        simpa only [pow_two,Pi.mul_def] using (dv t).mul (dv t)
      have e := f.vary x _ _ _ t A (dx t) sq
      rw [link _ (rangeX t ht) _ (closed t ht).2.2,show F (x t,v t)*v t+v t*F (x t,v t) -
        2*F (x t,v t)*v t = 0 by ring,mul_zero] at e
      exact e
    intro z hz
    have eq : I z = I T := by
      rcases hz.1.eq_or_lt with e|h
      · rw [e]
      have sub : Icc T z ⊆ Icc T R := Icc_subset_Icc_right hz.2
      obtain ⟨t,_,e⟩ := exists_hasDerivAt_eq_slope I (fun _ => 0) h
        (fun u hu => (di u (sub hu)).continuousAt.continuousWithinAt)
        (fun u hu => di u (sub (Ioo_subset_Icc_self hu)))
      rw [eq_div_iff (sub_pos.mpr h).ne',zero_mul] at e
      exact sub_eq_zero.mp e.symm
    unfold I at eq
    rw [xt,vt,neg_sq,Real.sq_sqrt hy.le,f.start] at eq
    have energy : v z ^ 2 = P (x z) := by unfold P; rw [← eq,f.compose,f.start]
    exact ⟨rangeX z hz,(closed z hz).2.1,energy,energy.trans_lt (bound _ (rangeX z hz))⟩
  let bad := Ici T ∩ okᶜ
  have ne : bad.Nonempty := by
    by_contra hn
    have good : ∀ t ≥ T, t ∈ ok := by
      intro t ht; by_contra no; exact hn ⟨t,ht,no⟩
    apply no_infinite_descent (x:=x) (v:=v) (T:=T) (P:=P) dx dv
      (continuous_iff_continuousAt.mpr fun t => (f.forward A y t).continuousAt) pos simple cf
    intro t ht
    have d := run t ht (fun u hu => good u hu.1) t (right_mem_Icc.mpr ht)
    exact ⟨d.1,d.2.1,d.2.2.1⟩
  have op : IsOpen ok := (isOpen_lt continuous_const cx).inter
    ((isOpen_lt cv continuous_const).inter (isOpen_lt (cv.pow 2) continuous_const))
  have cl : IsClosed bad := isClosed_Ici.inter op.isClosed_compl
  let R := sInf bad
  have least : IsLeast bad R := cl.isLeast_csInf ne ⟨T,fun _ h => h.1⟩
  have tr : T < R := lt_of_le_of_ne least.1.1 (fun e => least.1.2 (e ▸ init))
  have r := run R tr.le (by
    intro t ht
    by_contra no
    exact ht.2.not_ge (least.2 (show t ∈ bad from ⟨ht.1,no⟩)))
  have endpt := r R (right_mem_Icc.mpr tr.le)
  refine ⟨R,tr,le_antisymm (le_of_not_gt ?_) endpt.1.1,r⟩
  intro gt
  have hp := pos (g R).1 ⟨gt,endpt.1.2⟩
  have lt : (g R).2 < 0 := lt_of_le_of_ne endpt.2.1 (by
    intro h
    have e := endpt.2.2.1
    rw [h,zero_pow (by decide)] at e
    exact hp.ne e)
  exact least.1.2 ⟨gt,lt,endpt.2.2.2⟩
end BartnikCheck
