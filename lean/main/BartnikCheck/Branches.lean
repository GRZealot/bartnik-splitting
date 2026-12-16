import BartnikCheck.PhaseBox
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}

namespace PhaseBox
variable (B : PhaseBox f) {a : ℝ → PhasePair} {A T ξ r : ℝ}

theorem positive_branch (h : Base f a T) (ha : A = (a T).1)
    (ar : A ≤ B.ρ) (pg : ∀ u ∈ Ioc 0 A, 0 < f.G u) (hx : 0 < ξ) (hs : ξ ≤ B.ρ^2) :
    let s := Real.sqrt ξ
    let g := flight b T A (f.G A+ξ)
    ∃ R > T, (g R).1 = -s ∧ ∀ z ∈ Icc T R,
      zone B.ρ (g z) ∧ -s ≤ (g z).1 ∧ (g z).1 ≤ (a z).1 ∧
      (g z).2^2 ≤ f.G (g z).1 + 2*s^2 := by
  let s := Real.sqrt ξ
  let y := f.G A+ξ
  let g := flight b T A y
  have ap : 0 < A := ha.symm ▸ (h.signs T le_rfl).1
  have sp : 0 < s := Real.sqrt_pos.mpr hx
  have sr : s ≤ B.ρ := (Real.sqrt_le_iff.mpr ⟨B.small.le,hs⟩)
  have a0 : |A| ≤ B.ρ := by rwa [abs_of_pos ap]
  have sz : s^2 = ξ := Real.sq_sqrt hx.le
  have yy : 0 < y := by
    have e := (h.signs T le_rfl).2.2
    rw [← ha] at e
    unfold y; linarith [sq_nonneg (a T).2]
  have ax : ∀ u ∈ Icc (-s) A, |u| ≤ B.ρ :=
    fun u hu => abs_le.mpr ⟨(neg_le_neg sr).trans hu.1,hu.2.trans ar⟩
  have pos : ∀ u ∈ Icc (-s) A, 0 < f.Φ u A y := by
    intro u hu
    apply lt_of_lt_of_le _ (B.var_bound (ax u hu) a0 hx hs).1
    rcases le_or_gt u 0 with n|n
    · nlinarith [(abs_le.mp (B.flat u (ax _ hu))).1,hu.1]
    · linarith [pg u ⟨n,hu.2⟩]
  have bound : ∀ u ∈ Icc (-s) A, f.Φ u A y < 4*B.ρ^2 := by
    intro u hu
    have sq : u^2 ≤ B.ρ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) (ax u hu) 2
    apply lt_of_le_of_lt (B.var_bound (ax u hu) a0 hx hs).2
    linarith [(abs_le.mp (B.flat u (ax _ hu))).2]
  have qa : -s < A := by linarith
  obtain ⟨R,tr,endp,d⟩ := descend_to f qa (flight_ode b T A y) (launch_value _ _ _ _)
    yy (fun u hu => pos u (Ioc_subset_Icc_self hu)) bound
    (fun u hu v hv => B.link (u,v) ⟨ax u hu,hv⟩)
    (B.cont _ (ax _ (left_mem_Icc.mpr qa.le)))
    (fun eq => ((pos _ (left_mem_Icc.mpr qa.le)).ne' eq).elim)
  refine ⟨R,tr,endp,?_⟩
  intro z hz
  obtain ⟨u,_,e,m⟩ := d z hz
  refine ⟨⟨ax _ u,m.le⟩,u.1,compare_plus h ha (show f.G A < y by unfold y; linarith) d z hz,?_⟩
  rw [sz]
  exact e.trans_le (B.var_bound (ax _ u) a0 hx hs).2

theorem negative_branch (h : Base f a T) (ha : A = (a T).1)
    (ar : A ≤ B.ρ) (hr : r ∈ Ioo 0 A) (hx : 0 < ξ) (hy : ξ < f.G A)
    (root : f.P A ξ r = 0) (simple : 0 < deriv (f.P A ξ) r)
    (above : ∀ x ∈ Ioc r A, 0 < f.P A ξ x) :
    ∃ R, ReturnArc a (flight b T A (f.G A-ξ)) f.G T r B.ρ R := by
  let y := f.G A-ξ
  have ylt : y < f.G A := sub_lt_self _ hx
  have ax : ∀ u ∈ Icc r A, |u| ≤ B.ρ := fun u hu => by
    rw [abs_of_pos (hr.1.trans_le hu.1)]; exact hu.2.trans ar
  have bound : ∀ u ∈ Icc r A, f.Φ u A y < 4*B.ρ^2 := by
    intro u hu
    have sq : u^2 ≤ B.ρ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) (ax u hu) 2
    exact ((f.gap A u y).2 ylt).trans_le (by linarith [(abs_le.mp (B.flat u (ax u hu))).2,sq_nonneg B.ρ])
  have ra := ax r (left_mem_Icc.mpr hr.2.le)
  have force : 0 < b.F (r,0) := by
    have e : deriv (f.P A ξ) r = f.H r (f.P A ξ r) := (f.forward _ _ _).deriv
    rw [e,root] at simple
    have l := B.link (r,0) ⟨ra,by change (0:ℝ)^2 ≤ 4*B.ρ^2; linarith [sq_nonneg B.ρ]⟩
    simp only [zero_pow (by decide : 2 ≠ 0)] at l
    linarith
  obtain ⟨τ,ht,endp,d⟩ := descend_to f hr.2 (flight_ode b T A y) (launch_value _ _ _ _)
    (sub_pos.mpr hy) above bound (fun u hu v hv => B.link (u,v) ⟨ax u hu,hv⟩)
    (B.cont _ ra) (fun _ => force)
  exact ⟨_,return_arc h ha ar hr.1 ylt root ht endp d⟩
end PhaseBox
end BartnikCheck
