import BartnikCheck.Geometry
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ}
    {c : Chart b Q} {good : Graph Γ → ℝ → Prop} {w : Graph Γ}
namespace Geometry
namespace AtBottom
variable {H : Geometry f c good} {a : ℝ → PhasePair} {T : ℝ}
    (U : H.AtBottom a w T) {R y sign ξ : ℝ}

theorem separation (hx : 0 < ξ) (hy : 0 ≤ y) (gap : |y-f.G (a T).1| = ξ)
    (inBox : ∀ z ∈ Icc T R, zone H.B.ρ (flight b T (a T).1 y z)) :
    ∀ z ∈ Icc T R, H.S.C * dist (flight b T (a T).1 y z) (a z) ≤
      U.D*(Real.sqrt ξ)^2*Real.exp (H.p.μ*(z-T)) := by
  have gr := H.S.growth U.base.ode (flight_ode _ _ _ _) U.zoneBase inBox
    (H.S.kick U.base rfl hy gap)
  intro z hz
  rw [Real.sq_sqrt hx.le]
  apply (mul_le_mul_of_nonneg_left (gr z hz) (zero_le_one.trans H.S.hc)).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right U.large hx.le) (Real.exp_pos _).le

def path (hx : ξ ∈ Ioo 0 U.δ) (hy : 0 ≤ y) (gap : |y-f.G (a T).1| = ξ)
    (sg : |sign| = 1) (hr : T ≤ R)
    (inBox : ∀ z ∈ Icc T R, zone H.B.ρ (flight b T (a T).1 y z)) :
    FinitePath c good U.rates (liftGraph b a) w sign T (Real.sqrt ξ) := by
  have ode := flight_ode b T (a T).1 y
  have small : (Real.sqrt ξ)^2 < U.δ := by rw [Real.sq_sqrt hx.1.le]; exact hx.2
  have gr := U.separation hx.1 hy gap inBox
  exact {
    R := R
    hr := hr
    orbit := flight b T (a T).1 y
    localODE := fun z hz => ⟨H.chart _ (inBox z (Ioo_subset_Icc_self hz)),ode z⟩
    cont := flight_cont U.cont _ _ _
    difference := fun j z hz => (H.S.graph _ _ (inBox z hz) (U.zoneBase z hz.1) j).trans (gr z hz)
    admitTest := fun z hz => H.test _ _ (fun x => U.local_fits x hz.1.le small sg ode
      (inBox z (Ioo_subset_Icc_self hz)) 1 ⟨zero_le_one,le_rfl⟩)
    jet := fun x z hz => U.small_box x hz.1.le small sg ode (inBox z (Ioo_subset_Icc_self hz))
      (gr z (Ioo_subset_Icc_self hz)) }

/-- The exact single-root obligation of Experiments. The actual paths are
global translated centre flows, with both stopping times constructed. -/
theorem single {r : ℝ} (hr : r ∈ Ioo 0 (a T).1) (hx : ξ ∈ Ioo 0 U.δ)
    (root : f.P (a T).1 ξ r = 0) (simple : 0 < deriv (f.P (a T).1 ξ) r)
    (above : ∀ x ∈ Ioc r (a T).1, 0 < f.P (a T).1 ξ x) :
    Nonempty (Excursion c good U.rates (liftGraph b a) w
      (fun t => (a t).1) (fun t => (a t).2) T H.B.γ r (Real.sqrt ξ)) := by
  let A := (a T).1
  have ar : A ≤ H.B.ρ := (le_abs_self _).trans (U.zoneBase T le_rfl).1
  have hl := (lt_min_iff.mp (lt_min_iff.mp hx.2).1)
  obtain ⟨R₁,tr,e,d⟩ := H.B.positive_branch U.base rfl ar U.levels hx.1 hl.1.le
  obtain ⟨R₂,back⟩ := H.B.negative_branch U.base rfl ar hr hx.1 hl.2 root simple above
  have py : 0 ≤ f.G A+ξ := by have g : ξ < f.G A := hl.2; linarith [hx.1]
  have my : 0 ≤ f.G A-ξ := sub_nonneg.mpr hl.2.le
  have plus : |f.G A+ξ-f.G A| = ξ := by rw [add_sub_cancel_left,abs_of_pos hx.1]
  have minus : |f.G A-ξ-f.G A| = ξ := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hx.1]
  have sp := Real.sqrt_pos.mpr hx.1
  let out := U.path hx py plus (sign:=1) (by simp) tr.le (fun z hz => (d z hz).1)
  let ret := U.path hx my minus (sign:=-1) (by simp) back.hr (fun z hz => (back.all z hz).1)
  refine ⟨⟨out,ret,?_,?_,back.back,back.up,?_,?_,?_⟩⟩
  · intro j
    have h := d R₁ (right_mem_Icc.mpr tr.le)
    exact H.B.overshoot h.1 sp h.2.2.2 e j
  · intro j z hz
    obtain ⟨inZ,lo,hi,en⟩ := d z hz
    exact H.B.ceiling inZ sp en (U.base.signs z hz.1).1 lo hi U.broad j
  · intro z hz
    have gr := U.separation hx.1 my minus (R:=R₂) (fun t ht => (back.all t ht).1) z hz
    apply le_trans _ gr
    apply le_trans _ (le_mul_of_one_le_left dist_nonneg H.S.hc)
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  · intro z hz
    have h := back.all z hz
    exact ⟨h.2.1,h.2.2.1⟩
  · intro j z hz
    have h := back.all z hz
    exact H.B.shape h.1 (hr.1.trans_le h.2.1) h.2.2.2 j
end AtBottom
end Geometry
end BartnikCheck
