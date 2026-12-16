import BartnikCheck.CylinderLaw
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ} {c : Chart b Q}

namespace Centre
variable (U : Centre S b)
def unitMode := U.mn⁻¹ • U.m

omit [TopologicalSpace Γ] in
theorem lower_mode (j : Γ) : 1 ≤ S.ev j U.unitMode := by
  rw [unitMode,map_smul,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ U.positive,one_mul]
  exact U.lower j

def rates (A : Equation S Q) (κ : ℝ) (hk : 0 < κ) : Rates Γ where
  e := S.slice U.unitMode
  C := A.C
  D := 1
  E := 1
  M := ‖U.unitMode‖+1
  μ := κ/4
  κ := κ
  σ := κ/2
  k := (κ/2)^2/2
  hc := A.hc
  hd := one_pos
  he := zero_le_one
  hm := by positivity
  hu := by positivity
  hk := by positivity
  hs := half_pos hk
  rates := by linarith
  gap := by linarith
  eb := fun j => ⟨U.lower_mode j,(le_abs_self _).trans
    ((S.bound j U.unitMode).trans (le_add_of_nonneg_right zero_le_one))⟩

omit [TopologicalSpace Γ] in
theorem small_radius (A : Equation S Q) (p : Rates Γ) (e : E) :
    ∃ L > (0:ℝ), ∃ R > (0:ℝ), ‖expTriple e p.σ‖ ≤ L ∧ R < A.r ∧ p.C*L*R ≤ p.k := by
  let L := ‖expTriple e p.σ‖ + 1
  have hl : 0 < L := by unfold L;positivity
  have hc := mul_nonneg p.hc hl.le
  have pos : 0 < p.C*L+1 := by linarith
  let R := min (A.r/2) (p.k/(p.C*L+1))
  have hr : 0 < R := lt_min (half_pos A.hr) (div_pos p.hk pos)
  refine ⟨L,hl,R,hr,le_add_of_nonneg_right zero_le_one,
    (min_le_left _ _).trans_lt (half_lt_self A.hr),?_⟩
  have h := (le_div_iff₀ pos).mp (show R ≤ p.k/(p.C*L+1) from min_le_right _ _)
  linarith

/-- Agreement of the new calculus with the previously defined interface.
These are output clauses supplied with the constructed geometry. -/
theorem build_geometry [Nonempty Γ] (f : ScalarFlow b.F) (c : Chart b Q)
    (A : Equation S Q) (kernel : ∀ j, A.L j U.m = 0)
    (cont : Continuous (S.slice U.m))
    (cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => f.J p.1 p.2.1 p.2.2) 0)
    (κ : ℝ) (hk : 0 < κ) (r : ℝ) (le : A.r ≤ r) :
    ∃ H : Geometry f c (S.good r), H.p.κ = κ ∧ Continuous H.p.e ∧
      ∀ g z x K, S.reg g z → ‖S.data g z‖ ≤ K → Fits (H.jet x z).J g K := by
  let p := U.rates A κ hk
  obtain ⟨L,hl,R,hr,mode,rad,small⟩ := small_radius A p U.unitMode
  obtain ⟨P⟩ := U.make_patch f cj c.near p.hu hr
  have null : ∀ j, A.L j U.unitMode = 0 := fun j => by
    rw [unitMode,map_smul,kernel,smul_zero]
  let J := A.fibre p U.unitMode rfl rfl null rad mode
  have id : ∀ (a : ℝ → PhasePair) z, (∀ᶠ t in 𝓝 z, OrbitAt b.F a t) →
      zone P.B.ρ (a z) → S.Represents (liftGraph b a) z (prolong b.F U.u (a z)) :=
    fun a z da za => lift_values da (P.environment _ za)
  let H : Geometry f c (S.good r) := {
    B := P.B
    p := p
    L := L
    R := R
    hl := hl
    hr := hr
    scale := by change 2*((κ/2)^2/2)=(κ/2)^2;ring
    small := small
    S := P.stab
    chart := P.chart
    jet := J
    lift := by
      intro a z da za x
      obtain ⟨h,d⟩ := (id a z da za).result
      refine ⟨h,?_⟩
      change ‖S.data (liftGraph b a) z‖ ≤ R/8
      rw [d];exact P.small _ za
    variation := by
      intro a g z ode za zg x
      have vo := id g z (ode.mono fun _ h => h.2) zg
      have ao := id a z (ode.mono fun _ h => h.1) za
      change ‖S.data (liftGraph b g-liftGraph b a) z‖ ≤ _
      rw [(vo.sub ao).result.2]
      exact P.compare _ _ zg za
    test := by
      intro g z all
      have i := all (Classical.arbitrary Γ)
      exact ⟨i.1,i.2.trans_lt (rad.trans_le le)⟩ }
  refine ⟨H,rfl,?_,fun _ _ _ _ reg bound => ⟨reg,bound⟩⟩
  change Continuous (S.slice U.unitMode)
  have eq : S.slice U.unitMode = fun x => U.mn⁻¹ * S.slice U.m x := by
    funext x;simp [Sections.slice,unitMode]
  rw [eq];exact continuous_const.mul cont
end Centre
end BartnikCheck
