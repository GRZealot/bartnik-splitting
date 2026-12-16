import BartnikCheck.Trace
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}

namespace Centre
variable (U : Centre S b)

def pointD (p : PhasePair) (j : Γ) := (S.ev j).comp (fderiv ℝ U.u p)

theorem point_deriv {p : PhasePair} (h : ∀ᶠ q in 𝓝 p, U.smooth q) (j : Γ) :
    HasFDerivAt (fun q => b.U q j) (U.pointD p j) p := by
  have d := (h.self_of_nhds.2.1.differentiableAt (by decide)).hasFDerivAt
  exact ((S.ev j).hasFDerivAt.comp p d).congr_of_eventuallyEq
    (h.mono fun _ eq => (congrFun eq.2.2 j).symm)

theorem axis (a : ℝ) (h : ∀ᶠ q in 𝓝 (a,0), U.smooth q) (j : Γ) :
    U.pointD (a,0) j (0,1) = 0 := by
  have d := U.point_deriv h j
  rw [← d.fderiv]
  apply CylinderLaw.even_kills d.differentiableAt
  apply Eventually.of_forall
  intro t
  have e := congrFun (b.reversible (a,t)).2.1 j
  simpa [flipB,Prod.mk_add_mk,Prod.smul_mk] using e.symm

include U in
theorem slope :
    ∃ e > (0:ℝ), ∃ L : ℝ, ∀ᶠ p : PhasePair in 𝓝 (0,0), ∀ x,
      ∃ A B : ℝ, ∃ d : PhasePair →L[ℝ] ℝ,
        2*e ≤ A ∧ |B| ≤ L*|p.2| ∧ HasFDerivAt (fun q => b.U q x) d p ∧
        ∀ y : PhasePair, d y = A*y.1 + B*y.2 := by
  have hd := U.du.fderiv_right (m:=1) (by decide)
  obtain ⟨K,A,ha,lip⟩ := hd.exists_lipschitzOnWith
  have sm : ∀ᶠ p in 𝓝 (0:PhasePair), ‖fderiv ℝ U.u p - fderiv ℝ U.u 0‖ < U.mn/2 :=
    (hd.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa using half_pos U.positive))
  have ax : Tendsto (fun p : PhasePair => (p.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  have near := U.smooth_near.and (eventually_mem_set.mpr ha)
  have bound (p q y : PhasePair) (j : Γ) (hy : ‖y‖ = 1) :
      |U.pointD p j y - U.pointD q j y| ≤ ‖fderiv ℝ U.u p - fderiv ℝ U.u q‖ := by
    let D := fderiv ℝ U.u p - fderiv ℝ U.u q
    have e := (S.bound j (D y)).trans (D.le_opNorm y)
    simpa [pointD,D,hy] using e
  refine ⟨U.mn/4,by have := U.positive;positivity,K,?_⟩
  change ∀ᶠ p in 𝓝 (0:PhasePair), _
  filter_upwards [near,ax.eventually near,sm] with p hp hq hsm
  intro j
  let d := U.pointD p j
  refine ⟨d (1,0),d (0,1),d,?_,?_,U.point_deriv hp.1 j,?_⟩
  · have h := (abs_le.mp (bound p 0 (1,0) j (by simp [Prod.norm_def]))).1
    have e : U.pointD 0 j (1,0) = S.ev j U.m := by simp [pointD,U.tangent]
    rw [e] at h
    unfold d
    linarith [U.lower j]
  · have h := bound p (p.1,0) (0,1) j (by simp [Prod.norm_def])
    rw [U.axis p.1 hq.1 j,sub_zero,← dist_eq_norm] at h
    have e := h.trans (lip.dist_le_mul p hp.2 (p.1,0) hq.2)
    simpa [Prod.dist_eq] using e
  · intro y
    have e : y.1 • ((1,0) : PhasePair) + y.2 • ((0,1) : PhasePair) = y := by
      ext <;> simp
    conv => lhs; arg 2; rw [← e]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm y.1,mul_comm y.2]
end Centre
end BartnikCheck
