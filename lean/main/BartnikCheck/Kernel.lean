import BartnikCheck.FromRegular
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Q : Graph Γ → Graph Γ}
namespace Centre
variable (U : Centre S b)

def axisPath (t : ℝ) : PhasePair := (t,0)

theorem axisPath_deriv : HasDerivAt axisPath (1,0) 0 :=
  (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)

include U in
theorem vector_flat (f : ScalarFlow b.F) :
    vector b.F (axisPath 0) = 0 ∧ HasDerivAt (vector b.F ∘ axisPath) 0 0 := by
  have h : f.H 0 (0^2) = 2*b.F 0 := f.link.self_of_nhds
  rw [zero_pow (by decide),f.h0] at h
  refine ⟨Prod.ext rfl (by change b.F 0 = 0;linarith),?_⟩
  have hd : HasDerivAt (b.F ∘ axisPath) 0 0 :=
    (show HasFDerivAt b.F (0 : PhasePair →L[ℝ] ℝ) (axisPath 0) from U.zero).comp_hasDerivAt 0 axisPath_deriv
  exact (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hd

include U in
theorem along_flat (f : ScalarFlow b.F) {g : PhasePair → E} (h : ContDiffAt ℝ 2 g 0) :
    HasDerivAt (along b.F g ∘ axisPath) 0 0 := by
  have d := ((h.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  change HasFDerivAt _ _ (axisPath 0) at d
  obtain ⟨e,z⟩ := U.vector_flat f
  have k := (d.comp_hasDerivAt 0 axisPath_deriv).clm_apply z
  simp only [Function.comp_apply,e,map_zero,add_zero] at k
  exact k

theorem jet_deriv (f : ScalarFlow b.F) :
    HasDerivAt (prolong b.F U.u ∘ axisPath) (U.m,0,0) 0 := by
  have d := (U.du.differentiableAt (by decide)).hasFDerivAt
  change HasFDerivAt _ _ (axisPath 0) at d
  have a := d.comp_hasDerivAt 0 axisPath_deriv
  rw [U.tangent,one_smul] at a
  exact a.prodMk ((U.along_flat f (U.du.of_le (by decide))).prodMk
    (U.along_flat f (along_twice U.df U.du)))

theorem solves (f : ScalarFlow b.F) (c : Chart b Q) (D : CylinderLaw S V Q) :
    ∀ᶠ p in 𝓝 (0:PhasePair), ∀ j, D.q j (prolong b.F U.u p) = 0 := by
  have sm : ∀ᶠ p in 𝓝 (0:PhasePair), ‖prolong b.F U.u p‖ < D.r :=
    (prolong_smooth U.df U.du).continuousAt.norm.eventually
      (gt_mem_nhds (by simpa [U.at_zero f] using D.hr))
  filter_upwards [U.smooth_near,sm,c.near] with p hp small inside
  let a := fun t => b.flow t p
  have e : a 0 = p := (b.centre_group p 0 0).1
  have ode : ∀ᶠ t in 𝓝 (0:ℝ), OrbitAt b.F a t :=
    Eventually.of_forall fun t => ⟨(b.centre_ode p t).1,(b.centre_ode p t).2.1⟩
  have rep := lift_values (S:=S) (b:=b) (u:=U.u) ode (by rw [e];exact hp)
  obtain ⟨reg,eq⟩ := rep.result
  rw [e] at eq
  have ok : S.good D.r (liftGraph b a) 0 := ⟨reg,eq.symm ▸ small⟩
  intro j
  have eval : Q (liftGraph b a) j 0 = D.q j (S.data (liftGraph b a) 0) :=
    D.equation _ _ ok j
  rw [eq] at eval
  exact eval.symm.trans (lift_exact c a (e.symm ▸ inside) ode j)

theorem kernel (f : ScalarFlow b.F) (c : Chart b Q) (D : CylinderLaw S V Q) (j : Γ) :
    D.L j U.m = 0 := by
  obtain ⟨r,hr,_,_,_,h⟩ := D.uniform
  have diff := ((h j 0 (by simpa using hr)).1.differentiableAt (by decide)).hasFDerivAt
  have val : (prolong b.F U.u ∘ axisPath) 0 = 0 := U.at_zero f
  have d := (show HasFDerivAt (D.q j) (fderiv ℝ (D.q j) 0)
    ((prolong b.F U.u ∘ axisPath) 0) from by rw [val];exact diff).comp_hasDerivAt 0 (U.jet_deriv f)
  have eq : D.q j ∘ (prolong b.F U.u ∘ axisPath) =ᶠ[𝓝 0] fun _ => 0 :=
    (axisPath_deriv.continuousAt.eventually (U.solves f c D)).mono fun _ i => i j
  have k := d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq eq)
  simpa [D.linearized] using k
end Centre
end BartnikCheck
