import BartnikCheck.Projected
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ} {c : Chart b Q}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Y W : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup W]
    {s : OneSide b Y W}

variable {w : Graph Γ} {D : CylinderLaw S V Q}

structure RegularData (s : OneSide b Y W) (w : Graph Γ) (f : ScalarFlow b.F)
    (D : CylinderLaw S V Q) where
  U : Centre S b
  kernel : ∀ j, D.L j U.m = 0
  cont : Continuous (S.slice U.m)
  cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => f.J p.1 p.2.1 p.2.2) 0
  bg : Background s S w
  exactW : ∀ᶠ z in atTop, ∀ x, Q w x z = 0

theorem RegularData.local_data [Nonempty Γ] (I : RegularData s w f D) (c : Chart b Q) :
    ∃ L : LocalData s w f c (S.good D.r), L.tail.T = I.bg.T := by
  obtain ⟨A,e,le⟩ := D.equation_exists
  obtain ⟨H,hκ,ce,fits⟩ := I.U.build_geometry f c A (by rw [e];exact I.kernel)
    I.cont I.cj s.κ s.hκ D.r le
  refine ⟨⟨I.bg.tail I.U f,I.bg.readout,I.exactW,H,hκ,ce,?_⟩,rfl⟩
  intro d
  obtain ⟨K,hk,h⟩ := I.bg.strip.weighted d
  exact ⟨K,hk,Eventually.of_forall fun z x => fits _ _ x _ (h z).1 (h z).2⟩
end BartnikCheck
