import BartnikCheck.Kernel
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {Q : Graph Γ → Graph Γ}

omit [CompleteSpace X] in
theorem Sections.Represents.translate {g : Graph Γ} {p : Triple E} {y a : ℝ}
    (h : S.Represents g (y+a) p) : S.Represents (shifted g a) y p := by
  obtain ⟨u,d,e,rfl,h⟩ := h
  let l := fun t : ℝ => t+a
  have dl : ∀ t, HasDerivAt l 1 t := fun t => (hasDerivAt_id' t).add_const a
  refine ⟨u ∘ l,d ∘ l,e ∘ l,rfl,?_⟩
  filter_upwards [(dl y).continuousAt.eventually h] with t ht
  exact ⟨ht.1,by simpa using ht.2.1.scomp t (dl t),
    by simpa using ht.2.2.1.scomp t (dl t),ht.2.2.2.comp (dl t).continuousAt⟩

namespace CylinderLaw
variable (D : CylinderLaw S V Q)

open Classical in
def cut (g : Graph Γ) (j : Γ) (z : ℝ) :=
  if S.good D.r g z then Q g j z else 0

theorem agree {g : Graph Γ} {z : ℝ} (h : S.good D.r g z) (j : Γ) :
    D.cut g j z = Q g j z := if_pos h

def restricted : CylinderLaw S V D.cut :=
  { D with equation := fun _ _ h j => (D.agree h j).trans (D.equation _ _ h j) }

theorem transport {g h : Graph Γ} {z t : ℝ}
    (id : ∀ p, S.Represents g z p ↔ S.Represents h t p) :
    (S.good D.r g z ↔ S.good D.r h t) ∧ ∀ j, D.cut g j z = D.cut h j t := by
  have move (u : S.good D.r g z) : S.good D.r h t ∧ S.data h t = S.data g z := by
    obtain ⟨r,e⟩ := ((id _).mp u.1.rep).result
    exact ⟨⟨r,by rw [e];exact u.2⟩,e⟩
  have same : S.good D.r g z ↔ S.good D.r h t := by
    refine ⟨fun u => (move u).1,fun v => ?_⟩
    obtain ⟨r,e⟩ := ((id _).mpr v.1.rep).result
    exact ⟨r,by rw [e];exact v.2⟩
  refine ⟨same,fun j => ?_⟩
  by_cases u : S.good D.r g z
  · obtain ⟨v,e⟩ := move u
    rw [D.agree u,D.agree v,D.equation _ _ u,D.equation _ _ v,e]
  · simp [cut,u,mt same.mpr u]

theorem translate (g : Graph Γ) (a y : ℝ) :
    (S.good D.r g (y+a) ↔ S.good D.r (shifted g a) y) ∧
    ∀ j, D.cut g j (y+a) = D.cut (shifted g a) j y := by
  apply D.transport
  intro p
  refine ⟨fun h => h.translate,fun h => ?_⟩
  have r : S.Represents (shifted g a) (y+a + -a) p := by simpa using h
  exact r.translate.localize (Eventually.of_forall fun t j => by simp [shifted])

theorem local_eq (g h : Graph Γ) (z : ℝ)
    (same : ∀ᶠ t in 𝓝 z, ∀ j, g j t = h j t) (j : Γ) : D.cut g j z = D.cut h j z :=
  (D.transport fun _ => ⟨fun a => a.localize same,
    fun a => a.localize (same.mono fun _ e x => (e x).symm)⟩).2 j

theorem on_solution {g : Graph Γ} {z : ℝ} {j : Γ}
    (h : Q g j z = 0) : D.cut g j z = 0 := by simp [cut,h]
end CylinderLaw

namespace Centre
variable (U : Centre S b)
include U in
theorem chart (D : CylinderLaw S V Q)
    (remove : ∀ᶠ p in 𝓝 (0:PhasePair), ∀ j,
      Q (fun x t => b.read (b.τ t (b.core p)) x) j 0 = 0) : Nonempty (Chart b D.cut) := by
  have cd : ContDiffAt ℝ 1 (vector b.F) 0 :=
    contDiffAt_snd.prodMk (U.df.of_le (by decide))
  obtain ⟨K,A,ha,lip⟩ := cd.exists_lipschitzOnWith
  refine ⟨⟨_,(eventually_mem_set.mpr ha).eventually_nhds.and remove,?_,?_,D.local_eq⟩⟩
  · intro a d t ht eq oa od
    have da : ∀ᶠ s in 𝓝 t, HasDerivAt a (vector b.F (a s)) s :=
      oa.mono fun _ h => h.1.prodMk h.2
    have dd : ∀ᶠ s in 𝓝 t, HasDerivAt d (vector b.F (d s)) s :=
      od.mono fun _ h => h.1.prodMk h.2
    have h : A ∈ 𝓝 (a t) := ht.1
    apply ODE_solution_unique_of_eventually (v:=fun _ => vector b.F) (s:=fun _ => A)
      (Eventually.of_forall fun _ => lip) _ _ eq.symm
    · exact da.and (da.self_of_nhds.continuousAt.eventually h)
    · exact dd.and (dd.self_of_nhds.continuousAt.eventually (eq.symm ▸ h))
  · intro p hp j t
    let g : Graph Γ := fun x s => b.read (b.τ s (b.core p)) x
    have e := (D.translate g (-t) t).2 j
    rw [add_neg_cancel] at e
    exact e.symm.trans (D.on_solution (hp.2 j))
end Centre
end BartnikCheck
