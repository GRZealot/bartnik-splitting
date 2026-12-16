import BartnikCheck.TruePhase
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {Γ : Type*}
abbrev Triple (E : Type*) := E × E × E

structure Sections (Γ E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ev : Γ → E →L[ℝ] ℝ
  sep : ∀ u v, (∀ x, ev x u = ev x v) → u = v
  bound : ∀ x u, |ev x u| ≤ ‖u‖

namespace Sections
variable (S : Sections Γ E)

def slice (u : E) (j : Γ) := S.ev j u

def Represents (g : Graph Γ) (z : ℝ) (p : Triple E) :=
  ∃ a d e : ℝ → E, (a z,d z,e z) = p ∧
    ∀ᶠ t in 𝓝 z, (∀ j, S.ev j (a t) = g j t) ∧ HasDerivAt a (d t) t ∧
      HasDerivAt d (e t) t ∧ ContinuousAt e t

def reg (g : Graph Γ) (z : ℝ) := ∃ p, S.Represents g z p

def data (g : Graph Γ) (z : ℝ) : Triple E := by
  classical
  exact if h : S.reg g z then h.choose else 0

def good (r : ℝ) (g : Graph Γ) (z : ℝ) := S.reg g z ∧ ‖S.data g z‖ < r

variable {S} {g h : Graph Γ} {z : ℝ} {p q : Triple E}

theorem Represents.unique (u : S.Represents g z p) (v : S.Represents g z q) : p=q := by
  obtain ⟨a,b,c,rfl,ha⟩ := u
  obtain ⟨d,e,f,rfl,hd⟩ := v
  have eq : a =ᶠ[𝓝 z] d := by
    filter_upwards [ha,hd] with t h k
    exact S.sep _ _ fun j => (h.1 j).trans (k.1 j).symm
  have eq' : b =ᶠ[𝓝 z] e := by
    filter_upwards [ha,hd,eq.deriv] with t h k ed
    exact h.2.1.deriv.symm.trans (ed.trans k.2.1.deriv)
  exact Prod.ext eq.eq_of_nhds (Prod.ext eq'.eq_of_nhds
    (ha.self_of_nhds.2.2.1.deriv.symm.trans (eq'.deriv_eq.trans hd.self_of_nhds.2.2.1.deriv)))

theorem reg.rep (u : S.reg g z) : S.Represents g z (S.data g z) := by
  rw [data,dif_pos u];exact u.choose_spec

theorem Represents.result (u : S.Represents g z p) : S.reg g z ∧ S.data g z = p :=
  have h : S.reg g z := ⟨p,u⟩
  ⟨h,h.rep.unique u⟩

theorem Represents.add (u : S.Represents g z p) (v : S.Represents h z q) :
    S.Represents (g+h) z (p+q) := by
  obtain ⟨a,b,c,rfl,ha⟩ := u
  obtain ⟨d,e,f,rfl,hd⟩ := v
  refine ⟨a+d,b+e,c+f,rfl,?_⟩
  filter_upwards [ha,hd] with t i j
  exact ⟨fun x => by simp [i.1 x,j.1 x],i.2.1.add j.2.1,
    i.2.2.1.add j.2.2.1,i.2.2.2.add j.2.2.2⟩

theorem Represents.smul (u : S.Represents g z p) (r : ℝ) :
    S.Represents (r • g) z (r • p) := by
  obtain ⟨a,b,c,rfl,ha⟩ := u
  refine ⟨r • a,r • b,r • c,rfl,?_⟩
  filter_upwards [ha] with t i
  exact ⟨fun x => by simp [i.1 x],i.2.1.const_smul r,i.2.2.1.const_smul r,
    i.2.2.2.const_smul r⟩

theorem Represents.sub (u : S.Represents g z p) (v : S.Represents h z q) :
    S.Represents (g-h) z (p-q) := by
  simpa [sub_eq_add_neg] using u.add (v.smul (-1))

theorem Represents.localize (u : S.Represents g z p) (he : ∀ᶠ t in 𝓝 z, ∀ j, g j t = h j t) :
    S.Represents h z p := by
  obtain ⟨a,b,c,e,ha⟩ := u
  refine ⟨a,b,c,e,?_⟩
  filter_upwards [ha,he] with t i j
  exact ⟨fun x => (i.1 x).trans (j x),i.2⟩

theorem Represents.slice_eq (u : S.Represents g z p) : (fun j => g j z) = S.slice p.1 := by
  obtain ⟨a,b,c,rfl,ha⟩ := u
  exact funext fun j => (ha.self_of_nhds.1 j).symm

theorem Represents.second (u : S.Represents g z p) (j : Γ) :
    deriv (deriv (g j)) z = S.ev j p.2.2 := by
  obtain ⟨a,b,c,rfl,ha⟩ := u
  have h : g j =ᶠ[𝓝 z] (S.ev j) ∘ a := ha.mono fun _ i => (i.1 j).symm
  have d : deriv (g j) =ᶠ[𝓝 z] (S.ev j) ∘ b := by
    filter_upwards [ha,h.deriv] with t i e
    exact e.trans (((S.ev j).hasFDerivAt.comp_hasDerivAt t i.2.1).deriv)
  exact d.deriv_eq.trans (((S.ev j).hasFDerivAt.comp_hasDerivAt z ha.self_of_nhds.2.2.1).deriv)

theorem data_zero (z : ℝ) : S.data 0 z = 0 := by
  unfold data
  split
  · rename_i h
    exact h.choose_spec.unique (by
      refine ⟨fun _ => 0,fun _ => 0,fun _ => 0,rfl,Eventually.of_forall fun t => ?_⟩
      exact ⟨fun j => by simp,hasDerivAt_const _ _,hasDerivAt_const _ _,continuousAt_const⟩)
  · rfl
end Sections
end BartnikCheck
