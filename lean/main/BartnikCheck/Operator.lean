import BartnikCheck.Sections
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {Γ : Type*} {S : Sections Γ E} {Q : Graph Γ → Graph Γ}

/-- A local equation on the three section values, before any orbit is chosen. -/
structure Equation (S : Sections Γ E) (Q : Graph Γ → Graph Γ) where
  q : Γ → Triple E → ℝ
  L : Γ → E →L[ℝ] ℝ
  r : ℝ
  C : ℝ
  hr : 0 < r
  hc : 0 ≤ C
  eval : ∀ g z, S.good r g z → ∀ j, Q g j z = q j (S.data g z)
  smooth : ∀ j p, ‖p‖ < r → ContDiffAt ℝ 2 (q j) p
  bound : ∀ j p, ‖p‖ < r → ‖fderiv ℝ (fderiv ℝ (q j)) p‖ ≤ C
  linear : ∀ j v, fderiv ℝ (q j) 0 v = L j v.1 - S.ev j v.2.2

namespace Equation
variable (A : Equation S Q) {g v : Graph Γ} {t z : ℝ}
theorem add_line (rv : S.reg v z) (ok : S.good A.r (g+t • v) z) :
    S.reg g z ∧ ∀ y : ℝ, S.reg (g+y • v) z ∧
      S.data (g+y • v) z = S.data g z + y • S.data v z := by
  have rg : S.reg g z := by simpa using (ok.1.rep.sub (rv.rep.smul t)).result.1
  exact ⟨rg,fun y => (rg.rep.add (rv.rep.smul y)).result⟩

theorem line_deriv (rv : S.reg v z) (ok : S.good A.r (g+t • v) z) :
    HasDerivAt (fun y : ℝ => S.data (g+y • v) z) (S.data v z) t := by
  have e := (A.add_line rv ok).2
  have dh := ((hasDerivAt_id' t).smul_const (S.data v z)).const_add (S.data g z)
  rw [one_smul] at dh
  exact dh.congr_of_eventuallyEq (Eventually.of_forall fun y => (e y).2)

theorem first (rv : S.reg v z) (ok : S.good A.r (g+t • v) z) (j : Γ) :
    HasDerivAt (fun y : ℝ => Q (g+y • v) j z)
      (fderiv ℝ (A.q j) (S.data (g+t • v) z) (S.data v z)) t := by
  have dv := A.line_deriv rv ok
  have h := (A.smooth j _ ok.2).differentiableAt (by decide)
  apply (h.hasFDerivAt.comp_hasDerivAt t dv).congr_of_eventuallyEq
  filter_upwards [dv.continuousAt.norm.eventually (gt_mem_nhds ok.2)] with y hy
  exact A.eval _ _ ⟨((A.add_line rv ok).2 y).1,hy⟩ j

theorem along_second {q : E → ℝ} {a : ℝ → E} {u v : E}
    (da : HasDerivAt a u t) (dd : DifferentiableAt ℝ (fderiv ℝ q) (a t))
    {C : ℝ} (bound : ‖fderiv ℝ (fderiv ℝ q) (a t)‖ ≤ C) :
    ∃ r, HasDerivAt (fun s => fderiv ℝ q (a s) v) r t ∧ |r| ≤ C * ‖v‖ * ‖u‖ := by
  let B := fderiv ℝ (fderiv ℝ q) (a t)
  have h := (dd.hasFDerivAt.comp_hasDerivAt t da).clm_apply (hasDerivAt_const t v)
  refine ⟨B u v,by simpa only [map_zero,add_zero,Function.comp_def,B] using h,?_⟩
  rw [← Real.norm_eq_abs,mul_right_comm]
  exact ((B u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (norm_nonneg _))

theorem second {u : Graph Γ} (ru : S.reg u z)
    (ok : S.good A.r (g+t • u) z) (j : Γ) (v : Graph Γ) :
    ∃ a : ℝ, HasDerivAt (fun y : ℝ => fderiv ℝ (A.q j) (S.data (g+y • u) z) (S.data v z)) a t ∧
      |a| ≤ A.C * ‖S.data v z‖ * ‖S.data u z‖ := by
  have dh : DifferentiableAt ℝ (fderiv ℝ (A.q j)) (S.data (g+t • u) z) :=
    ((A.smooth j _ ok.2).fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  exact along_second (A.line_deriv ru ok) dh (A.bound j _ ok.2)

def localJet (p : Rates Γ) (eq : p.C = A.C) (x : Γ) (z : ℝ) : p.LocalJet Q x z where
  size g := ‖S.data g z‖
  reg g := S.reg g z
  ok g := S.good A.r g z
  d g v := fderiv ℝ (A.q x) (S.data g z) (S.data v z)
  nn _ := norm_nonneg _
  scalar := by
    intro g v t hv _
    rw [(hv.rep.smul t).result.2,map_smul,smul_eq_mul]
  first := fun _ _ _ hv h => A.first hv h x
  second := by
    intro g v u t _ hu ok
    rw [eq]
    exact A.second hu ok x v

def spatial (j : Γ) := Function.extend S.slice (A.L j) (fun _ => 0)
theorem space_eq (j : Γ) (u : E) : A.spatial j (S.slice u) = A.L j u := by
  have inj : Function.Injective S.slice := fun a b e => S.sep a b (congrFun e)
  exact inj.extend_apply _ _ _
end Equation
end BartnikCheck
