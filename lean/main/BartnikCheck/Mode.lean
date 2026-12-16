import BartnikCheck.Operator
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Γ : Type*} {S : Sections Γ E} {Q : Graph Γ → Graph Γ}

def expTriple (e : E) (σ : ℝ) : Triple E := (e,(-σ) • e,(-σ) • ((-σ) • e))

def expGraph (S : Sections Γ E) (e : E) (σ T a : ℝ) : Graph Γ :=
  fun j t => a*S.ev j e*Real.exp (-σ*(t-T))

theorem mode_jet (S : Sections Γ E) (e : E) (σ T a z : ℝ) :
    S.Represents (expGraph S e σ T a) z
      ((a*Real.exp (-σ*(z-T))) • expTriple e σ) := by
  let w := fun t => a*Real.exp (-σ*(t-T))
  have dw : ∀ t, HasDerivAt w (w t * (-σ)) t := by
    intro t
    have d := (((hasDerivAt_id' t).sub_const T).const_mul (-σ)).exp.const_mul a
    unfold w;convert d using 1;ring
  have deriv : ∀ (u : E) t, HasDerivAt (fun r => w r • u) (w t • ((-σ) • u)) t := by
    intro u t;rw [← mul_smul]; exact (dw t).smul_const _
  refine ⟨fun t => w t • e,fun t => w t • ((-σ) • e),fun t => w t • ((-σ) • ((-σ) • e)),
    rfl,Eventually.of_forall fun t => ?_⟩
  exact ⟨fun j => by simp [w,expGraph];ring,deriv _ t,deriv _ t,(deriv _ t).continuousAt⟩

theorem mode_norm {e : E} {j : Γ} (he : 1 ≤ S.ev j e) {σ T a z L : ℝ} (ha : 0 ≤ a)
    (hl : ‖expTriple e σ‖ ≤ L) :
    ‖S.data (expGraph S e σ T a) z‖ ≤ L * expGraph S e σ T a j z := by
  rw [(mode_jet S e σ T a z).result.2,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg ha (Real.exp_pos _).le)]
  unfold expGraph
  rw [mul_comm _ (‖_‖)]
  exact mul_le_mul hl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha he)
    (Real.exp_pos _).le) (mul_nonneg ha (Real.exp_pos _).le) ((norm_nonneg _).trans hl)

namespace Equation
variable (A : Equation S Q)

def fibre (p : Rates Γ) (e : E) (pe : p.e = S.slice e) (hc : p.C = A.C)
    (kernel : ∀ j, A.L j e = 0) {R L : ℝ} (hr : R < A.r)
    (hl : ‖expTriple e p.σ‖ ≤ L) (x : Γ) (z : ℝ) : Fibre p Q x z L R where
  J := A.localJet p hc x z
  ball := fun _ h => ⟨h.1,h.2.trans_lt hr⟩
  add := by
    intro g v hg hv
    change S.reg g z at hg
    change S.reg v z at hv
    obtain ⟨u,d⟩ := (hg.rep.add hv.rep).result
    refine ⟨u,?_⟩
    change ‖S.data (g+v) z‖ ≤ ‖S.data g z‖+‖S.data v z‖
    rw [d];exact norm_add_le _ _
  smul := by
    intro a g hg
    change S.reg g z at hg
    obtain ⟨u,d⟩ := (hg.rep.smul a).result
    refine ⟨u,?_⟩
    change ‖S.data (a • g) z‖ ≤ |a| * ‖S.data g z‖
    rw [d,norm_smul,Real.norm_eq_abs]
  spatial := A.spatial x
  kernel := by
    intro a
    have eq : a • p.e = S.slice (a • e) := by rw [pe];funext j;simp [Sections.slice]
    rw [eq,A.space_eq,map_smul,kernel,smul_zero]
  linearize := by
    intro g hg
    change S.reg g z at hg
    change fderiv ℝ (A.q x) (S.data 0 z) (S.data g z) = _
    rw [Sections.data_zero,A.linear,hg.rep.slice_eq,A.space_eq,hg.rep.second x]
    ring
  mode := by
    intro T a ha
    have e1 : 1 ≤ S.ev x e := by simpa [pe,Sections.slice] using (p.eb x).1
    rw [pe]
    exact ⟨(mode_jet S e p.σ T a z).result.1,mode_norm e1 ha hl⟩
  localize := by
    intro v w r h hv
    have i : S.reg v z := hv.1
    obtain ⟨u,d⟩ := (i.rep.localize h).result
    refine ⟨u,?_⟩
    change ‖S.data w z‖ ≤ r
    rw [d];exact hv.2
end Equation
end BartnikCheck
