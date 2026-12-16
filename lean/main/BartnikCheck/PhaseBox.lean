import BartnikCheck.Return
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}

/-- Fixed local estimates, with no dependence on a root, bottom time or orbit.
The absolute bound on G uses the genuine extension on both sides. -/
structure PhaseBox (f : ScalarFlow b.F) where
  ρ : ℝ
  γ : ℝ
  m : Γ → ℝ
  L : ℝ
  small : 0 < ρ
  pos : 0 < γ
  flat : ∀ x : ℝ, |x| ≤ ρ → |f.G x| ≤ x^2/4
  jac : ∀ x A u : ℝ, |x| ≤ ρ → |A| ≤ ρ → |u| ≤ 2*ρ^2 →
    f.J x A u ∈ Icc (1/2) 2
  link : ∀ p, zone ρ p → f.H p.1 (p.2^2) = 2*b.F p
  cont : ∀ x : ℝ, |x| ≤ ρ → ContinuousAt b.F (x,0)
  mode : ∀ j, 2*γ ≤ m j ∧ m j ≤ L
  tangent : ∀ p, zone ρ p → ∀ j,
    |b.U p j - m j*p.1| ≤ γ/4*(|p.1|+|p.2|)

namespace PhaseBox
variable (B : PhaseBox f)

theorem var_bound {x A ξ : ℝ} (hx : |x| ≤ B.ρ) (ha : |A| ≤ B.ρ)
    (hp : 0 < ξ) (hs : ξ ≤ B.ρ^2) :
    f.G x + ξ/2 ≤ f.Φ x A (f.G A+ξ) ∧ f.Φ x A (f.G A+ξ) ≤ f.G x + 2*ξ := by
  have der : ∀ u, HasDerivAt (f.Φ x A) (f.J x A u) u := by
    intro u
    simpa using f.vary (fun _ => A) (fun z => z) 0 1 u x
      (hasDerivAt_const u A) (hasDerivAt_id' u)
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (f.Φ x A) (f.J x A)
    (show f.G A < f.G A + ξ by linarith)
    (fun y _ => (der y).continuousAt.continuousWithinAt) (fun y _ => der y)
  have a2 : A^2 ≤ B.ρ^2 := by simpa using pow_le_pow_left₀ (abs_nonneg A) ha 2
  have gu := abs_le.mp (B.flat A ha)
  have ju := B.jac x A u hx ha (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  rw [show f.Φ x A (f.G A) = f.G x from f.compose _ _ _ _,
    show f.G A+ξ-f.G A = ξ by ring,eq_div_iff hp.ne'] at e
  constructor <;> linarith [mul_le_mul_of_nonneg_right ju.1 hp.le,
    mul_le_mul_of_nonneg_right ju.2 hp.le]

theorem shape {p : PhasePair} (h : zone B.ρ p) (hp : 0 < p.1)
    (hv : p.2^2 ≤ f.G p.1) (j : Γ) : B.γ*p.1 ≤ b.U p j := by
  have v : |p.2| ≤ p.1 := le_of_sq_le_sq (by
    rw [sq_abs];linarith [(abs_le.mp (B.flat _ h.1)).2,sq_nonneg p.1]) hp.le
  have a := (abs_le.mp (B.tangent p h j)).1
  rw [abs_of_pos hp] at a
  linarith [mul_le_mul_of_nonneg_right (B.mode j).1 hp.le,
    mul_le_mul_of_nonneg_left v B.pos.le,mul_pos B.pos hp]

theorem forward_graph {s : ℝ} {p : PhasePair} (h : zone B.ρ p)
    (hs : 0 < s) (hv : p.2^2 ≤ f.G p.1 + 2*s^2) (j : Γ) :
    b.U p j ≤ B.m j*p.1 + B.γ/4*(2*|p.1|+2*s) := by
  have v : |p.2| ≤ |p.1| + 2*s := by
    apply le_of_sq_le_sq _ (by linarith [abs_nonneg p.1])
    rw [sq_abs,add_sq,sq_abs]
    nlinarith [(abs_le.mp (B.flat _ h.1)).2,abs_nonneg p.1]
  linarith [(abs_le.mp (B.tangent p h j)).2,mul_le_mul_of_nonneg_left v B.pos.le]

theorem overshoot {s : ℝ} {p : PhasePair} (h : zone B.ρ p)
    (hs : 0 < s) (hv : p.2^2 ≤ f.G p.1 + 2*s^2) (he : p.1 = -s) (j : Γ) :
    b.U p j ≤ -B.γ*s := by
  have g := B.forward_graph h hs hv j
  rw [he,abs_neg,abs_of_pos hs] at g
  linarith [mul_le_mul_of_nonneg_right (B.mode j).1 hs.le]

theorem ceiling {s a D : ℝ} {p : PhasePair} (h : zone B.ρ p)
    (hs : 0 < s) (hv : p.2^2 ≤ f.G p.1 + 2*s^2) (ha : 0 < a)
    (lo : -s ≤ p.1) (hi : p.1 ≤ a) (hd : B.L+B.γ ≤ D) (j : Γ) :
    b.U p j ≤ D*(a+s) := by
  have hw : |p.1| ≤ a+s := abs_le.mpr ⟨by linarith,by linarith⟩
  have hm : 0 ≤ B.m j := by linarith [(B.mode j).1,B.pos]
  linarith only [B.forward_graph h hs hv j, mul_le_mul_of_nonneg_left hi hm,
    mul_le_mul_of_nonneg_right (B.mode j).2 ha.le,
    mul_le_mul_of_nonneg_left hw B.pos.le,
    mul_le_mul_of_nonneg_right hd (add_pos ha hs).le,
    mul_pos B.pos ha, mul_nonneg (hm.trans (B.mode j).2) hs.le]
end PhaseBox
end BartnikCheck
