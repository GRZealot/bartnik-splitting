import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology
namespace BartnikCheck

/-- N188 §3. A tail starting at T, once m'' ≤ c²m. No positivity of m'
is assumed. The lower bound is uniform for x ≥ T. -/
theorem slow_tail (m p q : ℝ → ℝ) (T c : ℝ) (hc : 0 < c)
    (dm : ∀ x ≥ T, HasDerivAt m (p x) x)
    (dp : ∀ x ≥ T, HasDerivAt p (q x) x)
    (curv : ∀ x ≥ T, q x ≤ c^2 * m x)
    (hm : Tendsto m atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 0)) :
    ∀ x ≥ T, 0 ≤ p x + c * m x ∧ Real.exp (c*T) * m T ≤ Real.exp (c*x) * m x := by
  let w := fun x => Real.exp (-c*x) * (p x + c * m x)
  have dw : ∀ x ≥ T, HasDerivAt w (Real.exp (-c*x) * (q x - c^2 * m x)) x := by
    intro x hx
    have d : HasDerivAt (fun y : ℝ => -c*y) (-c) x := by
      simpa using (hasDerivAt_id' x).const_mul (-c)
    have D := d.exp.mul ((dp x hx).add ((dm x hx).const_mul c))
    convert D using 1
    simp only [Pi.add_apply]
    ring
  have wd : AntitoneOn w (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
    · exact fun x hx => (dw x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dw x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : T ≤ x := interior_subset hx
      rw [(dw x h).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (curv x h))
  have tend : Tendsto (fun x : ℝ => Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have zero : Tendsto w atTop (𝓝 0) := by
    simpa [w] using tend.mul (hp.add (hm.const_mul c))
  have sign : ∀ x ≥ T, 0 ≤ p x + c * m x := by
    intro x hx
    have hw : 0 ≤ w x := by
      apply le_of_tendsto zero
      filter_upwards [eventually_ge_atTop x] with y hy
      exact wd hx (hx.trans hy) hy
    exact nonneg_of_mul_nonneg_right hw (Real.exp_pos _)
  let v := fun x => Real.exp (c*x) * m x
  have dv : ∀ x ≥ T, HasDerivAt v (Real.exp (c*x) * (p x + c * m x)) x := by
    intro x hx
    have d : HasDerivAt (fun y : ℝ => c*y) c x := by
      simpa using (hasDerivAt_id' x).const_mul c
    convert d.exp.mul (dm x hx) using 1
    ring
  have inc : MonotoneOn v (Set.Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun x hx => (dv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : T ≤ x := interior_subset hx
      rw [(dv x h).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sign x h)
  exact fun x hx => ⟨sign x hx, inc (Set.self_mem_Ici) hx hx⟩

/-- For every c>0 obtain a strictly positive lower bound on exp(c*x)*m(x)
from m'' ≤ C m², positivity and convergence. -/
theorem projected_lower (m p q : ℝ → ℝ) (T C : ℝ)
    (dm : ∀ x ≥ T, HasDerivAt m (p x) x)
    (dp : ∀ x ≥ T, HasDerivAt p (q x) x)
    (pos : ∀ x ≥ T, 0 < m x)
    (curv : ∀ x ≥ T, q x ≤ C * (m x)^2)
    (hm : Tendsto m atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 0)) :
    ∀ c : ℝ, 0 < c → ∃ B > 0, ∀ᶠ x in atTop, B ≤ Real.exp (c*x) * m x := by
  intro c hc
  have ht : Tendsto (fun x => C * m x) atTop (𝓝 0) := by
    simpa using hm.const_mul C
  obtain ⟨S,hs⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (pow_pos hc 2)))
  let L := max T S
  have hL : T ≤ L := le_max_left _ _
  have hq : ∀ x ≥ L, q x ≤ c^2 * m x := by
    intro x hx
    have hb : C * m x < c^2 := hs x ((le_max_right _ _).trans hx)
    have hmx := pos x (hL.trans hx)
    exact (curv x (hL.trans hx)).trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb.le hmx.le)
  have main := slow_tail m p q L c hc (fun x hx => dm x (hL.trans hx))
    (fun x hx => dp x (hL.trans hx)) hq hm hp
  exact ⟨_, mul_pos (Real.exp_pos (c*L)) (pos L hL),
    eventually_atTop.2 ⟨L, fun x hx => (main x hx).2⟩⟩
end BartnikCheck
