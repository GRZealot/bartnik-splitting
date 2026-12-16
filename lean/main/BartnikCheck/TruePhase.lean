import BartnikCheck.FromLocal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Filter Topology Set
noncomputable section
namespace BartnikCheck

namespace ScalarFlow
variable {F : PhasePair → ℝ} (f : ScalarFlow F)

theorem jac_id : f.J 0 0 0 = 1 := by
  have d : HasDerivAt (f.Φ 0 0) (f.J 0 0 0) 0 := by
    simpa using f.vary (fun _ => 0) (fun z => z) 0 1 0 0
      (hasDerivAt_const (0:ℝ) 0) (hasDerivAt_id' 0)
  have e : f.Φ 0 0 = fun y => y := funext (f.start 0)
  rw [e] at d
  exact d.unique (hasDerivAt_id' _)

theorem jac_near (cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => f.J p.1 p.2.1 p.2.2) 0) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 0, f.J p.1 p.2.1 p.2.2 ∈ Icc (1/2) 2 := by
  have h : f.J 0 0 0 ∈ Ioo (1/2) 2 := by rw [f.jac_id]; constructor <;> norm_num
  exact (cj.eventually (isOpen_Ioo.eventually_mem h)).mono fun _ ht => Ioo_subset_Icc_self ht

/-- Vary the starting point of the scalar characteristic, keeping its
terminal time fixed at x. No off-axis derivative of H is required. -/
theorem flat_near (cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => f.J p.1 p.2.1 p.2.2) 0)
    (df : HasFDerivAt F (0 : PhasePair →L[ℝ] ℝ) 0) :
    ∀ᶠ x : ℝ in 𝓝 0, |f.G x| ≤ x^2/4 := by
  have f0 : F 0 = 0 := by
    have e : f.H 0 (0^2) = 2*F 0 := f.link.self_of_nhds
    rw [zero_pow (by decide),f.h0] at e; linarith
  have sm : ∀ᶠ t : ℝ in 𝓝 0, f.H t 0 = 2*F (t,0) ∧ |F (t,0)| ≤ 1/16*|t| := by
    have l : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:PhasePair)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [l.eventually f.link,l.eventually (df.isLittleO.bound
      (show (0:ℝ)<1/16 by norm_num))] with t a b
    exact ⟨by simpa using a,by simpa [f0,Prod.norm_def,Real.norm_eq_abs] using b⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp sm
  obtain ⟨s,hs,j⟩ := Metric.eventually_nhds_iff.mp (f.jac_near cj)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (lt_min hr hs)] with x hx
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hx
  have pair : ∀ a b : ℝ, a < b → -|x| ≤ a → b ≤ |x| →
      b-a = |x| → |f.X x b - f.X x a| ≤ x^2/4 := by
    intro a b lt ha hb len
    obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope (f.X x) (fun u => f.J x u 0 * f.H u 0)
      lt (fun u _ => (f.xderiv x u).continuousAt.continuousWithinAt) (fun u _ => f.xderiv x u)
    have le := abs_le.mpr (show -|x| ≤ t ∧ t ≤ |x| from ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩)
    obtain ⟨h1,h2⟩ := h (y:=t) (by rw [Real.dist_eq,sub_zero];exact le.trans_lt (lt_min_iff.mp hx).1)
    have js := j (y:=(x,t,0)) (by
      have xs := (lt_min_iff.mp hx).2
      simpa [dist_zero_right,Prod.norm_def,Real.norm_eq_abs] using
        (max_lt xs (max_lt (le.trans_lt xs) hs)))
    have jb : |f.J x t 0| ≤ 2 := by rw [abs_of_nonneg (by linarith [js.1])];exact js.2
    rw [eq_div_iff (sub_pos.mpr lt).ne',len,h1] at eq
    rw [← eq,abs_mul,abs_abs,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    have ub : |f.J x t 0| * (2*|F (t,0)|) ≤ 2 * (2*(1/16*|x|)) :=
      mul_le_mul jb (mul_le_mul_of_nonneg_left (h2.trans
        (mul_le_mul_of_nonneg_left le (by norm_num))) (by norm_num))
        (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right ub (abs_nonneg x),sq_abs x]
  have xx : f.X x x = f.G x := by unfold X;rw [f.start,sub_zero]
  rcases lt_trichotomy x 0 with lt|e|gt
  · simpa [xx,(f.shot_zero x).1] using pair x 0 lt (by rw [abs_of_neg lt,neg_neg])
      (abs_nonneg _) (by rw [abs_of_neg lt,zero_sub])
  · simp [e,G,f.start]
  · simpa [xx,(f.shot_zero x).1] using pair 0 x gt (neg_nonpos.mpr (abs_nonneg _))
      (le_abs_self _) (by rw [abs_of_pos gt,sub_zero])
end ScalarFlow
end BartnikCheck
