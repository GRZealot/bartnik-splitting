import BartnikCheck.Escape
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- The fourth mirror sample is needed for third-order matching. -/
theorem mirror_coefficients (j : ℕ) (h : j ≤ 3) :
    10*(-1:ℝ)^j-20*(-2:ℝ)^j+15*(-3:ℝ)^j-4*(-4:ℝ)^j = 1 := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases e with e|e|e|e <;> subst j <;> norm_num

/-- N170 §4. At a zero of g, either positive leaves accumulate, or
the scalar equation is stationary and the constant orbit applies. -/
theorem zero_leaf {g r : ℝ → ℝ} {x k : ℝ}
    (zero : g x = 0) (dg : HasDerivAt g k x) (cr : ContinuousAt r x)
    (onPos : ∀ᶠ t in 𝓝 x, 0 < g t → r t = 0)
    (stationary : k = 0 → r x = 0) : r x = 0 := by
  by_contra bad
  have h : IsLocalMax g x := by
    have ne := cr.eventually (isOpen_ne.eventually_mem bad)
    filter_upwards [ne,onPos] with y hy hp
    rw [zero]
    exact le_of_not_gt (fun p => hy (hp p))
  exact bad (stationary (h.hasDerivAt_eq_zero dg))

/-- N171. The leaf itself depends on G. The residual Lipschitz estimate
moves that leaf, whereas the R estimate keeps the actual leaf fixed. -/
theorem negative_leaf {R : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {g Z L K : ℝ}
    (hz : 0 ≤ Z) (hk : 0 ≤ K)
    (fixed : |R g Z-R g g| ≤ L*|Z-g|)
    (vary : |(R g g-F g)-(R 0 0-F 0)| ≤ K*|g|)
    (at0 : R 0 0-F 0 = 0) (exactPos : 0 ≤ g → R g g = F g) :
    |R g Z-F g| ≤ (L+K)*|Z-g| := by
  have e : |R g g-F g| ≤ K*|Z-g| := by
    rcases le_total 0 g with p|n
    · rw [exactPos p,sub_self,abs_zero];exact mul_nonneg hk (abs_nonneg _)
    rw [at0,sub_zero,abs_of_nonpos n] at vary
    rw [abs_of_nonneg (sub_nonneg.mpr (n.trans hz))]
    exact vary.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  linarith [abs_sub_le (R g Z) (R g g) (F g)]

/-- The denominator is the *actual* past distance U. The comparison
with c may only be used on the high-distance component. -/
theorem past_denominator {U c C Z g G L p q : ℝ} (hc : 0 < c) (hU : c < U)
    (hC : 0 ≤ C) (lower : G-L*|Z-g| ≤ p) (jet : p-C/U ≤ q) :
    G-q ≤ L*|Z-g| + C/c := by
  linarith [div_le_div_of_nonneg_left hC hc hU.le]
end BartnikCheck
