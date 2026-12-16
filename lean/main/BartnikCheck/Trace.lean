import BartnikCheck.Realization
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] 
    {b : Bilateral X Z Γ}
variable {S : Sections Γ E}
variable {Y W : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup W]
    {s : OneSide b Y W}

def traceGraph (s : OneSide b Y W) (d : Y) : Graph Γ :=
  fun j t => b.read (b.τ t (s.emb d)) j

/-- Unweighted local estimate. One fixed unit-strip embedding suffices. -/
structure StripTrace (s : OneSide b Y W) (S : Sections Γ E) where
  C : ℝ
  hc : 0 < C
  localBound : ∀ (d : Y) (n : ℤ) (z : ℝ), z ∈ Icc (n:ℝ) ((n:ℝ)+1) →
    S.reg (traceGraph s d) z ∧ ‖S.data (traceGraph s d) z‖ ≤ C*|s.windows.dom n d|

namespace StripTrace
theorem unit_bound (s : OneSide b Y W) (d : Y) (n : ℤ) :
    |s.windows.dom n d| ≤ ‖d‖ * Real.exp (-s.κ*n) := by
  have h := sum_le_hasSum ({n} : Finset ℤ)
    (fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (s.windows.domainSum d 0)
  simp only [Finset.sum_singleton,sub_zero,oneSidedIndex,dist_zero_right] at h
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,sq_abs,mul_comm, pow_two (Real.exp _),← Real.exp_add,
    show s.κ*n+s.κ*n = 2*s.κ*n by ring]
  exact h

theorem weighted (T : StripTrace s S) (d : Y) :
    ∃ K > (0:ℝ), ∀ z, S.reg (traceGraph s d) z ∧
      ‖S.data (traceGraph s d) z‖ ≤ K*Real.exp (-s.κ*z) := by
  have hc := T.hc
  refine ⟨T.C * ‖d‖ * Real.exp s.κ + 1,by positivity,fun z => ?_⟩
  let n := ⌊z⌋
  have hz : z < (n:ℝ)+1 := Int.lt_floor_add_one z
  obtain ⟨reg,h⟩ := T.localBound d n z ⟨Int.floor_le z,hz.le⟩
  have he : -s.κ*n ≤ s.κ + -s.κ*z := by nlinarith [s.hκ]
  refine ⟨reg,h.trans ?_⟩
  calc
    _ ≤ T.C * (‖d‖ * Real.exp (s.κ + -s.κ*z)) := mul_le_mul_of_nonneg_left
      ((unit_bound s d n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
        (norm_nonneg _))) hc.le
    _ ≤ _ := by rw [Real.exp_add];linarith [Real.exp_pos (-s.κ*z)]

theorem value_bound {g : Graph Γ} {z : ℝ} (h : S.reg g z) (j : Γ) :
    |g j z| ≤ ‖S.data g z‖ := by
  rw [show g j z = S.ev j (S.data g z).1 from congrFun h.rep.slice_eq j]
  exact (S.bound j _).trans (by rw [Prod.norm_def];exact le_max_left _ _)
end StripTrace
end BartnikCheck
