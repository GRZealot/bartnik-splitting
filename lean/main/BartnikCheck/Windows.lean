import BartnikCheck.Exclusion
open Finset
noncomputable section
namespace BartnikCheck

def offsets : Finset ℤ := Icc (-3) 3
def bilateralIndex (n : ℤ) : ℝ := -|(n : ℝ)|
def oneSidedIndex (n : ℤ) : ℝ := n
def weightSq (i : ℤ → ℝ) (η : ℝ) (n : ℤ) := Real.exp (2*η*i n)
def LocalRatio (i : ℤ → ℝ) := ∀ n j, j ∈ offsets → i n - i (n+j) ≤ 3

theorem bilateral_ratio : LocalRatio bilateralIndex := by
  intro n j hj
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  have h : |(j:ℝ)| ≤ 3 := abs_le.mpr ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  unfold bilateralIndex
  rw [Int.cast_add]
  linarith [abs_add_le (n:ℝ) j]

theorem forward_ratio : LocalRatio oneSidedIndex := by
  intro n j hj
  have low : (-3:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  unfold oneSidedIndex
  rw [Int.cast_add]; linarith

theorem weight_shift {i : ℤ → ℝ} (hi : LocalRatio i) {η : ℝ} (hη : 0 ≤ η)
    (n j : ℤ) (hj : j ∈ offsets) :
    weightSq i η n ≤ Real.exp (6*η) * weightSq i η (n+j) := by
  unfold weightSq
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hi n j hj) hη]

/-- Local norms are evaluated on differences. The only nonlinear estimate
is on one output strip and its seven neighbouring input strips. -/
structure Windows {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
    (i : ℤ → ℝ) (η ε : ℝ) (N : X → Z) where
  dom : ℤ → X → ℝ
  ran : ℤ → Z → ℝ
  budget : ℝ
  hb : 0 ≤ budget
  loss : 7*budget*Real.exp (6*η) ≤ ε^2
  domainSum : ∀ x y, HasSum (fun n => weightSq i η n * (dom n (x-y))^2) (dist x y ^ 2)
  targetSum : ∀ x y, HasSum (fun n => weightSq i η n * (ran n (x-y))^2) (dist x y ^ 2)
  strip : ∀ x y n, (ran n (N x-N y))^2 ≤
      budget * ∑ j ∈ offsets, (dom (n+j) (x-y))^2

/-- Before forming a map into the weighted target space, the raw local
output norms already have summable weighted squares. -/
theorem window_sum {i : ℤ → ℝ} (hi : LocalRatio i) {η ε B L : ℝ}
    (hη : 0 ≤ η) (hb : 0 ≤ B) (loss : 7*B*Real.exp (6*η) ≤ ε^2)
    (D R : ℤ → ℝ) (hd : HasSum (fun n => weightSq i η n * D n ^ 2) (L ^ 2))
    (strip : ∀ n, R n ^ 2 ≤ B * ∑ j ∈ offsets, D (n+j) ^ 2) :
    ∃ S ≤ (ε*L)^2, HasSum (fun n => weightSq i η n * R n ^ 2) S := by
  have card : offsets.card = 7 := by rw [offsets,Int.card_Icc]; decide
  let d := fun n => weightSq i η n * (D n)^2
  have dn : ∀ n, 0 ≤ d n := fun n =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have bound : ∀ (S : Finset ℤ) j, (∑ n ∈ S, d (n+j)) ≤ L ^ 2 := by
    intro S j
    have h := sum_le_hasSum (S.image (fun n => n+j)) (fun n _ => dn n) (hd)
    rw [sum_image (by intro a _ b _ h; exact add_right_cancel h)] at h
    exact h
  have boundAll : ∀ S : Finset ℤ, (∑ n ∈ S, weightSq i η n * R n ^ 2) ≤ (ε*L)^2 := by
    intro S
    have total : (∑ n ∈ S, ∑ j ∈ offsets, d (n+j)) ≤ 7 * L ^ 2 := by
      rw [sum_comm]
      have h := sum_le_card_nsmul offsets (fun j => ∑ n ∈ S, d (n+j))
        (L ^ 2) (fun j _ => bound S j)
      simpa [card,nsmul_eq_mul] using h
    let k := B * Real.exp (6*η)
    have hk := mul_nonneg hb (Real.exp_pos (6*η)).le
    calc
      (∑ n ∈ S, weightSq i η n * R n ^ 2) ≤ ∑ n ∈ S, k * ∑ j ∈ offsets, d (n+j) := by
        refine sum_le_sum fun n _ => ?_
        apply (mul_le_mul_of_nonneg_left (strip n) (Real.exp_pos _).le).trans
        rw [mul_left_comm,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
        apply sum_le_sum
        intro j hj
        have q := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (weight_shift hi hη n j hj)
            (sq_nonneg (D (n+j)))) hb
        unfold k d
        unfold weightSq at *
        linarith only [q]
      _ ≤ k * (7*L ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left total hk
      _ ≤ _ := by
        unfold k
        linarith [mul_le_mul_of_nonneg_right loss (sq_nonneg (L))]
  have hs := summable_of_sum_le (fun n => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) boundAll
  exact ⟨_, hs.tsum_le_of_sum_le boundAll, hs.hasSum⟩

theorem nested_sum {κ η : ℝ} (hk : 0 ≤ κ) (he : κ ≤ η) (D : ℤ → ℝ)
    (hd : Summable (fun n => weightSq oneSidedIndex κ n * D n ^ 2)) :
    Summable (fun n => weightSq bilateralIndex η n * D n ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_ hd
  intro n
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold weightSq oneSidedIndex bilateralIndex
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (neg_abs_le (n : ℝ)) hk,
    mul_le_mul_of_nonneg_right he (abs_nonneg (n : ℝ))]

theorem window_lip {X Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
    {i : ℤ → ℝ} {η ε : ℝ} {N : X → Z}
    (W : Windows i η ε N) (hi : LocalRatio i) (hη : 0 ≤ η) (he : 0 ≤ ε)
    (x y : X) : dist (N x) (N y) ≤ ε*dist x y := by
  obtain ⟨S,hS,hs⟩ := window_sum hi hη W.hb W.loss (fun n => W.dom n (x-y))
    (fun n => W.ran n (N x-N y)) (W.domainSum x y) (W.strip x y)
  exact le_of_sq_le_sq ((HasSum.unique (W.targetSum (N x) (N y)) hs).le.trans hS)
    (mul_nonneg he dist_nonneg)

end BartnikCheck
