import Mathlib.Topology.MetricSpace.Contracting
import BartnikCheck.Critical
open Filter Topology Set
namespace BartnikCheck

/-- N187 §2. Apply this to the Riesz step on zero-trace functions.
The squared distance estimate is supplied by strong monotonicity and Lipschitz bounds. -/
theorem riesz_step {H : Type*} [MetricSpace H] [CompleteSpace H] [Nonempty H]
    (step : H → H) (c L η : ℝ) (hη : 0 < η) (small : η*L^2 < 2*c)
    (estimate : ∀ x y, dist (step x) (step y) ^ 2 ≤
      (1 - 2*η*c + η^2*L^2) * dist x y ^ 2) :
    ∃! x, step x = x := by
  let k := max 0 (1 - 2*η*c + η^2*L^2)
  have hk : 0 ≤ k := le_max_left _ _
  have h1 : k < 1 := max_lt zero_lt_one (by nlinarith [mul_lt_mul_of_pos_left small hη])
  let r : NNReal := ⟨(1+k)/2, by linarith⟩
  have contract : ContractingWith r step := by
    refine ⟨show (1+k)/2 < 1 by linarith, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (step x) (step y) ≤ (1+k)/2 * dist x y
    have bound : 1 - 2*η*c + η^2*L^2 ≤ ((1+k)/2)^2 :=
      (le_max_right _ _ : 1 - 2*η*c + η^2*L^2 ≤ k).trans (by nlinarith [sq_nonneg (1-k)])
    have sq := (estimate x y).trans (mul_le_mul_of_nonneg_right bound (sq_nonneg _))
    rw [← mul_pow] at sq
    exact le_of_sq_le_sq sq (mul_nonneg (by linarith) dist_nonneg)
  exact ⟨_,contract.fixedPoint_isFixedPt,fun _ h => contract.fixedPoint_unique h⟩

/-- X models L² on a finite cylinder with a.e. order. The convergence input
is the order-bounded monotone convergence property of this space. -/
theorem ordered_iteration {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] [T2Space X] (F : X → X) {u v : X}
    (huv : u ≤ v) (lo : u ≤ F u) (hi : F v ≤ v) (mono : Monotone F) (cont : Continuous F)
    (bounded : ∀ a : ℕ → X, Monotone a → (∀ n, a n ∈ Icc u v) →
      ∃ w, Tendsto a atTop (𝓝 w)) :
    ∃ w ∈ Icc u v, F w = w := by
  let a := fun n : ℕ => F^[n] u
  have step : ∀ n, a (n+1) = F (a n) := fun n => Function.iterate_succ_apply' F n u
  have inc : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact lo
    | succ n ih => rw [step (n+1),step n]; rw [step n] at ih; exact mono ih
  have bounds : ∀ n, a n ∈ Icc u v := by
    intro n
    refine ⟨inc (Nat.zero_le n), ?_⟩
    induction n with
    | zero => exact huv
    | succ n ih => rw [step]; exact (mono ih).trans hi
  obtain ⟨w,hw⟩ := bounded a inc bounds
  refine ⟨w,isClosed_Icc.mem_of_tendsto hw (Eventually.of_forall bounds),?_⟩
  apply tendsto_nhds_unique (cont.continuousAt.tendsto.comp hw)
  exact (hw.comp (tendsto_add_atTop_nat 1)).congr step

/-- N187 §4. Local zero propagation follows from weak Harnack with zero
source and continuity. Connectedness propagates the strict alternative. -/
theorem strict_side {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u w v : X → ℝ} (cu : Continuous u) (cw : Continuous w)
    (lo : ∀ x, u x ≤ w x) (gap : ∀ x, u x < v x)
    (localEq : ∀ x, u x = w x → ∀ᶠ y in 𝓝 x, u y = w y) :
    (∀ x, u x < w x) ∨ (∀ x, w x < v x) := by
  by_cases h : ∃ x, u x = w x
  · have cl : IsClopen {x | u x = w x} :=
      ⟨isClosed_eq cu cw, isOpen_iff_mem_nhds.mpr localEq⟩
    right
    intro x
    have e : u x = w x := Set.eq_univ_iff_forall.mp (cl.eq_univ h) x
    exact e ▸ gap x
  · exact Or.inl fun x => lt_of_le_of_ne (lo x) (fun e => h ⟨x,e⟩)

/-- N188 §§1–2. Solve for the correction d in Y, with N the translated
difference N_R(h+d)-N_R(h) and r the compactly supported residual. -/
theorem tracking_correction {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [CompleteSpace Y] (J : Z → Y) (D : Y → Z) (N : Y → Z) (r : Z)
    (rightInv : ∀ z, D (J z) = z) (leftInv : ∀ y, J (D y) = y)
    {C ε : ℝ} (hC : 0 ≤ C) (he : 0 ≤ ε) (small : C * ε < 1)
    (j : ∀ x y, dist (J x) (J y) ≤ C * dist x y)
    (lip : ∀ x y, dist (N x) (N y) ≤ ε * dist x y) :
    ∃! d, D d = N d - r := by
  let step := fun d => J (N d - r)
  let k : NNReal := ⟨C * ε,mul_nonneg hC he⟩
  have a : ContractingWith k step := by
    refine ⟨small,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (J _) (J _) ≤ C * ε * dist x y
    apply (j _ _).trans
    rw [dist_sub_right,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip x y) hC
  let d := a.fixedPoint step
  have eq : step d = d := a.fixedPoint_isFixedPt
  exact ⟨d, (congrArg D eq.symm).trans (rightInv _),fun y h =>
    a.fixedPoint_unique (show J (N y - r) = y by rw [← h,leftInv])⟩

end BartnikCheck
