import BartnikCheck.Contact
import BartnikCheck.Barrier
import BartnikCheck.Velocity

namespace BartnikCheck
variable {X : Type*} [TopologicalSpace X]

/-- N190: the tail is uniformly bounded on a compact subset of P. -/
theorem compact_tail {f : ℕ → X → ℝ} {S K : Set X} {C : ℝ}
    (tr : Transfer f S) (sb : SliceBound f S C) (hk : IsCompact K)
    (l : ℝ) (hl : C < l) : ∃ N, ∀ i ≥ N, ∀ y ∈ K, f i y ≤ l := by
  by_contra! bad
  obtain ⟨x, _, hx⟩ := compact_capture (a := l) (f := f) hk (by
    intro a ha N
    obtain ⟨i,hi,y,hy,hg⟩ := bad N
    exact ⟨i,hi,y,hy,ha.trans hg⟩)
  exact hl.not_ge (slice_control tr sb hx).1

/-- Uniform upper bound for all normalized distances on K, including the
finitely many early indices. Here f is A_i, not A_i minus b. -/
theorem compact_all {f : ℕ → X → ℝ} {S K : Set X} {C : ℝ} {b : X → ℝ}
    (tr : Transfer (fun i x => f i x - b x) S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (hb : ContinuousOn b K)
    (hc : ∀ i, ContinuousOn (f i) K) :
    ∃ M : ℝ, ∀ i, ∀ y ∈ K, f i y ≤ M := by
  obtain ⟨N,hN⟩ := compact_tail tr sb hk (C+1) (by linarith)
  obtain ⟨B,hB⟩ := hk.bddAbove_image hb
  have fin : ∀ n : ℕ, ∃ m : ℝ, ∀ i < n, ∀ y ∈ K, f i y ≤ m := by
    intro n
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨r,hr⟩ := hk.bddAbove_image (hc n)
      refine ⟨max m r, ?_⟩
      intro i hi y hy
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact le_trans (hm i h y hy) (le_max_left _ _)
      · exact le_trans (hr (Set.mem_image_of_mem _ hy)) (le_max_right _ _)
  obtain ⟨m, hm⟩ := fin N
  refine ⟨max m (C+1+B), ?_⟩
  intro i y hy
  rcases lt_or_ge i N with hi | hi
  · exact le_trans (hm i hi y hy) (le_max_left _ _)
  · have h : b y ≤ B := hB (Set.mem_image_of_mem _ hy)
    have h' : f i y - b y ≤ C+1 := hN i hi y hy
    exact le_trans (by linarith : f i y ≤ C+1+B) (le_max_right _ _)

/-- N191: a local lower bound for timelike increments propagates a
hypograph level to a fixed later point. The increment is approached from
below, so equality of the limiting height is not needed. -/
theorem move_level {f : ℕ → X → ℝ} {x y : X} {a D : ℝ}
    (h : Hyp f x a)
    (propagate : ∀ δ > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ N,
      ∀ i ≥ N, ∀ p ∈ U, a-δ < f i p → f i p + D-δ ≤ f i y) :
    Hyp f y (a+D) := by
  intro l hl V _ hy M
  let ε := (a+D-l)/3
  have hp : 0 < ε := by unfold ε; linarith
  obtain ⟨U,ho,hx,N,hN⟩ := propagate ε hp
  obtain ⟨i,hi,p,hu,hf⟩ := h (a-ε) (by linarith) U ho hx (max M N)
  have bound := hN i ((le_max_right _ _).trans hi) p hu hf
  refine ⟨i,(le_max_left _ _).trans hi,y,hy,?_⟩
  unfold ε at *
  linarith

/-- Counterexample to an attempted shortcut: strict order, positivity,
and monotonicity of two decaying graphs do not by themselves give a
uniform slide. No geometric or PDE assumptions are asserted here. -/
theorem order_alone_fails :
    let u := fun z : ℝ => 1 / (z + 1/z)
    let v := fun z : ℝ => 1 / z
    (∀ z ≥ (1 : ℝ), 0 < u z ∧ u z < v z) ∧
    AntitoneOn u (Set.Ici 1) ∧ StrictAntiOn v (Set.Ici 1) ∧
    (∀ z ≥ (1 : ℝ), v z ≤ 1 / z) ∧
    ∀ d > (0 : ℝ), ∀ T : ℝ, ∃ z ≥ T, 1 ≤ z-d ∧ v z < u (z-d) := by
  dsimp only
  refine ⟨?_,?_,?_,fun _ _ => le_rfl,?_⟩
  · intro z hz
    have h : 0 < z := by linarith
    have e := one_div_pos.mpr h
    exact ⟨one_div_pos.mpr (add_pos h e),one_div_lt_one_div_of_lt h (by linarith)⟩
  · intro x hx y hy h
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    have px : 0 < x := by linarith
    have py : 0 < y := by linarith
    apply one_div_le_one_div_of_le (add_pos px (one_div_pos.mpr px))
    have p : 0 ≤ (y-x)*(x*y-1) :=
      mul_nonneg (by linarith) (by nlinarith)
    field_simp
    linarith
  · intro x hx y _ h
    exact one_div_lt_one_div_of_lt (lt_of_lt_of_le zero_lt_one hx) h
  · intro d hd T
    let z := max T (max (1+d) (1/d+d+1))
    have h1 : 1+d ≤ z := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 1/d+d+1 ≤ z := (le_max_right _ _).trans (le_max_right _ _)
    have p : 0 < z-d := by linarith
    have hinv : 1/(z-d) < d := (one_div_lt p hd).2 (by linarith)
    refine ⟨z,le_max_left _ _,by linarith,?_⟩
    exact one_div_lt_one_div_of_lt (add_pos p (one_div_pos.mpr p)) (by linarith)

end BartnikCheck
