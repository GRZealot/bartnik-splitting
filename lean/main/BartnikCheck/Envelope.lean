import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/-! N190. A hypograph formulation permits an empty fibre (value minus infinity).
Only the domain P is modelled here. No causal or curvature theorem is assumed by Lean. -/
namespace BartnikCheck

variable {X : Type*} [TopologicalSpace X]

/-- The point (x,a) is below the joint upper limit. We test every open
neighbourhood and every tail. There is no choice of a common subsequence. -/
def Hyp (f : ℕ → X → ℝ) (x : X) (a : ℝ) : Prop :=
  ∀ l : ℝ, l < a → ∀ U : Set X, IsOpen U → x ∈ U →
    ∀ N : ℕ, ∃ i ≥ N, ∃ y ∈ U, l < f i y

theorem hyp_lower {f : ℕ → X → ℝ} {x : X} {a b : ℝ}
    (h : Hyp f x a) (hb : b ≤ a) : Hyp f x b :=
  fun l hl => h l (lt_of_lt_of_le hl hb)

/-- At a fixed level the hypograph is closed, including at jumps. -/
theorem hyp_closed (f : ℕ → X → ℝ) (a : ℝ) :
    IsClosed {x | Hyp f x a} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change ¬ Hyp f x a at hx
  unfold Hyp at hx
  push Not at hx
  obtain ⟨l, hl, U, hU, hxu, N, bad⟩ := hx
  refine ⟨U, ?_, hU, hxu⟩
  intro z hz h
  obtain ⟨i, hi, y, hy, hlt⟩ := (show Hyp f z a from h) l hl U hU hz N
  exact (not_lt_of_ge (bad i hi y hy)) hlt

/-- The vertical fibre is closed from below. -/
theorem hyp_limit {f : ℕ → X → ℝ} {x : X} {a : ℝ}
    (h : ∀ l < a, ∃ t > l, Hyp f x t) : Hyp f x a := by
  intro l hl
  obtain ⟨t, hlt, ht⟩ := h l hl
  exact ht l hlt

/-- A compact set cannot support arbitrarily late high values without
a single accumulation point at or above that level. -/
theorem compact_capture {f : ℕ → X → ℝ} {a : ℝ} {K : Set X}
    (hk : IsCompact K)
    (h : ∀ l < a, ∀ N : ℕ, ∃ i ≥ N, ∃ x ∈ K, l < f i x) :
    ∃ x ∈ K, Hyp f x a := by
  classical
  by_contra hn
  -- A bad point has an open neighbourhood with a strict upper bound below a.
  have localBad : ∀ x : K, ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∃ l < a, ∃ N : ℕ, ∀ i ≥ N, ∀ y ∈ U, f i y ≤ l := by
    intro x
    have he : ¬ Hyp f x.val a := fun ha => hn ⟨x.val, x.property, ha⟩
    unfold Hyp at he
    push Not at he
    obtain ⟨l, hl, U, ho, hx, N, bad⟩ := he
    exact ⟨U, ho, hx, l, hl, N, bad⟩
  choose U ho hx hb using localBad
  have hc : K ⊆ ⋃ x : K, U x := fun x hK => Set.mem_iUnion.mpr ⟨⟨x,hK⟩, hx ⟨x,hK⟩⟩
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover U ho hc
  have bound : ∀ t : Finset K, ∃ l < a, ∃ N : ℕ, ∀ i ≥ N,
      ∀ x ∈ t, ∀ y ∈ U x, f i y ≤ l := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨a-1, by linarith, 0, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨l, hl, N, b⟩ := ih
      obtain ⟨m, hm, M, c⟩ := hb x
      refine ⟨max l m, max_lt hl hm, max N M, ?_⟩
      intro i hi z hz y hy
      rcases Finset.mem_insert.mp hz with rfl | hs'
      · exact le_trans (c i (le_trans (le_max_right _ _) hi) y hy) (le_max_right _ _)
      · exact le_trans (b i (le_trans (le_max_left _ _) hi) z hs' y hy) (le_max_left _ _)
  obtain ⟨l, hl, N, b⟩ := bound s
  obtain ⟨i, hi, y, hy, hlt⟩ := h l hl N
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact (not_lt_of_ge (b i hi x hxs y hyx)) hlt

/-- At each interior point y, a neighbourhood admits transfers to some compact
piece of the slice S, whenever the excess is above a prescribed threshold. -/
def Transfer (f : ℕ → X → ℝ) (S : Set X) : Prop :=
  ∀ y : X, ∀ k : ℝ, ∃ K : Set X, IsCompact K ∧ K ⊆ S ∧
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ N : ℕ, ∀ i ≥ N, ∀ z ∈ U,
      k < f i z → ∃ x ∈ K, f i z ≤ f i x

/-- The slice estimate is only relative to the slice, pointwise in its interior.
The threshold can vary with the point, level, and neighbourhood. -/
def SliceBound (f : ℕ → X → ℝ) (S : Set X) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ l > C, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ N : ℕ, ∀ i ≥ N, ∀ z ∈ U ∩ S, f i z ≤ l

open scoped Classical in
/-- Capture from the ambient upper limit by a relative compact piece of S. -/
theorem slice_capture {f : ℕ → X → ℝ} {S : Set X} (tr : Transfer f S)
    {y : X} {a : ℝ} (hy : Hyp f y a) :
    ∃ x ∈ S, Hyp (fun i z => if z ∈ S then f i z else a - 1) x a := by
  classical
  obtain ⟨K, hk, hks, U, ho, hu, M, h⟩ := tr y (a-1)
  suffices cap : ∃ x ∈ K, Hyp (fun i z => if z ∈ S then f i z else a - 1) x a by
    obtain ⟨x,hx,hh⟩ := cap
    exact ⟨x, hks hx, hh⟩
  apply compact_capture hk
  intro l hl N
  obtain ⟨i, hi, z, hz, hv⟩ := hy (max l (a-1)) (max_lt hl (by linarith)) U ho hu (max M N)
  obtain ⟨x, hx, hb⟩ := h i (le_trans (le_max_left _ _) hi) z hz
    (lt_of_le_of_lt (le_max_right _ _) hv)
  refine ⟨i, le_trans (le_max_right _ _) hi, x, hx, ?_⟩
  simp only [if_pos (hks hx)]
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hv) hb

end BartnikCheck

namespace BartnikCheck
variable {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ} {S : Set X}

theorem slice_control (tr : Transfer f S) {C : ℝ} (sb : SliceBound f S C)
    {y : X} {a : ℝ} (hy : Hyp f y a) :
    a ≤ C ∧ ∃ x ∈ S, Hyp f x a := by
  classical
  obtain ⟨x, hx, h⟩ := slice_capture tr hy
  have lift : ∀ l < a, ∀ U : Set X, IsOpen U → x ∈ U →
      ∀ N : ℕ, ∃ i ≥ N, ∃ z ∈ U ∩ S, l < f i z := by
    intro l hl U ho hu N
    obtain ⟨i, hi, z, hz, hv⟩ := h (max l (a-1)) (max_lt hl (by linarith)) U ho hu N
    by_cases hzs : z ∈ S
    · simp only [if_pos hzs] at hv
      exact ⟨i, hi, z, ⟨hz, hzs⟩, lt_of_le_of_lt (le_max_left _ _) hv⟩
    · simp only [if_neg hzs] at hv
      exact False.elim ((not_lt_of_ge (le_max_right _ _)) hv)
  constructor
  · by_contra! hgt
    obtain ⟨l, hCl, hla⟩ := exists_between hgt
    obtain ⟨U, ho, hu, N, b⟩ := sb x hx l hCl
    obtain ⟨i, hi, z, hz, hv⟩ := lift l hla U ho hu N
    exact (not_lt_of_ge (b i hi z hz)) hv
  · refine ⟨x, hx, ?_⟩
    intro l hl U ho hu N
    obtain ⟨i, hi, z, hz, hv⟩ := lift l hl U ho hu N
    exact ⟨i, hi, z, hz.1, hv⟩

def levels (f : ℕ → X → ℝ) (S : Set X) : Set ℝ :=
  {a | ∃ x ∈ S, Hyp f x a}

/-- A fixed compact piece where the normalized values have a uniform lower
bound rules out a supremum of minus infinity. -/
theorem finite_excess (tr : Transfer f S) {C : ℝ} (sb : SliceBound f S C)
    {K : Set X} (hk : IsCompact K) {B : ℝ}
    (norm : ∀ i, ∃ x ∈ K, B ≤ f i x) :
    levels f Set.univ = levels f S ∧
    B ≤ sSup (levels f S) ∧ sSup (levels f S) ≤ C ∧
    (∀ y a, Hyp f y a → a ≤ sSup (levels f S)) ∧
    (∀ l < sSup (levels f S), ∃ x ∈ S, Hyp f x l) := by
  have eq : levels f Set.univ = levels f S := by
    ext a
    constructor
    · rintro ⟨x, _, ha⟩
      exact (slice_control tr sb ha).2
    · rintro ⟨x, _, ha⟩
      exact ⟨x, Set.mem_univ _, ha⟩
  have hb : B ∈ levels f S := by
    obtain ⟨x, _, h⟩ := compact_capture (f := f) (a := B) hk (by
      intro l hl N
      obtain ⟨x,hx,hn⟩ := norm N
      exact ⟨N, le_rfl, x, hx, lt_of_lt_of_le hl hn⟩)
    exact (slice_control tr sb h).2
  have upper : ∀ a ∈ levels f S, a ≤ C := by
    rintro a ⟨x, _, h⟩
    exact (slice_control tr sb h).1
  have bdd : BddAbove (levels f S) := ⟨C, upper⟩
  have ne : (levels f S).Nonempty := ⟨B, hb⟩
  refine ⟨eq, le_csSup bdd hb, csSup_le ne upper, ?_, ?_⟩
  · intro y a ha
    exact le_csSup bdd (slice_control tr sb ha).2
  · intro l hl
    obtain ⟨a, ⟨x, hx, ha⟩, hla⟩ := exists_lt_of_lt_csSup ne hl
    exact ⟨x, hx, hyp_lower ha hla.le⟩

end BartnikCheck

namespace BartnikCheck
variable {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ}

/-- The escaping case in N190: one strict gap for each compact subset,
without postulating a globally continuous upper limit. -/
theorem escape_compact {E : ℝ} (noHit : ∀ x, ¬ Hyp f x E)
    {K : Set X} (hk : IsCompact K) :
    ∃ l < E, ∀ x ∈ K, ¬ Hyp f x l := by
  let T := {l : ℝ // l < E}
  letI : Nonempty T := ⟨⟨E-1, by linarith⟩⟩
  let U : T → Set X := fun l => {x | Hyp f x l.val}ᶜ
  have cover : K ⊆ ⋃ l, U l := by
    intro x _
    by_contra h
    apply noHit x
    apply hyp_limit
    intro l hl
    obtain ⟨m, hlm, hm⟩ := exists_between hl
    refine ⟨m, hlm, ?_⟩
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨⟨m,hm⟩, hn⟩)
  have dir : Directed (· ⊆ ·) U := by
    intro i j
    refine ⟨⟨max i.val j.val, max_lt i.property j.property⟩, ?_, ?_⟩
    · intro x hx h
      exact hx (hyp_lower h (le_max_left _ _))
    · intro x hx h
      exact hx (hyp_lower h (le_max_right _ _))
  obtain ⟨l,hl⟩ := hk.elim_directed_cover U
    (fun t => (hyp_closed f t.val).isOpen_compl) cover dir
  exact ⟨l.val, l.property, fun _ hx => hl hx⟩

/-- Passing a continuous subtraction through the joint upper limit. -/
theorem hyp_sub_iff {b : X → ℝ} (hb : Continuous b) (x : X) (a : ℝ) :
    Hyp (fun i y => f i y - b y) x a ↔ Hyp f x (a + b x) := by
  constructor
  · intro h l hl U ho hu N
    let m := (a + (l - b x)) / 2
    have hm : m < a := by unfold m; linarith
    have hn : l - m < b x := by unfold m; linarith
    obtain ⟨i, hi, y, hy, hlt⟩ := h m hm (U ∩ {y | l - m < b y})
      (ho.inter (isOpen_lt continuous_const hb)) ⟨hu, hn⟩ N
    exact ⟨i, hi, y, hy.1, by linarith [show l - m < b y from hy.2]⟩
  · intro h l hl U ho hu N
    let m := (l+a)/2 + b x
    have hm : m < a + b x := by unfold m; linarith
    have hn : b x < m-l := by unfold m; linarith
    obtain ⟨i, hi, y, hy, hlt⟩ := h m hm (U ∩ {y | b y < m-l})
      (ho.inter (isOpen_lt hb continuous_const)) ⟨hu, hn⟩ N
    exact ⟨i, hi, y, hy.1, by linarith [show b y < m-l from hy.2]⟩

end BartnikCheck
