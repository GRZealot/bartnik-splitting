import BartnikCheck.Travel
import BartnikCheck.Checks
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- N131: the contact-gradient estimate, after choosing the aligned
increment and bounding the cross term by Cauchy-Schwarz. -/
theorem contact_gradient {a d K : ℝ} (hd : 0 < d)
    (support : a*(2*d) ≤ a*d + K*(2*d)^2/2) : a ≤ 2*K*d := by
  apply le_of_mul_le_mul_right _ hd
  linarith

/-- N131: alpha is chosen before the touching radius and amplitude. -/
theorem strict_annulus {R l U C : ℝ} (hr : 0 < R) (hl : 0 < l) (hc : 0 ≤ C) :
    ∃ a > (0:ℝ), ∀ d ∈ Icc (R/2) R,
      6*U*a-4*l*a^2*d^2+C*(2*a*d+1) < 0 := by
  obtain ⟨a,ha⟩ := exists_gt (max 1 ((6*U+C*(2*R+1))/(l*R^2)))
  have p : 1 < a := (le_max_left _ _).trans_lt ha
  have s := (div_lt_iff₀ (by positivity : 0 < l*R^2)).mp ((le_max_right _ _).trans_lt ha)
  have h : 0 < a := zero_lt_one.trans p
  refine ⟨a,h,fun d hd => ?_⟩
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ R/2) hd.1 2
  have m := mul_le_mul_of_nonneg_left sq (show 0 ≤ l*a^2 by positivity)
  have n := mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ C*a by positivity)
  linarith [mul_lt_mul_of_pos_right s h,mul_le_mul_of_nonneg_left p.le hc]

/-- N183: finite levels cannot persist along a boundary subsequence.
The null prefix is small on a fixed finite time band selected *after* t. -/
theorem null_prefix {L t : ℝ} (lt : L < t) {s v w d : ℕ → ℝ}
    (pre : Tendsto d atTop (𝓝 0))
    (cal : Tendsto (fun n => s n-w n) atTop (𝓝 t))
    (bad : ∀ n, s n-v n ≤ L)
    (join : ∀ᶠ n in atTop, v n - d n ≤ w n) : False := by
  have e : Tendsto (fun n => L+d n) atTop (𝓝 L) := by simpa using pre.const_add L
  exact lt.not_ge (le_of_tendsto_of_tendsto cal e
    (join.mono fun n hn => by dsimp;linarith [bad n]))

/-- Arbitrarily late counterexamples give a single cofinal sequence.
The extracted null ray and the prefix may depend on this sequence. -/
theorem boundary_deficit {s v : ℕ → ℝ}
    (extract : ∀ L : ℝ, ∀ i : ℕ → ℕ, Tendsto i atTop atTop →
      (∀ n, s (i n)-v (i n) ≤ L) → ∃ t > L, ∃ (j : ℕ → ℕ) (w d : ℕ → ℝ),
      Tendsto j atTop atTop ∧ Tendsto d atTop (𝓝 0) ∧ Tendsto (fun n => s (i (j n))-w n) atTop (𝓝 t) ∧
      ∀ᶠ n in atTop, v (i (j n)) - d n ≤ w n) :
    Tendsto (fun n => s n-v n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  by_contra bad
  have h : ∀ n : ℕ, ∃ k ≥ n, s k-v k < L := by
    intro n
    by_contra! hn
    exact bad ((eventually_ge_atTop n).mono fun k hk => hn k hk)
  choose i hi hL using h
  obtain ⟨t,ht,j,w,d,_,p,c,m⟩ :=
    extract L i (tendsto_atTop_mono hi tendsto_id) (fun n => (hL n).le)
  exact null_prefix (s:=fun n => s (i (j n))) (v:=fun n => v (i (j n))) ht p c
    (fun n => (hL _).le) m

/-- N191: if the shifted terminal point lies in a fixed compact region,
a uniformly bounded short segment cannot account for diverging height. -/
theorem no_interior_direction {X : Type*} {f : ℕ → X → ℝ} {K : Set X}
    {i : ℕ → ℕ} {z : ℕ → ℝ} {E B D : ℝ} {p : ℕ → X}
    (hi : Tendsto i atTop atTop) (hz : Tendsto z atTop atTop)
    (compact_bound : ∀ᶠ n in atTop, ∀ x ∈ K, f n x ≤ B)
    (hit : ∀ᶠ n in atTop, p n ∈ K ∧ z n + E ≤ f (i n) (p n) + D) : False := by
  obtain ⟨n,⟨mem,le⟩,ub,gt⟩ := (hit.and ((hi.eventually compact_bound).and
    (hz.eventually (eventually_gt_atTop (B+D-E))))).exists
  linarith [ub _ mem]
theorem short_segment_contradiction {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → ℝ} {b : X → ℝ} {K S : Set X} {C : ℝ}
    (hb : Continuous b) (move : SliceMove f b S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (cf : ∀ n, ContinuousOn (f n) K)
    {i : ℕ → ℕ} {z : ℕ → ℝ} {E D : ℝ} {p : ℕ → X}
    (hi : Tendsto i atTop atTop) (hz : Tendsto z atTop atTop)
    (hit : ∀ᶠ n in atTop, p n ∈ K ∧ z n + E ≤ f (i n) (p n) + D) : False := by
  obtain ⟨B,ub⟩ := compact_all (slice_move_transfer hb move) sb hk hb.continuousOn cf
  exact no_interior_direction hi hz (Eventually.of_forall ub) hit
end BartnikCheck
