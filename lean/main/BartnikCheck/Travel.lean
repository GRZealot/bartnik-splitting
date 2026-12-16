import BartnikCheck.Spectrum
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- N171 §3. Integrated positive-part chain rule for a BV subsolution
with nonpositive singular derivative, tested against affine functions. -/
structure Travel (L ε T : ℝ) (v : ℝ → ℝ) : Prop where
  length : 0 ≤ T
  localBound : BddAbove (v '' Icc 0 T)
  chain : ∀ a k m : ℝ, 0 ≤ m →
    (∀ s ∈ Icc 0 T, a+k*s < v s → L*|v s| + ε - k ≤ m) →
    ∀ t ∈ Icc 0 T, max (v t-(a+k*t)) 0 ≤ max (v 0-a) 0 + m*t

namespace Travel
variable {L ε T : ℝ} {v : ℝ → ℝ} (P : Travel L ε T v)
include P
theorem affine {a k : ℝ} (hL : 0 ≤ L) (short : L*T ≤ 1/4) (init : v 0 ≤ a)
    (slope : ∀ t ∈ Icc 0 T, L*|a+k*t| + ε ≤ k) :
    ∀ t ∈ Icc 0 T, v t ≤ a+k*t := by
  let w := fun t => max (v t-(a+k*t)) 0
  let M := sSup (w '' Icc 0 T)
  have ub : BddAbove (w '' Icc 0 T) := by
    obtain ⟨B,hB⟩ := P.localBound
    refine ⟨max (B-a+|k| *T) 0, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have b : v t ≤ B := hB ⟨_,ht,rfl⟩
    exact max_le_max (by linarith [mul_le_mul_of_nonneg_right (neg_le_abs k) ht.1,
      mul_le_mul_of_nonneg_left ht.2 (abs_nonneg k)]) le_rfl
  have bound : ∀ t ∈ Icc 0 T, w t ≤ M := fun t ht => le_csSup ub ⟨t,ht,rfl⟩
  have hi : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,P.length⟩
  have hm : 0 ≤ M := (le_max_right _ _).trans (bound 0 hi)
  have estimate := P.chain a k (L*M) (mul_nonneg hL hm) (by
    intro s hs pos
    have g : v s-(a+k*s) ≤ M := (le_max_left _ _).trans (bound s hs)
    have e : |v s| ≤ |a+k*s| + M := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (a+k*s),neg_le_abs (a+k*s)]
    linarith [mul_le_mul_of_nonneg_left e hL,slope s hs])
  have sm : M ≤ M/4 := by
    apply csSup_le (s:=w '' Icc 0 T) ⟨w 0,0,hi,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    have e := estimate t ht
    rw [max_eq_right (sub_nonpos.mpr init)] at e
    unfold w
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 hL) hm,
      mul_le_mul_of_nonneg_left short hm]
  intro t ht
  have k1 : v t - (a+k*t) ≤ M := (le_max_left _ _).trans (bound t ht)
  linarith

/-- One comparison for both orientations. Positive tolerance b is independent
of the individual travelling length, once L*T and ε*T are small. -/
theorem envelope {b a : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε) (hb : 0 < b)
    (short : L*T ≤ 1/4) (small : ε*T ≤ b/4) (init : v 0 ≤ a)
    (lo : -b ≤ a) (hi : a ≤ b/2) : ∀ t ∈ Icc 0 T, v t ≤ a+b/2 := by
  let k := L*b+ε
  have hk : 0 ≤ k := by unfold k;positivity
  have inc (t : ℝ) (ht : t ∈ Icc 0 T) : k*t ≤ b/2 := by
    apply (mul_le_mul_of_nonneg_left ht.2 hk).trans
    unfold k
    linarith [mul_le_mul_of_nonneg_right short hb.le]
  have slope : ∀ t ∈ Icc 0 T, L*|a+k*t| + ε ≤ k := by
    intro t ht
    have h : |a+k*t| ≤ b := abs_le.mpr ⟨by linarith [mul_nonneg hk ht.1],
      by linarith [inc t ht]⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_left h hL) _
  intro t ht
  linarith [P.affine hL short init slope t ht,inc t ht]

theorem backward {b : ℝ} (hL : 0 ≤ L) (he : 0 ≤ ε) (hb : 0 < b)
    (short : L*T ≤ 1/4) (small : ε*T ≤ b/4) (init : v 0 ≤ -b)
    (endpt : 0 ≤ v T) : False := by
  linarith [P.envelope hL he hb short small init le_rfl (by linarith) T ⟨P.length,le_rfl⟩]
end Travel

/-- The initial singular endpoint is not assumed to have a finite slope.
Every proper subinterval may be used. -/
theorem cannot_approach_zero {g : ℝ → ℝ} {L b : ℝ}
    (hL : 0 ≤ L) (hb : 0 < b) (cg : ContinuousAt g 0) (g0 : g 0 = 0)
    (runs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ ε T : ℝ, ∃ v : ℝ → ℝ,
      Travel L ε T v ∧ 0 ≤ ε ∧ L*T ≤ 1/4 ∧ ε*T ≤ b/4 ∧ v 0 ≤ -b ∧ -g r ≤ v T) :
    False := by
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), g r < b/2 :=
    (cg.eventually (gt_mem_nhds (by rw [g0];exact half_pos hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,⟨ε,T,v,P,he,short,small,init,last⟩,lt⟩ := (runs.and ev).exists
  linarith [P.envelope hL he hb short small init le_rfl (by linarith) T ⟨P.length,le_rfl⟩]

/-- The forward case with a positive lower bound on the inverse squared slope
at the target leaf, uniform over the approximating family. -/
theorem positive_leaf {g L m : ℝ} (hL : 0 ≤ L) (hm : 0 < m)
    (runs : ∀ b > (0:ℝ), ∃ ε T : ℝ, ∃ v : ℝ → ℝ,
      Travel L ε T v ∧ 0 ≤ ε ∧ L*T ≤ 1/4 ∧ ε*T ≤ b/4 ∧ v 0 ≤ b/2 ∧ m-g ≤ v T) :
    0 < g := by
  obtain ⟨ε,T,v,P,he,short,small,init,last⟩ := runs (m/2) (half_pos hm)
  linarith [P.envelope hL he (half_pos hm) short small init (by linarith) le_rfl T
    ⟨P.length,le_rfl⟩]
end BartnikCheck
