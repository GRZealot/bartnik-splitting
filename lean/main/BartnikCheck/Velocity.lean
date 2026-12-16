import BartnikCheck.Decay
import Mathlib.Tactic.FieldSimp

namespace BartnikCheck

/-- N188 §4. Local Glaeser estimate for a nonnegative C² function on an interval.
Only an upper bound on G'' is needed. The displaced evaluation point must
remain in the interval, which is an explicit hypothesis. -/
theorem velocity_sq_bound {I : Set ℝ} (conv : Convex ℝ I)
    {G p q : ℝ → ℝ} {l x : ℝ} (hl : 0 < l) (hx : x ∈ I)
    (step : x - p x / l ∈ I)
    (nonneg : ∀ t ∈ I, 0 ≤ G t)
    (dG : ∀ t ∈ I, HasDerivAt G (p t) t)
    (dp : ∀ t ∈ I, HasDerivAt p (q t) t)
    (bound : ∀ t ∈ I, q t ≤ l) :
    (p x)^2 ≤ 2 * l * G x := by
  let h := fun t => p t - p x - l * (t-x)
  let g := fun t => G t - G x - p x * (t-x) - (l/2)*((t-x)*(t-x))
  have dh : ∀ t ∈ I, HasDerivAt h (q t - l) t := by
    intro t ht
    have d : HasDerivAt (fun s : ℝ => l*(s-x)) l t := by
      simpa using ((hasDerivAt_id' t).sub_const x).const_mul l
    exact ((dp t ht).sub_const (p x)).sub d
  have dg : ∀ t ∈ I, HasDerivAt g (h t) t := by
    intro t ht
    have d := (hasDerivAt_id' t).sub_const x
    have D := (((dG t ht).sub_const (G x)).sub (d.const_mul (p x))).sub
      ((d.mul d).const_mul (l/2))
    convert D using 1
    simp only [h]
    ring
  have ha : AntitoneOn h I := by
    apply antitoneOn_of_deriv_nonpos conv
    · exact fun t ht => (dh t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dh t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(dh t (interior_subset ht)).deriv]
      exact sub_nonpos.mpr (bound t (interior_subset ht))
  have z : h x = 0 := by simp [h]
  have z' : g x = 0 := by simp [g]
  have upper : ∀ y ∈ I, g y ≤ 0 := by
    intro y hy
    rw [← z']
    rcases le_total y x with le | le
    · have inc : MonotoneOn g (I ∩ Set.Iic x) := by
        apply monotoneOn_of_deriv_nonneg (conv.inter (convex_Iic x))
        · exact fun t ht => (dg t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (dg t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have hI := interior_subset ht
          rw [(dg t hI.1).deriv, ← z]
          exact ha hI.1 hx hI.2
      exact inc ⟨hy,le⟩ ⟨hx,Set.self_mem_Iic⟩ le
    · have dec : AntitoneOn g (I ∩ Set.Ici x) := by
        apply antitoneOn_of_deriv_nonpos (conv.inter (convex_Ici x))
        · exact fun t ht => (dg t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (dg t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have hI := interior_subset ht
          rw [(dg t hI.1).deriv, ← z]
          exact ha hx hI.1 hI.2
      exact dec ⟨hx,Set.self_mem_Ici⟩ ⟨hy,le⟩ le
  have hu := upper _ step
  have he : 2*l*g (x-p x/l) = 2*l*G (x-p x/l) - 2*l*G x + (p x)^2 := by
    unfold g
    field_simp
    ring
  have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*l by linarith) hu
  have h2 := mul_nonneg (show 0 ≤ 2*l by linarith) (nonneg _ step)
  linarith

end BartnikCheck
