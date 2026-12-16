import BartnikCheck.Reduction
open Filter Topology Set
namespace BartnikCheck
variable {X W Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
  [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X] [CompleteSpace Y]
  [TopologicalSpace Γ] {b : Bilateral X W Γ} {s : OneSide b Y B}
  {u v w : Graph Γ} {Z : ℝ}

/-- The original reduce implication, with explicit analytic hypotheses.
No assumption about existence of Tracked or Shooting is needed. -/
theorem reduce_proved [Nonempty Γ] {Q : Graph Γ → Graph Γ}
    {good : Graph Γ → ℝ → Prop} {c : Chart b Q} {flow : ScalarFlow b.F}
    (cw : Joint w) (data : AnalyticData s w flow c good) (start : Z ≤ data.tail.T) :
    (∀ x z, Z ≤ z → 0 < w x z ∧ u x z ≤ w x z ∧ w x z ≤ v x z) →
    ∃ o : Tracked w, ∀ᶠ T in atTop,
      Nonempty (Shooting Q (StripSmooth good) w T (o.a T)) := by
  intro bounds
  exact reduce_from_estimates cw data (fun t ht x => (bounds x t (start.trans ht)).1)

/-- Reuse the unchanged N194 theorem. Nonemptiness of Γ follows from near. -/
theorem exclusion_from_data [CompactSpace Γ] [PreconnectedSpace Γ]
    (cu : Joint u) (cv : Joint v) (cw : Joint w)
    (zero : UniformZero u) (mono : ∀ x, Antitone (u x))
    (ordered : ∀ x z, Z ≤ z → 0 ≤ u x z ∧ u x z < v x z)
    (dec : ∀ x, StrictAntiOn (v x) (Ici Z))
    (near : ∀ M : ℝ, ∀ δ > (0:ℝ), ∃ x z ε, M ≤ z ∧ 0 < ε ∧ ε < δ ∧
      v x z ≤ u x (z-ε))
    (f : ℕ → Graph Γ) (R : ℕ → ℝ) (grow : Tendsto R atTop atTop)
    (onStrip : ∀ n x z, z ∈ Icc Z (R n) → u x z ≤ f n x z ∧ f n x z ≤ v x z)
    (lim : ∀ x z, Z ≤ z → Tendsto (fun n => f n x z) atTop (𝓝 (w x z)))
    (h0 : ∀ p : Γ × Ici Z, w p.1 p.2.val = 0 →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, w q.1 q.2.val = 0)
    (hu : ∀ p : Γ × Ici Z, u p.1 p.2.val = w p.1 p.2.val →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, u q.1 q.2.val = w q.1 q.2.val)
    {Q : Graph Γ → Graph Γ} {good : Graph Γ → ℝ → Prop}
    (tests : LocalTests Q good u v Z)
    {c : Chart b Q} {flow : ScalarFlow b.F}
    (data : AnalyticData s w flow c good) (start : Z ≤ data.tail.T) : False := by
  obtain ⟨x,_⟩ := near 0 1 zero_lt_one
  letI : Nonempty Γ := ⟨x⟩
  exact exclude_critical_tail cu cv cw zero mono ordered dec near f R grow onStrip lim h0 hu
    tests (reduce_proved cw data start)

end BartnikCheck
