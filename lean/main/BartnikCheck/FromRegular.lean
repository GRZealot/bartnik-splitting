import BartnikCheck.Regular
open Filter Topology Set
namespace BartnikCheck
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X W Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
  [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X] [CompleteSpace Y]
  [TopologicalSpace Γ] {b : Bilateral X W Γ} {s : OneSide b Y B}
  {u v w : Graph Γ} {Z : ℝ}

/-- Both single-root paths and the old raw argument are constructed internally. -/
theorem reduce_from_regular [Nonempty Γ] {Q : Graph Γ → Graph Γ}
    {S : Sections Γ E} {D : CylinderLaw S V Q} (c : Chart b Q) {flow : ScalarFlow b.F}
    (cw : Joint w) (data : RegularData s w flow D) (start : Z ≤ data.bg.T) :
    (∀ x z, Z ≤ z → 0 < w x z ∧ u x z ≤ w x z ∧ w x z ≤ v x z) →
    ∃ o : Tracked w, ∀ᶠ T in atTop,
      Nonempty (Shooting Q (StripSmooth (S.good D.r)) w T (o.a T)) := by
  obtain ⟨L,ht⟩ := data.local_data c
  exact reduce_from_local cw L (ht.symm ▸ start : Z ≤ L.tail.T)

/-- Reuse the unchanged N194 theorem. Nonemptiness of Γ follows from near. -/
theorem exclusion_from_regular [CompactSpace Γ] [PreconnectedSpace Γ]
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
    {Q : Graph Γ → Graph Γ} {S : Sections Γ E} {D : CylinderLaw S V Q}
    (tests : LocalTests Q (S.good D.r) u v Z)
    (c : Chart b Q) {flow : ScalarFlow b.F}
    (data : RegularData s w flow D) (start : Z ≤ data.bg.T) : False := by
  obtain ⟨x,_⟩ := near 0 1 zero_lt_one
  letI : Nonempty Γ := ⟨x⟩
  exact exclude_critical_tail cu cv cw zero mono ordered dec near f R grow onStrip lim h0 hu
    tests (reduce_from_regular c cw data start)

end BartnikCheck
