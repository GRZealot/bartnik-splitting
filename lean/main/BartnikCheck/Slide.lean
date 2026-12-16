import BartnikCheck.Envelope
import Mathlib.Topology.Order.Monotone

namespace BartnikCheck

variable {X Γ : Type*} [TopologicalSpace X]

/-- N191: the past radius uses a closed superlevel set, even for a discontinuous limit. -/
def radii (f : ℕ → X → ℝ) (Y : ℝ → X) (R a : ℝ) : Set ℝ :=
  {r | r = 0 ∨ (r ∈ Set.Ioc 0 R ∧ Hyp f (Y r) a)}

theorem radii_closed {f : ℕ → X → ℝ} {Y : ℝ → X} {R a : ℝ}
    (cont : ContinuousOn Y (Set.Ioc 0 R)) : IsClosed (radii f Y R a) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro r hr
  change ¬ (r = 0 ∨ (r ∈ Set.Ioc 0 R ∧ Hyp f (Y r) a)) at hr
  rcases lt_trichotomy r 0 with hneg | heq | hp
  · refine ⟨Set.Iio 0, ?_, isOpen_Iio, hneg⟩
    intro s hs h
    change s < 0 at hs
    rcases h with h0 | ⟨hI, _⟩
    · exact hs.ne h0
    · exact (not_lt_of_ge hs.le) hI.1
  · exact (hr (Or.inl heq)).elim
  by_cases hR : r ≤ R
  · have hn : Y r ∈ {x | Hyp f x a}ᶜ := fun h => hr (.inr ⟨⟨hp,hR⟩,h⟩)
    obtain ⟨U, ho, hu⟩ := continuousOn_iff'.mp cont _ (hyp_closed f a).isOpen_compl
    have hrU : r ∈ U ∩ Set.Ioc 0 R := by
      have aux : r ∈ Y ⁻¹' {x | Hyp f x a}ᶜ ∩ Set.Ioc 0 R := ⟨hn, hp,hR⟩
      rwa [hu] at aux
    refine ⟨U ∩ Set.Ioi 0, ?_, ho.inter isOpen_Ioi, hrU.1, hp⟩
    intro s hs h
    rcases h with h0 | ⟨hI,hyp⟩
    · exact (ne_of_gt hs.2) h0
    · have aux : s ∈ U ∩ Set.Ioc 0 R := ⟨hs.1,hI⟩
      rw [← hu] at aux
      exact aux.1 hyp
  · refine ⟨Set.Ioi 0 ∩ Set.Ioi R, ?_, isOpen_Ioi.inter isOpen_Ioi, hp, lt_of_not_ge hR⟩
    intro s hs h
    rcases h with h0 | ⟨hI,_⟩
    · exact (ne_of_gt hs.1) h0
    · exact (not_lt_of_ge hI.2) hs.2

theorem radii_bdd (f : ℕ → X → ℝ) (Y : ℝ → X) (R a : ℝ) :
    BddAbove (radii f Y R a) := by
  refine ⟨max 0 R, ?_⟩
  intro r hr
  rcases hr with h0 | ⟨hI, _⟩
  · exact h0 ▸ le_max_left _ _
  · exact le_trans hI.2 (le_max_right _ _)

/-- Strict ordering does not use attainment of equality at the past endpoint. -/
theorem strict_radii {f : ℕ → X → ℝ} {Y : ℝ → X} {b : X → ℝ} {E R z v : ℝ}
    (cont : ContinuousOn Y (Set.Ioc 0 R))
    (mono : StrictAntiOn (b ∘ Y) (Set.Ioc 0 R))
    (none : ∀ x, ¬ Hyp f x (E + b x))
    (hv : v ∈ Set.Ioc 0 R) (height : b (Y v) = z) :
    sSup (radii f Y R (E+z)) < v := by
  have h := (radii_closed (f := f) (a := E+z) cont).csSup_mem
    ⟨0, Or.inl rfl⟩ (radii_bdd _ _ _ _)
  rcases h with hu | ⟨hu, ha⟩
  · rw [hu]; exact hv.1
  · by_contra! hle
    have he := mono.antitoneOn hv hu hle
    simp only [Function.comp_apply, height] at he
    exact none _ (hyp_lower ha (add_le_add_right he E))

/-- Abstract axial endpoint, with E fixed. -/
noncomputable def past (f : ℕ → X → ℝ) (Y : Γ → ℝ → X) (E R : ℝ) (x : Γ) (z : ℝ) :=
  sSup (radii f (Y x) R (E+z))

/-- Uniform sliding is incompatible with arbitrarily high near-contacts.
The PDE which yields this slide is a premise, not a theorem of this file. -/
theorem slide_excludes {f : ℕ → X → ℝ} {Y : Γ → ℝ → X} {E R Z : ℝ}
    {v : Γ → ℝ → ℝ}
    (dec : ∀ x, StrictAntiOn (v x) (Set.Ici Z))
    (near : ∀ T : ℝ, ∀ δ : ℝ, 0 < δ → ∃ x z ε, T ≤ z ∧ 0 < ε ∧ ε < δ ∧
      v x z ∈ Set.Ioc 0 R ∧ Hyp f (Y x (v x z)) (E + (z-ε)))
    (slide : ∃ d > 0, ∃ T : ℝ, ∀ x z, T ≤ z → past f Y E R x (z-d) ≤ v x z) :
    False := by
  obtain ⟨d, hd, T, hs⟩ := slide
  obtain ⟨x,z,ε,hz,_,he,hv,ha⟩ := near (max Z T) d hd
  have hZ := le_trans (le_max_left _ _) hz
  have hT := le_trans (le_max_right _ _) hz
  have hlt : z < z+d-ε := by linarith
  have h1 : v x z ≤ past f Y E R x (z-ε) :=
    le_csSup (radii_bdd _ _ _ _) (Or.inr ⟨hv,ha⟩)
  have h2 := hs x (z+d-ε) (le_trans hT hlt.le)
  rw [show z+d-ε-d = z-ε by linarith] at h2
  exact (not_lt_of_ge (le_trans h1 h2)) (dec x hZ (le_trans hZ hlt.le) hlt)

end BartnikCheck
