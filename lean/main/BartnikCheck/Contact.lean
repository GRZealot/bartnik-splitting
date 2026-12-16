import BartnikCheck.Inverse
namespace BartnikCheck

variable {X Γ : Type*} [TopologicalSpace X]

/-- N190 §4, an equality of distances, not the geodesic limit theorem.
The gap at y is realized, and the past segment provides a lower support at x. -/
theorem interior_contact {f : ℕ → X → ℝ} {b : X → ℝ} {E : ℝ} {x y z : X}
    {d : X → X → ℝ} {t : ℝ}
    (upper : ∀ w a, Hyp f w a → a ≤ E + b w)
    (support : Hyp f x (E + b y - d x y))
    (steepXY : d x y ≤ b y - b x)
    (steepXZ : d x z ≤ b z - b x)
    (calibrated : b z = b y + t)
    (reverseTriangle : d x y + t ≤ d x z) :
    b y - b x = d x y ∧ d x z = d x y + t := by
  have bound := upper x _ support
  constructor <;> linarith

/-- Produce the local strict-gain assumption directly from the distance increment.
The condition is only imposed where the initial distance is positive. -/
theorem gain_of_increment {D : ℕ → X → ℝ} {c : ℕ → ℝ} {Y : ℝ → X} {R a : ℝ}
    (div : ∀ k : ℝ, ∃ N, ∀ i ≥ N, k < c i)
    (inc : ∀ r ∈ Set.Ioc 0 R, ∀ s : ℝ, 0 < s → s < r →
        ∃ ε > (0 : ℝ), ∃ U : Set X, IsOpen U ∧ Y r ∈ U ∧
          ∀ i, ∀ y ∈ U, 0 < D i y → D i y + ε ≤ D i (Y s)) :
    Gain (fun i y => D i y - c i) Y R a := by
  intro r hr s hs h
  obtain ⟨ε,he,U,ho,hu,hi⟩ := inc r hr s hs h
  obtain ⟨N,hN⟩ := div (ε-a)
  refine ⟨a-ε, by linarith, U, ho, hu, N, ?_⟩
  intro i hn y hy hval
  have hd : 0 < D i y := by linarith [hN i hn]
  linarith [hi i y hy hd]

/-- Interior versus escape. K can depend on the height bound T.
Only the escape-to-tube step and the uniform slide are geometric/PDE inputs.
The slide is only required for a strictly ordered pair of graphs. -/
theorem force_contact {f : ℕ → X → ℝ} {b : X → ℝ} {S K : Set X} {B C E R Z : ℝ}
    {Y : Γ → ℝ → X} {v : Γ → ℝ → ℝ}
    (hb : Continuous b)
    (tr : Transfer (fun i x => f i x - b x) S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (norm : ∀ i, ∃ y ∈ K, B ≤ f i y - b y)
    (defE : E = sSup (levels (fun i x => f i x - b x) S))
    (axes : ∀ x, ContinuousOn (Y x) (Set.Ioc 0 R))
    (time : ∀ x, StrictAntiOn (b ∘ Y x) (Set.Ioc 0 R))
    (inv : ∀ x z, Z ≤ z → v x z ∈ Set.Ioc 0 R ∧ b (Y x (v x z)) = z)
    (transport : ∀ T : ℝ, ∃ L : Set X, IsCompact L ∧
      ∀ y ∈ S, y ∉ L → ∀ a, Hyp f y (a + b y) →
        ∃ x z, T ≤ z ∧ Hyp f (Y x (v x z)) (a + z))
    (slide : (∀ x z, Z ≤ z → past f Y E R x z < v x z) →
      ∃ d > 0, ∃ T : ℝ, ∀ x z, T ≤ z → past f Y E R x (z-d) ≤ v x z) :
    (∀ w a, Hyp f w a → a ≤ E + b w) ∧ ∃ y, Hyp f y (E + b y) := by
  obtain ⟨_, _, _, ub, approxE⟩ := finite_excess tr sb hk norm
  rw [← defE] at ub approxE
  constructor
  · intro w a h
    have h0 : Hyp (fun i x => f i x - b x) w (a - b w) := by
      apply (hyp_sub_iff hb w _).2
      rw [sub_add_cancel]
      exact h
    linarith [ub w _ h0]
  by_contra! noHit
  have none : ∀ x, ¬ Hyp (fun i y => f i y - b y) x E :=
    fun x h => noHit x ((hyp_sub_iff hb x E).1 h)
  have dec : ∀ x, StrictAntiOn (v x) (Set.Ici Z) := by
    intro x z hz w hw hzw
    obtain ⟨hzI,hzv⟩ := inv x z hz
    obtain ⟨hwI,hwv⟩ := inv x w hw
    by_contra! h
    have hn := (time x).antitoneOn hzI hwI h
    simp only [Function.comp_apply, hzv, hwv] at hn
    exact hzw.not_ge hn
  have ordered : ∀ x z, Z ≤ z → past f Y E R x z < v x z := by
    intro x z hz
    obtain ⟨hI, hh⟩ := inv x z hz
    exact strict_radii (axes x) (time x) noHit hI hh
  apply slide_excludes dec _ (slide ordered)
  intro T δ hd
  obtain ⟨L, hL, move⟩ := transport (max Z T)
  obtain ⟨l, hl, gap⟩ := escape_compact none hL
  obtain ⟨a, ha, haE⟩ := exists_between (max_lt hl (show E-δ < E by linarith))
  obtain ⟨y, hy, hval⟩ := approxE a haE
  have outside : y ∉ L := fun inside =>
    gap y inside (hyp_lower hval ((le_max_left _ _).trans ha.le))
  obtain ⟨x,z,hz,point⟩ := move y hy outside a ((hyp_sub_iff hb y a).1 hval)
  have small := lt_of_le_of_lt (le_max_right _ _) ha
  refine ⟨x,z,E-a,(le_max_right _ _).trans hz,by linarith,by linarith,
    (inv x z ((le_max_left _ _).trans hz)).1, ?_⟩
  rw [show E + (z - (E-a)) = a + z by ring]
  exact point

end BartnikCheck
