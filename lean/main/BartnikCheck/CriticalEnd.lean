import BartnikCheck.Barriers
import BartnikCheck.Cylinder

open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*} [TopologicalSpace Γ]

/-- X(r) records the initial deficit needed to turn at r. P(ξ,t) is the
perturbed squared velocity solved backwards in the centre coordinate.
Supplying the orbit estimates is only required for simple first turns,
after discarding a finite initial segment. -/
structure Shooting (Q : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (w : Graph Γ) (T A : ℝ) where
  X : ℝ → ℝ
  P : ℝ → ℝ → ℝ
  initial : 0 < A
  origin : X 0 = 0
  tangent : HasDerivAt X 0 0
  cont : ContinuousOn X (Icc 0 A)
  positive : ∀ r ∈ Ioc 0 A, 0 < X r
  diff : ∀ r ∈ Ioo 0 A, DifferentiableAt ℝ X r
  root : ∀ r ∈ Ioo 0 A, P (X r) r = 0 ∧
      ∃ J > (0:ℝ), deriv X r = J * deriv (P (X r)) r
  sign : ∀ t ∈ Ioc 0 A, ∀ ξ, 0 < ξ → ξ < X t → 0 < P ξ t
  construct : ∀ r ξ : ℕ → ℝ, Tendsto r atTop (𝓝 0) → Tendsto ξ atTop (𝓝 0) →
    (∀ n, r n ∈ Ioo 0 A ∧ 0 < ξ n ∧ P (ξ n) (r n) = 0 ∧
      0 < deriv (P (ξ n)) (r n) ∧ ∀ t ∈ Ioc (r n) A, 0 < P (ξ n) t) →
    ∃ N : ℕ, Nonempty (Outgoing Q Smooth w T (fun n => Real.sqrt (ξ (n+N)))) ∧
      Nonempty (Returning Q Smooth w T A (fun n => Real.sqrt (ξ (n+N))) (fun n => r (n+N)))

theorem realize_strips {Q : Graph Γ → Graph Γ} {Smooth : Graph Γ → ℝ → ℝ → Prop}
    {u v w : Graph Γ} {T A : ℝ} (test : Touch Q Smooth u v T)
    (s : Shooting Q Smooth w T A) :
    Nonempty (LowerData v w T) ∧ Nonempty (UpperData u w T) := by
  obtain ⟨r,ξ,hr,hξ,simple⟩ := simple_turns s.P s.initial s.origin s.tangent s.cont
    s.positive s.diff s.root s.sign
  obtain ⟨N,⟨l⟩,⟨h⟩⟩ := s.construct r ξ hr hξ simple
  have pos := fun n : ℕ => Real.sqrt_pos.mpr (simple (n+N)).2.1
  have lim : Tendsto (fun n => Real.sqrt (ξ (n+N))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hξ.comp (tendsto_add_atTop_nat N)).sqrt
  exact ⟨make_lower test l pos lim,make_upper test h pos lim
    (fun n => (simple (n+N)).1.1) s.initial⟩

variable [CompactSpace Γ] [PreconnectedSpace Γ]

/-- The precise assumptions retained from the elliptic and ODE arguments.
Only the base amplitude A=o.a(T) is used when constructing the two strips. -/
structure CriticalInputs (Q : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (u v w : Graph Γ) where
  orbit : Tracked w
  cu : Joint u
  cv : Joint v
  cw : Joint w
  order : ∀ᶠ z in atTop, ∀ x, 0 ≤ u x z ∧ u x z ≤ w x z ∧ w x z ≤ v x z ∧ u x z < v x z
  zero : UniformZero u
  mono : ∀ x, Antitone (u x)
  harnack : ∀ᶠ z in atTop, ∀ x, u x z = w x z → ∀ᶠ y in 𝓝 x, u y z = w y z
  test : ∀ᶠ T in atTop, Touch Q Smooth u v T
  shoot : ∀ᶠ T in atTop, Nonempty (Shooting Q Smooth w T (orbit.a T))

variable {Q : Graph Γ → Graph Γ} {Smooth : Graph Γ → ℝ → ℝ → Prop} {u v w : Graph Γ}

theorem slide_from_shooting (h : CriticalInputs Q Smooth u v w) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, ∀ x z, M ≤ z → u x (z-d) ≤ v x z := by
  have mid : Intermediate u v w := by
    refine ⟨h.cw,h.order.mono (fun _ hz x => (hz x).2),h.harnack,?_⟩
    filter_upwards [h.test,h.shoot] with T ht hs
    obtain ⟨s⟩ := hs
    exact realize_strips ht s
  exact critical_slide h.cu h.cv (h.order.mono (fun _ hz x => (hz x).1))
    h.zero h.mono mid h.orbit

/-- The N191 contradiction does not invert the limiting past graph at a jump. -/
theorem critical_exclusion (h : CriticalInputs Q Smooth u v w)
    {Z : ℝ} (dec : ∀ x, StrictAntiOn (v x) (Ici Z))
    (near : ∀ M : ℝ, ∀ δ > (0:ℝ), ∃ x z ε, M ≤ z ∧ 0 < ε ∧ ε < δ ∧
      v x z ≤ u x (z-ε)) : False := by
  obtain ⟨d,hd,M,slide⟩ := slide_from_shooting h
  obtain ⟨x,z,ε,hz,_,he,gap⟩ := near (max Z M) d hd.1
  have high : Z ≤ z := (le_max_left _ _).trans hz
  have inc : z < z+d-ε := by linarith
  have moved := slide x (z+d-ε) (((le_max_right _ _).trans hz).trans inc.le)
  rw [show z+d-ε-d = z-ε by ring] at moved
  exact (dec x high (high.trans inc.le) inc).not_ge (gap.trans moved)

end BartnikCheck
