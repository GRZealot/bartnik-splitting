import BartnikCheck.Iteration
open Filter Topology Set
namespace BartnikCheck

/-- Pointwise absorption on the positive set. -/
theorem absorb_mass {d g C m : ℝ} (mass : C+C^2+1/4 ≤ m) :
    (g^2+d^2)/4 ≤ g^2/2-C*d*g+(m-C)*d^2 := by
  nlinarith [sq_nonneg (g/2-C*d),mul_le_mul_of_nonneg_right mass (sq_nonneg d)]

/-- T(a,h,k) pairs the shifted operator at a with (h-k)₊.
M(a,h,k) pairs the mass term at a with that test. Only admissible
comparisons are used, so the end traces of u and v need not agree. -/
theorem finite_cylinder {X H : Type*} [PartialOrder X] [MetricSpace X]
    [OrderClosedTopology X] [MetricSpace H] [CompleteSpace H] [Nonempty H]
    (u v : X) (uv : u ≤ v) (embed : H → X) (step : X → H → H)
    (T M : X → X → X → ℝ) (adm : X → X → Prop)
    (c L η : ℝ) (hη : 0 < η) (small : η*L^2 < 2*c)
    (estimate : ∀ f x y, dist (step f x) (step f y) ^ 2 ≤
      (1-2*η*c+η^2*L^2)*dist x y ^ 2)
    (test : ∀ f y, step f y = y → ∀ h k, adm h k → T (embed y) h k = M f h k)
    (traces : ∀ x y, adm u (embed x) ∧ adm (embed x) v ∧ adm (embed x) (embed y))
    (coercive : ∀ h k, adm h k → ¬ h ≤ k → T k h k < T h h k)
    (mass : ∀ f g, f ≤ g → ∀ h k, adm h k → M f h k ≤ M g h k)
    (sub : ∀ k, adm u k → T u u k ≤ M u u k)
    (sup : ∀ h, adm h v → M v h v ≤ T v h v)
    (stable : ∀ f g x y, step f x = x → step g y = y →
      dist (embed x) (embed y) ≤ L * dist f g)
    (bounded : ∀ a : ℕ → X, Monotone a → (∀ n, a n ∈ Icc u v) →
      ∃ w, Tendsto a atTop (𝓝 w)) :
    ∃ y, embed y ∈ Icc u v ∧ step (embed y) y = y ∧
      ∀ h k, adm h k → T (embed y) h k = M (embed y) h k := by
  choose y hy using fun f => (riesz_step (step f) c L η hη small (estimate f)).exists
  let F := fun f => embed (y f)
  have eq : ∀ f h k, adm h k → T (F f) h k = M f h k := fun f => test f _ (hy f)
  have lo : u ≤ F u := by
    by_contra bad
    have tr := (traces (y u) (y u)).1
    exact (coercive _ _ tr bad).not_ge ((sub _ tr).trans_eq (eq u _ _ tr).symm)
  have hi : F v ≤ v := by
    by_contra bad
    have tr := (traces (y v) (y v)).2.1
    exact (coercive _ _ tr bad).not_ge ((eq v _ _ tr).trans_le (sup _ tr))
  have mono : Monotone F := by
    intro f g fg
    by_contra bad
    have tr := (traces (y f) (y g)).2.2
    exact (coercive _ _ tr bad).not_ge
      ((eq f _ _ tr).trans_le ((mass f g fg _ _ tr).trans_eq (eq g _ _ tr).symm))
  have cont : Continuous F := by
    let K : NNReal := ⟨max L 0,le_max_right _ _⟩
    have lip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun f g =>
      (stable f g _ _ (hy f) (hy g)).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) dist_nonneg)
    exact lip.continuous
  obtain ⟨w,hw,hf⟩ := ordered_iteration F uv lo hi mono cont bounded
  change embed (y w) = w at hf
  refine ⟨y w,hf.symm ▸ hw,?_,?_⟩
  · rw [hf]; exact hy w
  · intro h k tr
    exact (test w _ (hy w) h k tr).trans (congrArg (fun x => M x h k) hf.symm)

/-- N187 §3. An H² solution and a W²,⁴ solution are compared in the
weaker space. Only intertwinement on the embedded space is required. -/
theorem two_norm_transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] {K L : NNReal}
    {F : X → X} {G : Y → Y} (i : Y → X) (hf : ContractingWith K F)
    (hg : ContractingWith L G) (compatible : ∀ y, F (i y) = i (G y))
    {x : X} (hx : F x = x) : ∃ y, G y = y ∧ x = i y := by
  let y := hg.fixedPoint G
  have hy : G y = y := hg.fixedPoint_isFixedPt
  have h : F (i y) = i y := (compatible y).trans (congrArg i hy)
  refine ⟨y,hy,?_⟩
  have bound := hf.dist_inequality x (i y)
  rw [hx,h,dist_self,dist_self] at bound
  simpa using bound

end BartnikCheck
