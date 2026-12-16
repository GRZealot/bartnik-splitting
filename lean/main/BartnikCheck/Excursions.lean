import BartnikCheck.Lift
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
  {b : Bilateral X Z Γ} {Q : Graph Γ → Graph Γ} [TopologicalSpace Γ]
  {c : Chart b Q} {good : Graph Γ → ℝ → Prop} {p : Rates Γ}
  {V w : Graph Γ} {a v : ℝ → ℝ} {T γ : ℝ}

/-- Pointwise finite excursions at a single admissible simple root r.
The corrected functions, their signs and uniformity in sequences are not inputs. -/
structure Excursion (c : Chart b Q) (good : Graph Γ → ℝ → Prop)
    (p : Rates Γ) (V w : Graph Γ) (a v : ℝ → ℝ) (T γ r s : ℝ) where
  plus : FinitePath c good p V w 1 T s
  minus : FinitePath c good p V w (-1) T s
  terminal : ∀ x, liftGraph b plus.orbit x plus.R ≤ -γ*s
  small : ∀ x z, z ∈ Icc T plus.R → liftGraph b plus.orbit x z ≤ p.D*(a z+s)
  returned : (minus.orbit minus.R).1 = a T
  up : 0 ≤ (minus.orbit minus.R).2
  velocity : ∀ z ∈ Icc T minus.R,
    |(minus.orbit z).2 - v z| ≤ p.D*s^2*Real.exp (p.μ*(z-T))
  comparison : ∀ z ∈ Icc T minus.R, r ≤ (minus.orbit z).1 ∧ a z ≤ (minus.orbit z).1
  shape : ∀ x z, z ∈ Icc T minus.R → γ*(minus.orbit z).1 ≤ liftGraph b minus.orbit x z

/-- Constants are fixed at T. The pointwise construction uses only one
root at a time, with no choice of a common sequence cutoff. -/
structure Launch (c : Chart b Q) (good : Graph Γ → ℝ → Prop) (w : Graph Γ)
    (a v : ℝ → ℝ) (f : ScalarFlow b.F) (T : ℝ) where
  p : Rates Γ
  ce : Continuous p.e
  γ : ℝ
  cg : 0 < γ
  δ : ℝ
  dp : 0 < δ
  kernel : ∀ x z, T ≤ z → 0 ≤ b.U (a z,v z) x
  approx : ∀ x z, T ≤ z → |w x z - b.U (a z,v z) x| ≤ p.E*Real.exp (-p.κ*(z-T))
  relative : ∀ x z, T ≤ z → |w x z - b.U (a z,v z) x| ≤ γ*a z/4
  launch : ∀ r ∈ Ioo 0 (a T), ∀ ξ ∈ Ioo 0 δ, f.P (a T) ξ r = 0 →
    0 < deriv (f.P (a T) ξ) r → (∀ t ∈ Ioc r (a T), 0 < f.P (a T) ξ t) →
    Nonempty (Excursion c good p (liftGraph b (fun z => (a z,v z))) w a v T γ r (Real.sqrt ξ))

/-- The lower terminal separation is forced by the sign of the base
graph and the negative overshoot of the perturbed orbit. -/
theorem separated [Nonempty Γ] {r s : ℝ}
    (e : Excursion c good p V w a v T γ r s)
    (hγ : 0 < γ) (nn : ∀ x z, T ≤ z → 0 ≤ V x z) :
    s ≤ p.D/γ*s^2*Real.exp (p.μ*(e.plus.R-T)) := by
  let x := Classical.arbitrary Γ
  have d := (abs_le.mp (e.plus.difference x _ ⟨e.plus.hr,le_rfl⟩)).1
  have h : γ*s ≤ p.D*s^2*Real.exp (p.μ*(e.plus.R-T)) := by
    linarith [e.terminal x,nn x _ e.plus.hr]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hγ,mul_comm s]
  exact h

theorem escape_plus {R s : ℕ → ℝ} {D μ : ℝ}
    (hd : 0 < D) (hm : 0 < μ) (hs : ∀ n, 0 < s n) (lim : Tendsto s atTop (𝓝 0))
    (sep : ∀ n, s n ≤ D*(s n)^2*Real.exp (μ*(R n-T))) :
    Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have bound : Tendsto (fun n => D*s n*Real.exp (μ*(M-T))) atTop (𝓝 0) := by
    simpa using (lim.const_mul D).mul_const (Real.exp (μ*(M-T)))
  filter_upwards [bound.eventually (gt_mem_nhds zero_lt_one)] with n hn
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h.le T) hm.le))
    (mul_nonneg hd.le (sq_nonneg (s n)))
  have lt := mul_lt_mul_of_pos_left hn (hs n)
  linarith [(sep n).trans h1]

/-- A returning velocity cannot change sign on a bounded time interval.
Use a compact minimum of -v, with no lower bound imposed at infinity. -/
theorem escape_minus {R s : ℕ → ℝ} {D μ : ℝ}
    (hd : 0 < D) (hm : 0 < μ) (lim : Tendsto s atTop (𝓝 0))
    (cont : ContinuousOn v (Ici T)) (neg : ∀ t ≥ T, v t < 0)
    (hr : ∀ n, T ≤ R n)
    (sep : ∀ n, -v (R n) ≤ D*(s n)^2*Real.exp (μ*(R n-T))) :
    Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro M
  obtain ⟨l,hl,lower⟩ := (isCompact_Icc (a:=T) (b:=M)).exists_forall_le'
    (cont.neg.mono (Icc_subset_Ici_self)) (a:=0) (fun z hz => neg_pos.mpr (neg z hz.1))
  have bound : Tendsto (fun n => D*(s n)^2*Real.exp (μ*(M-T))) atTop (𝓝 0) := by
    simpa using ((lim.pow 2).const_mul D).mul_const (Real.exp (μ*(M-T)))
  filter_upwards [bound.eventually (gt_mem_nhds hl)] with n hn
  by_contra! h
  exact hn.not_ge ((lower _ ⟨hr n,h.le⟩).trans ((sep n).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right h.le T) hm.le))
      (mul_nonneg hd.le (sq_nonneg _)))))

/-- The tangent X'(0)=0 is enough to absorb the return penalty.
No uniform lower bound for the slope at a turning point is required. -/
theorem root_penalty {F : PhasePair → ℝ} (f : ScalarFlow F) (A : ℝ)
    {r ξ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (pos : ∀ n, 0 < r n)
    (root : ∀ n, f.P A (ξ n) (r n) = 0) {L : ℝ} (hl : 0 < L) (hg : 0 < γ) :
    ∀ᶠ n in atTop, L * ξ n ≤ γ*r n/4 := by
  have eq : ∀ n, ξ n = f.X A (r n) := by
    intro n
    have h := congrArg (f.Φ A (r n)) (root n)
    unfold ScalarFlow.P at h
    rw [f.compose,f.start] at h
    unfold ScalarFlow.X
    linarith
  have t : Tendsto (fun z => f.X A z / z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [smul_eq_mul,(f.shot_zero A).1,div_eq_mul_inv,mul_comm] using
      (f.shot_zero A).2.tendsto_slope_zero_right
  have toRight : Tendsto r atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall pos⟩
  have h := (t.comp toRight).eventually (gt_mem_nhds (show 0 < γ/(4*L) by positivity))
  filter_upwards [h] with n hn
  change f.X A (r n) / r n < γ / (4*L) at hn
  have bnd := (div_lt_div_iff₀ (pos n) (by positivity : 0 < 4*L)).mp hn
  rw [eq n]
  linarith

end BartnikCheck
