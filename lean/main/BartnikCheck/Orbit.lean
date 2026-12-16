import BartnikCheck.Velocity

open Filter Topology Set
namespace BartnikCheck

def Slow (a : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun z => Real.exp (c*z) * a z) atTop atTop

theorem slow_of_bounds {a : ℝ → ℝ}
    (h : ∀ c : ℝ, 0 < c → ∃ B > 0, ∀ᶠ z in atTop, B ≤ Real.exp (c*z) * a z) :
    Slow a := by
  intro c hc
  obtain ⟨B,hB,hb⟩ := h (c/2) (by linarith)
  have ht := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < c/2 by linarith))).atTop_mul_const hB
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [hb] with z hz
  change Real.exp (c/2*z)*B ≤ Real.exp (c*z)*a z
  rw [show c*z = c/2*z+c/2*z by ring, Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

theorem exp_dominated {a : ℝ → ℝ} (h : Slow a) {κ : ℝ} (hk : 0 < κ)
    (C : ℝ) : ∀ᶠ z in atTop, C * Real.exp (-κ*z) < a z := by
  filter_upwards [(h κ hk).eventually (eventually_gt_atTop C)] with z hz
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),mul_comm]
  exact hz

theorem centre_slow {a m : ℝ → ℝ} (hm : Slow m) {κ C : ℝ} (hk : 0 < κ)
    (track : ∀ᶠ z in atTop, |a z - m z| ≤ C * Real.exp (-κ*z)) :
    Slow a ∧ ∀ᶠ z in atTop, 0 < a z := by
  have hm2 : ∀ᶠ z in atTop, m z / 2 < a z := by
    filter_upwards [exp_dominated hm hk (2*C),track] with z hz he
    linarith [(abs_le.mp he).1]
  constructor
  · intro c hc
    apply tendsto_atTop_mono' atTop _ ((hm c hc).atTop_mul_const (show 0 < (1:ℝ)/2 by norm_num))
    filter_upwards [hm2] with z hz
    change Real.exp (c*z) * m z * (1/2) ≤ Real.exp (c*z) * a z
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · filter_upwards [hm2,exp_dominated hm hk 0] with z h h'
    linarith

/-- Reflect a fixed left point across each putative late turning point.
Uniqueness of the reversible ODE is needed only on the reflected segment. -/
theorem eventual_descent {a b : ℝ → ℝ} {T : ℝ}
    (da : ∀ z ≥ T, HasDerivAt a (b z) z) (cb : ContinuousOn b (Ici T))
    (ha : Tendsto a atTop (𝓝 0)) (pos : ∀ᶠ z in atTop, 0 < a z)
    (reflect : ∀ t ≥ T, b t = 0 → ∀ y ∈ Icc T t, a (2*t-y) = a y) :
    ∀ᶠ z in atTop, b z < 0 := by
  obtain ⟨S,hs⟩ := eventually_atTop.mp pos
  let Y := max T S
  have hy := hs Y (le_max_right _ _)
  obtain ⟨M,hm⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds hy))
  let L := max Y M
  have hT : T ≤ L := (le_max_left T S).trans (le_max_left Y M)
  have nz : ∀ t ≥ L, b t ≠ 0 := by
    intro t ht eq
    have h1 : Y ≤ t := (le_max_left _ _).trans ht
    have h2 : M ≤ t := (le_max_right _ _).trans ht
    exact (hm (2*t-Y) (by linarith)).ne
      (reflect t (hT.trans ht) eq Y ⟨le_max_left T S,h1⟩)
  have neg : ∃ x ≥ L, b x < 0 := by
    by_contra! nn
    have inc : MonotoneOn a (Ici L) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici L)
      · exact fun x hx => (da x (hT.trans hx)).continuousAt.continuousWithinAt
      · exact fun x hx => (da x (hT.trans (interior_subset hx))).differentiableAt.differentiableWithinAt
      · intro x hx
        have h : L ≤ x := interior_subset hx
        rw [(da x (hT.trans h)).deriv]
        exact nn x h
    exact (hs L ((le_max_right T S).trans (le_max_left Y M))).not_ge
      (ge_of_tendsto ha ((eventually_ge_atTop L).mono (fun _ h => inc self_mem_Ici h h)))
  obtain ⟨x,hx,bx⟩ := neg
  filter_upwards [eventually_ge_atTop L] with t ht
  by_contra! ge
  obtain ⟨z,hz,eq⟩ := (isPreconnected_Ici (a:=L)).intermediate_value
    (show x ∈ Ici L from hx) (show t ∈ Ici L from ht) (cb.mono (Ici_subset_Ici.mpr hT))
    (show (0:ℝ) ∈ Icc (b x) (b t) from ⟨bx.le,ge⟩)
  exact nz z hz eq

/-- A nonnegative C² extension of G across zero supplies, for each l>0,
a two-sided interval. The displaced point is shown to lie inside it. -/
structure FlatSpeed (G p q : ℝ → ℝ) : Prop where
  grad : ContinuousAt p 0
  zero : p 0 = 0
  small : ∀ l > (0:ℝ), ∃ r > (0:ℝ), ∀ t ∈ Icc (-r) r,
    0 ≤ G t ∧ HasDerivAt G (p t) t ∧ HasDerivAt p (q t) t ∧ q t ≤ l

theorem speed_slow {a b db G p q : ℝ → ℝ} (flat : FlatSpeed G p q)
    (ha : Tendsto a atTop (𝓝 0)) (neg : ∀ᶠ z in atTop, b z < 0)
    (orbit : ∀ᶠ z in atTop, HasDerivAt b (db z) z ∧ b z ^ 2 = G (a z) ∧
      2 * db z = p (a z)) : Slow (fun z => -b z) := by
  apply slow_of_bounds
  intro c hc
  let l := 2*c^2
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨r,hr,H⟩ := flat.small l hl
  have hp : Tendsto (fun z => p (a z)) atTop (𝓝 0) := by
    simpa [Function.comp_def,flat.zero] using flat.grad.tendsto.comp ha
  have move : Tendsto (fun z => a z - p (a z)/l) atTop (𝓝 0) := by
    simpa using ha.sub (hp.div_const l)
  have band : Icc (-r) r ∈ 𝓝 (0:ℝ) := Icc_mem_nhds (by linarith) hr
  have est : ∀ᶠ z in atTop, b z < 0 ∧ HasDerivAt b (db z) z ∧ db z ≤ c*(-b z) := by
    filter_upwards [neg,orbit,ha.eventually (eventually_mem_set.mpr band),
      move.eventually (eventually_mem_set.mpr band)] with z hn ho hz hs
    have h := velocity_sq_bound (G:=G) (p:=p) (q:=q) (convex_Icc (-r) r)
      hl hz hs (fun t ht => (H t ht).1) (fun t ht => (H t ht).2.1)
      (fun t ht => (H t ht).2.2.1) (fun t ht => (H t ht).2.2.2)
    rw [← ho.2.1,← ho.2.2] at h
    refine ⟨hn,ho.1,le_of_sq_le_sq ?_ (mul_nonneg hc.le (neg_nonneg.mpr hn.le))⟩
    unfold l at h
    linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp est
  let g := fun z => Real.exp (c*z) * (-b z)
  have dg : ∀ z ≥ T, HasDerivAt g (Real.exp (c*z)*(c*(-b z)-db z)) z := by
    intro z hz
    have d : HasDerivAt (fun y : ℝ => c*y) c z := by
      simpa using (hasDerivAt_id' z).const_mul c
    convert d.exp.mul (hT z hz).2.1.neg using 1
    simp only [Pi.neg_apply]
    ring
  have inc : MonotoneOn g (Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T)
    · exact fun x hx => (dg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have h : T ≤ x := interior_subset hx
      rw [(dg x h).deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hT x h).2.2)
  exact ⟨g T,mul_pos (Real.exp_pos _) (neg_pos.mpr (hT T le_rfl).1),
    (eventually_ge_atTop T).mono (fun _ h => inc self_mem_Ici h h)⟩
end BartnikCheck
