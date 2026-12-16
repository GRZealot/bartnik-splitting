import BartnikCheck.Synthesis
import BartnikCheck.Turning

open Filter Topology Set
namespace BartnikCheck

/-- The terminal jet separation at Δ=R₊-T implies that the exponentially
small correction at R₊ is at most quadratic in s=√ξ. -/
theorem end_decay {μ κ Δ D s : ℝ} (hs : 0 < s) (hΔ : 0 ≤ Δ)
    (rate : 2*μ ≤ κ) (sep : s ≤ D*s^2*Real.exp (μ*Δ)) :
    Real.exp (-κ*Δ) ≤ (D*s)^2 := by
  have h : 1 ≤ D*s*Real.exp (μ*Δ) := by
    apply le_of_mul_le_mul_left _ hs
    linarith
  have g : Real.exp (-(μ*Δ)) ≤ D*s := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    exact h
  have e : -κ*Δ ≤ -(μ*Δ) + -(μ*Δ) := by linarith [mul_le_mul_of_nonneg_right rate hΔ]
  apply (Real.exp_le_exp.mpr e).trans
  rw [Real.exp_add,← sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le g 2

theorem negative_end {s μ κ Δ D E B c l : ℝ} (hs : 0 < s) (hΔ : 0 ≤ Δ)
    (rate : 2*μ ≤ κ) (sep : s ≤ D*s^2*Real.exp (μ*Δ))
    (hE : 0 ≤ E) (small : (E*D^2+B)*s < c)
    (endval : l ≤ -c*s + E*Real.exp (-κ*Δ) + B*s^2) :
    l < 0 := by
  have h := mul_le_mul_of_nonneg_left (end_decay hs hΔ rate sep) hE
  linarith [mul_lt_mul_of_pos_right small hs]

theorem positive_return {a y r c ψ corr V h : ℝ}
    (order : a ≤ y) (root : r ≤ y) (hc : 0 < c)
    (lower : c*y ≤ V) (track : |ψ| ≤ c*a/4) (penalty : corr ≤ c*r/4)
    (val : h = V + ψ - corr) : c*y/2 ≤ h := by
  linarith [(abs_le.mp track).1,mul_le_mul_of_nonneg_left order hc.le,
    mul_le_mul_of_nonneg_left root hc.le]

variable {Γ : Type*}

/-- A mixed second difference, evaluated where the three other corners
solve the PDE exactly. z is measured from the bottom. -/
theorem mixed_error {z κ μ C D E ξ raw a b c jet psi : ℝ}
    (hC : 0 ≤ C) (hjet : 0 ≤ jet) (hpsi : 0 ≤ psi)
    (zeros : a = 0 ∧ b = 0 ∧ c = 0)
    (mixed : |raw - a - b + c| ≤ C * jet * psi)
    (diff : jet ≤ D*ξ*Real.exp (μ*z)) (decay : psi ≤ E*Real.exp (-κ*z)) :
    |raw| ≤ (C*D*E)*ξ*Real.exp (-(κ-μ)*z) := by
  rcases zeros with ⟨rfl,rfl,rfl⟩
  simp only [sub_zero,add_zero] at mixed
  apply mixed.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left diff hC) decay hpsi
    (mul_nonneg hC (hjet.trans diff))).trans
  rw [show -(κ-μ)*z = μ*z + -κ*z by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem bands_of_growth {w : Γ → ℝ → ℝ} {f : ℕ → Γ → ℝ → ℝ}
    {R s : ℕ → ℝ} {C μ T : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (grow : Tendsto R atTop atTop) (small : Tendsto s atTop (𝓝 0))
    (dist : ∀ n x z, z ∈ Icc T (R n) →
      |f n x z - w x z| ≤ C*(s n)^2*Real.exp (μ*(z-T))) :
    OnBands f w T := by
  intro M e he
  have lim : Tendsto (fun n => C*(s n)^2*Real.exp (μ*(M-T))) atTop (𝓝 0) := by
    simpa using ((small.pow 2).const_mul C).mul_const (Real.exp (μ*(M-T)))
  filter_upwards [tendsto_atTop.1 grow M,lim.eventually (gt_mem_nhds he)] with n hr hn
  intro x z hz
  apply (dist n x z ⟨hz.1,hz.2.trans hr⟩).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 T) hμ))
    (mul_nonneg hC (sq_nonneg _))) hn

/-- A scalar majorant tending to zero plus an n-dependent error tending to
zero suffices even on the variable interval [M,R n]. -/
theorem uniform_tail {l : ℕ → Γ → ℝ → ℝ} {R s : ℕ → ℝ} {A : ℝ → ℝ} {T : ℝ}
    (ha : Tendsto A atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (bound : ∀ n x z, z ∈ Icc T (R n) → l n x z ≤ A z + s n) :
    ∀ e > (0:ℝ), ∃ M, ∀ᶠ n in atTop, ∀ x t, t ∈ Icc M (R n) → l n x t < e := by
  intro e he
  have h : (0:ℝ) < e/2 := by linarith
  obtain ⟨L,hL⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds h))
  refine ⟨max T L,?_⟩
  filter_upwards [hs.eventually (gt_mem_nhds h)] with n hn
  intro x t ht
  obtain ⟨ht1,ht2⟩ := max_le_iff.mp ht.1
  linarith [bound n x t ⟨ht1,ht.2⟩,hL t ht2]

end BartnikCheck
