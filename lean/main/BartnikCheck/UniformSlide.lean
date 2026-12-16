import BartnikCheck.Critical

open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]

/-- q is Q(lower) or -Q(upper). The two analytic estimates use the same
positive small parameter and distinct exponential rates. -/
def Residual (q : Γ → ℝ → ℝ) (T R : ℝ) : Prop :=
  ∃ C D ρ σ ξ : ℝ, 0 ≤ C ∧ C < D ∧ σ ≤ ρ ∧ 0 < ξ ∧
    ∀ x z, z ∈ Ioo T R → ∃ raw : ℝ,
      |raw| ≤ C * ξ * Real.exp (-ρ*(z-T)) ∧
      q x z ≤ raw - D * ξ * Real.exp (-σ*(z-T))

omit [TopologicalSpace Γ] [CompactSpace Γ] in
theorem residual_sign {q : Γ → ℝ → ℝ} {T R : ℝ} (r : Residual q T R) :
    ∀ x z, z ∈ Ioo T R → q x z < 0 := by
  obtain ⟨C,D,ρ,σ,ξ,hC,hD,hρ,hξ,a⟩ := r
  intro x z hz
  obtain ⟨raw,err,push⟩ := a x z hz
  have s : -ρ*(z-T) ≤ -σ*(z-T) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hρ) (sub_nonneg.mpr hz.1.le)
  have h := (le_abs_self raw).trans (err.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr s) (mul_nonneg hC hξ.le)))
  exact push.trans_lt (sub_neg.mpr (h.trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hD hξ) (Real.exp_pos _))))

def OnBands (l : ℕ → Γ → ℝ → ℝ) (w : Γ → ℝ → ℝ) (T : ℝ) :=
  ∀ M : ℝ, ∀ e > (0 : ℝ), ∀ᶠ n in atTop, ∀ x t, t ∈ Icc T M → |l n x t - w x t| < e

omit [TopologicalSpace Γ] [CompactSpace Γ] in
theorem band_limit {l : ℕ → Γ → ℝ → ℝ} {w : Γ → ℝ → ℝ} {T : ℝ}
    (h : OnBands l w T) (x : Γ) (z : ℝ) (hz : T ≤ z) :
    Tendsto (fun n => l n x z) atTop (𝓝 (w x z)) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [h z e he] with n hn
  rw [Real.dist_eq]
  exact hn x _ ⟨hz,le_rfl⟩

/-- Data are only needed along one perturbation sequence. -/
structure LowerData (v w : Γ → ℝ → ℝ) (T : ℝ) where
  R : ℕ → ℝ
  l : ℕ → Γ → ℝ → ℝ
  q : ℕ → Γ → ℝ → ℝ
  grow : Tendsto R atTop atTop
  bands : OnBands l w T
  tail : ∀ e > (0:ℝ), ∃ M, ∀ᶠ n in atTop, ∀ x t, t ∈ Icc M (R n) → l n x t < e
  cont : ∀ n, Joint (l n)
  top : ∀ n x, l n x (R n) < 0
  error : ∀ n, Residual (q n) T (R n)
  viscosity : ∀ n d, d ∈ Ioo (0:ℝ) 1 → ∀ s ≥ (0:ℝ),
    (∀ x z, T ≤ z → z+s ≤ R n → l n x (z+s) ≤ v x (z+d)) →
    ∀ x z, T < z → z+s < R n → l n x (z+s) = v x (z+d) → 0 ≤ q n x (z+s)

structure UpperData (u w : Γ → ℝ → ℝ) (T : ℝ) where
  R : ℕ → ℝ
  h : ℕ → Γ → ℝ → ℝ
  q : ℕ → Γ → ℝ → ℝ
  grow : Tendsto R atTop atTop
  bands : OnBands h w T
  cont : ∀ n, Joint (h n)
  top : ∃ c > (0:ℝ), ∀ n x, c ≤ h n x (R n)
  pos : ∀ n x z, z ∈ Icc T (R n) → 0 < h n x z
  error : ∀ n, Residual (fun x z => -q n x z) T (R n)
  viscosity : ∀ n d, d ∈ Ioo (0:ℝ) 1 → ∀ s ≥ (0:ℝ),
    (∀ x z, z ∈ Icc T (R n) → u x (z-d+s) ≤ h n x z) →
    ∀ x z, z ∈ Ioo T (R n) → 0 < u x (z-d+s) → u x (z-d+s) = h n x z → q n x z ≤ 0

theorem lower_slide {v w : Γ → ℝ → ℝ} {T : ℝ}
    (cv : Joint v) (cw : Joint w) (wp : ∀ x, 0 ≤ w x T)
    (vp : ∀ x z, T ≤ z → 0 < v x z)
    (dec : ∀ x z, T ≤ z → w x z ≤ w x T)
    (gap : ∀ x, w x T < v x T) (a : LowerData v w T) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∀ x z, T ≤ z → w x z ≤ v x (z+d) := by
  have joint : Joint (fun x d => v x (T+d) - w x T) :=
    (cv.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
      (cw.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨d,hd,e,he,hgap⟩ := uniform_gap joint (by simpa using gap)
  obtain ⟨M,hM⟩ := a.tail e he
  refine ⟨d,hd,fun x z hz => le_of_tendsto (band_limit a.bands x z hz) ?_⟩
  filter_upwards [hM, a.bands M e he, tendsto_atTop.1 a.grow z] with n far near hr
  have bottom : ∀ y t, t ∈ Icc T (a.R n) → a.l n y t < v y (T+d) := by
    intro y t ht
    rcases le_total t M with h|h
    · linarith [(abs_lt.mp (near y t ⟨ht.1,h⟩)).2,dec y t ht.1,hgap y]
    · linarith [far y t ⟨h,ht.2⟩,wp y,hgap y]
  exact (lower_strip (hz.trans hr) (a.cont n) cv bottom (a.top n)
    (fun y t ht => vp y _ (by linarith [hd.1])) (residual_sign (a.error n))
    (a.viscosity n d hd) x z ⟨hz,hr⟩).le

theorem upper_slide {u w : Γ → ℝ → ℝ} {T : ℝ}
    (cu : Joint u) (cw : Joint w) (zero : UniformZero u)
    (mono : ∀ x, Antitone (u x)) (gap : ∀ x, u x T < w x T) (a : UpperData u w T) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∀ x z, T ≤ z → u x (z-d) ≤ w x z := by
  have joint : Joint (fun x d => w x T - u x (T-d)) :=
    (cw.comp (continuous_fst.prodMk continuous_const)).sub
      (cu.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))
  obtain ⟨d,hd,e,he,hgap⟩ := uniform_gap joint (by simpa using gap)
  obtain ⟨c,hc,top⟩ := a.top
  obtain ⟨M,hM⟩ := zero c hc
  refine ⟨d,hd,fun x z hz => ge_of_tendsto (band_limit a.bands x z hz) ?_⟩
  filter_upwards [a.bands T e he,tendsto_atTop.1 a.grow z,tendsto_atTop.1 a.grow (M+d)]
    with n near hr far
  have bottom : ∀ y, u y (T-d) < a.h n y T := by
    intro y
    linarith [(abs_lt.mp (near y T ⟨le_rfl,le_rfl⟩)).1,hgap y]
  have final : ∀ y, u y (a.R n - d) < a.h n y (a.R n) :=
    fun y => (hM y _ (by linarith)).trans_le (top n y)
  exact (upper_strip (a.cont n) cu zero mono bottom final (a.pos n)
    (fun y t ht => neg_neg_iff_pos.mp (residual_sign (a.error n) y t ht))
    (a.viscosity n d hd) x z ⟨hz,hr⟩).le

end BartnikCheck
