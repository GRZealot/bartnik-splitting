import BartnikCheck.TrackingMap

open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- The mean value argument only uses derivatives on the two parameter
segments. Their endpoints are inside the small jet chart. -/
theorem unit_mvt {f g : ℝ → ℝ} (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 = g t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => h x (Ioo_subset_Icc_self hx))
  exact ⟨t,ht,by simpa using e.symm⟩

def PatchBound (f : ℝ → ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ d : ℝ → ℝ → ℝ,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (fun i => f i s) (d t s) t) ∧
    ∀ t ∈ Ioo (0:ℝ) 1, ∃ g : ℝ → ℝ, ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt (d t) (g s) s ∧ |g s| ≤ M

theorem rectangle_bound {f : ℝ → ℝ → ℝ} {M : ℝ} (h : PatchBound f M) :
    |f 1 1 - f 1 0 - f 0 1 + f 0 0| ≤ M := by
  obtain ⟨d,hd,dd⟩ := h
  have first : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun t => f t 1 - f t 0) (d t 1 - d t 0) t := by
    intro t ht
    exact (hd t ht 1 ⟨zero_le_one,le_rfl⟩).sub (hd t ht 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨t,ht,eq⟩ := unit_mvt (g:=fun t => d t 1-d t 0) first
  obtain ⟨g,hg⟩ := dd t ht
  obtain ⟨s,hs,e⟩ := unit_mvt (g:=g) (fun s hs => (hg s hs).1)
  rw [show f 1 1 - f 1 0 - f 0 1 + f 0 0 = g s by linarith]
  exact (hg s (Ioo_subset_Icc_self hs)).2

variable {Γ : Type*}
def rectangle (V P w : Graph Γ) (i j : ℝ) : Graph Γ :=
  fun x t => V x t + i * (P x t - V x t) + j * (w x t - V x t)

theorem corners {V P w : Graph Γ} (A : Graph Γ → Graph Γ) (x : Γ) (z M : ℝ)
    (h : PatchBound (fun i j => A (rectangle V P w i j) x z) M) :
    |A (fun y t => P y t + w y t - V y t) x z - A P x z - A w x z + A V x z| ≤ M := by
  have r := rectangle_bound h
  have a : rectangle V P w 1 1 = fun y t => P y t + w y t - V y t := by
    funext y t; unfold rectangle; ring
  have b : rectangle V P w 1 0 = P := by funext y t; unfold rectangle; ring
  have c : rectangle V P w 0 1 = w := by funext y t; unfold rectangle; ring
  have d : rectangle V P w 0 0 = V := by funext y t; unfold rectangle; ring
  rwa [a,b,c,d] at r

/-- e is rescaled to min e ≥ 1, k is half the linear decay coefficient.
The size of the correction is fixed before the orbit parameter is shrunk. -/
structure Rates (Γ : Type*) where
  e : Γ → ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  M : ℝ
  μ : ℝ
  κ : ℝ
  σ : ℝ
  k : ℝ
  hc : 0 ≤ C
  hd : 0 < D
  he : 0 ≤ E
  hm : 0 < M
  hu : 0 < μ
  hk : 0 < k
  hs : 0 < σ
  rates : σ ≤ κ-μ
  gap : 2*μ ≤ κ
  eb : ∀ x, 1 ≤ e x ∧ e x ≤ M

namespace Rates
variable (p : Rates Γ)
def amp := (p.C*p.D*p.E+1)/p.k
def cap := p.amp*p.M
def bump (T s : ℝ) : Graph Γ :=
  fun x z => p.amp*s^2*p.e x*Real.exp (-p.σ*(z-T))
def line (V P w : Graph Γ) (sign T s t : ℝ) : Graph Γ :=
  fun x z => P x z + w x z - V x z + t * sign * p.bump T s x z

theorem amp_pos : 0 < p.amp := div_pos
  (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg p.hc p.hd.le) p.he) zero_lt_one) p.hk

theorem margin : p.C*p.D*p.E < p.k*p.amp := by
  unfold amp
  rw [mul_div_cancel₀ _ p.hk.ne']
  linarith

theorem bump_range {T z : ℝ} (s : ℝ) (x : Γ) (hz : T ≤ z) :
    p.amp*s^2*Real.exp (-p.σ*(z-T)) ≤ p.bump T s x z ∧
    p.bump T s x z ≤ p.cap*s^2 := by
  have a := mul_nonneg p.amp_pos.le (sq_nonneg s)
  have e := p.eb x
  have decay : Real.exp (-p.σ*(z-T)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p.hs.le) (sub_nonneg.mpr hz))
  unfold bump cap
  constructor
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a e.1) (Real.exp_pos _).le
  · apply (mul_le_of_le_one_right (mul_nonneg a (zero_le_one.trans e.1)) decay).trans
    rw [mul_right_comm p.amp p.M]
    exact mul_le_mul_of_nonneg_left e.2 a

/-- A is Q in the lower branch and -Q in the upper branch. The signed
directional derivative differs from -2*k*bump by at most k*bump. -/
def JetTest (A : Graph Γ → Graph Γ) (V P w : Graph Γ) (sign T s : ℝ) (x : Γ) (z : ℝ) :=
  (∃ j ≥ (0:ℝ), ∃ a ≥ (0:ℝ), j ≤ p.D*s^2*Real.exp (p.μ*(z-T)) ∧
    a ≤ p.E*Real.exp (-p.κ*(z-T)) ∧
    PatchBound (fun i k => A (rectangle V P w i k) x z) (p.C*j*a)) ∧
  ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => A (p.line V P w sign T s t) x z) (g t) t ∧
    |g t + 2*p.k*p.bump T s x z| ≤ p.k*p.bump T s x z

theorem build_box {A : Graph Γ → Graph Γ} {V P w : Graph Γ} {sign T R s : ℝ}
    (exactQ : ∀ x z, z ∈ Ioo T R → A P x z = 0 ∧ A w x z = 0 ∧ A V x z = 0)
    (test : ∀ x z, z ∈ Ioo T R → p.JetTest A V P w sign T s x z) :
    JetBox A w (p.line V P w sign T s 1) T R s := by
  refine ⟨V,P,p.C,p.D,p.E,p.k*p.amp,p.μ,p.κ,p.σ,p.hc,p.hd.le,p.he,p.margin,p.rates,?_⟩
  intro x z hz
  obtain ⟨a,b,c⟩ := exactQ x z hz
  obtain ⟨⟨j,hj,v,hv,h1,h2,m⟩,g,d⟩ := test x z hz
  refine ⟨a,b,c,⟨j,hj,v,hv,corners A x z _ m,h1,h2⟩,?_⟩
  obtain ⟨t,ht,e⟩ := unit_mvt (g:=g) (fun t ht => (d t ht).1)
  have zero : p.line V P w sign T s 0 = fun y t => P y t+w y t-V y t := by
    funext y t; simp [line]
  rw [zero] at e
  have push := (abs_le.mp (d t (Ioo_subset_Icc_self ht)).2).2
  have bound := mul_le_mul_of_nonneg_left (p.bump_range s x hz.1.le).1 p.hk.le
  linarith

end Rates
end BartnikCheck
