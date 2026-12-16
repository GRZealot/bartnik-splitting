import BartnikCheck.Mode
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}

def vector (F : PhasePair → ℝ) (p : PhasePair) : PhasePair := (p.2,F p)
def along (F : PhasePair → ℝ) (u : PhasePair → E) (p : PhasePair) : E :=
  fderiv ℝ u p (vector F p)
def prolong (F : PhasePair → ℝ) (u : PhasePair → E) (p : PhasePair) : Triple E :=
  (u p, along F u p, along F (along F u) p)

theorem along_twice {F : PhasePair → ℝ} {u : PhasePair → E} {p : PhasePair}
    (df : ContDiffAt ℝ 2 F p) (du : ContDiffAt ℝ 3 u p) :
    ContDiffAt ℝ 2 (along F u) p :=
  (du.fderiv_right (m:=2) (by decide)).clm_apply (contDiffAt_snd.prodMk df)

theorem prolong_smooth {F : PhasePair → ℝ} {u : PhasePair → E} {p : PhasePair}
    (df : ContDiffAt ℝ 2 F p) (du : ContDiffAt ℝ 3 u p) :
    ContDiffAt ℝ 1 (prolong F u) p := by
  have d1 := along_twice df du
  have d2 : ContDiffAt ℝ 1 (along F (along F u)) p :=
    (d1.fderiv_right (m:=1) (by decide)).clm_apply
      (contDiffAt_snd.prodMk (df.of_le (by decide)))
  exact (du.of_le (by decide)).prodMk ((d1.of_le (by decide)).prodMk d2)

theorem lift_values {u : PhasePair → E} {a : ℝ → PhasePair} {z : ℝ}
    (flow : ∀ᶠ t in 𝓝 z, OrbitAt b.F a t)
    (env : ∀ᶠ p in 𝓝 (a z), ContDiffAt ℝ 2 b.F p ∧ ContDiffAt ℝ 3 u p ∧ S.slice (u p) = b.U p) :
    S.Represents (liftGraph b a) z (prolong b.F u (a z)) := by
  have der : ∀ t, OrbitAt b.F a t → HasDerivAt a (vector b.F (a t)) t :=
    fun _ h => h.1.prodMk h.2
  have ca := (der z flow.self_of_nhds).continuousAt
  refine ⟨u ∘ a,(along b.F u) ∘ a,(along b.F (along b.F u)) ∘ a,rfl,?_⟩
  filter_upwards [flow,ca.eventually env] with t ht h
  obtain ⟨df,du,eq⟩ := h
  have dt := der t ht
  have d1 := along_twice df du
  have d2 := (prolong_smooth df du).continuousAt.snd.snd
  exact ⟨congrFun eq, (du.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dt,
    (d1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ dt,
    d2.comp dt.continuousAt⟩

structure Centre (S : Sections Γ E) (b : Bilateral X Z Γ) where
  u : PhasePair → E
  m : E
  mn : ℝ
  positive : 0 < mn
  lower : ∀ j, mn ≤ S.ev j m
  value : u 0 = 0
  tangent : ∀ p : PhasePair, fderiv ℝ u 0 p = p.1 • m
  du : ContDiffAt ℝ 3 u 0
  df : ContDiffAt ℝ 2 b.F 0
  zero : HasFDerivAt b.F (0 : PhasePair →L[ℝ] ℝ) 0
  trace : ∀ᶠ p in 𝓝 0, S.slice (u p) = b.U p

namespace Centre
variable (U : Centre S b)

def smooth (p : PhasePair) :=
  ContDiffAt ℝ 2 b.F p ∧ ContDiffAt ℝ 3 U.u p ∧ S.slice (U.u p) = b.U p

theorem smooth_near : ∀ᶠ p in 𝓝 (0:PhasePair), ∀ᶠ q in 𝓝 p, U.smooth q := by
  apply eventually_eventually_nhds.mpr
  exact (U.df.eventually (by decide)).and ((U.du.eventually (by decide)).and U.trace)

theorem remainder : ∀ᶠ p in 𝓝 (0:PhasePair), ∀ j,
    |b.U p j - S.ev j U.m*p.1| ≤ (U.mn/2)/4*(|p.1|+|p.2|) := by
  have h := (U.du.differentiableAt (by decide)).hasFDerivAt
  have e := div_pos (div_pos U.positive (show (0:ℝ)<2 by norm_num)) (show (0:ℝ)<4 by norm_num)
  filter_upwards [U.trace,h.isLittleO.bound e] with p tr h
  intro j
  simp only [U.value,sub_zero,U.tangent,Prod.norm_def,Real.norm_eq_abs] at h
  have w := (S.bound j (U.u p - p.1 • U.m)).trans h
  rw [← tr]
  simp only [map_sub,map_smul,smul_eq_mul,mul_comm p.1] at w
  exact w.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))) e.le)

theorem at_zero (f : ScalarFlow b.F) : prolong b.F U.u 0 = 0 := by
  have e : f.H 0 (0^2) = 2*b.F 0 := f.link.self_of_nhds
  rw [zero_pow (by decide),f.h0] at e
  have h : vector b.F 0 = 0 := Prod.ext rfl (by change b.F 0=0;linarith)
  simp [prolong,along,h,U.value]
end Centre
end BartnikCheck
