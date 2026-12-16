import BartnikCheck.LocalJet
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]

def OrbitAt (F : PhasePair → ℝ) (c : ℝ → PhasePair) (t : ℝ) :=
  HasDerivAt (fun s => (c s).1) (c t).2 t ∧ HasDerivAt (fun s => (c s).2) (F (c t)) t

def liftGraph (b : Bilateral X Z Γ) (c : ℝ → PhasePair) : Graph Γ :=
  fun x t => b.U (c t) x

/-- Local ODE uniqueness and the removal of the cutoff for small data
at the middle of a translated window. Locality is only used on that window. -/
structure Chart (b : Bilateral X Z Γ) (Q : Graph Γ → Graph Γ) where
  region : Set PhasePair
  near : region ∈ 𝓝 (0,0)
  unique : ∀ (c d : ℝ → PhasePair) t, c t ∈ region → d t = c t →
    (∀ᶠ s in 𝓝 t, OrbitAt b.F c s) → (∀ᶠ s in 𝓝 t, OrbitAt b.F d s) →
    c =ᶠ[𝓝 t] d
  remove : ∀ p ∈ region, ∀ x t, Q (fun y s => b.read (b.τ (s-t) (b.core p)) y) x t = 0
  locality : ∀ g h : Graph Γ, ∀ t, (∀ᶠ s in 𝓝 t, ∀ y, g y s = h y s) →
    ∀ x, Q g x t = Q h x t

variable {b : Bilateral X Z Γ} {Q : Graph Γ → Graph Γ}
theorem lift_exact (c : Chart b Q) (a : ℝ → PhasePair) {t : ℝ}
    (ht : a t ∈ c.region) (solve : ∀ᶠ s in 𝓝 t, OrbitAt b.F a s) :
    ∀ x, Q (liftGraph b a) x t = 0 := by
  let d := fun s => b.flow (s-t) (a t)
  have hd : d t = a t := by
    unfold d; rw [sub_self]; exact (b.centre_group (a t) 0 0).1
  have ode : ∀ s, OrbitAt b.F d s := by
    intro s
    obtain ⟨da,dv,_⟩ := b.centre_ode (a t) (s-t)
    have sh : HasDerivAt (fun y : ℝ => y-t) 1 s := (hasDerivAt_id' s).sub_const t
    constructor
    · simpa only [mul_one,Function.comp_def,d] using da.comp s sh
    · simpa only [mul_one,Function.comp_def,d] using dv.comp s sh
  have eq := c.unique a d t ht hd solve (Eventually.of_forall ode)
  intro x
  refine (c.locality _ _ t ?_ x).trans (c.remove (a t) ht x t)
  filter_upwards [eq] with s hs
  intro y
  unfold liftGraph
  rw [hs]
  exact congrFun (b.centre_ode (a t) (s-t)).2.2 y

namespace Rates
variable (p : Rates Γ)
theorem cap_pos : 0 < p.cap := mul_pos p.amp_pos p.hm
theorem line_dist {V P w : Graph Γ} {s T z sign : ℝ} {x : Γ}
    (sg : |sign| = 1) (hz : T ≤ z)
    (bound : |P x z - V x z| ≤ p.D*s^2*Real.exp (p.μ*(z-T))) :
    |p.line V P w sign T s 1 x z - w x z| ≤
      (p.D+p.cap)*s^2*Real.exp (p.μ*(z-T)) := by
  have e := p.bump_range s x hz
  have pos : 0 ≤ p.bump T s x z :=
    (mul_nonneg (mul_nonneg p.amp_pos.le (sq_nonneg _)) (Real.exp_pos _).le).trans e.1
  have grow := Real.one_le_exp_iff.mpr (mul_nonneg p.hu.le (sub_nonneg.mpr hz))
  have cap := (e.2.trans (le_mul_of_one_le_right
    (mul_nonneg p.cap_pos.le (sq_nonneg s)) grow))
  unfold line
  rw [show P x z+w x z-V x z+1*sign*p.bump T s x z-w x z =
    (P x z-V x z)+sign*p.bump T s x z by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,sg,one_mul,abs_of_nonneg pos,add_mul,add_mul]
  exact add_le_add bound cap

variable [TopologicalSpace Γ]
theorem line_joint {V P w : Graph Γ} (v : Joint V) (q : Joint P) (h : Joint w)
    (ce : Continuous p.e) (sign T s : ℝ) :
    Joint (p.line V P w sign T s 1) := by
  have bumpC : Joint (p.bump T s) :=
    (continuous_const.mul (ce.comp continuous_fst)).mul
      (continuous_const.mul (continuous_snd.sub continuous_const)).rexp
  exact ((q.add h).sub v).add (continuous_const.mul bumpC)
end Rates

variable [TopologicalSpace Γ]

/-- A perturbation before the exponential correction. The test bound
concerns derivatives wrt parameters, not a sign of Q at the corrected graph. -/
structure FinitePath (c : Chart b Q) (good : Graph Γ → ℝ → Prop)
    (p : Rates Γ) (V w : Graph Γ) (sign T s : ℝ) where
  R : ℝ
  hr : T ≤ R
  orbit : ℝ → PhasePair
  localODE : ∀ t ∈ Ioo T R, orbit t ∈ c.region ∧ OrbitAt b.F orbit t
  cont : Joint (liftGraph b orbit)
  difference : ∀ x z, z ∈ Icc T R →
    |liftGraph b orbit x z - V x z| ≤ p.D*s^2*Real.exp (p.μ*(z-T))
  admitTest : StripSmooth good (p.line V (liftGraph b orbit) w sign T s 1) T R
  jet : ∀ x z, z ∈ Ioo T R →
    p.SmallBox Q V (liftGraph b orbit) w sign T s x z

theorem path_box {c : Chart b Q} {good : Graph Γ → ℝ → Prop}
    {p : Rates Γ} {V w : Graph Γ} {sign T s : ℝ}
    (v : ∀ x z, T < z → Q V x z = 0) (hw : ∀ x z, T < z → Q w x z = 0)
    (a : FinitePath c good p V w sign T s) :
    JetBox (fun g y t => sign * Q g y t) w (p.line V (liftGraph b a.orbit) w sign T s 1) T a.R s := by
  apply p.build_box _ (fun x z hz => p.jet_test (a.jet x z hz) hz.1.le)
  intro x z hz
  have exactP := lift_exact c a.orbit (a.localODE z hz).1
    ((eventually_mem_set.mpr (Ioo_mem_nhds hz.1 hz.2)).mono fun t ht => (a.localODE t ht).2) x
  simp [exactP,hw x z hz.1,v x z hz.1]

end BartnikCheck
