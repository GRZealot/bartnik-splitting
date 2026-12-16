import BartnikCheck.ScalarFlow
import Mathlib.Analysis.Calculus.Deriv.Prod

open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X] [CompleteSpace Y]
  {b : Bilateral X Z Γ} {s : OneSide b Y B} {w : Graph Γ}

def coords (b : Bilateral X Z Γ) (x : X) (t : ℝ) := b.init (b.τ t x)

/-- Projection and trace estimates on a cut-off background. The one-sided
embedding estimates apply to every d, before solving the correction equation. -/
structure TailEstimates (s : OneSide b Y B) (w : Graph Γ) where
  T : ℝ
  K : ℝ
  κ : ℝ
  hk : 0 < κ
  sameWeight : κ = s.κ
  positive : ∀ t ≥ T, (∀ x, 0 < w x t) → 0 < (coords b s.h t).1
  nonlinear : (∀ t ≥ T, ∀ x, 0 < w x t) → ∀ t ≥ T, b.accel (b.τ t s.h) ≤ K * (coords b s.h t).1 ^ 2
  low : Tendsto (coords b s.h) atTop (𝓝 (0,0))
  traces : ∀ d : Y, ∃ C : ℝ, ∀ᶠ z in atTop,
    |(coords b (s.h + s.emb d) z).1 - (coords b s.h z).1| ≤ C * Real.exp (-κ*z) ∧
    |(coords b (s.h + s.emb d) z).2 - (coords b s.h z).2| ≤ C * Real.exp (-κ*z) ∧
    ∀ x, ∃ r : ℝ, |r| ≤ C * Real.exp (-κ*z) ∧
      HasDerivAt (fun t => w x t - b.read (b.τ t (s.h + s.emb d)) x) r z
  fzero : b.F (0,0) = 0
  cf : ContinuousAt b.F (0,0)
  graph : ∃ e > (0:ℝ), ∃ L : ℝ, ∀ᶠ p : PhasePair in 𝓝 (0,0), ∀ x,
    ∃ A B : ℝ, ∃ d : PhasePair →L[ℝ] ℝ,
      2*e ≤ A ∧ |B| ≤ L*|p.2| ∧ HasFDerivAt (fun q => b.U q x) d p ∧
      ∀ y : PhasePair, d y = A*y.1 + B*y.2

theorem perturbed_limit {a m : ℝ → ℝ} {C κ : ℝ} (hk : 0 < κ)
    (hm : Tendsto m atTop (𝓝 0))
    (err : ∀ᶠ t in atTop, |a t - m t| ≤ C * Real.exp (-κ*t)) :
    Tendsto a atTop (𝓝 0) := by
  have e : Tendsto (fun t => C * Real.exp (-κ*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).const_mul C
  have lo : Tendsto (fun t => m t - C * Real.exp (-κ*t)) atTop (𝓝 0) := by simpa using hm.sub e
  have hi : Tendsto (fun t => m t + C * Real.exp (-κ*t)) atTop (𝓝 0) := by simpa using hm.add e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (err.mono fun _ h => by linarith [(abs_le.mp h).1])
    (err.mono fun _ h => by linarith [(abs_le.mp h).2])

/-- The tracked orbit and its exact identity with the corrected graph.
The same scalar flow f will be used in the shooting construction. -/
theorem build_tracked (tail : TailEstimates s w) (f : ScalarFlow b.F)
    (wp : ∀ t ≥ tail.T, ∀ x, 0 < w x t) :
    ∃ (o : Tracked w) (d : Y),
      (∀ t, (o.a t,o.b t) = coords b (s.h + s.emb d) t) ∧
      (∀ t, b.U (o.a t,o.b t) = b.read (b.τ t (s.h + s.emb d))) ∧
      (∀ t, HasDerivAt o.a (o.b t) t ∧ HasDerivAt o.b (b.F (o.a t,o.b t)) t) ∧
      Tendsto o.b atTop (𝓝 0) ∧ b.D (s.h + s.emb d) = b.N (s.h + s.emb d) := by
  obtain ⟨d,sol,rep⟩ := corrected_centre s
  let x := s.h + s.emb d
  let a := fun t => (coords b x t).1
  let v := fun t => (coords b x t).2
  let m := fun t => (coords b s.h t).1
  let p := fun t => (coords b s.h t).2
  let q := fun t => b.accel (b.τ t s.h)
  let dv := fun t => b.F (a t,v t)
  obtain ⟨C,err⟩ := tail.traces d
  have mz : Tendsto m atTop (𝓝 0) := (continuous_fst.tendsto _).comp tail.low
  have pz : Tendsto p atTop (𝓝 0) := (continuous_snd.tendsto _).comp tail.low
  have az : Tendsto a atTop (𝓝 0) := perturbed_limit tail.hk mz (err.mono fun _ h => h.1)
  have vz : Tendsto v atTop (𝓝 0) := perturbed_limit tail.hk pz (err.mono fun _ h => h.2.1)
  have center : ∀ t, b.core (a t,v t) = b.τ t x := rep
  have graph : ∀ t, b.U (a t,v t) = b.read (b.τ t x) := fun t => congrArg b.read (center t)
  have da : ∀ t, HasDerivAt a (v t) t := b.d1 x
  have db : ∀ t, HasDerivAt v (dv t) t := by
    intro t
    unfold dv Bilateral.F
    rw [center]
    exact b.d2 x t
  have dz : Tendsto dv atTop (𝓝 0) := by
    have h := tail.cf.tendsto.comp (az.prodMk_nhds vz)
    rwa [tail.fzero] at h
  let M := max C tail.K
  have bigger : ∀ t, C * Real.exp (-tail.κ*t) ≤ M * Real.exp (-tail.κ*t) :=
    fun t => mul_le_mul_of_nonneg_right (le_max_left C tail.K) (Real.exp_pos _).le
  have jet : ∃ e > (0:ℝ), ∃ L : ℝ, ∀ᶠ z in atTop, ∀ y, ∃ A B r : ℝ,
      2*e ≤ A ∧ |B| ≤ L*|v z| ∧ |r| ≤ M*Real.exp (-tail.κ*z) ∧
      HasDerivAt (w y) (A*v z+B*dv z+r) z := by
    obtain ⟨e,he,L,hL⟩ := tail.graph
    refine ⟨e,he,L,?_⟩
    filter_upwards [(az.prodMk_nhds vz).eventually hL,err] with z hg h
    intro y
    obtain ⟨A,B,D,hA,hB,der,form⟩ := hg y
    obtain ⟨r,hr,dr⟩ := h.2.2 y
    refine ⟨A,B,r,hA,hB,hr.trans (bigger z),?_⟩
    have prod : HasDerivAt (fun t => (a t,v t)) (v z,dv z) z := (da z).prodMk (db z)
    have dd := der.comp_hasDerivAt z prod
    rw [form] at dd
    apply (dd.add dr).congr_of_eventuallyEq
    filter_upwards with t
    change w y t = b.U (a t,v t) y + (w y t - b.read (b.τ t x) y)
    rw [graph]; ring
  let o : Tracked w := {
    m := m, mp := p, mpp := q, a := a, b := v, db := dv, T := tail.T, C := M, κ := tail.κ
    hk := tail.hk
    dm := fun z _ => b.d1 s.h z
    dmp := fun z _ => b.d2 s.h z
    positive := fun z hz => tail.positive z hz (wp z hz)
    quadratic := fun z hz => (tail.nonlinear wp z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right C tail.K) (sq_nonneg _))
    mz := mz, mpz := pz, az := az
    track := err.mono fun z h => h.1.trans (bigger z)
    da := fun z _ => da z
    cb := fun z _ => (db z).continuousAt.continuousWithinAt
    dbz := dz
    reflect := fun _ _ ht y _ => b.reflect_turn sol ht y
    phase := fun pa nv => f.flat_phase da db az vz pa nv
    jet := jet }
  exact ⟨o,d,fun _ => rfl,graph,fun t => ⟨da t,db t⟩,vz,sol⟩
end BartnikCheck
