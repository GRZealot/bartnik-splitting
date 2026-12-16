import BartnikCheck.Single
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ}
    {c : Chart b Q} {good : Graph Γ → ℝ → Prop} {w : Graph Γ}
variable {Y W : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup W]
    {s : OneSide b Y W}

/-- Local operator data, and the actual one-sided trace bound. This bound
is valid for every d, independently of any truncated equation or orbit. -/
structure LocalData (s : OneSide b Y W) (w : Graph Γ) (f : ScalarFlow b.F)
    (c : Chart b Q) (good : Graph Γ → ℝ → Prop) where
  tail : TailEstimates s w
  read : Readout s w tail.κ
  exactW : ∀ᶠ z in atTop, ∀ x, Q w x z = 0
  H : Geometry f c good
  same : H.p.κ = tail.κ
  ce : Continuous H.p.e
  embed : ∀ d : Y, ∃ E > (0:ℝ), ∀ᶠ z in atTop, ∀ x,
    Fits (H.jet x z).J (fun j t => b.read (b.τ t (s.emb d)) j) (E*Real.exp (-tail.κ*z))

theorem zone_near {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ p in 𝓝 ((0,0) : PhasePair), zone ρ p := by
  have h₁ : Continuous (fun p : PhasePair => |p.1|) := continuous_fst.abs
  have h₂ : Continuous (fun p : PhasePair => p.2^2) := continuous_snd.pow 2
  have a : |((0,0) : PhasePair).1| < ρ := by simpa using hr
  have v : ((0,0) : PhasePair).2^2 < 4*ρ^2 := by
    change (0:ℝ)^2 < 4*ρ^2; linarith [sq_pos_of_pos hr]
  filter_upwards [h₁.continuousAt.eventually (gt_mem_nhds a),
    h₂.continuousAt.eventually (gt_mem_nhds v)] with p hp hv
  exact ⟨hp.le,hv.le⟩

namespace LocalData
variable (I : LocalData s w f c good)

omit [TopologicalSpace Γ] in
theorem kernel_bound (B : PhaseBox f) :
    ∀ᶠ p : PhasePair in 𝓝 (0,0), 0 < p.1 → p.2^2 = f.G p.1 → ∀ j, 0 ≤ b.U p j := by
  filter_upwards [zone_near B.small] with p hp
  intro h e j
  exact (mul_pos B.pos h).le.trans (B.shape hp h e.le j)

omit [TopologicalSpace Γ] in
theorem projected {y : X} (sol : b.D y = b.N y) :
    (∀ t, OrbitAt b.F (coords b y) t) ∧
    ∀ t, b.U (coords b y t) = b.read (b.τ t y) := by
  have e : ∀ t, b.core (coords b y t) = b.τ t y := fun t => b.identify (b.shiftSolve y sol t)
  constructor
  · intro t
    refine ⟨b.d1 y t,?_⟩
    unfold Bilateral.F
    rw [e]
    exact b.d2 y t
  · intro t; unfold Bilateral.U; rw [e]

theorem actual_jet (d : Y) (sol : b.D (s.h+s.emb d) = b.N (s.h+s.emb d)) :
    ∃ E > (0:ℝ), ∀ᶠ z in atTop, ∀ x,
    Fits (I.H.jet x z).J (w-liftGraph b (coords b (s.h+s.emb d))) (E*Real.exp (-I.H.p.κ*z)) := by
  obtain ⟨E,he,h⟩ := I.embed d
  obtain ⟨T,high⟩ := eventually_atTop.mp I.read.agree
  refine ⟨E,he,?_⟩
  filter_upwards [h,eventually_gt_atTop T] with z hz zT
  intro x
  rw [I.same]
  have n := (I.H.jet x z).scale (hz x) (show |(-1:ℝ)| ≤ 1 by simp)
  refine (I.H.jet x z).localize _ _ _ ?_ n
  filter_upwards [lt_mem_nhds zT] with t ht
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,liftGraph,(projected sol).2 t,
    I.read.additive,high t ht.le]
  ring

theorem raw_proved (d : Y) :
    let y := s.h+s.emb d
    let path := coords b y
    b.D y = b.N y → Tendsto path atTop (𝓝 (0,0)) →
    (∀ᶠ z in atTop, 0 < (path z).1 ∧ (path z).2 < 0 ∧
       (path z).2^2 = f.G (path z).1) →
    ∀ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ T in atTop,
      Nonempty (Experiments c good f w path I.tail.κ K γ T) := by
  intro y a sol lim signs K hk
  have ode : ∀ z, OrbitAt b.F a z := (projected sol).1
  have az : Tendsto (fun t => (a t).1) atTop (𝓝 0) := lim.fst_nhds
  have ca : Continuous (fun t => (a t).1) :=
    continuous_iff_continuousAt.mpr fun t => (ode t).1.continuousAt
  obtain ⟨r,hr,pg⟩ := f.range_positive (b:=fun t => (a t).2) ca az
    (signs.mono fun _ u => u.1) (signs.mono fun _ u => u.2.1) (signs.mono fun _ u => u.2.2)
  obtain ⟨E,he,tail⟩ := I.actual_jet d sol
  have hκ : 0 < I.H.p.κ := I.same.symm ▸ I.tail.hk
  have decay : Tendsto (fun t => E*Real.exp (-I.H.p.κ*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul E
  have rad : 0 < I.H.R/8 := div_pos I.H.hr (by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (((signs.and (lim.eventually (zone_near I.H.B.small))).and tail).and
      (decay.eventually (gt_mem_nhds rad)))
  refine ⟨I.H.B.γ,I.H.B.pos,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (0:ℝ),
    az.eventually (gt_mem_nhds hr)] with T high hT low
  let D := max 1 (max (I.H.B.L+I.H.B.γ) (I.H.S.C*(I.H.S.N/(-(a T).2))))
  have res : ∀ z ≥ T, ∀ x, Fits (I.H.jet x z).J (w-liftGraph b a)
      (min (I.H.R/8) (max K E*Real.exp (-I.H.p.κ*(z-T)))) := by
    intro z hz x
    have e := hM z (high.trans hz)
    have u := e.1.2 x
    refine ⟨u.1,le_min (u.2.trans e.2.le) (u.2.trans ?_)⟩
    exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (hk.le.trans (le_max_left _ _))
  let U : I.H.AtBottom a w T := {
    base := ⟨ode,fun z hz => (hM z (high.trans hz)).1.1.1⟩
    zoneBase := fun z hz => (hM z (high.trans hz)).1.1.2
    levels := fun x hx => pg x ⟨hx.1,hx.2.trans low.le⟩
    D := D
    E := max K E
    hd := zero_lt_one.trans_le (le_max_left _ _)
    he := he.le.trans (le_max_right _ _)
    broad := (le_max_left _ _).trans (le_max_right _ _)
    large := (le_max_right _ _).trans (le_max_right _ _)
    residual := res
    cont := I.read.cont }
  exact ⟨⟨U.rates,I.same,le_max_left _ _,I.ce,U.δ,U.delta_pos,
    fun _ r' _ ξ' root slope above => U.single r' ξ' root slope above⟩⟩

def analytic : AnalyticData s w f c good :=
  ⟨I.tail,I.read,I.exactW,kernel_bound I.H.B,I.raw_proved⟩
end LocalData
end BartnikCheck
