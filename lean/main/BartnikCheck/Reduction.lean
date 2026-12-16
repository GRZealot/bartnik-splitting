import BartnikCheck.Assembly
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X] [CompleteSpace Y]
  [TopologicalSpace Γ] {b : Bilateral X Z Γ} {s : OneSide b Y B}
  {w : Graph Γ} {Q : Graph Γ → Graph Γ} {good : Graph Γ → ℝ → Prop}
  {c : Chart b Q} {f : ScalarFlow b.F}

/-- The actual time trace and one-sided embedding, independently of any
solution. Adding an arbitrary spatial offset to w breaks agree. -/
structure Readout (s : OneSide b Y B) (w : Graph Γ) (κ : ℝ) : Prop where
  agree : ∀ᶠ t in atTop, b.read (b.τ t s.h) = fun x => w x t
  additive : ∀ x y t j, b.read (b.τ t (x+y)) j =
    b.read (b.τ t x) j + b.read (b.τ t y) j
  cont : ∀ x, Joint (fun j t => b.read (b.τ t x) j)
  decay : ∀ d : Y, ∃ K > (0:ℝ), ∀ᶠ t in atTop, ∀ j,
    |b.read (b.τ t (s.emb d)) j| ≤ K*Real.exp (-κ*t)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem actual_error {κ : ℝ} (read : Readout s w κ) (d : Y) {V : Graph Γ}
    (link : ∀ t, (fun x => V x t) = b.read (b.τ t (s.h+s.emb d))) :
    Joint V ∧ ∃ K > (0:ℝ), ∀ᶠ t in atTop, ∀ j, |w j t - V j t| ≤ K*Real.exp (-κ*t) := by
  have eq : V = (fun j t => b.read (b.τ t (s.h+s.emb d)) j) :=
    funext fun j => funext fun t => congrFun (link t) j
  refine ⟨eq.symm ▸ read.cont _,?_⟩
  obtain ⟨K,hk,h⟩ := read.decay d
  refine ⟨K,hk,?_⟩
  filter_upwards [read.agree,h] with t ht e
  intro j
  have h1 : b.read (b.τ t s.h) j = w j t := congrFun ht j
  simp only [eq]
  rw [read.additive,h1,show w j t - (w j t + b.read (b.τ t (s.emb d)) j) =
    -b.read (b.τ t (s.emb d)) j by ring,abs_neg]
  exact e j

/-- Input on a single finite trajectory pair for each admissible perturbation.
No sequence threshold or uniform slide is supplied.
All constants including the normalisation of the kernel are fixed before ξ. -/
structure Experiments (c : Chart b Q) (good : Graph Γ → ℝ → Prop)
    (f : ScalarFlow b.F) (w : Graph Γ) (path : ℝ → PhasePair) (κ K γ T : ℝ) where
  p : Rates Γ
  same : p.κ = κ
  ample : K ≤ p.E
  ce : Continuous p.e
  δ : ℝ
  dp : 0 < δ
  single : ∀ r ∈ Ioo 0 (path T).1, ∀ ξ ∈ Ioo 0 δ, f.P (path T).1 ξ r = 0 →
    0 < deriv (f.P (path T).1 ξ) r → (∀ t ∈ Ioc r (path T).1, 0 < f.P (path T).1 ξ t) →
    Nonempty (Excursion c good p (liftGraph b path) w
      (fun t => (path t).1) (fun t => (path t).2) T γ r (Real.sqrt ξ))

/-- Analytic input remaining after the weighted fixed-point construction.
The PDE and the constants refer to the same background and same corrected
solution. The terminal inequalities are tested before barrier correction. -/
structure AnalyticData (s : OneSide b Y B) (w : Graph Γ) (f : ScalarFlow b.F)
    (c : Chart b Q) (good : Graph Γ → ℝ → Prop) where
  tail : TailEstimates s w
  read : Readout s w tail.κ
  exactW : ∀ᶠ z in atTop, ∀ x, Q w x z = 0
  kernel : ∀ᶠ p : PhasePair in 𝓝 (0,0), 0 < p.1 → p.2^2 = f.G p.1 → ∀ j, 0 ≤ b.U p j
  raw : ∀ d : Y, let y := s.h+s.emb d
                 let path := coords b y
                 b.D y = b.N y → Tendsto path atTop (𝓝 (0,0)) →
                 (∀ᶠ z in atTop, 0 < (path z).1 ∧ (path z).2 < 0 ∧
                     (path z).2^2 = f.G (path z).1) →
                 ∀ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ T in atTop,
                   Nonempty (Experiments c good f w path tail.κ K γ T)

/-- This produces exactly the existential target of the old reduce argument. -/
theorem reduce_from_estimates [Nonempty Γ] (cw : Joint w)
    (data : AnalyticData s w f c good) (wp : ∀ t ≥ data.tail.T, ∀ x, 0 < w x t) :
    ∃ o : Tracked w, ∀ᶠ T in atTop,
      Nonempty (Shooting Q (StripSmooth good) w T (o.a T)) := by
  obtain ⟨o,d,coord,link,ode,bz,sol⟩ := build_tracked data.tail f wp
  let y := s.h+s.emb d
  let path := fun t => (o.a t,o.b t)
  let V := liftGraph b path
  have ident : path = coords b y := funext coord
  have lim : Tendsto path atTop (𝓝 (0,0)) := o.az.prodMk_nhds bz
  have iv := f.invariant (a:=o.a) (b:=o.b) (fun t => (ode t).1)
    (fun t => (ode t).2) o.az bz
  have exactV : ∀ᶠ z in atTop, ∀ j, Q V j z = 0 := by
    filter_upwards [lim.eventually (eventually_mem_set.mpr c.near)] with z hz
    exact lift_exact c path hz (Eventually.of_forall ode)
  obtain ⟨slow,sign⟩ := tracked_limits o
  have pa := sign.mono fun _ h => h.1
  have nv := sign.mono fun _ h => h.2.1
  have ca : Continuous o.a := continuous_iff_continuousAt.mpr
    (fun z => (ode z).1.continuousAt)
  obtain ⟨r,hr,posG⟩ := f.range_positive ca o.az pa nv (iv.mono fun _ h => h.1)
  obtain ⟨cv,K,hK,err⟩ := actual_error data.read d (V:=V) link
  have pro := data.raw d
  change b.D y = b.N y → Tendsto (coords b y) atTop (𝓝 (0,0)) →
    (∀ᶠ z in atTop, 0 < (coords b y z).1 ∧ (coords b y z).2 < 0 ∧
        (coords b y z).2^2 = f.G (coords b y z).1) →
    ∀ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ T in atTop,
      Nonempty (Experiments c good f w (coords b y) data.tail.κ K γ T) at pro
  rw [← ident] at pro
  obtain ⟨γ,hγ,hraw⟩ := pro sol lim ((sign.and iv).mono
    (fun _ h => ⟨h.1.1,h.1.2.1,h.2.1⟩)) K hK
  have rel : ∀ᶠ z in atTop, ∀ j, |w j z - V j z| ≤ γ*o.a z/4 := by
    filter_upwards [err,exp_dominated slow data.tail.hk (4*K/γ)] with z he hs
    intro j
    have hh := hs.trans_le (min_le_left _ _)
    rw [div_mul_eq_mul_div,div_lt_iff₀ hγ] at hh
    linarith [he j]
  -- Use positivity of w only indirectly: V is the centre graph.
  have posV : ∀ᶠ z in atTop, ∀ j, 0 ≤ V j z := by
    filter_upwards [lim.eventually data.kernel,pa,iv] with z h ha hv
    exact h ha hv.1
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((((((exactV.and data.exactW).and nv).and err).and rel).and posV).and pa)
  refine ⟨o,?_⟩
  filter_upwards [hraw,eventually_ge_atTop M,eventually_ge_atTop (0:ℝ),
    o.az.eventually (gt_mem_nhds hr)] with T hT high T0 aT
  obtain ⟨p⟩ := hT
  have approx : ∀ j z, T ≤ z → |w j z - V j z| ≤ p.p.E*Real.exp (-p.p.κ*(z-T)) := by
    intro j z hz
    apply ((hM z (high.trans hz)).1.1.1.2 j).trans
    rw [p.same]
    exact mul_le_mul p.ample (Real.exp_le_exp.mpr (by nlinarith [data.tail.hk]))
      (Real.exp_pos _).le p.p.he
  let launch : Launch c good w o.a o.b f T :=
    ⟨p.p,p.ce,γ,hγ,p.δ,p.dp,fun j z hz => (hM z (high.trans hz)).1.2 j,
      approx,fun j z hz => (hM z (high.trans hz)).1.1.2 j,p.single⟩
  exact build_shooting launch cw cv
    (fun j z hz => (hM z (high.trans hz.le)).1.1.1.1.1.1 j)
    (fun j z hz => (hM z (high.trans hz.le)).1.1.1.1.1.2 j)
    o.az (fun z _ => (ode z).2.continuousAt.continuousWithinAt)
    (fun z hz => (hM z (high.trans hz)).1.1.1.1.2) (hM T high).2
    (fun t ht => posG t ⟨ht.1,ht.2.trans aT.le⟩)
end BartnikCheck
