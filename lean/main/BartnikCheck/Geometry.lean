import BartnikCheck.Fibre
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ}
    {c : Chart b Q} {good : Graph Γ → ℝ → Prop} {w : Graph Γ}

/-- Pointwise data only. There is no shooting parameter or base time.
The size estimate at x,z is on an arbitrary small solution germ. -/
structure Geometry (f : ScalarFlow b.F) (c : Chart b Q) (good : Graph Γ → ℝ → Prop) where
  B : PhaseBox f
  p : Rates Γ
  L : ℝ
  R : ℝ
  hl : 0 < L
  hr : 0 < R
  scale : 2*p.k = p.σ^2
  small : p.C*L*R ≤ p.k
  S : Stability b B.ρ p.μ
  chart : ∀ q, zone B.ρ q → q ∈ c.region
  jet : ∀ x z, Fibre p Q x z L R
  lift : ∀ (a : ℝ → PhasePair) z, (∀ᶠ t in 𝓝 z, OrbitAt b.F a t) → zone B.ρ (a z) →
    ∀ x, Fits (jet x z).J (liftGraph b a) (R/8)
  variation : ∀ (a g : ℝ → PhasePair) z, (∀ᶠ t in 𝓝 z, OrbitAt b.F a t ∧ OrbitAt b.F g t) →
    zone B.ρ (a z) → zone B.ρ (g z) → ∀ x,
    (jet x z).J.size (liftGraph b g - liftGraph b a) ≤ S.C * dist (g z) (a z)
  test : ∀ g z, (∀ x, Fits (jet x z).J g R) → good g z

namespace Geometry
variable (H : Geometry f c good)

def rate (D E : ℝ) (hd : 0 < D) (he : 0 ≤ E) : Rates Γ :=
  { H.p with D := D, E := E, hd := hd, he := he }

structure AtBottom (a : ℝ → PhasePair) (w : Graph Γ) (T : ℝ) where
  base : Base f a T
  zoneBase : ∀ z ≥ T, zone H.B.ρ (a z)
  levels : ∀ u ∈ Ioc 0 (a T).1, 0 < f.G u
  D : ℝ
  E : ℝ
  hd : 0 < D
  he : 0 ≤ E
  broad : H.B.L + H.B.γ ≤ D
  large : H.S.C * (H.S.N/(-(a T).2)) ≤ D
  residual : ∀ z ≥ T, ∀ x, Fits (H.jet x z).J (w-liftGraph b a)
      (min (H.R/8) (E*Real.exp (-H.p.κ*(z-T))))
  cont : ∀ x, Joint (fun j t => b.read (b.τ t x) j)

namespace AtBottom
variable {H : Geometry f c good} {a : ℝ → PhasePair} {T : ℝ}
    (U : H.AtBottom a w T)
def rates := H.rate U.D U.E U.hd U.he
def δ := min (min (H.B.ρ^2) (f.G (a T).1)) (H.R/8/(H.L*U.rates.cap))

theorem delta_pos : 0 < U.δ := by
  have hp := (U.base.signs T le_rfl).1
  exact lt_min (lt_min (sq_pos_of_pos H.B.small) (U.levels _ ⟨hp,le_rfl⟩))
    (div_pos (div_pos H.hr (by norm_num)) (mul_pos H.hl U.rates.cap_pos))

variable {s sign z : ℝ} {g : ℝ → PhasePair}

theorem bump_fits (x : Γ) (hz : T ≤ z) (hs : s^2 < U.δ) :
    Fits (H.jet x z).J (U.rates.bump T s) (H.L*U.rates.bump T s x z) ∧
    Fits (H.jet x z).J (U.rates.bump T s) (H.R/8) := by
  have h : Fits (H.jet x z).J (U.rates.bump T s) (H.L*U.rates.bump T s x z) :=
    (H.jet x z).mode T (U.rates.amp*s^2) (mul_nonneg U.rates.amp_pos.le (sq_nonneg _))
  have limit := (lt_div_iff₀ (mul_pos H.hl U.rates.cap_pos)).mp (hs.trans_le (min_le_right _ _))
  refine ⟨h,h.1,h.2.trans ?_⟩
  apply (mul_le_mul_of_nonneg_left (U.rates.bump_range s x hz).2 H.hl.le).trans
  linarith only [limit]

theorem local_fits (x : Γ) (hz : T ≤ z) (hs : s^2 < U.δ) (sg : |sign| = 1)
    (go : ∀ t, OrbitAt b.F g t) (gz : zone H.B.ρ (g z))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Fits (H.jet x z).J (U.rates.line (liftGraph b a) (liftGraph b g) w sign T s t) H.R := by
  have e := U.residual z hz x
  exact (H.jet x z).line_fits (H.lift g z (Eventually.of_forall go) gz x)
    ⟨e.1,e.2.trans (min_le_left _ _)⟩ (U.bump_fits x hz hs).2 sg ht

def small_box (x : Γ) (hz : T ≤ z) (hs : s^2 < U.δ) (sg : |sign| = 1)
    (go : ∀ t, OrbitAt b.F g t) (gz : zone H.B.ρ (g z))
    (gr : H.S.C * dist (g z) (a z) ≤ U.D*s^2*Real.exp (H.p.μ*(z-T))) :
    U.rates.SmallBox Q (liftGraph b a) (liftGraph b g) w sign T s x z := by
  let J := H.jet x z
  have av := H.lift a z (Eventually.of_forall U.base.ode) (U.zoneBase z hz) x
  have gv := H.lift g z (Eventually.of_forall go) gz x
  have e := U.residual z hz x
  have m := (U.bump_fits x hz hs).1
  have l := U.local_fits x hz hs sg go gz
  exact {
    J := J.transport U.rates rfl
    unit := sg
    scale := H.scale
    spatial := J.spatial
    kernel := J.kernel
    linearize := J.linearize
    rp := (J.diff gv av).1
    rwv := e.1
    rb := m.1
    rs := (J.smul sign _ m.1).1
    square := fun i hi j hj => J.square av gv ⟨e.1,e.2.trans (min_le_left _ _)⟩ i j hi hj
    rays := fun t ht => ⟨(l t ht).1,fun r hr =>
      J.ball _ (J.scale (l t ht) (show |r| ≤ 1 by rw [abs_of_nonneg hr.1];exact hr.2))⟩
    pert := (H.variation a g z (Eventually.of_forall fun t => ⟨U.base.ode t,go t⟩)
      (U.zoneBase z hz) gz x).trans gr
    tail := e.2.trans (min_le_right _ _)
    L := H.L
    radius := H.R
    small := H.small
    bumpBound := m.2
    radiusBound := fun t ht => (l t ht).2 }
end AtBottom
end Geometry
end BartnikCheck
