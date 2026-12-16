import BartnikCheck.Slope
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}
variable [TopologicalSpace Γ] {Q : Graph Γ → Graph Γ} {c : Chart b Q}
variable {Y W : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup W]
    {s : OneSide b Y W}

variable {w : Graph Γ}

/-- The projection on the section and its first derivative gives the
increment of the two coordinates. No decay is assumed for this projection. -/
structure Background (s : OneSide b Y W) (S : Sections Γ E) (w : Graph Γ) where
  T : ℝ
  K : ℝ
  positive : ∀ t ≥ T, (∀ x, 0 < w x t) → 0 < (coords b s.h t).1
  nonlinear : (∀ t ≥ T, ∀ x, 0 < w x t) → ∀ t ≥ T, b.accel (b.τ t s.h) ≤ K * (coords b s.h t).1 ^ 2
  low : Tendsto (coords b s.h) atTop (𝓝 (0,0))
  strip : StripTrace s S
  proj : E →L[ℝ] ℝ
  increment : ∀ d : Y, ∀ z, coords b (s.h + s.emb d) z - coords b s.h z =
    (proj (S.data (traceGraph s d) z).1,proj (S.data (traceGraph s d) z).2.1)
  agree : ∀ᶠ t in atTop, b.read (b.τ t s.h) = fun x => w x t
  additive : ∀ x y t j, b.read (b.τ t (x+y)) j =
    b.read (b.τ t x) j + b.read (b.τ t y) j
  cont : ∀ x, Joint (fun j t => b.read (b.τ t x) j)

omit [TopologicalSpace Γ] in
theorem Sections.Represents.slope {g : Graph Γ} {z : ℝ} {p : Triple E}
    (u : S.Represents g z p) (j : Γ) : HasDerivAt (g j) (S.ev j p.2.1) z := by
  obtain ⟨a,d,e,rfl,h⟩ := u
  exact ((S.ev j).hasFDerivAt.comp_hasDerivAt z h.self_of_nhds.2.1).congr_of_eventuallyEq
    (h.mono fun _ i => (i.1 j).symm)

namespace Background
variable (P : Background s S w)

def readout : Readout s w s.κ where
  agree := P.agree
  additive := P.additive
  cont := P.cont
  decay := by
    intro d
    obtain ⟨K,hk,h⟩ := P.strip.weighted d
    exact ⟨K,hk,Eventually.of_forall fun t j =>
      (StripTrace.value_bound (h t).1 j).trans (h t).2⟩

omit [CompleteSpace X] in
include P in
theorem residual (d : Y) :
    ∀ᶠ z in atTop, ∀ x, HasDerivAt
      (fun t => w x t - b.read (b.τ t (s.h + s.emb d)) x)
      (-(S.ev x (S.data (traceGraph s d) z).2.1)) z := by
  obtain ⟨_,_,h⟩ := P.strip.weighted d
  obtain ⟨M,hM⟩ := eventually_atTop.1 P.agree
  filter_upwards [eventually_gt_atTop M] with z hz
  intro x
  apply ((h z).1.rep.slope x).neg.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hz] with t h
  have ht := hM t (le_of_lt h)
  simp [P.additive,ht,traceGraph]

def tail (U : Centre S b) (f : ScalarFlow b.F) : TailEstimates s w where
  T := P.T
  K := P.K
  κ := s.κ
  hk := s.hκ
  sameWeight := rfl
  positive := P.positive
  nonlinear := P.nonlinear
  low := P.low
  fzero := by
    have h : f.H 0 (0^2) = 2*b.F (0,0) := f.link.self_of_nhds
    rw [zero_pow (by decide),f.h0] at h
    linarith
  cf := U.df.continuousAt
  graph := U.slope
  traces := by
    intro d
    obtain ⟨K,hk,h⟩ := P.strip.weighted d
    let L := max ‖P.proj‖ 1
    refine ⟨L*K,?_⟩
    filter_upwards [P.residual d] with z hz
    let p := S.data (traceGraph s d) z
    have bound : L*‖p‖ ≤ L*K*Real.exp (-s.κ*z) := by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (h z).2 (le_trans zero_le_one (le_max_right _ _))
    have proj (e : E) (he : ‖e‖ ≤ ‖p‖) : |P.proj e| ≤ L*K*Real.exp (-s.κ*z) := by
      rw [← Real.norm_eq_abs]
      exact ((P.proj.le_opNorm e).trans (mul_le_mul (le_max_left _ _) he (norm_nonneg _)
        (le_trans zero_le_one (le_max_right _ _)))).trans bound
    have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def p];exact le_max_left _ _
    have h2 : ‖p.2.1‖ ≤ ‖p‖ := by
      rw [Prod.norm_def p,Prod.norm_def p.2];exact le_max_of_le_right (le_max_left _ _)
    have i := P.increment d z
    rw [← Prod.fst_sub,← Prod.snd_sub,i]
    refine ⟨proj _ h1,proj _ h2,fun j => ⟨_,?_,hz j⟩⟩
    rw [abs_neg]
    exact ((S.bound j _).trans h2).trans ((le_mul_of_one_le_left (norm_nonneg _)
      (le_max_right _ _)).trans bound)
end Background
end BartnikCheck
