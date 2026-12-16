import BartnikCheck.Positive
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X W Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W] [CompleteSpace X]
    {b : Bilateral X W Γ} {S : Sections Γ E}

/-- Weight-loss estimate: weakSize evaluates the forcing at twice the
original weight. The inverse followed by a fixed local trace is bounded
in this weaker norm. No same-weight quadratic estimate is required. -/
structure Initial (S : Sections Γ E) (b : Bilateral X W Γ) where
  read : X →+ E × ℝ
  eval : ∀ x, S.slice (read x).1 = b.read x
  acc : ∀ x, (read x).2 = b.accel x
  m : E
  mn : ℝ
  pos : 0 < mn
  lower : ∀ j, mn ≤ S.ev j m
  hom : ∀ p, read (b.H p) = (p.1 • m,0)
  const0 : b.N 0 = 0
  init0 : b.init 0 = 0
  B : ℝ
  hb : 0 < B
  sizeH : ∀ p, dist (b.H p) (b.H 0) ≤ B*‖p‖
  weakSize : W → ℝ
  quadratic : ∀ x, weakSize (b.N x) ≤ B*‖x‖^2
  lin : ∀ y, ‖read (b.L y)‖ ≤ B*weakSize y
  smoothU : ContDiffAt ℝ 3 (fun p => (read (b.core p)).1) 0
  smoothF : ContDiffAt ℝ 2 b.F 0

namespace Initial
variable (I : Initial S b)
def linPart : PhasePair →L[ℝ] E × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight I.m).prod 0

include I in
theorem origin : b.core 0 = 0 := by
  rw [← I.init0]
  exact b.identify (by rw [map_zero,I.const0])

theorem size (p : PhasePair) :
    ‖b.core p‖ ≤ I.B/(1-b.C*b.ε)*‖p‖ := by
  have h := (b.dependence p 0).trans (I.sizeH p)
  rw [I.origin,dist_zero_right] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr b.small),mul_comm]
  exact h

theorem first : HasFDerivAt (fun p => I.read (b.core p)) I.linPart 0 := by
  have hb := I.hb
  let L := I.B/(1-b.C*b.ε)
  let K := I.B*I.B*L^2
  have hl : 0 < L := div_pos hb (sub_pos.mpr b.small)
  have hk : 0 < K := by unfold K;positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:PhasePair) (div_pos hc hk)] with p hp
  rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hk] at hp
  have fixed : b.H p + b.L (b.N (b.core p)) = b.core p :=
    (b.contraction p).fixedPoint_isFixedPt
  have eq : I.read (b.core p) - I.linPart p = I.read (b.L (b.N (b.core p))) := by
    have a := congrArg I.read fixed
    rw [map_add,I.hom] at a
    rw [← a,add_comm,show I.linPart p = (p.1 • I.m,0) from rfl,add_sub_cancel_right]
  simp only [zero_add,I.origin,map_zero,sub_zero,eq]
  calc
    _ ≤ I.B*I.weakSize (b.N (b.core p)) := I.lin _
    _ ≤ I.B*(I.B*(L*‖p‖)^2) := mul_le_mul_of_nonneg_left
      ((I.quadratic _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (I.size p) 2) hb.le)) hb.le
    _ = ‖p‖*K*‖p‖ := by unfold K;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)

def centre : Centre S b where
  u p := (I.read (b.core p)).1
  m := I.m
  mn := I.mn
  positive := I.pos
  lower := I.lower
  value := by simp [I.origin]
  tangent := by
    intro p
    have d := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp (0:PhasePair) I.first
    exact DFunLike.congr_fun d.fderiv p
  du := I.smoothU
  df := I.smoothF
  zero := by
    have d := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp (0:PhasePair) I.first
    exact d.congr_of_eventuallyEq (Eventually.of_forall fun p => (I.acc _).symm)
  trace := Eventually.of_forall fun _ => I.eval _
end Initial
end BartnikCheck
