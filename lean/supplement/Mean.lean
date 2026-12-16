import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
open MeasureTheory Set Metric
noncomputable section
namespace Key
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [PreconnectedSpace X]

/-- Quantitative local L¹ weak Harnack on the fixed volume. The same
constant and radius bound work at every centre on a sufficiently late tail. -/
def Harnack (μ : Measure X) (g : X → ℝ) :=
  ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ p : X, ∀ r ∈ Ioo (0:ℝ) r₀,
    IntegrableOn g (ball p r) μ ∧
    ∀ y ∈ ball p (r/2), (∫ x in ball p r, g x ∂μ) ≤ C * μ.real (ball p r) * g y

theorem all_or_none {g : X → ℝ} (h : Harnack μ g)
    (cg : Continuous g) (nn : ∀ x, 0 ≤ g x) :
    (∀ x, g x = 0) ∨ (∀ x, 0 < g x) := by
  obtain ⟨C,R,_,hR,mean⟩ := h
  have op : IsOpen {x | g x = 0} := by
    apply isOpen_iff.mpr
    intro p hp
    change g p = 0 at hp
    let r := R/2
    have pr : 0 < r := half_pos hR
    refine ⟨r,pr,?_⟩
    obtain ⟨integ,est⟩ := mean p r ⟨pr,half_lt_self hR⟩
    have up := est p (mem_ball_self (half_pos pr))
    rw [hp,mul_zero] at up
    intro q hq
    change g q = 0
    by_contra nz
    have mass : 0 < μ.restrict (ball p r) (Function.support g) := by
      rw [Measure.restrict_apply' measurableSet_ball]
      exact (cg.isOpen_support.inter isOpen_ball).measure_pos μ ⟨q,nz,hq⟩
    exact up.not_gt ((integral_pos_iff_support_of_nonneg nn integ).mpr mass)
  by_cases ex : ∃ x, g x = 0
  · left
    have eq := (show IsClopen {x | g x = 0} from ⟨isClosed_eq cg continuous_const,op⟩).eq_univ ex
    intro x
    exact show x ∈ {x | g x = 0} by rw [eq]; exact mem_univ _
  · exact Or.inr (fun x => lt_of_le_of_ne (nn x) (fun e => ex ⟨x,e.symm⟩))

theorem strict_tail {u w v : X → ℝ}
    (cu : Continuous u) (cw : Continuous w) (cv : Continuous v)
    (order : ∀ x, 0 ≤ u x ∧ u x ≤ w x ∧ w x ≤ v x ∧ u x < v x)
    (pos : ∃ x, 0 < u x) (a : Harnack μ w)
    (b : Harnack μ (w-u)) (c : Harnack μ (v-w)) :
    (∀ x, 0 < w x) ∧ ((∀ x, u x < w x) ∨ (∀ x, w x < v x)) ∧
    ((∀ x, u x = w x) ∨ (∀ x, u x < w x)) ∧
    ((∀ x, w x = v x) ∨ (∀ x, w x < v x)) := by
  obtain ⟨p,hp⟩ := pos
  have pw := (all_or_none a cw (fun x => (order x).1.trans (order x).2.1)).resolve_left
    (fun e => (hp.trans_le (order p).2.1).ne' (e p))
  have lo := all_or_none b (cw.sub cu) (fun x => sub_nonneg.mpr (order x).2.1)
  have hi := all_or_none c (cv.sub cw) (fun x => sub_nonneg.mpr (order x).2.2.1)
  simp only [Pi.sub_apply,sub_eq_zero,sub_pos] at lo hi
  refine ⟨pw,?_,lo.imp_left (fun e x => (e x).symm),hi.imp_left (fun e x => (e x).symm)⟩
  rcases lo with e|lt
  · right
    intro x
    rw [e x]
    exact (order x).2.2.2
  · exact Or.inl lt
#print axioms strict_tail
end Key
