import BartnikCheck.Remainder
import BartnikCheck.Initial
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X W Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
    [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X]
    [TopologicalSpace Γ] {b : Bilateral X W Γ} {s : OneSide b Y B}
    {Q : Graph Γ → Graph Γ} {S : Sections Γ E} {D : CylinderLaw S V Q}
    {w : Graph Γ} {flow : ScalarFlow b.F}

/-- Integration against the positive adjoint density. Additivity is
required only for the actual continuous integrands. -/
structure DualDensity (D : CylinderLaw S V Q) where
  avg : (Γ → ℝ) → ℝ
  proj : E →L[ℝ] ℝ
  mass : ℝ
  hm : 0 < mass
  eval : ∀ u, avg (S.slice u) = proj u
  positive : ∀ g, Continuous g → (∀ x, 0 < g x) → 0 < avg g
  bound : ∀ g, Continuous g → ∀ K : ℝ, (∀ x, |g x| ≤ K) → |avg g| ≤ mass*K
  null : ∀ u, avg (fun j => D.L j u) = 0
  minus : ∀ u e, avg (fun j => S.ev j u-D.L j e) =
    avg (S.slice u)-avg (fun j => D.L j e)
  cont : ∀ u, Continuous (S.slice u) ∧ Continuous (fun j => D.L j u)

structure OriginData (s : OneSide b Y B) (w : Graph Γ) (flow : ScalarFlow b.F)
    (D : CylinderLaw S V Q) where
  initial : Initial S b
  cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => flow.J p.1 p.2.1 p.2.2) 0
  remove : ∀ᶠ p in 𝓝 (0:PhasePair), ∀ j,
    Q (fun x t => b.read (b.τ t (b.core p)) x) j 0 = 0
  P : DualDensity D
  strip : StripTrace s S
  shift : ∀ d : Y, ∀ z, (coords b (s.h+s.emb d) z).1 - (coords b s.h z).1 =
    P.proj (S.data (traceGraph s d) z).1
  agree : ∀ᶠ t in atTop, b.read (b.τ t s.h) = fun x => w x t
  additive : ∀ x y t j, b.read (b.τ t (x+y)) j =
    b.read (b.τ t x) j + b.read (b.τ t y) j
  cont : ∀ x, Joint (fun j t => b.read (b.τ t x) j)
  low : Tendsto (coords b s.h) atTop (𝓝 (0,0))
  real : ∀ᶠ z in atTop, S.good D.r w z ∧ (∀ j, Q w j z = 0) ∧
    (coords b s.h z).1 = P.proj (S.data w z).1 ∧
    b.accel (b.τ z s.h) = P.proj (S.data w z).2.2
  interior : (∀ᶠ z in atTop, ∀ x, 0 < w x z) → ∃ A > (0:ℝ),
    ∀ᶠ z in atTop, ∀ j, ‖D.slot j (S.data w z)‖ ≤ A*(coords b s.h z).1

namespace OriginData
variable (I : OriginData s w flow D)
theorem increment (d : Y) (z : ℝ) :
    coords b (s.h+s.emb d) z - coords b s.h z =
      (I.P.proj (S.data (traceGraph s d) z).1,I.P.proj (S.data (traceGraph s d) z).2.1) := by
  apply Prod.ext (I.shift d z)
  have dd := (b.d1 (s.h+s.emb d) z).sub (b.d1 s.h z)
  obtain ⟨_,_,h⟩ := I.strip.weighted d
  obtain ⟨a,u,e,eq,rep⟩ := (h z).1.rep
  rw [← eq]
  apply dd.unique
  apply (I.P.proj.hasFDerivAt.comp_hasDerivAt z rep.self_of_nhds.2.1).congr_of_eventuallyEq
  filter_upwards [rep.eventually_nhds] with t ht
  have p : S.Represents (traceGraph s d) t (a t,u t,e t) := ⟨a,u,e,rfl,ht⟩
  exact (I.shift d t).trans (congrArg (fun y : Triple E => I.P.proj y.1) p.result.2)

include I
theorem positive : ∀ᶠ t in atTop, (∀ x, 0 < w x t) → 0 < (coords b s.h t).1 := by
  filter_upwards [I.real] with t h
  intro pos
  rw [h.2.2.1,← I.P.eval]
  apply I.P.positive _ (I.P.cont _).1
  rw [← h.1.1.rep.slice_eq]
  exact pos

theorem quadratic (pos : ∀ᶠ z in atTop, ∀ x, 0 < w x z) :
    ∃ K > (0:ℝ), ∀ᶠ z in atTop, |b.accel (b.τ z s.h)| ≤ K*(coords b s.h z).1^2 := by
  obtain ⟨r,hr,C,hc,h⟩ := D.error_control
  obtain ⟨A,ha,ha'⟩ := I.interior pos
  have decay : Tendsto (fun z => A*(coords b s.h z).1) atTop (𝓝 0) := by
    simpa using (((continuous_fst.tendsto _).comp I.low).const_mul A)
  refine ⟨I.P.mass*C*A^2,by have := I.P.hm;positivity,?_⟩
  filter_upwards [I.real,ha',decay.eventually (gt_mem_nhds hr)] with z hz az small
  let p := S.data w z
  have est := I.P.bound (fun j => S.ev j p.2.2-D.L j p.1)
    ((I.P.cont p.2.2).1.sub (I.P.cont p.1).2) (C*(A*(coords b s.h z).1)^2) (by
      intro j
      exact (h w z hz.1 j (hz.2.1 j) ((az j).trans_lt small)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (az j) 2) hc.le))
  rw [I.P.minus,I.P.null,sub_zero,I.P.eval] at est
  rw [hz.2.2.2]
  exact est.trans (le_of_eq (by ring))

theorem build (Z : ℝ) : ∃ data : CylinderData s w flow D, Z ≤ data.bg.T := by
  have estimate : ∃ K : ℝ, ∀ᶠ z in atTop, (∀ᶠ t in atTop, ∀ x, 0 < w x t) →
      b.accel (b.τ z s.h) ≤ K*(coords b s.h z).1^2 := by
    by_cases h : ∀ᶠ t in atTop, ∀ x, 0 < w x t
    · obtain ⟨K,_,ev⟩ := I.quadratic h
      exact ⟨K,ev.mono fun _ e _ => (le_abs_self _).trans e⟩
    · exact ⟨0,Eventually.of_forall fun _ p => (h p).elim⟩
  obtain ⟨K,h⟩ := estimate
  obtain ⟨T,ht⟩ := eventually_atTop.1 ((eventually_ge_atTop Z).and (I.positive.and h))
  let bg : Background s S w :=
    ⟨T,K,fun z hz => (ht z hz).2.1,
      fun p z hz => (ht z hz).2.2 (eventually_atTop.2 ⟨T,p⟩),
      I.low,I.strip,I.P.proj,I.increment,I.agree,I.additive,I.cont⟩
  exact ⟨⟨I.initial.centre,(I.P.cont _).1,I.cj,bg,I.remove,I.real.mono fun _ e => e.2.1⟩,
    (ht T le_rfl).1⟩
end OriginData
end BartnikCheck
