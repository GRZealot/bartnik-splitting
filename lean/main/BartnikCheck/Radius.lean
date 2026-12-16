import BartnikCheck.Motion
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}
variable {S : Sections Γ E}

theorem shrink_zone {F : PhasePair → ℝ} (g : ScalarFlow F)
    (cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => g.J p.1 p.2.1 p.2.2) 0)
    (df : HasFDerivAt F (0 : PhasePair →L[ℝ] ℝ) 0)
    {P : PhasePair → Prop} (hp : ∀ᶠ p in 𝓝 (0:PhasePair), P p) :
    ∃ ρ > (0:ℝ), (∀ p, zone ρ p → P p) ∧
      (∀ x : ℝ, |x| ≤ ρ → |g.G x| ≤ x^2/4) ∧
      ∀ x A u : ℝ, |x| ≤ ρ → |A| ≤ ρ → |u| ≤ 2*ρ^2 → g.J x A u ∈ Icc (1/2) 2 := by
  obtain ⟨r,hr,ri⟩ := Metric.eventually_nhds_iff.mp hp
  obtain ⟨s,hs,si⟩ := Metric.eventually_nhds_iff.mp (g.flat_near cj df)
  obtain ⟨t,ht,ti⟩ := Metric.eventually_nhds_iff.mp (g.jac_near cj)
  let ρ := min (min (r/4) (s/2)) (min (t/4) 1)
  have h : 0 < ρ := by unfold ρ;positivity
  have inn : ρ ≤ min (min (r/4) (s/2)) (min (t/4) 1) := le_rfl
  simp only [le_min_iff] at inn
  refine ⟨ρ,h,?_,?_,?_⟩
  · intro p hz
    apply ri
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    have v : |p.2| ≤ 2*ρ := by
      apply le_of_sq_le_sq _ (by linarith)
      rw [sq_abs];linarith [hz.2]
    exact max_lt (by linarith [inn.1.1,hz.1]) (by linarith [inn.1.1])
  · intro x hx
    exact si (by rw [Real.dist_eq,sub_zero];linarith [inn.1.2])
  · intro x A u hx ha hu
    apply ti (y:=(x,A,u))
    simp only [dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (by linarith [inn.2.1])
      (max_lt (by linarith [inn.2.1]) (by nlinarith [inn.2.1,inn.2.2]))

structure Patch (U : Centre S b) (f : ScalarFlow b.F) (D : Set PhasePair) (μ R : ℝ) where
  B : PhaseBox f
  stab : Stability b B.ρ μ
  chart : ∀ p, zone B.ρ p → p ∈ D
  environment : ∀ p, zone B.ρ p → ∀ᶠ q in 𝓝 p, U.smooth q
  small : ∀ p, zone B.ρ p → ‖prolong b.F U.u p‖ ≤ R/8
  compare : ∀ p q, zone B.ρ p → zone B.ρ q →
    ‖prolong b.F U.u p - prolong b.F U.u q‖ ≤ stab.C*dist p q

namespace Centre
variable (U : Centre S b)
include U in
theorem force_lip {μ N : ℝ} (hμ : 0 < μ) (hn : 0 < N) :
    ∃ V ∈ 𝓝 (0 : PhasePair), ∀ p ∈ V, ∀ q ∈ V, N*|b.F p-b.F q| ≤ μ*dist p q := by
  let k : NNReal := ⟨μ/N,(div_pos hμ hn).le⟩
  have small : ‖fderiv ℝ b.F 0‖₊ < k := by
    rw [U.zero.fderiv,nnnorm_zero]
    exact show (0:ℝ) < μ/N from div_pos hμ hn
  obtain ⟨V,hv,lip⟩ := (U.df.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).exists_lipschitzOnWith_of_nnnorm_lt k small
  refine ⟨V,hv,?_⟩
  intro p hp q hq
  have e : dist (b.F p) (b.F q) ≤ μ/N*dist p q := lip.dist_le_mul p hp q hq
  rw [Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ hn] at e
  rw [mul_comm N];exact e

theorem make_patch (f : ScalarFlow b.F)
    (cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => f.J p.1 p.2.1 p.2.2) 0)
    {D : Set PhasePair} (hd : D ∈ 𝓝 (0:PhasePair)) {μ R : ℝ} (hμ : 0 < μ) (hr : 0 < R) :
    Nonempty (Patch U f D μ R) := by
  let N := max 1 (1/μ)
  have hn : 1 ≤ N := le_max_left _ _
  have ratio : 1 ≤ μ*N := by rw [mul_comm,← div_le_iff₀ hμ];exact le_max_right _ _
  obtain ⟨V,hv,force⟩ := U.force_lip hμ (zero_lt_one.trans_le hn)
  let W := prolong b.F U.u
  have cw : ContDiffAt ℝ 1 W 0 := prolong_smooth U.df U.du
  obtain ⟨K,A,ha,lip⟩ := cw.exists_lipschitzOnWith
  have sm : ∀ᶠ p in 𝓝 (0:PhasePair), ‖W p‖ < R/8 :=
    cw.continuousAt.norm.eventually (gt_mem_nhds (by
      change ‖prolong b.F U.u 0‖ < R/8;rw [U.at_zero f,norm_zero];linarith))
  have near := (eventually_mem_set.mpr hd).and ((eventually_mem_set.mpr hv).and
    ((eventually_mem_set.mpr ha).and (sm.and (U.smooth_near.and (U.remainder.and f.link)))))
  obtain ⟨ρ,hρ,h,flat,jac⟩ := shrink_zone f cj U.zero near
  have env := fun p hp => (h p hp).2.2.2.2.1
  let B : PhaseBox f := {
    ρ := ρ
    γ := U.mn/2
    m := S.slice U.m
    L := ‖U.m‖
    small := hρ
    pos := half_pos U.positive
    flat := flat
    jac := jac
    link := fun p hp => (h p hp).2.2.2.2.2.2
    cont := fun x hx => ((env (x,0) ⟨hx,by
      change (0:ℝ)^2 ≤ 4*ρ^2;linarith [sq_nonneg ρ]⟩).self_of_nhds.1).continuousAt
    mode := fun j => ⟨by change 2*(U.mn/2) ≤ S.ev j U.m;linarith [U.lower j],
      (le_abs_self _).trans (S.bound j U.m)⟩
    tangent := fun p hp => (h p hp).2.2.2.2.2.1 }
  let C := max 1 (K:ℝ)
  have wc : ∀ p q, zone ρ p → zone ρ q → ‖W p-W q‖ ≤ C*dist p q := by
    intro p q hp hq
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul p (h p hp).2.2.1 q (h q hq).2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have graph : ∀ p q, zone ρ p → zone ρ q → ∀ j,
      |b.U p j-b.U q j| ≤ C*dist p q := by
    intro p q hp hq j
    rw [← (env p hp).self_of_nhds.2.2,← (env q hq).self_of_nhds.2.2]
    unfold Sections.slice
    rw [← map_sub]
    apply (S.bound j _).trans
    exact (le_max_left ‖U.u p-U.u q‖ ‖(W p-W q).2‖).trans (wc p q hp hq)
  let stab : Stability b B.ρ μ :=
    ⟨N,C,hn,le_max_left _ _,hμ,ratio,fun p q hp hq => force p (h p hp).2.1 q (h q hq).2.1,graph⟩
  exact ⟨⟨B,stab,fun p hp => (h p hp).1,env,fun p hp => (h p hp).2.2.2.1.le,wc⟩⟩
end Centre
end BartnikCheck
