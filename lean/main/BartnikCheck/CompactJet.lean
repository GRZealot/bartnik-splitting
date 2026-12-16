import BartnikCheck.Radius
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem near_norm {f : V → E} {x : V} (h : ContinuousAt f x) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 :=
  h.norm.eventually (gt_mem_nhds (by linarith))

theorem uniform_second {K : Set V} (hk : IsCompact K) {φ : V → ℝ}
    (sm : ∀ v ∈ K, ContDiffAt ℝ 2 φ v) :
    ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ v ∈ K, ∀ u, dist u v < r →
      ContDiffAt ℝ 2 φ u ∧ ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ C := by
  let P := fun (s : Set V) => ∃ r > (0:ℝ), ∃ C > (0:ℝ), ∀ v ∈ s, ∀ u, dist u v < r →
    ContDiffAt ℝ 2 φ u ∧ ‖fderiv ℝ (fderiv ℝ φ) u‖ ≤ C
  apply hk.induction_on (p:=P)
  · exact ⟨1,one_pos,1,one_pos,fun _ h => h.elim⟩
  · rintro s t sub ⟨r,hr,C,hC,h⟩
    exact ⟨r,hr,C,hC,fun v hv => h v (sub hv)⟩
  · rintro s t ⟨r,hr,C,hC,h⟩ ⟨l,hl,D,hD,k⟩
    refine ⟨min r l,lt_min hr hl,max C D,hC.trans_le (le_max_left _ _),?_⟩
    rintro v (hv|hv) u hu
    · obtain ⟨a,b⟩ := h v hv u (lt_min_iff.mp hu).1
      exact ⟨a,b.trans (le_max_left _ _)⟩
    · obtain ⟨a,b⟩ := k v hv u (lt_min_iff.mp hu).2
      exact ⟨a,b.trans (le_max_right _ _)⟩
  · intro x hx
    let B := fderiv ℝ (fderiv ℝ φ)
    have c : ContinuousAt B x :=
      (((sm x hx).fderiv_right (m:=1) (by decide)).fderiv_right (m:=0) (by decide)).continuousAt
    have small := near_norm (f:=B) c
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (((sm x hx).eventually (by decide)).and small)
    have e := half_pos hr
    refine ⟨Metric.ball x (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x e),
      r/2,e,‖B x‖+1,by positivity,?_⟩
    intro v hv u hu
    have d := h (y:=u) ((dist_triangle u v x).trans_lt (by
      rw [Metric.mem_ball] at hv;linarith))
    exact ⟨d.1,d.2.le⟩

def pull (φ : V → ℝ) (p : V) (L : E →L[ℝ] V) (u : E) := φ (p + L u)

theorem pull_diff {φ : V → ℝ} {p : V} {L : E →L[ℝ] V} {u : E}
    (sm : ContDiffAt ℝ 2 φ (p+L u)) :
    ContDiffAt ℝ 2 (pull φ p L) u ∧
    fderiv ℝ (pull φ p L) u = (fderiv ℝ φ (p+L u)).comp L := by
  have lin : ContDiffAt ℝ 2 (fun v => p+L v) u :=
    contDiffAt_const.add L.contDiff.contDiffAt
  exact ⟨sm.comp u lin,((sm.differentiableAt (by decide)).hasFDerivAt.comp u
    (L.hasFDerivAt.const_add p)).fderiv⟩

theorem pull_second {φ : V → ℝ} {p : V} {L : E →L[ℝ] V} {u : E}
    (sm : ContDiffAt ℝ 2 φ (p+L u)) {C M : ℝ} (hc : 0 ≤ C) (hl : ‖L‖ ≤ M)
    (bound : ‖fderiv ℝ (fderiv ℝ φ) (p+L u)‖ ≤ C) :
    ‖fderiv ℝ (fderiv ℝ (pull φ p L)) u‖ ≤ C*M*M := by
  let B := fderiv ℝ (fderiv ℝ φ) (p+L u)
  have h := ((sm.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)).hasFDerivAt.comp u
    (L.hasFDerivAt.const_add p)
  have e : fderiv ℝ (pull φ p L) =ᶠ[𝓝 u]
      fun y => (fderiv ℝ φ (p+L y)).comp L := by
    filter_upwards [(L.hasFDerivAt.const_add p).continuousAt.eventually
      (sm.eventually (by decide))] with y hy
    exact (pull_diff hy).2
  let T := (ContinuousLinearMap.compL ℝ E V ℝ).flip L
  have d : HasFDerivAt (fderiv ℝ (pull φ p L)) (T.comp (B.comp L)) u :=
    (T.hasFDerivAt.comp u h).congr_of_eventuallyEq e
  have hm := (norm_nonneg L).trans hl
  rw [d.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(B (L v)).comp L‖ ≤ _
  apply ((B (L v)).opNorm_comp_le L).trans
  have b : ‖B (L v)‖ ≤ C*(M*‖v‖) := (B.le_opNorm _).trans
    (mul_le_mul bound ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
      (norm_nonneg _) hc)
  apply (mul_le_mul b hl (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)
end BartnikCheck
