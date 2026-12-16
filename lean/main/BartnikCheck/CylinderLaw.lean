import BartnikCheck.CompactJet
open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Γ : Type*} {S : Sections Γ E} {Q : Graph Γ → Graph Γ}

/-- In a local frame V contains coefficient parameters and graph data.
P extracts the Hessian. A already carries the minus sign. W is the
normalization of the null normal. The slot maps need only be bounded. -/
structure CylinderLaw (S : Sections Γ E) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Graph Γ → Graph Γ) where
  K : Set V
  compact : IsCompact K
  origin : Γ → V
  mem : ∀ j, origin j ∈ K
  slot : Γ → Triple E →L[ℝ] V
  M : ℝ
  hm : 0 < M
  size : ∀ j, ‖slot j‖ ≤ M
  P : V →L[ℝ] V
  A : V → V →L[ℝ] ℝ
  B : V → ℝ
  W : V → ℝ
  smooth : ∀ x ∈ K, ContDiffAt ℝ 2 A x ∧ ContDiffAt ℝ 2 B x ∧
    ContDiffAt ℝ 2 W x ∧ W x = 1
  hess0 : ∀ j, P (origin j) = 0
  base0 : ∀ j, B (origin j) = 0
  axial : ∀ j v w, A (origin j) (P (slot j (0,v,w))) = -S.ev j w
  even : ∀ j v w, ∀ᶠ t : ℝ in 𝓝 0,
    B (origin j + t • slot j (0,v,w)) = B (origin j + t • (-slot j (0,v,w)))
  r : ℝ
  hr : 0 < r
  equation : ∀ g z, S.good r g z → ∀ j,
    let y := origin j + slot j (S.data g z)
    Q g j z = (A y (P y) + B y)/W y

namespace CylinderLaw
variable (D : CylinderLaw S V Q)
def φ (v : V) := (D.A v (D.P v)+D.B v)/D.W v
def q (j : Γ) := pull D.φ (D.origin j) (D.slot j)
def total (j : Γ) : Triple E →L[ℝ] ℝ :=
  (((D.A (D.origin j)).comp D.P) + fderiv ℝ D.B (D.origin j)).comp (D.slot j)
def L (j : Γ) := (D.total j).comp (ContinuousLinearMap.inl ℝ E (E × E))

theorem even_kills {B : V → ℝ} {p v : V}
    (h : DifferentiableAt ℝ B p)
    (ev : ∀ᶠ t : ℝ in 𝓝 0, B (p + t • v) = B (p + t • (-v))) :
    fderiv ℝ B p v = 0 := by
  have alongLine : ∀ u : V, HasDerivAt (fun t : ℝ => B (p+t • u)) (fderiv ℝ B p u) 0 := by
    intro u
    have d : HasDerivAt (fun t : ℝ => p+t • u) u 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
    have hp : HasFDerivAt B (fderiv ℝ B p) (p+(0:ℝ) • u) := by
      simpa using h.hasFDerivAt
    exact hp.comp_hasDerivAt _ d
  have eq := (alongLine v).unique ((alongLine (-v)).congr_of_eventuallyEq ev)
  rw [map_neg] at eq;linarith

theorem split_linear (j : Γ) (h : Triple E) :
    D.total j h = D.L j h.1 - S.ev j h.2.2 := by
  have eq : D.total j (0,h.2.1,h.2.2) = -S.ev j h.2.2 := by
    have bd := (D.smooth _ (D.mem j)).2.1.differentiableAt (by decide)
    change D.A _ (D.P (D.slot j (0,h.2.1,h.2.2))) +
      fderiv ℝ D.B _ (D.slot j (0,h.2.1,h.2.2)) = _
    rw [D.axial,even_kills bd (D.even _ _ _),add_zero]
  have e : (h.1,(0,0)) + ((0,h.2.1,h.2.2) : Triple E) = h := by
    ext <;> simp
  have v := congrArg (D.total j) e
  rw [map_add,eq] at v
  exact v.symm.trans (by rw [sub_eq_add_neg];rfl)

theorem smooth_phi (x : V) (hx : x ∈ D.K) : ContDiffAt ℝ 2 D.φ x := by
  obtain ⟨a,b,w,e⟩ := D.smooth x hx
  exact ((a.clm_apply D.P.contDiff.contDiffAt).add b).div w (by rw [e];norm_num)

theorem normalize (p : V) (hp : p ∈ D.K) (h : D.P p = 0) (b0 : D.B p = 0) (v : V) :
    fderiv ℝ D.φ p v = D.A p (D.P v) + fderiv ℝ D.B p v := by
  obtain ⟨a,b,w,e⟩ := D.smooth p hp
  let line := fun t : ℝ => p + t • v
  have der : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have start : line 0 = p := by simp [line]
  have ad := ((a.differentiableAt (by decide)).hasFDerivAt)
  have bd := (b.differentiableAt (by decide)).hasFDerivAt
  have wd := (w.differentiableAt (by decide)).hasFDerivAt
  have dd := ((D.smooth_phi p hp).differentiableAt (by decide)).hasFDerivAt
  rw [← start] at ad bd wd dd
  have left := (dd.comp_hasDerivAt 0 der).mul (wd.comp_hasDerivAt 0 der)
  have right := ((ad.comp_hasDerivAt 0 der).clm_apply
    (D.P.hasFDerivAt.comp_hasDerivAt 0 der)).add (bd.comp_hasDerivAt 0 der)
  have eq : (D.φ ∘ line)*(D.W ∘ line) =ᶠ[𝓝 0]
      (fun y => D.A (line y) (D.P (line y))) + D.B ∘ line := by
    have ne : D.W (line 0) ≠ 0 := by rw [start,e];norm_num
    filter_upwards [(wd.comp_hasDerivAt 0 der).continuousAt.eventually
      (eventually_ne_nhds ne)] with t ht
    exact div_mul_cancel₀ _ ht
  have uv := left.unique (right.congr_of_eventuallyEq eq)
  have val : D.φ p = 0 := by simp [φ,h,b0]
  simpa only [Function.comp_apply,start,e,val,h,map_zero,mul_one,zero_mul,add_zero,zero_add] using uv

theorem linearized (j : Γ) (v : Triple E) :
    fderiv ℝ (D.q j) 0 v = D.L j v.1 - S.ev j v.2.2 := by
  have h : ContDiffAt ℝ 2 D.φ (D.origin j + D.slot j 0) := by
    rw [map_zero,add_zero];exact D.smooth_phi _ (D.mem j)
  unfold q
  rw [(pull_diff h).2,ContinuousLinearMap.comp_apply,map_zero,add_zero,
    D.normalize _ (D.mem j) (D.hess0 j) (D.base0 j)]
  exact D.split_linear j v

theorem uniform :
    ∃ r > (0:ℝ), r ≤ D.r ∧ ∃ C > (0:ℝ), ∀ j p, ‖p‖ < r →
      ContDiffAt ℝ 2 (D.q j) p ∧ ‖fderiv ℝ (fderiv ℝ (D.q j)) p‖ ≤ C := by
  obtain ⟨r,hr,C,hc,h⟩ := uniform_second D.compact D.smooth_phi
  refine ⟨min D.r (r/D.M),lt_min D.hr (div_pos hr D.hm),min_le_left _ _,
    C*D.M*D.M,mul_pos (mul_pos hc D.hm) D.hm,?_⟩
  intro j p hp
  have d : dist (D.origin j+D.slot j p) (D.origin j) < r := by
    rw [dist_eq_norm,add_sub_cancel_left]
    have l := (lt_div_iff₀ D.hm).mp (lt_min_iff.mp hp).2
    apply lt_of_le_of_lt ((D.slot j).le_opNorm _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (D.size j) (norm_nonneg _))
      (by rw [mul_comm];exact l)
  obtain ⟨sm,b⟩ := h _ (D.mem j) _ d
  exact ⟨(pull_diff sm).1,pull_second sm hc.le (D.size j) b⟩

theorem equation_exists : ∃ A : Equation S Q, A.L = D.L ∧ A.r ≤ D.r := by
  obtain ⟨r,hr,le,C,hc,h⟩ := D.uniform
  exact ⟨⟨D.q,D.L,r,C,hr,hc.le,fun g z hz j =>
    D.equation g z ⟨hz.1,hz.2.trans_le le⟩ j,fun j p u => (h j p u).1,
    fun j p u => (h j p u).2,D.linearized⟩,rfl,le⟩
end CylinderLaw
end BartnikCheck
