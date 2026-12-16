import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open MeasureTheory Filter Topology Set
noncomputable section
namespace Key
variable {X : Type}  {h w : X → ℝ}

def band (h : X → ℝ) (R : ℝ) := h ⁻¹' Ioo R (2*R)
def cut (R t : ℝ) := max 0 (min 1 (2-t/R))
def slope (R t : ℝ) := if t ∈ Ioo R (2*R) then -(1/R) else 0
def mass (h w : X → ℝ) (R : ℝ) (x : X) := (cut R (h x)*w x)^2

/-- Values of E(αw,ρβw) after expanding height multipliers.
J is the shared principal cross term. L contains the derivative of ρ.
None of these coefficient fields depends on the cutoff radius. -/
structure Fields (X : Type) where
  base : X → ℝ
  J : X → ℝ
  L : X → ℝ
  B : X → ℝ
  D : X → ℝ

def Fields.eval (F : Fields X) (u a da b db : ℝ) (x : X) :=
  a*b*F.base x + (da*b+a*db)*F.J x +
  (da*b*F.L x + a*db*F.B x + da*db*F.D x)*u^2
def test (F : Fields X) (h w : X → ℝ) (R : ℝ) (x : X) :=
  F.eval (w x) (cut R (h x)) (slope R (h x)) (cut R (h x)) (slope R (h x)) x
def weak (F : Fields X) (h w : X → ℝ) (R : ℝ) (x : X) :=
  F.eval (w x) 1 0 (cut R (h x)^2) (2*cut R (h x)*slope R (h x)) x

theorem commute (F : Fields X) (h w : X → ℝ) (R : ℝ) (x : X) :
    test F h w R x - weak F h w R x =
    (slope R (h x)^2 * F.D x + cut R (h x)*slope R (h x)*(F.L x-F.B x))*w x^2 := by
  unfold test weak Fields.eval
  ring

theorem pointwise {R C ε : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (F : Fields X) (bound : ∀ x, F.D x ≤ C ∧ F.B x-F.L x ≤ C)
    (small : ∀ x, R ≤ h x → |w x| ≤ ε) :
    test F h w R - weak F h w R ≤
      (band h R).indicator (fun _ => (2*C/R)*ε^2) := by
  intro x
  rw [Pi.sub_apply,commute]
  by_cases inb : x ∈ band h R
  · rw [indicator_of_mem inb]
    change h x ∈ Ioo R (2*R) at inb
    have pos : 0 < R := by linarith
    have c : 0 ≤ cut R (h x) := le_max_left _ _
    have one : cut R (h x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have a := mul_le_mul_of_nonneg_left (bound x).1 (sq_nonneg (1/R))
    have b := mul_le_mul_of_nonneg_left (bound x).2 (mul_nonneg c (by positivity : 0 ≤ 1/R))
    have inv : 1/R ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    have k := mul_le_mul_of_nonneg_right inv (by positivity : 0 ≤ (1/R)*C)
    have l := mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (1/R)*C)
    simp only [slope,if_pos inb]
    apply le_trans (mul_le_mul_of_nonneg_right _ (sq_nonneg (w x)))
    · exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((small x inb.1.le).trans (le_abs_self ε)))
        (by positivity : 0 ≤ 2*C/R)
    · rw [show 2*C/R = 2*(1/R)*C by ring]
      linarith only [a,b,k,l]
  · rw [indicator_of_notMem inb]
    change h x ∉ Ioo R (2*R) at inb
    simp [slope,inb]

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
theorem annulus (F : Fields X) {R C V ε : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (bound : ∀ x, F.D x ≤ C ∧ F.B x-F.L x ≤ C)
    (ch : Continuous h) (vol : μ (band h R) ≠ ⊤) (size : μ.real (band h R) ≤ V*R)
    (it : Integrable (test F h w R) μ) (iw : Integrable (weak F h w R) μ)
    (small : ∀ x, R ≤ h x → |w x| ≤ ε) :
    (∫ x, test F h w R x ∂μ) - (∫ x, weak F h w R x ∂μ) ≤ V*(2*C)*ε^2 := by
  have ms : MeasurableSet (band h R) := (isOpen_Ioo.preimage ch).measurableSet
  have aux : Integrable ((band h R).indicator (fun _ => (2*C/R)*ε^2)) μ :=
    (integrable_indicator_iff ms).mpr (integrableOn_const vol)
  have m := integral_mono (it.sub iw) aux (pointwise hr hc F bound small)
  simp only [Pi.sub_apply,integral_sub it iw,integral_indicator ms,setIntegral_const,smul_eq_mul] at m
  have pos : 0 < R := by linarith
  refine m.trans ((mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (2*C/R)*ε^2)).trans ?_)
  exact le_of_eq (by field_simp)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem mass_mono {S R : ℝ} (hs : 0 < S) (le : S ≤ R) :
    mass h w S ≤ mass h w R := by
  intro x
  have hr := hs.trans_le le
  have mono : cut S (h x) ≤ cut R (h x) := by
    unfold cut
    by_cases a : 0 ≤ h x
    · exact max_le_max le_rfl (min_le_min le_rfl
        (sub_le_sub_left (div_le_div_of_nonneg_left a hs le) 2))
    · have u : h x/R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) hr.le
      exact max_le_max le_rfl ((min_le_left _ _).trans (le_min le_rfl (by linarith)))
  unfold mass
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) mono 2) (sq_nonneg _)

/-- On a fixed measure and with a single set of coefficient fields, an
arbitrary fixed core has positive mass if the continuous difference is nonzero. -/
theorem vanishing [μ.IsOpenPosMeasure] {F : Fields X} {C V k : ℝ}
    (hc : 0 ≤ C) (hk : 0 < k) (ch : Continuous h) (cw : Continuous w)
    (bound : ∀ x, F.D x ≤ C ∧ F.B x-F.L x ≤ C)
    (small : ∀ ε > (0:ℝ), ∃ M, ∀ x, M ≤ h x → |w x| ≤ ε)
    (bounds : ∀ᶠ R : ℝ in atTop,
      μ (band h R) ≠ ⊤ ∧ μ.real (band h R) ≤ V*R ∧
      Integrable (mass h w R) μ ∧ Integrable (test F h w R) μ ∧ Integrable (weak F h w R) μ ∧
      k*(∫ x, mass h w R x ∂μ) ≤ ∫ x, test F h w R x ∂μ ∧
      (∫ x, weak F h w R x ∂μ) ≤ 0) :
    ∀ x, w x = 0 := by
  intro x
  by_contra nz
  obtain ⟨S,⟨_,_,ig,_⟩,hs,high⟩ := (bounds.and ((eventually_gt_atTop 0).and
    (eventually_ge_atTop (h x)))).exists
  have eq : cut S (h x) = 1 := by
    have a : h x/S ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
    rw [cut,min_eq_left (by linarith : (1:ℝ) ≤ 2 - h x/S),max_eq_right zero_le_one]
  have cm : Continuous (mass h w S) :=
    ((continuous_const.max (continuous_const.min
      (continuous_const.sub (ch.div_const S)))).mul cw).pow 2
  have ps : 0 < ∫ p, mass h w S p ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero (x:=x) cm ig (fun _ => sq_nonneg _)
      (by simp [mass,eq,nz])
  have ct : ContinuousAt (fun e : ℝ => V*(2*C)*e^2) 0 :=
    continuousAt_const.mul (continuousAt_id.pow 2)
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, V*(2*C)*e^2 < k*(∫ p, mass h w S p ∂μ) :=
    (ct.eventually (gt_mem_nhds (by simpa using mul_pos hk ps))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,tiny⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ev).exists
  obtain ⟨M,tail⟩ := small e he
  obtain ⟨R,⟨vol,size,im,it,iw,lower,upper⟩,one,le,big⟩ := (bounds.and
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop S).and (eventually_ge_atTop M)))).exists
  have err := annulus F one hc bound ch vol size it iw (fun p hp => tail p (big.trans hp))
  have mon := mul_le_mul_of_nonneg_left (integral_mono ig im (mass_mono hs le)) hk.le
  exact tiny.not_ge (mon.trans (lower.trans (by linarith only [upper,err])))

#print axioms commute
#print axioms pointwise
#print axioms annulus
#print axioms mass_mono
#print axioms vanishing
end Key
