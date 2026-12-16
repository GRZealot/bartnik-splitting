import BartnikCheck.FromCylinder
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {Γ : Type} {u v : Graph Γ} {Z : ℝ}

/-- N186 §4. Product expansion after integration. The two occurrences of
cross have the same coefficient by symmetry of the principal matrix. -/
structure CutForm where
  base : ℝ
  cross : ℝ
  left : ℝ
  right : ℝ
  square : ℝ
  weak : ℝ
  tested : ℝ
  weak_eq : weak = base + 2*cross + 2*right
  test_eq : tested = base + 2*cross + left + right + square
  sign : weak ≤ 0

theorem CutForm.commute (q : CutForm) : q.tested ≤ q.square + q.left - q.right := by
  linarith [q.weak_eq,q.test_eq,q.sign]

/-- G and M are the weighted gradient energy and mass of the quotient.
The invariant-density identity is applied to its square. -/
structure TubeEnergy (u v : Graph Γ) (T d lam : ℝ) where
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : 0 < C
  q : ℝ → CutForm
  G : ℝ → ℝ
  M : ℝ → ℝ
  H : ℝ → ℝ
  lin : ℝ → ℝ
  Hpos : ∀ R ≥ T, 0 ≤ H R
  gn : ∀ R ≥ T, 0 ≤ G R
  mn : ∀ R ≥ T, 0 ≤ M R
  invariant : ∀ R ≥ T, 2*(lin R - lam*M R) - 2*G R = 0
  control : ∀ R ≥ T, c * H R ≤ G R + M R
  perturb : ∀ R ≥ T, lin R - (q R).tested ≤ min 1 lam * c / 2 * H R
  annulus : ∀ R ≥ T, 1 ≤ R → ∀ e > (0:ℝ), (∀ x z, R ≤ z → u x (z-d) ≤ e) →
    (q R).square + (q R).left - (q R).right ≤ C*(4/R+2)*e^2
  detect : ∀ x z, T ≤ z → v x z < u x (z-d) →
    ∃ a > (0:ℝ), ∀ᶠ R in atTop, a ≤ H R

namespace TubeEnergy
variable {T d lam : ℝ} (A : TubeEnergy u v T d lam)
theorem coercive (hl : 0 < lam) (R : ℝ) (h : T ≤ R) :
    min 1 lam * A.c / 2 * A.H R ≤ (A.q R).tested := by
  have le := mul_le_mul_of_nonneg_left (A.control R h) (le_min zero_le_one hl.le)
  linarith [A.invariant R h,A.perturb R h,
    mul_le_mul_of_nonneg_right (min_le_left 1 lam) (A.gn R h),
    mul_le_mul_of_nonneg_right (min_le_right 1 lam) (A.mn R h)]

include A in
theorem compare (hl : 0 < lam) (small : UniformZero u) :
    ∀ x z, T ≤ z → u x (z-d) ≤ v x z := by
  intro x z hz
  by_contra! bad
  obtain ⟨a,ha,lo⟩ := A.detect x z hz bad
  let k := min 1 lam * A.c / 2
  have hk : 0 < k := half_pos (mul_pos (lt_min one_pos hl) A.hc)
  have ct : ContinuousAt (fun e : ℝ => A.C*6*e^2) 0 :=
    continuousAt_const.mul (continuousAt_id.pow 2)
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, A.C*6*e^2 < k*a :=
    (ct.eventually (gt_mem_nhds (by simpa using mul_pos hk ha))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,he,tiny⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ev).exists
  obtain ⟨M,hM⟩ := small e he
  obtain ⟨R,hr,hT,h1,hR⟩ := (lo.and ((eventually_ge_atTop T).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop (M+d))))).exists
  have up : 4/R+2 ≤ 6 := by
    have h : 4/R ≤ 4 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
    linarith
  exact tiny.not_ge (calc
    k*a ≤ k*A.H R := mul_le_mul_of_nonneg_left hr hk.le
    _ ≤ _ := A.coercive hl R hT
    _ ≤ _ := (A.q R).commute
    _ ≤ _ := A.annulus R hT h1 e he (fun j t ht => (hM j _ (by linarith)).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up A.hC.le) (sq_nonneg _))
end TubeEnergy

def SlideAt (u v : Graph Γ) :=
  ∃ d > (0:ℝ), ∃ T : ℝ, ∀ x z, T ≤ z → u x (z-d) ≤ v x z

def PositiveInput (u v : Graph Γ) (Z lam : ℝ) :=
  ∃ T ≥ Z, ∀ d ∈ Ioo (0:ℝ) 1, (∀ x, u x (T-d) < v x T) →
    Nonempty (TubeEnergy u v T d lam)

theorem positive_slide [TopologicalSpace Γ] [CompactSpace Γ] {lam : ℝ}
    (hl : 0 < lam) (cu : Joint u) (cv : Joint v) (small : UniformZero u)
    (ord : ∀ x z, Z ≤ z → u x z < v x z) (input : PositiveInput u v Z lam) :
    SlideAt u v := by
  obtain ⟨T,ht,h⟩ := input
  have cont : Joint (fun x d => v x T - u x (T-d)) :=
    (cv.comp (continuous_fst.prodMk continuous_const)).sub
      (cu.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))
  obtain ⟨d,hd,e,he,gap⟩ := uniform_gap cont (fun x => by simpa using sub_pos.mpr (ord x T ht))
  obtain ⟨A⟩ := h d hd (fun x => sub_pos.mp (he.trans_le (gap x)))
  exact ⟨d,hd.1,T,A.compare hl small⟩
end BartnikCheck
