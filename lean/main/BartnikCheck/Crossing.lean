import BartnikCheck.Dichotomy
import BartnikCheck.Sequence
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X : Type*} [TopologicalSpace X] {Γ : Type}
    {f : ℕ → X → ℝ} {b : X → ℝ} {E : ℝ}

def clampGraph (v : Graph Γ) (Z : ℝ) : Graph Γ := fun x z => v x (max Z z)

theorem past_order (Y : Γ → ℝ → X) (E R : ℝ) (x : Γ) :
    Antitone (past f Y E R x) ∧ ∀ z, 0 ≤ past f Y E R x z := by
  constructor
  · intro a c hac
    apply csSup_le (show (radii f (Y x) R (E+c)).Nonempty from ⟨0, Or.inl rfl⟩)
    intro t h
    apply le_csSup (radii_bdd f (Y x) R (E+a))
    exact h.imp_right fun g => ⟨g.1,hyp_lower g.2 (by linarith)⟩
  · exact fun z => le_csSup (radii_bdd f (Y x) R (E+z)) (Or.inl rfl)

/-- A calibrated timelike crossing. Only finite distance increments on
neighbourhoods and only when the initial distance is positive. -/
structure Step (f : ℕ → X → ℝ) (b : X → ℝ) (x q : X) where
  c : ℕ → ℝ
  grow : Tendsto c atTop atTop
  inc : ∀ e > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ i, 0 < f i y + c i →
    f i y + (b q-b x) - e ≤ f i q

theorem Step.transport {x q : X} (h : Step f b x q) (a : ℝ)
    (v : Hyp f x (a+b x)) : Hyp f q (a+b q) := by
  intro l hl U _ hq N
  let e := (a+b q-l)/3
  have he : 0 < e := by unfold e;linarith
  obtain ⟨V,sub,op,hx⟩ := mem_nhds_iff.mp (h.inc e he)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (h.grow.eventually (eventually_ge_atTop (e-a-b x)))
  obtain ⟨i,hi,y,hy,gt⟩ := v (a+b x-e) (by linarith) V op hx (max M N)
  have pos : 0 < f i y + h.c i := by linarith [hM i ((le_max_left _ _).trans hi)]
  have gain := sub hy i pos
  exact ⟨i,(le_max_right _ _).trans hi,q,hq,by unfold e at *;linarith⟩

variable [TopologicalSpace Γ] [CompactSpace Γ] [PreconnectedSpace Γ]
structure Tube (f : ℕ → X → ℝ) (b : X → ℝ) (E : ℝ) (y : ℕ → X)
    (Γ : Type) [TopologicalSpace Γ] where
  Y : Γ → ℝ → X
  v : Graph Γ
  R : ℝ
  Z : ℝ
  hr : 0 < R
  axes : ∀ x, ContinuousOn (Y x) (Ioc 0 R)
  slice : ∀ r ∈ Ioc 0 R, Continuous (fun x => b (Y x r))
  time : ∀ x, StrictAntiOn (b ∘ Y x) (Ioc 0 R)
  inv : ∀ x z, Z ≤ z → v x z ∈ Ioc 0 R ∧ b (Y x (v x z)) = z
  meet : ∀ N : ℕ, ∀ T : ℝ, ∃ n ≥ N, ∃ x z, T ≤ z ∧ z ≥ Z ∧
    Nonempty (Step f b (y n) (Y x (v x z)))
  pde : (∀ x z, Z ≤ z → past f Y E R x z < v x z) →
    Nonempty (Alternatives (clampGraph (past f Y E R) Z) (clampGraph v Z) Z)

namespace Tube
variable {y : ℕ → X} (A : Tube f b E y Γ)
omit [PreconnectedSpace Γ] in
theorem tail : UniformZero A.v := by
  intro e he
  let r := min A.R (e/2)
  have hr : r ∈ Ioc 0 A.R := ⟨lt_min A.hr (half_pos he),min_le_left _ _⟩
  obtain ⟨B,hB⟩ := (isCompact_univ.image (A.slice r hr)).bddAbove
  refine ⟨max A.Z B,fun x z hz => ?_⟩
  obtain ⟨i,j⟩ := A.inv x z ((le_max_left _ _).trans hz)
  have le : b (A.Y x r) ≤ B := hB (mem_image_of_mem _ (mem_univ x))
  have s : A.v x z ≤ r := by
    by_contra! h
    have g : b (A.Y x (A.v x z)) < b (A.Y x r) := A.time x hr i h
    linarith [le_max_right A.Z B]
  exact s.trans_lt ((min_le_right _ _).trans_lt (half_lt_self he))

theorem shift (ord : ∀ x z, A.Z ≤ z → past f A.Y E A.R x z < A.v x z) :
    SlideAt (past f A.Y E A.R) A.v := by
  obtain ⟨P⟩ := A.pde ord
  have mono : ∀ x, Antitone (clampGraph (past f A.Y E A.R) A.Z x) :=
    fun x _ _ h => (past_order A.Y E A.R x).1 (max_le_max le_rfl h)
  have zero : UniformZero (clampGraph (past f A.Y E A.R) A.Z) := by
    intro e he
    obtain ⟨M,hM⟩ := A.tail e he
    exact ⟨M,fun x z hz => (ord x _ (le_max_left A.Z z)).trans (hM x _ (hz.trans (le_max_right _ _)))⟩
  have dec : ∀ x, StrictAntiOn (clampGraph A.v A.Z x) (Ici A.Z) := by
    intro x z hz t ht hzt
    simp only [clampGraph,max_eq_right (show A.Z ≤ z from hz),max_eq_right (show A.Z ≤ t from ht)]
    obtain ⟨i,j⟩ := A.inv x z hz
    obtain ⟨k,l⟩ := A.inv x t ht
    by_contra! h
    have g := (A.time x).antitoneOn i k h
    simp only [Function.comp_apply,j,l] at g
    exact hzt.not_ge g
  obtain ⟨d,hd,T,hT⟩ := P.slide zero mono (fun x z hz =>
    ⟨(past_order A.Y E A.R x).2 _,ord x _ (le_max_left _ _)⟩) dec
  refine ⟨d,hd,max T (A.Z+d),fun x z hz => ?_⟩
  have g := hT x z ((le_max_left _ _).trans hz)
  have h : A.Z+d ≤ z := (le_max_right _ _).trans hz
  simpa only [clampGraph,max_eq_right (show A.Z ≤ z-d by linarith),
    max_eq_right (show A.Z ≤ z by linarith)] using g
end Tube
end BartnikCheck
