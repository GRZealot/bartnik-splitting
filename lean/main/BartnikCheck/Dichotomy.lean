import BartnikCheck.Moment
import BartnikCheck.OpenMass
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {Γ : Type} {u v : Graph Γ} {Z : ℝ}
def NearTop (u v : Graph Γ) :=
  ∀ M : ℝ, ∀ δ > (0:ℝ), ∃ x z ε, M ≤ z ∧ 0 < ε ∧ ε < δ ∧
    v x z ≤ u x (z-ε)

theorem near_of_no_slide (h : ¬ SlideAt u v) : NearTop u v := by
  unfold SlideAt at h
  push Not at h
  intro M δ hd
  obtain ⟨x,z,hz,bad⟩ := h (δ/2) (half_pos hd) M
  exact ⟨x,z,δ/2,hz,half_pos hd,half_lt_self hd,bad.le⟩

def High (u : Graph Γ) := ∀ M : ℝ, ∃ x z, M ≤ z ∧ 0 < u x z

theorem NearTop.high (h : NearTop u v) (ord : ∀ x z, Z ≤ z → 0 ≤ u x z ∧ u x z < v x z) :
    High u := by
  intro M
  obtain ⟨x,z,e,hz,_,he,hit⟩ := h (max Z (M+1)) 1 one_pos
  obtain ⟨a,b⟩ := ord x z ((le_max_left _ _).trans hz)
  exact ⟨x,z-e,by linarith [le_max_right Z (M+1)],(a.trans_lt b).trans_le hit⟩

variable [TopologicalSpace Γ]
/-- The PDE data are only requested for graphs with arbitrarily high positive points.
No trajectory, exclusion, near-contact or slide is contained in these data. -/
def CriticalInput (u v : Graph Γ) (Z : ℝ) :=
  ∃ (X W Y B E V : Type) (_ : NormedAddCommGroup X) (_ : NormedAddCommGroup W)
    (_ : NormedAddCommGroup Y) (_ : NormedAddCommGroup B)
    (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : CompleteSpace X) (_ : CompleteSpace Y)
    (b : Bilateral X W Γ) (s : OneSide b Y B) (Q : Graph Γ → Graph Γ)
    (S : Sections Γ E) (D : CylinderLaw S V Q) (flow : ScalarFlow b.F)
    (w : Graph Γ) (f : ℕ → Graph Γ) (R : ℕ → ℝ),
    Joint w ∧ Tendsto R atTop atTop ∧
    (∀ n x z, z ∈ Icc Z (R n) → u x z ≤ f n x z ∧ f n x z ≤ v x z) ∧
    (∀ x z, Z ≤ z → Tendsto (fun n => f n x z) atTop (𝓝 (w x z))) ∧
    WeakMean (restrictTail Z w) ∧ WeakMean (restrictTail Z w - restrictTail Z u) ∧
    Signs D u v Z ∧ Nonempty (OriginData s w flow D)

structure Alternatives (u v : Graph Γ) (Z : ℝ) where
  lam : ℝ
  nonneg : 0 ≤ lam
  cu : Joint u
  cv : Joint v
  positive : 0 < lam → ∃ T ≥ Z, ∀ d ∈ Ioo (0:ℝ) 1, (∀ x, u x (T-d) < v x T) →
    Nonempty (CutTest u v T d lam)
  critical : lam = 0 → High u → CriticalInput u v Z

variable [CompactSpace Γ] [PreconnectedSpace Γ]
theorem Alternatives.slide (A : Alternatives u v Z)
    (small : UniformZero u) (mono : ∀ x, Antitone (u x))
    (ord : ∀ x z, Z ≤ z → 0 ≤ u x z ∧ u x z < v x z)
    (dec : ∀ x, StrictAntiOn (v x) (Ici Z)) : SlideAt u v := by
  rcases A.nonneg.eq_or_lt with zero|pos
  · by_contra bad
    have near := near_of_no_slide bad
    obtain ⟨X,W,Y,B,E,V,i₁,i₂,i₃,i₄,i₅,i₆,i₇,i₈,i₉,i₀,b,s,Q,S,D,flow,w,f,R,
      cw,grow,strip,lim,h0,hu,signs,⟨raw⟩⟩ := A.critical zero.symm (near.high ord)
    obtain ⟨data,start⟩ := raw.build Z
    obtain ⟨hit,eq⟩ := closed_zero_sets cw A.cu h0 hu (fun x z hz => (ord x z hz).1)
      f R grow (fun n x z hz => (strip n x z hz).1) lim
    exact exclusion_from_cylinder A.cu A.cv cw small mono ord dec near f R grow
      strip lim hit eq signs data start
  · obtain ⟨T,ht,forms⟩ := A.positive pos
    apply positive_slide pos A.cu A.cv small (fun x z h => (ord x z h).2)
    refine ⟨T,ht,fun d hd bottom => ?_⟩
    obtain ⟨F⟩ := forms d hd bottom
    exact F.energy A.cu A.cv bottom
end BartnikCheck
