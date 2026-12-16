import BartnikCheck.Germ
open Filter Topology Set
namespace BartnikCheck
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X W Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup W]
  [NormedAddCommGroup Y] [NormedAddCommGroup B] [CompleteSpace X] [CompleteSpace Y]
  [TopologicalSpace Γ] {b : Bilateral X W Γ} {s : OneSide b Y B}
  {u v w : Graph Γ} {Z : ℝ}

variable {Q : Graph Γ → Graph Γ} {S : Sections Γ E} {D : CylinderLaw S V Q}

structure CylinderData (s : OneSide b Y B) (w : Graph Γ) (flow : ScalarFlow b.F)
    (D : CylinderLaw S V Q) where
  U : Centre S b
  cont : Continuous (S.slice U.m)
  cj : ContinuousAt (fun p : ℝ × ℝ × ℝ => flow.J p.1 p.2.1 p.2.2) 0
  bg : Background s S w
  remove : ∀ᶠ p in 𝓝 (0:PhasePair), ∀ j,
    Q (fun x t => b.read (b.τ t (b.core p)) x) j 0 = 0
  exactW : ∀ᶠ z in atTop, ∀ x, Q w x z = 0

structure Signs (D : CylinderLaw S V Q) (u v : Graph Γ) (Z : ℝ) : Prop where
  sup : ∀ g x y, Z < y → S.good D.r g y → g x y = v x y →
    (∀ᶠ p : Γ × ℝ in 𝓝 (x,y), g p.1 p.2 ≤ v p.1 p.2) → 0 ≤ Q g x y
  sub : ∀ g x y, Z < y → S.good D.r g y → 0 < u x y → u x y = g x y →
    (∀ᶠ p : Γ × ℝ in 𝓝 (x,y), u p.1 p.2 ≤ g p.1 p.2) → Q g x y ≤ 0

theorem Signs.tests (a : Signs D u v Z) : LocalTests D.cut (S.good D.r) u v Z where
  equiv := fun g t y h => ⟨(D.translate g t y).1.mp h,fun x => ((D.translate g t y).2 x).symm⟩
  sup := by
    intro g x y hy h e k
    rw [D.agree h]
    exact a.sup g x y hy h e k
  sub := by
    intro g x y hy h m e k
    rw [D.agree h]
    exact a.sub g x y hy h m e k

omit [CompleteSpace Y] in
theorem CylinderData.regular {flow : ScalarFlow b.F} (I : CylinderData s w flow D) :
    Nonempty (Chart b D.cut) ∧ ∃ A : RegularData s w flow D.restricted, A.bg.T = I.bg.T := by
  obtain ⟨c⟩ := I.U.chart D I.remove
  exact ⟨⟨c⟩,⟨I.U,I.U.kernel flow c D.restricted,I.cont,I.cj,I.bg,
    I.exactW.mono fun _ e j => D.on_solution (e j)⟩,rfl⟩

/-- Reuse the unchanged N194 theorem. Nonemptiness of Γ follows from near. -/
theorem exclusion_from_cylinder [CompactSpace Γ] [PreconnectedSpace Γ]
    (cu : Joint u) (cv : Joint v) (cw : Joint w)
    (zero : UniformZero u) (mono : ∀ x, Antitone (u x))
    (ordered : ∀ x z, Z ≤ z → 0 ≤ u x z ∧ u x z < v x z)
    (dec : ∀ x, StrictAntiOn (v x) (Ici Z))
    (near : ∀ M : ℝ, ∀ δ > (0:ℝ), ∃ x z ε, M ≤ z ∧ 0 < ε ∧ ε < δ ∧
      v x z ≤ u x (z-ε))
    (f : ℕ → Graph Γ) (R : ℕ → ℝ) (grow : Tendsto R atTop atTop)
    (onStrip : ∀ n x z, z ∈ Icc Z (R n) → u x z ≤ f n x z ∧ f n x z ≤ v x z)
    (lim : ∀ x z, Z ≤ z → Tendsto (fun n => f n x z) atTop (𝓝 (w x z)))
    (h0 : ∀ p : Γ × Ici Z, w p.1 p.2.val = 0 →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, w q.1 q.2.val = 0)
    (hu : ∀ p : Γ × Ici Z, u p.1 p.2.val = w p.1 p.2.val →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, u q.1 q.2.val = w q.1 q.2.val)
    (signs : Signs D u v Z) {flow : ScalarFlow b.F}
    (data : CylinderData s w flow D) (start : Z ≤ data.bg.T) : False := by
  obtain ⟨⟨c⟩,A,hT⟩ := data.regular
  exact exclusion_from_regular cu cv cw zero mono ordered dec near f R grow onStrip lim h0 hu
    signs.tests c A (by rw [hT];exact start)

end BartnikCheck
