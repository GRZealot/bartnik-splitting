import BartnikCheck.Limits
import BartnikCheck.Local

open Filter Topology Set
namespace BartnikCheck

/-- N191 application on the critical branch. The subsequence f and its
limit w, propagation of zeros, the tracked trajectory and the finite orbit
estimates are the remaining analytic inputs. -/
theorem exclude_critical_tail {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [PreconnectedSpace Γ] {u v w : Graph Γ} {Z : ℝ}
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
    {Q : Graph Γ → Graph Γ} {good : Graph Γ → ℝ → Prop}
    (tests : LocalTests Q good u v Z)
    (reduce : (∀ x z, Z ≤ z → 0 < w x z ∧ u x z ≤ w x z ∧ w x z ≤ v x z) →
      ∃ o : Tracked w, ∀ᶠ T in atTop,
        Nonempty (Shooting Q (StripSmooth good) w T (o.a T))) : False := by
  obtain ⟨x,z,ε,hz,_,he,close⟩ := near (Z+1) 1 zero_lt_one
  have base := ordered x z (by linarith)
  have hp := (base.1.trans_lt base.2).trans_le close
  have pos : ∃ y t, Z ≤ t ∧ 0 < u y t := ⟨x,z-ε,by linarith,hp⟩
  have bounds := (exhausted_order f R grow onStrip lim cw cu ordered pos h0 hu).1
  obtain ⟨o,shoot⟩ := reduce bounds
  have crit : CriticalInputs Q (StripSmooth good) u v w := by
    refine ⟨o,cu,cv,cw,?_,zero,mono,?_,touch_of_local tests,shoot⟩
    · filter_upwards [eventually_ge_atTop Z] with t ht
      intro y
      exact ⟨(ordered y t ht).1,(bounds y t ht).2.1,(bounds y t ht).2.2,(ordered y t ht).2⟩
    · filter_upwards [eventually_ge_atTop Z] with t ht
      intro y eq
      let ι : Γ → Γ × Ici Z := fun a => (a,⟨t,ht⟩)
      have ci : Continuous ι := continuous_id.prodMk continuous_const
      exact (ci.continuousAt (x:=y)).tendsto.eventually (hu (ι y) eq)
  exact critical_exclusion crit dec near
end BartnikCheck
