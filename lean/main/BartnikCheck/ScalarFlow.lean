import BartnikCheck.Weighted
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- Scalar flow of a smoothly cut off extension of H=2 Fhat. The identity
in vary is the initial-time/initial-height variational formula. -/
structure ScalarFlow (F : PhasePair → ℝ) where
  H : ℝ → ℝ → ℝ
  Φ : ℝ → ℝ → ℝ → ℝ
  J : ℝ → ℝ → ℝ → ℝ
  start : ∀ r y, Φ r r y = y
  compose : ∀ t r s y, Φ t r (Φ r s y) = Φ t s y
  forward : ∀ r y t, HasDerivAt (fun z => Φ z r y) (H t (Φ t r y)) t
  vary : ∀ (a y : ℝ → ℝ) (da dy z t : ℝ), HasDerivAt a da z → HasDerivAt y dy z →
    HasDerivAt (fun s => Φ t (a s) (y s))
      (J t (a z) (y z) * (dy - H (a z) (y z)*da)) z
  jp : ∀ t r y, 0 < J t r y
  cont : ContinuousAt (fun p : PhasePair => Φ 0 p.1 p.2) (0,0)
  h0 : H 0 0 = 0
  link : ∀ᶠ p : PhasePair in 𝓝 (0,0), H p.1 (p.2^2) = 2*F p
  -- C² of the extension by zero of Φ(t;0,0), prior to any sign argument.
  extension : ∃ p q : ℝ → ℝ, ContinuousAt p 0 ∧ p 0 = 0 ∧ ContinuousAt q 0 ∧ q 0 = 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r => if 0 ≤ r then Φ r 0 0 else 0) (p t) t ∧
      HasDerivAt p (q t) t

namespace ScalarFlow
variable {F : PhasePair → ℝ} (f : ScalarFlow F)
def G (t : ℝ) := f.Φ t 0 0
def X (A r : ℝ) := f.G A - f.Φ A r 0
def P (A ξ t : ℝ) := f.Φ t A (f.G A - ξ)

theorem increasing (t r : ℝ) : StrictMono (f.Φ t r) := by
  have h : ∀ y, HasDerivAt (f.Φ t r) (f.J t r y) y := by
    intro y
    simpa using f.vary (fun _ => r) (fun z => z) 0 1 y t
      (hasDerivAt_const y r) (hasDerivAt_id' y)
  apply strictMono_of_deriv_pos
  intro y
  rw [(h y).deriv]
  exact f.jp _ _ _

theorem xderiv (A r : ℝ) : HasDerivAt (f.X A) (f.J A r 0 * f.H r 0) r := by
  have v := f.vary (fun z => z) (fun _ => 0) 1 0 r A
    (hasDerivAt_id' r) (hasDerivAt_const r (0:ℝ))
  simpa [X] using v.const_sub (f.G A)

theorem shot_zero (A : ℝ) : f.X A 0 = 0 ∧ HasDerivAt (f.X A) 0 0 := by
  exact ⟨sub_self _,by simpa [f.h0] using f.xderiv A 0⟩

theorem shot_pos {r : ℝ} (A : ℝ) (hr : 0 < f.G r) : 0 < f.X A r := by
  have h := f.increasing A r hr
  unfold G at h
  rw [f.compose] at h
  exact sub_pos.mpr h

theorem shot_root (A r : ℝ) :
    f.P A (f.X A r) r = 0 ∧ ∃ J > (0:ℝ),
      deriv (f.X A) r = J * deriv (f.P A (f.X A r)) r := by
  have h : f.P A (f.X A r) r = 0 := by
    unfold P X
    rw [sub_sub_cancel,f.compose,f.start]
  refine ⟨h,f.J A r 0,f.jp _ _ _,?_⟩
  have e : deriv (f.P A (f.X A r)) r = f.H r (f.P A (f.X A r) r) :=
    (f.forward _ _ _).deriv
  rw [e,h,(f.xderiv A r).deriv]

theorem shot_sign {A r ξ : ℝ} (h : ξ < f.X A r) : 0 < f.P A ξ r := by
  have q := f.increasing r A (sub_lt_sub_left h (f.G A))
  exact (f.shot_root A r).1 ▸ (show f.P A (f.X A r) r < f.P A ξ r from q)

theorem invariant {a b : ℝ → ℝ}
    (da : ∀ t, HasDerivAt a (b t) t)
    (db : ∀ t, HasDerivAt b (F (a t,b t)) t)
    (az : Tendsto a atTop (𝓝 0)) (bz : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ z in atTop, b z ^ 2 = f.G (a z) ∧ f.H (a z) (b z^2) = 2*F (a z,b z) := by
  let I := fun z => f.Φ 0 (a z) (b z^2)
  have ht : Tendsto I atTop (𝓝 0) := by
    have b2 : Tendsto (fun x => b x ^ 2) atTop (𝓝 0) := by simpa using bz.pow 2
    have ht2 := f.cont.tendsto.comp (az.prodMk_nhds b2)
    simpa [I,Function.comp_def,f.start] using ht2
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((az.prodMk_nhds bz).eventually f.link)
  have der : ∀ z ≥ T, HasDerivAt I 0 z := by
    intro z hz
    have h : HasDerivAt (fun r => b r ^ 2)
        (F (a z,b z)*b z + b z*F (a z,b z)) z := by
      simpa only [pow_two,Pi.mul_def] using (db z).mul (db z)
    have link : f.H (a z) (b z^2) = 2 * F (a z,b z) := hT z hz
    have eq := f.vary a _ _ _ z 0 (da z) h
    rw [link,show F (a z,b z)*b z + b z*F (a z,b z) - 2*F (a z,b z)*b z = 0 by ring,
        mul_zero] at eq
    exact eq
  have cn : ContinuousOn I (Ici T) :=
    fun z hz => (der z hz).continuousAt.continuousWithinAt
  have df : DifferentiableOn ℝ I (interior (Ici T)) :=
    fun z hz => (der z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have inc := monotoneOn_of_deriv_nonneg (convex_Ici T) cn df
    (fun z hz => (der z (interior_subset hz)).deriv.ge)
  have dec := antitoneOn_of_deriv_nonpos (convex_Ici T) cn df
    (fun z hz => (der z (interior_subset hz)).deriv.le)
  filter_upwards [eventually_ge_atTop T] with z hz
  have e : I z = 0 := le_antisymm
    (ge_of_tendsto ht ((eventually_ge_atTop z).mono fun _ h => inc hz (hz.trans h) h))
    (le_of_tendsto ht ((eventually_ge_atTop z).mono fun _ h => dec hz (hz.trans h) h))
  refine ⟨?_,hT z hz⟩
  have ee := congrArg (f.Φ (a z) 0) e
  unfold I at ee
  rwa [f.compose,f.start] at ee

theorem range_positive {a b : ℝ → ℝ} (ca : Continuous a)
    (az : Tendsto a atTop (𝓝 0)) (pa : ∀ᶠ z in atTop, 0 < a z)
    (nb : ∀ᶠ z in atTop, b z < 0) (inv : ∀ᶠ z in atTop, b z^2 = f.G (a z)) :
    ∃ r > (0:ℝ), ∀ t ∈ Ioc 0 r, 0 < f.G t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((pa.and nb).and inv)
  refine ⟨a T,(hT T le_rfl).1.1,?_⟩
  intro t ht
  obtain ⟨z,hz,hlt⟩ := ((eventually_ge_atTop T).and
    (az.eventually (gt_mem_nhds ht.1))).exists
  obtain ⟨u,hu,eq⟩ := (isPreconnected_Ici (a:=T)).intermediate_value hz self_mem_Ici
    ca.continuousOn (show t ∈ Icc (a z) (a T) from ⟨hlt.le,ht.2⟩)
  rw [← eq,← (hT u hu).2]
  exact sq_pos_of_ne_zero (hT u hu).1.2.ne

include f in
theorem flat_phase {a b : ℝ → ℝ}
    (da : ∀ t, HasDerivAt a (b t) t)
    (db : ∀ t, HasDerivAt b (F (a t,b t)) t)
    (az : Tendsto a atTop (𝓝 0)) (bz : Tendsto b atTop (𝓝 0))
    (pa : ∀ᶠ z in atTop, 0 < a z) (nb : ∀ᶠ z in atTop, b z < 0) :
    ∃ G p q, FlatSpeed G p q ∧ ∀ᶠ z in atTop, HasDerivAt b (F (a z,b z)) z ∧
      b z ^ 2 = G (a z) ∧ 2 * F (a z,b z) = p (a z) := by
  have inv := f.invariant da db az bz
  obtain ⟨r,hr,pos⟩ := f.range_positive (continuous_iff_continuousAt.mpr
    (fun t => (da t).continuousAt)) az pa nb (inv.mono fun _ v => v.1)
  obtain ⟨p,q,cp,p0,cq,q0,de⟩ := f.extension
  let G := fun t => if 0 ≤ t then f.Φ t 0 0 else 0
  refine ⟨G,p,q,⟨cp,p0,?_⟩,?_⟩
  · intro l hl
    have hq : ∀ᶠ t in 𝓝 (0:ℝ), q t < l :=
      cq.tendsto.eventually (gt_mem_nhds (by rwa [q0]))
    obtain ⟨a₀,b₀,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (show {t | _} ∈ 𝓝 (0:ℝ) from de.and hq)
    let d := min r (min (-a₀/2) (b₀/2))
    have hd : 0 < d := lt_min hr (lt_min (by linarith) (by linarith))
    refine ⟨d,hd,?_⟩
    intro t ht
    have le := min_le_right r (min (-a₀/2) (b₀/2))
    have lo : d ≤ -a₀/2 := le.trans (min_le_left _ _)
    have hi : d ≤ b₀/2 := le.trans (min_le_right _ _)
    obtain ⟨⟨dg,dp⟩,bnd⟩ := sub (show t ∈ Ioo a₀ b₀ from
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    refine ⟨?_,dg,dp,bnd.le⟩
    rcases lt_trichotomy t 0 with h|h|h
    · simp [G,not_le.mpr h]
    · simp [G,h,f.start]
    · simp only [G,if_pos h.le]
      exact (pos t ⟨h,ht.2.trans (min_le_left _ _)⟩).le
  · filter_upwards [pa,inv,az.eventually de] with z hp hi hd
    have he : G =ᶠ[𝓝 (a z)] f.G := by
      filter_upwards [lt_mem_nhds hp] with t ht
      exact if_pos (le_of_lt ht)
    have dG : HasDerivAt G (f.H (a z) (f.G (a z))) (a z) :=
      (f.forward 0 0 (a z)).congr_of_eventuallyEq he
    have v := dG.unique hd.1
    rw [← hi.1,hi.2] at v
    exact ⟨db z,hi.1.trans he.eq_of_nhds.symm,v⟩

end ScalarFlow
end BartnikCheck
