import BartnikCheck.Barrier
import BartnikCheck.Decay

open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]

/-- The functions on closed strips can be extended by clamping height.
Only the values on the stated strips occur in the comparisons. -/
def Joint (f : Γ → ℝ → ℝ) := Continuous (fun p : Γ × ℝ => f p.1 p.2)

theorem uniform_gap {f : Γ → ℝ → ℝ} (hc : Joint f) (hp : ∀ x, 0 < f x 0) :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∃ e > (0 : ℝ), ∀ x, e ≤ f x d := by
  let A := {p : Γ × ℝ | f p.1 p.2 ≤ 0}
  have ho : IsOpen (Prod.snd '' A)ᶜ :=
    (isClosedMap_snd_of_compactSpace _ (isClosed_le hc continuous_const)).isOpen_compl
  have hin : (0 : ℝ) ∈ (Prod.snd '' A)ᶜ := by
    rintro ⟨⟨x,t⟩,h,eq⟩
    change t = 0 at eq
    subst t
    exact (hp x).not_ge h
  obtain ⟨d,hd,h⟩ := (show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) 1 ∧
    d ∈ (Prod.snd '' A)ᶜ from
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
      (eventually_mem_set.mpr (nhdsWithin_le_nhds (ho.mem_nhds hin)))).exists
  have cont : Continuous (fun x => f x d) :=
    (show Continuous _ from hc).comp (continuous_id.prodMk continuous_const)
  obtain ⟨e,he,hx⟩ := isCompact_univ.exists_forall_le' cont.continuousOn
    (a := 0) (fun x _ => lt_of_not_ge (fun h' => h ⟨(x,d),h',rfl⟩))
  exact ⟨d,hd,e,he,fun x => hx x trivial⟩

/-- Lower barrier. Clamp at R when the translated interval runs out.
The test is only invoked at genuine interior contacts. -/
theorem lower_strip {l v q : Γ → ℝ → ℝ} {T R d : ℝ}
    (hr : T ≤ R) (cl : Joint l) (cv : Joint v)
    (bottom : ∀ x t, t ∈ Icc T R → l x t < v x (T+d))
    (top : ∀ x, l x R < 0) (vp : ∀ x z, T ≤ z → 0 < v x (z+d))
    (strict : ∀ x t, t ∈ Ioo T R → q x t < 0)
    (test : ∀ s ≥ (0:ℝ), (∀ x z, T ≤ z → z+s ≤ R → l x (z+s) ≤ v x (z+d)) →
      ∀ x z, T < z → z+s < R → l x (z+s) = v x (z+d) → 0 ≤ q x (z+s)) :
    ∀ x z, z ∈ Icc T R → l x z < v x (z+d) := by
  let K := Γ × Icc T R
  let P := Icc (0:ℝ) (R-T)
  letI : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g := fun p : K × P =>
    v p.1.1 (p.1.2.val+d) - l p.1.1 (min (p.1.2.val + p.2.val) R)
  have cg : Continuous g := by
    unfold g
    exact (cv.comp (continuous_fst.fst.prodMk
      (continuous_fst.snd.subtype_val.add continuous_const))).sub
      (cl.comp (continuous_fst.fst.prodMk
        ((continuous_fst.snd.subtype_val.add continuous_snd.subtype_val).min continuous_const)))
  let s0 : P := ⟨R-T,sub_nonneg.mpr hr,le_rfl⟩
  have start : ∀ a, 0 < g (a,s0) := by
    rintro ⟨x,z⟩
    change 0 < v x (z.val+d) - l x (min (z.val+(R-T)) R)
    rw [min_eq_right (by linarith [z.property.1] : R ≤ z.val+(R-T))]
    exact sub_pos.mpr ((top x).trans (vp x _ z.property.1))
  have inner : ∀ s : P, (∀ a, 0 ≤ g (a,s)) → ∀ a, a ∉ (∅ : Set K) → g (a,s) ≠ 0 := by
    rintro s all ⟨x,z⟩ _ eq
    have e : v x (z.val+d) = l x (min (z.val+s.val) R) := sub_eq_zero.mp eq
    have hz := z.property.1
    have hs := s.property.1
    rcases lt_or_ge (z.val+s.val) R with ht|ht
    · rw [min_eq_left ht.le] at e
      rcases hz.eq_or_lt with he|he
      · exact (bottom x _ ⟨by linarith,ht.le⟩).ne (e.symm.trans (congrArg (fun t => v x (t+d)) he.symm))
      have hle : ∀ y t, T ≤ t → t+s.val ≤ R → l y (t+s.val) ≤ v y (t+d) := by
        intro y t t1 t2
        have h := sub_nonneg.mp (all (y,⟨t,t1,by linarith⟩))
        change l y (min (t+s.val) R) ≤ v y (t+d) at h
        rwa [min_eq_left t2] at h
      exact (strict x _ ⟨by linarith,ht⟩).not_ge (test s.val hs hle x _ he ht e.symm)
    · rw [min_eq_right ht] at e
      exact ((top x).trans (vp x _ hz)).ne e.symm
  intro x z hz
  have h := first_contact g ∅ s0 cg start (by simp) inner ⟨0,le_rfl,sub_nonneg.mpr hr⟩ (x,⟨z,hz⟩)
  change 0 < v x (z+d) - l x (min (z+0) R) at h
  rwa [add_zero,min_eq_left hz.2,sub_pos] at h

def UniformZero (f : Γ → ℝ → ℝ) :=
  ∀ e > (0:ℝ), ∃ M, ∀ x z, M ≤ z → f x z < e

/-- Upper barrier. The starting translation depends on the finite strip.
Only contacts at strictly positive values of u are tested. -/
theorem upper_strip {h u q : Γ → ℝ → ℝ} {T R d : ℝ}
    (ch : Joint h) (cu : Joint u) (zero : UniformZero u)
    (mono : ∀ x, Antitone (u x))
    (bottom : ∀ x, u x (T-d) < h x T) (top : ∀ x, u x (R-d) < h x R)
    (pos : ∀ x z, z ∈ Icc T R → 0 < h x z)
    (strict : ∀ x z, z ∈ Ioo T R → 0 < q x z)
    (test : ∀ s ≥ (0:ℝ), (∀ x z, z ∈ Icc T R → u x (z-d+s) ≤ h x z) →
      ∀ x z, z ∈ Ioo T R → 0 < u x (z-d+s) → u x (z-d+s) = h x z → q x z ≤ 0) :
    ∀ x z, z ∈ Icc T R → u x (z-d) < h x z := by
  let K := Γ × Icc T R
  let P := Ici (0:ℝ)
  letI : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let g := fun p : K × P => h p.1.1 p.1.2.val - u p.1.1 (p.1.2.val-d+p.2.val)
  have c : Continuous (fun a : K => h a.1 a.2.val) :=
    ch.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have cg : Continuous g :=
    (c.comp continuous_fst).sub (cu.comp (continuous_fst.fst.prodMk
      ((continuous_fst.snd.subtype_val.sub continuous_const).add continuous_snd.subtype_val)))
  obtain ⟨e,he,below⟩ := isCompact_univ.exists_forall_le' c.continuousOn
    (a:=0) (fun a _ => pos a.1 _ a.2.property)
  obtain ⟨M,hM⟩ := zero e he
  let s0 : P := ⟨max 0 (M+d-T),le_max_left (0:ℝ) (M+d-T)⟩
  have start : ∀ a, 0 < g (a,s0) := by
    rintro ⟨x,z⟩
    have hs : M+d-T ≤ s0.val := le_max_right _ _
    exact sub_pos.mpr ((hM x (z.val-d+s0.val) (by linarith [z.property.1])).trans_le
      (below (x,z) trivial))
  have inner : ∀ s : P, (∀ a, 0 ≤ g (a,s)) → ∀ a, a ∉ (∅ : Set K) → g (a,s) ≠ 0 := by
    rintro s all ⟨x,z⟩ _ heq
    have eq : u x (z.val-d+s.val) = h x z.val := (sub_eq_zero.mp heq).symm
    have hs : 0 ≤ s.val := s.property
    have base := (mono x (show z.val-d ≤ z.val-d+s.val by linarith))
    have out : ∀ t, u x (t-d) < h x t → t ≠ z.val := by
      rintro _ a rfl
      exact a.not_ge (eq ▸ base : h x z.val ≤ u x (z.val-d))
    have iz : z.val ∈ Ioo T R :=
      ⟨lt_of_le_of_ne z.property.1 (out T (bottom x)),
       lt_of_le_of_ne z.property.2 (Ne.symm (out R (top x)))⟩
    exact (strict x _ iz).not_ge (test s.val hs
      (fun y t ht => sub_nonneg.mp (all (y,⟨t,ht⟩))) x _ iz
      (eq.symm ▸ pos x _ z.property) eq)
  intro x z hz
  have a := first_contact g ∅ s0 cg start (by simp) inner ⟨0,le_refl (0:ℝ)⟩ (x,⟨z,hz⟩)
  change 0 < h x z - u x (z-d+0) at a
  rwa [add_zero,sub_pos] at a

end BartnikCheck
