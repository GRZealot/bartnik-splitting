import BartnikCheck.Slide
import Mathlib.Order.LiminfLimsup

open Filter
namespace BartnikCheck
variable {X : Type*} [TopologicalSpace X]

/-- Local timelike gain: moving from Y r to Y s, s < r, raises the value
at nearby points by a uniform positive amount once it is near level a.
This is the precise local input required for the difficult direction. -/
def Gain (f : ℕ → X → ℝ) (Y : ℝ → X) (R a : ℝ) : Prop :=
  ∀ r ∈ Set.Ioc 0 R, ∀ s : ℝ, 0 < s → s < r →
    ∃ l < a, ∃ U : Set X, IsOpen U ∧ Y r ∈ U ∧ ∃ N : ℕ,
      ∀ i ≥ N, ∀ y ∈ U, l < f i y → a ≤ f i (Y s)

def cuts (f : ℕ → X → ℝ) (Y : ℝ → X) (R a : ℝ) (i : ℕ) : Set ℝ :=
  {r | r = 0 ∨ (r ∈ Set.Ioc 0 R ∧ a ≤ f i (Y r))}

/-- N191 §2. Ambient, joint upper limit, then closed superlevel endpoint
equals the pointwise limsup of the finite endpoints. No continuity of the
limiting height, or realization of the limit by one subsequence, is used. -/
theorem inverse_limsup {f : ℕ → X → ℝ} {Y : ℝ → X} {R a : ℝ}
    (hr : 0 ≤ R) (cont : ContinuousOn Y (Set.Ioc 0 R))
    (mono : ∀ i, AntitoneOn (f i ∘ Y) (Set.Ioc 0 R)) (gain : Gain f Y R a) :
    sSup (radii f Y R a) = limsup (fun i => sSup (cuts f Y R a i)) atTop := by
  let u := fun i => sSup (cuts f Y R a i)
  have H0 : ∀ i, (0 : ℝ) ∈ cuts f Y R a i := fun _ => Or.inl rfl
  have hR : ∀ i, R ∈ upperBounds (cuts f Y R a i) := by
    intro i r h
    rcases h with e | h'
    · rwa [e]
    · exact h'.1.2
  have bdd : ∀ i, BddAbove (cuts f Y R a i) := fun i => ⟨R,hR i⟩
  have up : ∀ i, u i ≤ R := fun i => csSup_le ⟨0,H0 i⟩ (fun _ h => hR i h)
  have lo : ∀ i, 0 ≤ u i := fun i => le_csSup (bdd i) (H0 i)
  have h₁ : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop lo
  have h₂ : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall up)
  apply le_antisymm
  · refine csSup_le (s := radii f Y R a) ⟨0, Or.inl rfl⟩ ?_
    intro r hm
    apply (le_limsup_iff h₁ h₂).2
    intro l hl
    apply frequently_atTop.2
    intro N
    rcases hm with h0 | ⟨hI,hyp⟩
    · exact ⟨N, le_rfl, lt_of_lt_of_le (by rwa [← h0]) (lo N)⟩
    obtain ⟨s,hs,hsr⟩ := exists_between (max_lt hl hI.1)
    have hpos := lt_of_le_of_lt (le_max_right _ _) hs
    obtain ⟨b,hb,U,ho,hy,M,hb'⟩ := gain r hI s hpos hsr
    obtain ⟨i,hi,y,hU,hval⟩ := hyp b hb U ho hy (max N M)
    have hcut : s ∈ cuts f Y R a i := Or.inr
      ⟨⟨hpos, hsr.le.trans hI.2⟩, hb' i ((le_max_right _ _).trans hi) y hU hval⟩
    exact ⟨i,(le_max_left _ _).trans hi,lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_left _ _) hs) (le_csSup (bdd i) hcut)⟩
  · let L := limsup u atTop
    have hLR : L ≤ R := limsup_le_of_le h₁ (Eventually.of_forall up)
    by_cases hL : L ≤ 0
    · exact le_trans hL (le_csSup (radii_bdd _ _ _ _) (Or.inl rfl))
    have hpos := lt_of_not_ge hL
    have LI : L ∈ Set.Ioc 0 R := ⟨hpos,hLR⟩
    apply le_csSup (radii_bdd _ _ _ _)
    refine Or.inr ⟨LI, ?_⟩
    intro l hl U ho hy N
    obtain ⟨V,hV,hEq⟩ := continuousOn_iff'.mp cont U ho
    have hLV : L ∈ V := by
      have h : L ∈ Y ⁻¹' U ∩ Set.Ioc 0 R := ⟨hy,LI⟩
      rw [hEq] at h
      exact h.1
    obtain ⟨t,ht,hsub⟩ := exists_Ioc_subset_of_mem_nhds' (hV.mem_nhds hLV) hpos
    obtain ⟨s,hts,hs⟩ := exists_between ht.2
    have si : s ∈ Set.Ioc 0 R := ⟨lt_of_le_of_lt ht.1 hts, hs.le.trans hLR⟩
    have hsy : Y s ∈ U := by
      have h : s ∈ V ∩ Set.Ioc 0 R := ⟨hsub ⟨hts,hs.le⟩,si⟩
      rw [← hEq] at h
      exact h.1
    obtain ⟨i,hi,hu⟩ := frequently_atTop.mp ((le_limsup_iff h₁ h₂).mp le_rfl s hs) N
    obtain ⟨r,hh,hsr⟩ := exists_lt_of_lt_csSup (s := cuts f Y R a i) ⟨0,H0 i⟩ hu
    rcases hh with h0 | ⟨ri,hval⟩
    · exact False.elim (hsr.not_ge (h0.le.trans si.1.le))
    exact ⟨i,hi,Y s,hsy,lt_of_lt_of_le hl (hval.trans (mono i si ri hsr.le))⟩

end BartnikCheck
