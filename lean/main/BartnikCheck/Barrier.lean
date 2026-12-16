import BartnikCheck.Slide

open Filter Topology
namespace BartnikCheck

/-- N189, the first-contact principle on a compact parametrized cylinder.
Boundary strictness and exclusion of interior touching are separate premises.
K is the reference cylinder (the varying interval can be rescaled to [0,1]).
P is the connected parameter interval of the slide. -/
theorem first_contact {K P : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace P] [PreconnectedSpace P]
    (g : K × P → ℝ) (edge : Set K) (initial : P)
    (cont : Continuous g) (start : ∀ x, 0 < g (x, initial))
    (bd : ∀ s x, x ∈ edge → 0 < g (x,s))
    (pde : ∀ s, (∀ x, 0 ≤ g (x,s)) → ∀ x, x ∉ edge → g (x,s) ≠ 0) :
    ∀ s x, 0 < g (x,s) := by
  let good : Set P := {s | ∀ x, 0 < g (x,s)}
  have ho : IsOpen good := by
    rw [← isClosed_compl_iff]
    have hset : goodᶜ = Prod.snd '' {p : K × P | g p ≤ 0} := by
      ext s
      constructor
      · intro hn
        change ¬ ∀ x, 0 < g (x,s) at hn
        push Not at hn
        obtain ⟨x,hx⟩ := hn
        exact ⟨(x,s),hx,rfl⟩
      · rintro ⟨⟨x,t⟩,hx,rfl⟩ hs
        exact (not_lt_of_ge hx) (hs x)
    rw [hset]
    exact isClosedMap_snd_of_compactSpace _ (isClosed_le cont continuous_const)
  have hc : IsClosed good := by
    have hset : good = ⋂ x : K, {s | 0 ≤ g (x,s)} := by
      ext s
      rw [Set.mem_iInter]
      constructor
      · exact fun h x => (h x).le
      · intro h x
        by_cases hx : x ∈ edge
        · exact bd s x hx
        · exact lt_of_le_of_ne (h x) (Ne.symm (pde s h x hx))
    rw [hset]
    exact isClosed_iInter fun x =>
      isClosed_le continuous_const (cont.comp (continuous_const.prodMk continuous_id))
  have all : good = Set.univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨initial,start⟩
  intro s
  exact (show s ∈ good from all.symm ▸ Set.mem_univ s)

/-- Pass a sequence of compact sliding problems to an infinite cylinder.
The terminal parameters and evaluation points may vary with n and z.
d is necessarily fixed before the limit, not chosen afterwards. -/
theorem pass_slide {Γ K P : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace P] [PreconnectedSpace P]
    (u v : Γ → ℝ → ℝ) (d T : ℝ)
    (g : ℕ → K × P → ℝ) (edge : Set K) (initial : ℕ → P)
    (cont : ∀ n, Continuous (g n))
    (start : ∀ n x, 0 < g n (x,initial n))
    (bd : ∀ n s x, x ∈ edge → 0 < g n (x,s))
    (pde : ∀ n s, (∀ x, 0 ≤ g n (x,s)) → ∀ x, x ∉ edge → g n (x,s) ≠ 0)
    (limit : ∀ x z, T ≤ z → ∃ pt : ℕ → K × P, ∃ L : ℝ,
      Tendsto (fun n => g n (pt n)) atTop (𝓝 L) ∧ L ≤ v x z - u x (z-d)) :
    ∀ x z, T ≤ z → u x (z-d) ≤ v x z := by
  intro x z hz
  obtain ⟨pt,L,ht,hL⟩ := limit x z hz
  have hn : 0 ≤ L := by
    apply ge_of_tendsto ht
    exact Eventually.of_forall fun n =>
      (first_contact (g n) edge (initial n) (cont n) (start n) (bd n)
        (pde n) (pt n).2 (pt n).1).le
  exact sub_nonneg.mp (hn.trans hL)

/-- Uniformization over finitely many disjoint components. The empty case
also works. We only require the shifted argument to be above the threshold. -/
theorem finite_slides {I Γ : Type*} [Finite I] (u v : Γ → ℝ → ℝ) (label : Γ → I)
    (mono : ∀ x, Antitone (u x))
    (localSlides : ∀ i, ∃ d > 0, ∃ T : ℝ,
      ∀ x, label x = i → ∀ z ≥ T, u x (z-d) ≤ v x z) :
    ∃ d > 0, ∃ T : ℝ, ∀ x z, T ≤ z → u x (z-d) ≤ v x z := by
  classical
  have agg : ∀ s : Finset I, ∃ d > 0, ∃ T : ℝ,
      ∀ x, label x ∈ s → ∀ z ≥ T, u x (z-d) ≤ v x z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨d,hd,T,h⟩ := ih
      obtain ⟨e,he,U,k⟩ := localSlides i
      refine ⟨min d e,lt_min hd he,max T U,?_⟩
      intro x hx z hz
      rcases Finset.mem_insert.mp hx with eq | mem
      · exact (mono x (sub_le_sub_left (min_le_right _ _) z)).trans
          (k x eq z ((le_max_right _ _).trans hz))
      · exact (mono x (sub_le_sub_left (min_le_left _ _) z)).trans
          (h x mem z ((le_max_left _ _).trans hz))
  letI := Fintype.ofFinite I
  obtain ⟨d,hd,T,h⟩ := agg Finset.univ
  exact ⟨d,hd,T,fun x => h x (Finset.mem_univ _)⟩

theorem past_anti {X Γ : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (Y : Γ → ℝ → X) (E R : ℝ) (x : Γ) : Antitone (past f Y E R x) := by
  intro z w h
  refine csSup_le_csSup (radii_bdd _ _ _ _) ⟨0, Or.inl rfl⟩ ?_
  intro r hr
  rcases hr with eq | ⟨hi,hh⟩
  · exact Or.inl eq
  · exact Or.inr ⟨hi,hyp_lower hh (add_le_add_right h E)⟩

end BartnikCheck
