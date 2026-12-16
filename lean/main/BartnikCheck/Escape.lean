import BartnikCheck.NullBoundary
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- N178. A left-pointing lower support at every positive parameter
suffices. This avoids differentiability of the distance at cut points. -/
theorem supported_drop {f : ℝ → ℝ} {b A : ℝ} (hb : 0 < b)
    (cont : ContinuousOn f (Icc 0 b))
    (lower : ∀ s ∈ Ioc 0 b, ∃ g : ℝ → ℝ, ∃ a < -A,
      HasDerivAt g a s ∧ g s = f s ∧ ∀ᶠ t in 𝓝[<] s, g t ≤ f t) :
    f b + A*b ≤ f 0 := by
  let h := fun t => f t + A*t
  have hc : ContinuousOn h (Icc 0 b) :=
    cont.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨s,hs,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.le) hc
  have endval : h b ≤ h s := m ⟨hb.le,le_rfl⟩
  rcases hs.1.eq_or_lt with z|pos
  · simpa [h,← z] using endval
  obtain ⟨g,a,ha,d,e,supp⟩ := lower s ⟨pos,hs.2⟩
  have sl := ((hasDerivAt_iff_tendsto_slope.mp d).mono_left
    (nhdsLT_le_nhdsNE s)).eventually (gt_mem_nhds ha)
  obtain ⟨t,ht,le,lt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT pos)).and
    (supp.and sl)).exists
  rw [slope_def_field,div_lt_iff_of_neg (sub_neg.mpr ht.2),e] at lt
  have hi : f t + A*t ≤ f s + A*s := m ⟨ht.1.le,ht.2.le.trans hs.2⟩
  linarith

/-- A bounded-distance escaping family is impossible. For each velocity
bound, compact flow images capture the endpoints of bounded-speed segments. -/
theorem escape_contradiction {X : Type*} [TopologicalSpace X] {z : ℕ → X} {b M : ℝ}
    (hb : 0 < b) (f : ℕ → ℝ → ℝ)
    (esc : ∀ K : Set X, IsCompact K → ∀ᶠ n in atTop, z n ∉ K)
    (ran : ∀ n, f n 0 ≤ M ∧ 0 ≤ f n b)
    (cont : ∀ n, ContinuousOn (f n) (Icc 0 b))
    (support : ∀ A > (0:ℝ), ∃ K : Set X, IsCompact K ∧
      ∀ n, ∀ s ∈ Ioc 0 b, ∃ g : ℝ → ℝ, ∃ a : ℝ, HasDerivAt g a s ∧
        g s = f n s ∧ (∀ᶠ t in 𝓝[<] s, g t ≤ f n t) ∧ (-A ≤ a → z n ∈ K)) :
    False := by
  obtain ⟨A,hA⟩ := exists_gt (max 0 (M/b))
  obtain ⟨K,k,p⟩ := support A ((le_max_left _ _).trans_lt hA)
  obtain ⟨n,hn⟩ := (esc K k).exists
  have h := supported_drop (A:=A) hb (cont n) (by
    intro s hs
    obtain ⟨g,a,d,e,u,q⟩ := p n s hs
    exact ⟨g,a,lt_of_not_ge (mt q hn),d,e,u⟩)
  linarith [(ran n).1,(ran n).2,(div_lt_iff₀ hb).mp ((le_max_right _ _).trans_lt hA)]

/-- N182. One fixed intermediate time works for the whole compact set. -/
theorem uniform_late {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (U : ℕ → Set X) (op : ∀ n, IsOpen (U n)) (mono : Monotone U)
    (cover : ∀ x ∈ K, ∃ n, x ∈ U n) {b : ℕ → ℝ} {a : ℕ → X → ℝ}
    (join : ∀ n, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, x ∈ U n → b i ≤ a i x+C) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, b i-a i x ≤ C := by
  obtain ⟨n,h⟩ := hk.elim_directed_cover U op
    (fun x hx => mem_iUnion.mpr (cover x hx)) (fun i j =>
      ⟨max i j,mono (le_max_left _ _),mono (le_max_right _ _)⟩)
  obtain ⟨C,hc⟩ := join n
  exact ⟨C,hc.mono fun i hi x hx => by linarith [hi x hx (h hx)]⟩
end BartnikCheck
