import BartnikCheck.Contact

namespace BartnikCheck
variable {X : Type*} [TopologicalSpace X]

/-- N190–191. Select the tube *after* choosing the maximizing sequence.
Only crossings along a subsequence of that one sequence are needed.
The geometric crossing and the analytic comparison are explicit inputs. -/
theorem sequence_contact {f : ℕ → X → ℝ} {b : X → ℝ} {S K : Set X} {B C E : ℝ}
    (hb : Continuous b)
    (tr : Transfer (fun i x => f i x - b x) S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (norm : ∀ i, ∃ y ∈ K, B ≤ f i y - b y)
    (defE : E = sSup (levels (fun i x => f i x - b x) S))
    (crossing : ∀ y : ℕ → X, (∀ n, y n ∈ S) →
      (∀ L : Set X, IsCompact L → ∃ N, ∀ n ≥ N, y n ∉ L) →
      ∃ (Γ : Type) (Y : Γ → ℝ → X) (v : Γ → ℝ → ℝ) (R Z : ℝ),
        (∀ x, ContinuousOn (Y x) (Set.Ioc 0 R)) ∧
        (∀ x, StrictAntiOn (b ∘ Y x) (Set.Ioc 0 R)) ∧
        (∀ x z, Z ≤ z → v x z ∈ Set.Ioc 0 R ∧ b (Y x (v x z)) = z) ∧
        (∀ N : ℕ, ∀ T : ℝ, ∃ n ≥ N, ∃ x z, T ≤ z ∧
          ∀ a, Hyp f (y n) (a + b (y n)) → Hyp f (Y x (v x z)) (a + z)) ∧
        ((∀ x z, Z ≤ z → past f Y E R x z < v x z) →
          ∃ d > 0, ∃ T : ℝ, ∀ x z, T ≤ z → past f Y E R x (z-d) ≤ v x z)) :
    (∀ w a, Hyp f w a → a ≤ E + b w) ∧ ∃ y, Hyp f y (E + b y) := by
  obtain ⟨_, _, _, ub, approxE⟩ := finite_excess tr sb hk norm
  rw [← defE] at ub approxE
  constructor
  · intro w a h
    have h0 : Hyp (fun i x => f i x - b x) w (a - b w) := by
      apply (hyp_sub_iff hb w _).2
      rw [sub_add_cancel]
      exact h
    linarith [ub w _ h0]
  by_contra! noHit
  have none : ∀ x, ¬ Hyp (fun i y => f i y - b y) x E :=
    fun x h => noHit x ((hyp_sub_iff hb x E).1 h)
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have pos : ∀ n, 0 < e n := fun n => one_div_pos.mpr (by positivity)
  have small : ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ n ≥ N, e n < d := by
    intro d hd
    obtain ⟨N,hn⟩ := exists_nat_gt (1 / d)
    refine ⟨N, fun n h => ?_⟩
    have hN : (N : ℝ) ≤ n := by exact_mod_cast h
    exact (one_div_lt (by positivity : 0 < (n : ℝ) + 1) hd).2 (by linarith)
  choose y hy high using fun n => approxE (E-e n) (sub_lt_self _ (pos n))
  have escapes : ∀ L : Set X, IsCompact L → ∃ N, ∀ n ≥ N, y n ∉ L := by
    intro L hL
    obtain ⟨l,hl,gap⟩ := escape_compact none hL
    obtain ⟨N,hN⟩ := small (E-l) (by linarith)
    exact ⟨N, fun n hn hin => gap (y n) hin (hyp_lower (high n) (by linarith [hN n hn]))⟩
  obtain ⟨Γ,Y,v,R,Z,axes,time,inv,move,slide⟩ := crossing y hy escapes
  have dec : ∀ x, StrictAntiOn (v x) (Set.Ici Z) := by
    intro x z hz w hw hzw
    obtain ⟨hzI,hzv⟩ := inv x z hz
    obtain ⟨hwI,hwv⟩ := inv x w hw
    by_contra! h
    have hn := (time x).antitoneOn hzI hwI h
    simp only [Function.comp_apply, hzv, hwv] at hn
    exact hzw.not_ge hn
  have ordered : ∀ x z, Z ≤ z → past f Y E R x z < v x z := by
    intro x z hz
    obtain ⟨hI, hh⟩ := inv x z hz
    exact strict_radii (axes x) (time x) noHit hI hh
  apply slide_excludes dec _ (slide ordered)
  intro T δ hd
  obtain ⟨N,hN⟩ := small δ hd
  obtain ⟨n,hn,x,z,hz,hmove⟩ := move N (max Z T)
  refine ⟨x,z,e n,(le_max_right _ _).trans hz,pos n,hN n hn,
    (inv x z ((le_max_left _ _).trans hz)).1, ?_⟩
  rw [show E + (z - e n) = E - e n + z by ring]
  exact hmove _ ((hyp_sub_iff hb _ _).1 (high n))

end BartnikCheck
