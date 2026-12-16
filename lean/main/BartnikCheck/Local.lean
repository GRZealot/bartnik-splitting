import BartnikCheck.CriticalEnd
open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*} [TopologicalSpace Γ]

def shifted (g : Graph Γ) (a : ℝ) : Graph Γ := fun x z => g x (z+a)

def StripSmooth (good : Graph Γ → ℝ → Prop) (g : Graph Γ) (T R : ℝ) :=
  ∀ t ∈ Ioo T R, good g t

/-- Local test hypotheses only. At a height y the admissible test
function is smooth in some open band containing y. -/
structure LocalTests (Q : Graph Γ → Graph Γ) (good : Graph Γ → ℝ → Prop)
    (u v : Graph Γ) (Z : ℝ) : Prop where
  equiv : ∀ g a y, good g (y+a) →
    good (shifted g a) y ∧ ∀ x, Q (shifted g a) x y = Q g x (y+a)
  sup : ∀ g x y, Z < y → good g y → g x y = v x y →
    (∀ᶠ p : Γ × ℝ in 𝓝 (x,y), g p.1 p.2 ≤ v p.1 p.2) → 0 ≤ Q g x y
  sub : ∀ g x y, Z < y → good g y → 0 < u x y → u x y = g x y →
    (∀ᶠ p : Γ × ℝ in 𝓝 (x,y), u p.1 p.2 ≤ g p.1 p.2) → Q g x y ≤ 0

theorem touch_of_local {Q : Graph Γ → Graph Γ} {good : Graph Γ → ℝ → Prop}
    {u v : Graph Γ} {Z : ℝ} (h : LocalTests Q good u v Z) :
    ∀ᶠ T in atTop, Touch Q (StripSmooth good) u v T := by
  filter_upwards [eventually_ge_atTop (Z+1)] with T hT
  constructor
  · intro g R hg d hd s hs all x z hz hr eq
    have shift : z+d+(s-d) = z+s := by ring
    obtain ⟨ok,same⟩ := h.equiv g (s-d) (z+d) (by
      rw [shift]; exact hg _ ⟨by linarith,hr⟩)
    have close : ∀ᶠ p : Γ × ℝ in 𝓝 (x,z+d), shifted g (s-d) p.1 p.2 ≤ v p.1 p.2 := by
      have ev : ∀ᶠ p : Γ × ℝ in 𝓝 (x,z+d), p.2 ∈ Ioo (T+d) (R-s+d) :=
        continuous_snd.continuousAt.tendsto.eventually
          (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith : T+d < z+d)
            (by linarith : z+d < R-s+d)))
      filter_upwards [ev] with p hp
      have a := all p.1 (p.2-d) (by linarith [hp.1]) (by linarith [hp.2])
      rw [sub_add_cancel,show p.2-d+s=p.2+(s-d) by ring] at a
      exact a
    have q := h.sup _ x _ (by linarith [hd.1] : Z < z+d) ok
      (by unfold shifted; rwa [shift]) close
    rwa [same x,shift] at q
  · intro g R hg d hd s hs all x z hz pos eq
    have shift : z-d+s+(d-s) = z := by ring
    obtain ⟨ok,same⟩ := h.equiv g (d-s) (z-d+s) (by rw [shift]; exact hg z hz)
    have close : ∀ᶠ p : Γ × ℝ in 𝓝 (x,z-d+s), u p.1 p.2 ≤ shifted g (d-s) p.1 p.2 := by
      have ev : ∀ᶠ p : Γ × ℝ in 𝓝 (x,z-d+s), p.2 ∈ Ioo (T-d+s) (R-d+s) :=
        continuous_snd.continuousAt.tendsto.eventually
          (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith [hz.1] : T-d+s < z-d+s)
            (by linarith [hz.2] : z-d+s < R-d+s)))
      filter_upwards [ev] with p hp
      have a := all p.1 (p.2+(d-s)) ⟨by linarith [hp.1],by linarith [hp.2]⟩
      rw [show p.2+(d-s)-d+s=p.2 by ring] at a
      exact a
    have q := h.sub _ x _ (by linarith [hd.2,hz.1] : Z < z-d+s) ok pos
      (by unfold shifted; rwa [shift]) close
    rwa [same x,shift] at q
end BartnikCheck
