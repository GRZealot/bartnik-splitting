import BartnikCheck.Growth
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {Γ : Type*} {p : Rates Γ} {Q : Graph Γ → Graph Γ} {x : Γ} {z : ℝ}

def Fits (J : p.LocalJet Q x z) (v : Graph Γ) (r : ℝ) := J.reg v ∧ J.size v ≤ r

structure Fibre (p : Rates Γ) (Q : Graph Γ → Graph Γ) (x : Γ) (z L R : ℝ) where
  J : p.LocalJet Q x z
  ball : ∀ v, Fits J v R → J.ok v
  add : ∀ v w, J.reg v → J.reg w → Fits J (v+w) (J.size v + J.size w)
  smul : ∀ (a : ℝ) v, J.reg v → Fits J (a • v) (|a| * J.size v)
  spatial : (Γ → ℝ) → ℝ
  kernel : ∀ a : ℝ, spatial (a • p.e) = 0
  linearize : ∀ v, J.reg v → J.d 0 v =
    -deriv (deriv (v x)) z + spatial (fun y => v y z)
  mode : ∀ T (a : ℝ), 0 ≤ a →
    let g : Graph Γ := fun j t => a*p.e j*Real.exp (-p.σ*(t-T))
    Fits J g (L*g x z)
  localize : ∀ (v w : Graph Γ) r, (∀ᶠ t in 𝓝 z, ∀ j, v j t = w j t) → Fits J v r → Fits J w r

namespace Fibre
variable {L R : ℝ} (H : Fibre p Q x z L R)
    {v w : Graph Γ} {u t : ℝ}
theorem sum (a : Fits H.J v u) (b : Fits H.J w t) : Fits H.J (v+w) (u+t) :=
  let e := H.add v w a.1 b.1
  ⟨e.1,e.2.trans (add_le_add a.2 b.2)⟩

theorem scale (a : Fits H.J v u) {c : ℝ} (hc : |c| ≤ 1) : Fits H.J (c • v) u :=
  let e := H.smul c v a.1
  ⟨e.1,e.2.trans ((mul_le_of_le_one_left (H.J.nn v) hc).trans a.2)⟩

theorem diff (a : Fits H.J v u) (b : Fits H.J w t) : Fits H.J (v-w) (u+t) := by
  simpa [sub_eq_add_neg] using H.sum a (H.scale b (c:=-1) (by simp))

theorem square {V P : Graph Γ} (a : Fits H.J V (R/8)) (d : Fits H.J P (R/8))
    (e : Fits H.J (w-V) (R/8)) (i j : ℝ) (hi : i ∈ Icc (0:ℝ) 1) (hj : j ∈ Icc (0:ℝ) 1) :
    H.J.ok (rectangle V P w i j) := by
  have g := H.sum (H.sum a (H.scale (H.diff d a) (show |i| ≤ 1 by rw [abs_of_nonneg hi.1];exact hi.2)))
    (H.scale e (show |j| ≤ 1 by rw [abs_of_nonneg hj.1];exact hj.2))
  apply H.ball
  exact ⟨g.1,g.2.trans (by linarith [H.J.nn V,a.2])⟩

theorem line_fits {V P : Graph Γ} {p' : Rates Γ} {T s sign : ℝ}
    (d : Fits H.J P (R/8)) (e : Fits H.J (w-V) (R/8))
    (m : Fits H.J (p'.bump T s) (R/8)) (sg : |sign| = 1) (ht : t ∈ Icc (0:ℝ) 1) :
    Fits H.J (p'.line V P w sign T s t) R := by
  have h : |t*sign| ≤ 1 := by rw [abs_mul,sg,mul_one,abs_of_nonneg ht.1]; exact ht.2
  have a := H.sum (H.sum d e) (H.scale m h)
  have eq : p'.line V P w sign T s t = P+(w-V)+(t*sign) • p'.bump T s := by
    funext y q; simp [Rates.line]; ring
  rw [eq]
  exact ⟨a.1,a.2.trans (by linarith [H.J.nn P,d.2])⟩

def transport (q : Rates Γ) (eq : q.C = p.C) : q.LocalJet Q x z where
  size := H.J.size
  reg := H.J.reg
  ok := H.J.ok
  d := H.J.d
  nn := H.J.nn
  scalar := H.J.scalar
  first := H.J.first
  second := by rw [eq];exact H.J.second

end Fibre
end BartnikCheck
