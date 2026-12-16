import BartnikCheck.DistanceLine
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- N192 §2. An integrated BV upper inequality on a stopped interval.
m can be any constant majorant. At a premature exit the upper trace
would have to reach the threshold. No attainment of a supremum is needed. -/
structure Stopped (L lam δ l a : ℝ) where
  s : ℝ
  t : ℝ
  z : ℝ → ℝ
  hs : 0 ≤ s
  hst : s ≤ t
  htl : t ≤ l
  bounds : ∀ r ∈ Icc s t, 0 ≤ z r ∧ z r ≤ δ
  exit : t = l ∨ δ ≤ z t
  integrated : ∀ m : ℝ, (∀ r ∈ Icc s t, z r ≤ m) → ∀ r ∈ Icc s t,
    z r ≤ a + L*m*(r-s) + lam*(r^2-s^2)/2

namespace Stopped
variable {L lam δ l a : ℝ} (A : Stopped L lam δ l a)
theorem bound (hl : 0 ≤ L) (short : L*l ≤ 1/2) (neg : lam ≤ 0) :
    ∀ r ∈ Icc A.s A.t, A.z r ≤ 2*a := by
  let m := sSup (A.z '' Icc A.s A.t)
  have le : ∀ r ∈ Icc A.s A.t, A.z r ≤ m :=
    fun r h => le_csSup ⟨δ,by rintro _ ⟨x,hx,rfl⟩;exact (A.bounds _ hx).2⟩ ⟨r,h,rfl⟩
  have hs : A.s ∈ Icc A.s A.t := ⟨le_rfl,A.hst⟩
  have hm := (A.bounds _ hs).1.trans (le _ hs)
  have sm : m ≤ a + m/2 := by
    apply csSup_le (s:=A.z '' Icc A.s A.t) ⟨A.z A.s,⟨A.s,hs,rfl⟩⟩
    rintro _ ⟨r,hr,rfl⟩
    have du := mul_le_mul_of_nonneg_left
      (show r-A.s ≤ l by linarith [A.hs,hr.2,A.htl]) hl
    have loss := mul_nonpos_of_nonpos_of_nonneg neg
      (sub_nonneg.mpr (pow_le_pow_left₀ A.hs hr.1 2))
    linarith [A.integrated m le r hr,mul_le_mul_of_nonneg_right (du.trans short) hm]
  exact fun r hr => (le r hr).trans (by linarith)

include A in
theorem impossible (hl : 0 ≤ L) (short : L*l ≤ 1/2) (neg : lam < 0)
    (small : 2*a < δ) (early : A.s ≤ l/2) (tiny : 16*a < -lam*l^2) : False := by
  have ub := A.bound hl short neg.le
  have ht : A.t ∈ Icc A.s A.t := ⟨A.hst,le_rfl⟩
  have last := ub A.t ht
  have done : A.t = l := A.exit.resolve_right (by linarith)
  have ha := (A.bounds _ ht).1.trans last
  have len : L*(A.t-A.s) ≤ 1/2 := by nlinarith [A.hs]
  have sq := pow_le_pow_left₀ A.hs early 2
  have k := A.integrated (2*a) ub _ ht
  have g : lam*(l/2)^2 ≤ lam*A.s^2 := mul_le_mul_of_nonpos_left sq neg.le
  have hn := (A.bounds _ ht).1
  rw [done] at k hn len
  linarith [hn,mul_le_mul_of_nonneg_right len ha]
end Stopped

/-- N185 §1. A uniform Taylor remainder at the two polynomial leaves. -/
theorem cubic_guards {l C A r f g : ℝ} (h : 0 < l) (hc : 0 ≤ C) (hr : 0 < r)
    (ha : 0 ≤ A) (large : C*(1+2*l) ≤ 3*A) (small : A*r ≤ l/2)
    (plus : |f-2*l*r| ≤ C*(r^2+(l*r^2+A*r^3)))
    (minus : |g-2*l*r| ≤ C*(r^2+(l*r^2-A*r^3))) :
    f ≤ 2*l*r + 3*A*r^2 ∧ 2*l*r - 3*A*r^2 ≤ g := by
  have b := mul_le_mul_of_nonneg_right (show A*r ≤ l by linarith) (sq_nonneg r)
  have h1 := mul_le_mul_of_nonneg_left (show r^2+(l*r^2+A*r^3) ≤ (1+2*l)*r^2 by linarith) hc
  have h2 := mul_le_mul_of_nonneg_left (show r^2+(l*r^2-A*r^3) ≤ (1+2*l)*r^2 by
    linarith [show 0 ≤ A*r^3 by positivity,show 0 ≤ l*r^2 by positivity]) hc
  constructor <;> linarith [(abs_le.mp plus).2,(abs_le.mp minus).1,
    mul_le_mul_of_nonneg_right large (sq_nonneg r)]

/-- Uniform bound on the difference of the singular reciprocal roots.
In particular no individual integrability at zero is required. -/
theorem endpoint_gap {l A r : ℝ} (h : 0 < l) (ha : 0 ≤ A)
    (hr : 0 < r) (small : A*r ≤ l/2) :
    0 ≤ 1/Real.sqrt (l*r^2-A*r^3) - 1/Real.sqrt (l*r^2+A*r^3) ∧
    1/Real.sqrt (l*r^2-A*r^3) - 1/Real.sqrt (l*r^2+A*r^3) ≤ A/(Real.sqrt (l/2))^3 := by
  let u := Real.sqrt (l*r^2-A*r^3)
  let v := Real.sqrt (l*r^2+A*r^3)
  let c := Real.sqrt (l/2)
  have hc : 0 < c := by unfold c; positivity
  have m : (c*r)^2 ≤ l*r^2-A*r^3 := by
    rw [mul_pow,show c^2 = l/2 from Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_right small (sq_nonneg r)]
  have n : l*r^2-A*r^3 ≤ l*r^2+A*r^3 := by linarith [show 0 ≤ A*r^3 by positivity]
  have cu : c*r ≤ u := by
    unfold u
    exact (Real.le_sqrt (by positivity) ((sq_nonneg _).trans m)).mpr m
  have uv : u ≤ v := Real.sqrt_le_sqrt n
  have hu := (show 0 < c*r by positivity).trans_le cu
  have hv := hu.trans_le uv
  have eq : (v-u)*(v+u) = 2*A*r^3 := by
    have q := (sq_nonneg _).trans m
    have e : u^2 = _ := Real.sq_sqrt q
    have f : v^2 = _ := Real.sq_sqrt (q.trans n)
    nlinarith
  change 0 ≤ 1/u - 1/v ∧ 1/u - 1/v ≤ A/c^3
  rw [div_sub_div _ _ hu.ne' hv.ne',one_mul,mul_one]
  refine ⟨div_nonneg (sub_nonneg.mpr uv) (by positivity),?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < v+u by positivity)
  have p := mul_le_mul cu (cu.trans uv) (by positivity) hu.le
  have q := mul_le_mul p (show 2*(c*r) ≤ v+u by linarith) (by positivity) (by positivity)
  have hq := congrArg (fun x => x*c^3) eq
  dsimp at hq
  linarith [mul_le_mul_of_nonneg_left q ha]
end BartnikCheck
