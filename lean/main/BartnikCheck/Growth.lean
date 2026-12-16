import BartnikCheck.Branches
import Mathlib.Analysis.ODE.Gronwall
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}

def scaled (N : ℝ) (p q : PhasePair) : PhasePair := (p.1-q.1,N*(p.2-q.2))

theorem scaled_dist {N : ℝ} (hn : 1 ≤ N) (p q : PhasePair) :
    dist p q ≤ ‖scaled N p q‖ := by
  simp only [Prod.dist_eq,Prod.norm_def,scaled,Real.norm_eq_abs,Real.dist_eq,abs_mul]
  rw [abs_of_nonneg (show 0 ≤ N by linarith)]
  exact max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) hn)

structure Stability (b : Bilateral X Z Γ) (ρ μ : ℝ) where
  N : ℝ
  C : ℝ
  hn : 1 ≤ N
  hc : 1 ≤ C
  hp : 0 < μ
  ratio : 1 ≤ μ*N
  force : ∀ p q, zone ρ p → zone ρ q → N*|b.F p-b.F q| ≤ μ*dist p q
  graph : ∀ p q, zone ρ p → zone ρ q → ∀ j, |b.U p j-b.U q j| ≤ C*dist p q

namespace Stability
variable {ρ μ : ℝ} (S : Stability b ρ μ)
theorem scaled_rhs {p q : PhasePair} (u : zone ρ p) (w : zone ρ q) :
    ‖(p.2-q.2,S.N*(b.F p-b.F q))‖ ≤ μ*‖scaled S.N p q‖ := by
  have hn : 0 ≤ S.N := zero_le_one.trans S.hn
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
  apply max_le
  · have g : S.N*|p.2-q.2| ≤ ‖scaled S.N p q‖ := by
      simp only [Prod.norm_def,scaled,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
      exact le_max_right _ _
    exact (le_mul_of_one_le_left (abs_nonneg _) S.ratio).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left g S.hp.le)
  · exact (S.force p q u w).trans (mul_le_mul_of_nonneg_left (scaled_dist S.hn p q) S.hp.le)

theorem growth {a g : ℝ → PhasePair} {T R δ : ℝ}
    (da : ∀ t, OrbitAt b.F a t) (dg : ∀ t, OrbitAt b.F g t)
    (za : ∀ t ≥ T, zone ρ (a t)) (zg : ∀ t ∈ Icc T R, zone ρ (g t))
    (init : ‖scaled S.N (g T) (a T)‖ ≤ δ) :
    ∀ t ∈ Icc T R, dist (g t) (a t) ≤ δ*Real.exp (μ*(t-T)) := by
  let d := fun t => scaled S.N (g t) (a t)
  let v := fun t => ((g t).2-(a t).2,S.N*(b.F (g t)-b.F (a t)))
  have der : ∀ t, HasDerivAt d (v t) t := fun t =>
    ((dg t).1.sub (da t).1).prodMk (((dg t).2.sub (da t).2).const_mul S.N)
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le (f:=d) (f':=v) (K:=μ) (ε:=0)
    (b:=R) (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => (der t).hasDerivWithinAt) init (fun t ht => by
      rw [add_zero]; exact S.scaled_rhs (zg t (Ico_subset_Icc_self ht)) (za t ht.1))
  intro t ht
  exact (scaled_dist S.hn _ _).trans (by simpa only [gronwallBound_ε0] using gr t ht)

theorem kick {a : ℝ → PhasePair} {T A y ξ : ℝ} (h : Base f a T)
    (ha : A = (a T).1) (hy : 0 ≤ y) (diff : |y-f.G A| = ξ) :
    ‖scaled S.N (flight b T A y T) (a T)‖ ≤ (S.N/(-(a T).2))*ξ := by
  have hv := (h.signs T le_rfl).2.1
  have e := (h.signs T le_rfl).2.2
  rw [← ha] at e
  let u := Real.sqrt y
  let v := -(a T).2
  have pv : 0 < v := neg_pos.mpr hv
  have id : |u-v| * (u+v) = ξ := by
    rw [← abs_of_nonneg (show 0 ≤ u+v from add_nonneg (Real.sqrt_nonneg _) pv.le),
      ← abs_mul,show (u-v)*(u+v) = y-f.G A by
        have su : u^2=y := Real.sq_sqrt hy
        have sv : v^2=f.G A := by unfold v;rw [neg_sq,e]
        linarith]
    exact diff
  have bound : |u-v| ≤ ξ/v := by
    rw [le_div_iff₀ pv,← id]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hn : 0 ≤ S.N := zero_le_one.trans S.hn
  rw [launch_value,Prod.norm_def]
  simp only [scaled,ha,sub_self,Real.norm_eq_abs,abs_zero,abs_mul,abs_of_nonneg hn]
  have eq : -Real.sqrt y - (a T).2 = -(u-v) := by unfold u v;ring
  rw [eq,abs_neg, max_eq_right (mul_nonneg hn (abs_nonneg _)),div_mul_eq_mul_div,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound hn
end Stability
end BartnikCheck
