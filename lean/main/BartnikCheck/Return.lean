import BartnikCheck.Flight
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}

def zone (ρ : ℝ) (p : PhasePair) := |p.1| ≤ ρ ∧ p.2^2 ≤ 4*ρ^2

structure ReturnArc (a g : ℝ → PhasePair) (G : ℝ → ℝ) (T r ρ R : ℝ) : Prop where
  hr : T ≤ R
  back : (g R).1 = (a T).1
  up : 0 ≤ (g R).2
  all : ∀ z ∈ Icc T R, zone ρ (g z) ∧ r ≤ (g z).1 ∧ (a z).1 ≤ (g z).1 ∧
    (g z).2^2 ≤ G (g z).1

theorem return_arc {a : ℝ → PhasePair} {T A y r ρ τ : ℝ}
    (h : Base f a T) (ha : A = (a T).1) (ar : A ≤ ρ) (hr : 0 < r)
    (hy : y < f.G A) (root : f.Φ r A y = 0)
    (ht : T < τ) (endp : (flight b T A y τ).1 = r)
    (d : ∀ z ∈ Icc T τ, Down (flight b T A y) (fun u => f.Φ u A y) r A (4*ρ^2) z) :
    ReturnArc a (flight b T A y) f.G T r ρ (2*τ-T) := by
  have e := (d τ (right_mem_Icc.mpr ht.le)).2.2.1
  simp only [endp,root] at e
  have turn : (flight b T A y τ).2 = 0 := sq_eq_zero_iff.mp e
  have endv := flight_flip turn T
  rw [launch_value] at endv
  refine ⟨by linarith,by rw [endv];exact ha,by simp [endv,flipB,Real.sqrt_nonneg],?_⟩
  intro z hz
  obtain ⟨u,hu,huz,ex,ev⟩ : ∃ u ∈ Icc T τ, u ≤ z ∧
      (flight b T A y z).1 = (flight b T A y u).1 ∧
      (flight b T A y z).2^2 = (flight b T A y u).2^2 := by
    rcases le_total z τ with le|le
    · exact ⟨z,⟨hz.1,le⟩,le_rfl,rfl,rfl⟩
    have eq := flight_flip turn (2*τ-z)
    rw [show 2*τ-(2*τ-z)=z by ring] at eq
    exact ⟨2*τ-z,⟨by linarith [hz.2],by linarith⟩,by linarith,by rw [eq];rfl,
      by rw [eq];simp [flipB]⟩
  obtain ⟨bounds,_,energy,small⟩ := d u hu
  unfold zone
  rw [ex,ev]
  refine ⟨⟨?_,small.le⟩,bounds.1,?_,energy.trans_le ((f.gap A _ y).2 hy).le⟩
  · rw [abs_of_pos (hr.trans_le bounds.1)]
    exact bounds.2.trans ar
  · exact (h.anti (show u ∈ Ici T from hu.1) (show z ∈ Ici T from hz.1) huz).trans
      (compare_minus h ha hy d u hu)
end BartnikCheck
