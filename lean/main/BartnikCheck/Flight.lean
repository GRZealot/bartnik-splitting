import BartnikCheck.FirstExit
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
    {b : Bilateral X Z Γ} {f : ScalarFlow b.F}

def flight (b : Bilateral X Z Γ) (T A y t : ℝ) : PhasePair :=
  b.flow (t-T) (A,-Real.sqrt y)

theorem launch_value (b : Bilateral X Z Γ) (T A y : ℝ) :
    flight b T A y T = (A,-Real.sqrt y) := by
  unfold flight; rw [sub_self]; exact (b.centre_group _ 0 0).1

theorem flight_ode (b : Bilateral X Z Γ) (T A y t : ℝ) : OrbitAt b.F (flight b T A y) t := by
  obtain ⟨d,e,_⟩ := b.centre_ode (A,-Real.sqrt y) (t-T)
  have a : HasDerivAt (fun z => z-T) 1 t := (hasDerivAt_id' t).sub_const T
  constructor
  · simpa only [mul_one,Function.comp_def,flight] using d.comp t a
  · simpa only [mul_one,Function.comp_def,flight] using e.comp t a

theorem flight_cont [TopologicalSpace Γ] (h : ∀ x, Joint (fun j t => b.read (b.τ t x) j))
    (T A y : ℝ) : Joint (liftGraph b (flight b T A y)) := by
  have eq : (fun p : Γ × ℝ => liftGraph b (flight b T A y) p.1 p.2) =
      (fun p : Γ × ℝ => b.read (b.τ p.2 (b.core (A,-Real.sqrt y))) p.1) ∘
      (fun p : Γ × ℝ => (p.1,p.2-T)) := by
    funext p
    exact congrFun (b.centre_ode _ _).2.2 _
  unfold Joint
  rw [eq]
  exact (h _).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))

theorem flight_flip {T A y τ : ℝ} (turn : (flight b T A y τ).2 = 0) (z : ℝ) :
    flight b T A y (2*τ-z) = flipB (flight b T A y z) := by
  let p : PhasePair := (A,-Real.sqrt y)
  let u := b.τ (τ-T) (b.core p)
  have sol := b.shiftSolve _ (b.core_spec p).1 (τ-T)
  have fixed : b.rev u = u := by
    rw [← b.identify (b.revSolve _ sol),b.revInit]
    have eq : flipB (b.init u) = b.init u := Prod.ext rfl (neg_eq_self.mpr turn)
    rw [eq,b.identify sol]
  have h := b.reverse u (τ-z)
  rw [fixed] at h
  unfold u at h
  rw [b.addTime,b.addTime,show τ-T+(τ-z)=2*τ-z-T by ring,show τ-T+ -(τ-z)=z-T by ring] at h
  exact (congrArg b.init h).trans (b.revInit _)

structure Base (f : ScalarFlow b.F) (a : ℝ → PhasePair) (T : ℝ) : Prop where
  ode : ∀ z, OrbitAt b.F a z
  signs : ∀ z ≥ T, 0 < (a z).1 ∧ (a z).2 < 0 ∧ (a z).2^2 = f.G (a z).1

variable {a : ℝ → PhasePair} {T : ℝ}
theorem Base.anti (h : Base f a T) : AntitoneOn (fun z => (a z).1) (Ici T) :=
  antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun z _ => (h.ode z).1.continuousAt.continuousWithinAt)
    (fun z _ => (h.ode z).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (h.ode z).1.deriv.le.trans (h.signs z (interior_subset hz)).2.1.le)

theorem ScalarFlow.gap {F : PhasePair → ℝ} (f : ScalarFlow F) (A u y : ℝ) :
    (f.G A < y → f.G u < f.Φ u A y) ∧ (y < f.G A → f.Φ u A y < f.G u) := by
  have e : f.Φ u A (f.G A) = f.G u := f.compose _ _ _ _
  exact ⟨fun h => e ▸ f.increasing u A h,fun h => e ▸ f.increasing u A h⟩

theorem compare_plus (h : Base f a T) {A y R q M : ℝ}
    (ha : A = (a T).1) (hy : f.G A < y)
    (d : ∀ z ∈ Icc T R, Down (flight b T A y) (fun u => f.Φ u A y) q A M z) :
    ∀ z ∈ Icc T R, (flight b T A y z).1 ≤ (a z).1 := by
  have o := flight_ode b T A y
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f':=fun t => (flight b T A y t).2) (B':=fun t => (a t).2)
    (fun t _ => (o t).1.continuousAt.continuousWithinAt)
    (fun t _ => (o t).1.hasDerivWithinAt) _ (fun t => (h.ode t).1)
  · intro t ht eq
    have u := d t (Ico_subset_Icc_self ht)
    have sq := u.2.2.1
    rw [eq] at sq
    have lt := (f.gap A (a t).1 y).1 hy
    nlinarith [u.2.1,(h.signs t ht.1).2.2]
  · rw [launch_value,ha]

theorem compare_minus (h : Base f a T) {A y R q M : ℝ}
    (ha : A = (a T).1) (hy : y < f.G A)
    (d : ∀ z ∈ Icc T R, Down (flight b T A y) (fun u => f.Φ u A y) q A M z) :
    ∀ z ∈ Icc T R, (a z).1 ≤ (flight b T A y z).1 := by
  have o := flight_ode b T A y
  apply image_le_of_deriv_right_lt_deriv_boundary
    (B':=fun t => (flight b T A y t).2) (f':=fun t => (a t).2)
    (fun t _ => (h.ode t).1.continuousAt.continuousWithinAt)
    (fun t _ => (h.ode t).1.hasDerivWithinAt) _ (fun t => (o t).1)
  · intro t ht eq
    have u := d t (Ico_subset_Icc_self ht)
    have sq := u.2.2.1
    rw [← eq] at sq
    have lt := (f.gap A (a t).1 y).2 hy
    nlinarith [(h.signs t ht.1).2.1,(h.signs t ht.1).2.2]
  · rw [launch_value,ha]
end BartnikCheck
