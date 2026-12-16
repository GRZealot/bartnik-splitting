import BartnikCheck.StripEstimates

open Filter Topology Set
namespace BartnikCheck
abbrev Graph (Γ : Type*) := Γ → ℝ → ℝ
variable {Γ : Type*}

/-- Both signs use the same Q. Smooth denotes admissibility as an interior
test on a strip. A clamped extension need not be smooth at its ends. -/
structure Touch (Q : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (u v : Graph Γ) (T : ℝ) : Prop where
  above : ∀ g R, Smooth g T R → ∀ d ∈ Ioo (0:ℝ) 1, ∀ s ≥ (0:ℝ),
    (∀ x z, T ≤ z → z+s ≤ R → g x (z+s) ≤ v x (z+d)) →
    ∀ x z, T < z → z+s < R → g x (z+s) = v x (z+d) → 0 ≤ Q g x (z+s)
  below : ∀ g R, Smooth g T R → ∀ d ∈ Ioo (0:ℝ) 1, ∀ s ≥ (0:ℝ),
    (∀ x z, z ∈ Icc T R → u x (z-d+s) ≤ g x z) →
    ∀ x z, z ∈ Ioo T R → 0 < u x (z-d+s) → u x (z-d+s) = g x z → Q g x z ≤ 0

/-- A is the signed operator Q or -Q. The three exact solutions are V,
the perturbed graph Vp, and w. W=Vp+w-V is the fourth corner. -/
def JetBox (A : Graph Γ → Graph Γ) (w g : Graph Γ) (T R s : ℝ) :=
  ∃ (V Vp : Graph Γ) (C D E B μ κ σ : ℝ),
    0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ E ∧ C*D*E < B ∧ σ ≤ κ-μ ∧
    ∀ x z, z ∈ Ioo T R →
    let W := fun y t => Vp y t + w y t - V y t
    A Vp x z = 0 ∧ A w x z = 0 ∧ A V x z = 0 ∧
    (∃ j ≥ (0:ℝ), ∃ p ≥ (0:ℝ),
      |A W x z - A Vp x z - A w x z + A V x z| ≤ C*j*p ∧
      j ≤ D*s^2*Real.exp (μ*(z-T)) ∧ p ≤ E*Real.exp (-κ*(z-T))) ∧
    A g x z ≤ A W x z - B*s^2*Real.exp (-σ*(z-T))

theorem box_residual {A : Graph Γ → Graph Γ} {w g : Graph Γ} {T R s : ℝ}
    (hs : 0 < s) (h : JetBox A w g T R s) : Residual (A g) T R := by
  obtain ⟨V,Vp,C,D,E,B,μ,κ,σ,hC,hD,hE,hB,hr,H⟩ := h
  refine ⟨C*D*E,B,κ-μ,σ,s^2,mul_nonneg (mul_nonneg hC hD) hE,hB,hr,
    pow_pos hs 2,?_⟩
  intro x z hz
  obtain ⟨a,b,c,⟨j,hj,p,hp,m,δ,ε⟩,push⟩ := H x z hz
  exact ⟨_,mixed_error hC hj hp ⟨a,b,c⟩ m δ ε,push⟩

variable [TopologicalSpace Γ]

/-- Bounds along a family of finite orbits. The time growth exponent and
constants can depend on T but must be uniform in n. -/
structure Family (A : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (w : Graph Γ) (T : ℝ) (s : ℕ → ℝ) where
  R : ℕ → ℝ
  f : ℕ → Graph Γ
  grow : Tendsto R atTop atTop
  cont : ∀ n, Joint (f n)
  smooth : ∀ n, Smooth (f n) T (R n)
  box : ∀ n, JetBox A w (f n) T (R n) (s n)
  close : ∃ C ≥ (0:ℝ), ∃ μ ≥ (0:ℝ), ∀ n x z, z ∈ Icc T (R n) →
      |f n x z - w x z| ≤ C * (s n)^2 * Real.exp (μ*(z-T))

structure Outgoing (Q : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (w : Graph Γ) (T : ℝ) (s : ℕ → ℝ) extends Family Q Smooth w T s where
  major : ∃ (a : ℝ → ℝ) (e : ℕ → ℝ), Tendsto a atTop (𝓝 0) ∧
    Tendsto e atTop (𝓝 0) ∧ ∀ n x z, z ∈ Icc T (R n) → f n x z ≤ a z + e n
  finish : ∃ μ κ D E B c : ℝ, 2*μ ≤ κ ∧ 0 ≤ E ∧ 0 < c ∧ ∀ n,
    T ≤ R n ∧ s n ≤ D*(s n)^2*Real.exp (μ*(R n-T)) ∧ (E*D^2+B)*s n < c ∧
    ∀ x, f n x (R n) ≤ -c*s n + E*Real.exp (-κ*(R n-T)) + B*(s n)^2

structure Returning (Q : Graph Γ → Graph Γ) (Smooth : Graph Γ → ℝ → ℝ → Prop)
    (w : Graph Γ) (T A : ℝ) (s r : ℕ → ℝ)
    extends Family (fun g x z => -Q g x z) Smooth w T s where
  y : ℕ → ℝ → ℝ
  endtime : ∀ n, T ≤ R n ∧ y n (R n) = A
  along : ∃ c > (0:ℝ), ∀ n x z, z ∈ Icc T (R n) →
    r n ≤ y n z ∧ ∃ a V ψ corr : ℝ, a ≤ y n z ∧ c*y n z ≤ V ∧
      |ψ| ≤ c*a/4 ∧ corr ≤ c*r n/4 ∧ f n x z = V+ψ-corr

variable {Q : Graph Γ → Graph Γ} {Smooth : Graph Γ → ℝ → ℝ → Prop}
  {u v w : Graph Γ} {T A : ℝ} {s r : ℕ → ℝ}

theorem make_lower (test : Touch Q Smooth u v T)
    (l : Outgoing Q Smooth w T s) (pos : ∀ n, 0 < s n)
    (lim : Tendsto s atTop (𝓝 0)) : Nonempty (LowerData v w T) := by
  obtain ⟨C,hC,μ,hμ,cl⟩ := l.close
  obtain ⟨a,e,ha,he,bound⟩ := l.major
  obtain ⟨m,κ,D,E,B,c,rate,hE,_,fin⟩ := l.finish
  refine ⟨⟨l.R,l.f,fun n => Q (l.f n),l.grow,bands_of_growth hC hμ l.grow lim cl,
    uniform_tail ha he bound,l.cont,?_,fun n => box_residual (pos n) (l.box n),
    fun n => test.above _ _ (l.smooth n)⟩⟩
  intro n x
  obtain ⟨hr,sep,small,endval⟩ := fin n
  exact negative_end (pos n) (sub_nonneg.mpr hr) rate sep hE small (endval x)

theorem make_upper (test : Touch Q Smooth u v T)
    (h : Returning Q Smooth w T A s r) (pos : ∀ n, 0 < s n)
    (lim : Tendsto s atTop (𝓝 0)) (roots : ∀ n, 0 < r n) (hA : 0 < A) :
    Nonempty (UpperData u w T) := by
  obtain ⟨C,hC,μ,hμ,cl⟩ := h.close
  obtain ⟨c,hc,along⟩ := h.along
  have bound : ∀ n x z, z ∈ Icc T (h.R n) → 0 < h.y n z ∧ c*h.y n z/2 ≤ h.f n x z := by
    intro n x z hz
    obtain ⟨root,a,V,ψ,corr,order,low,track,pen,val⟩ := along n x z hz
    exact ⟨(roots n).trans_le root,positive_return order root hc low track pen val⟩
  refine ⟨⟨h.R,h.f,fun n => Q (h.f n),h.grow,bands_of_growth hC hμ h.grow lim cl,
    h.cont,?_,?_,fun n => box_residual (pos n) (h.box n),
    fun n => test.below _ _ (h.smooth n)⟩⟩
  · refine ⟨c*A/2,by positivity,fun n x => ?_⟩
    have b := (bound n x _ ⟨(h.endtime n).1,le_rfl⟩).2
    rwa [(h.endtime n).2] at b
  · intro n x z hz
    obtain ⟨hp,hle⟩ := bound n x z hz
    exact lt_of_lt_of_le (by positivity) hle

end BartnikCheck
