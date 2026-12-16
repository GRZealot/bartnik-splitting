import BartnikCheck.JetPaths

open Set
noncomputable section
namespace BartnikCheck
namespace Rates
variable {Γ : Type*} (p : Rates Γ)

/-- Local calculus at a point. reg is needed because arbitrary functions
need not have a two-jet. All operator derivatives are unsigned. -/
structure LocalJet (Q : Graph Γ → Graph Γ) (x : Γ) (z : ℝ) where
  size : Graph Γ → ℝ
  reg : Graph Γ → Prop
  ok : Graph Γ → Prop
  d : Graph Γ → Graph Γ → ℝ
  nn : ∀ v, 0 ≤ size v
  scalar : ∀ g v (r : ℝ), reg v → ok g → d g (r • v) = r * d g v
  first : ∀ g v (t : ℝ), reg v → ok (g + t • v) →
    HasDerivAt (fun r : ℝ => Q (g + r • v) x z) (d (g + t • v) v) t
  second : ∀ g v u (t : ℝ), reg v → reg u → ok (g + t • u) →
    ∃ a : ℝ, HasDerivAt (fun r : ℝ => d (g + r • u) v) a t ∧ |a| ≤ p.C*size v*size u

structure SmallBox (Q : Graph Γ → Graph Γ) (V P w : Graph Γ)
    (sign T s : ℝ) (x : Γ) (z : ℝ) where
  J : p.LocalJet Q x z
  unit : |sign| = 1
  scale : 2*p.k = p.σ^2
  spatial : (Γ → ℝ) → ℝ
  kernel : ∀ a : ℝ, spatial (a • p.e) = 0
  linearize : ∀ v, J.reg v → J.d 0 v =
    -deriv (deriv (v x)) z + spatial (fun y => v y z)
  rp : J.reg (P-V)
  rwv : J.reg (w-V)
  rb : J.reg (p.bump T s)
  rs : J.reg (sign • p.bump T s)
  square : ∀ i ∈ Icc (0:ℝ) 1, ∀ j ∈ Icc (0:ℝ) 1, J.ok (rectangle V P w i j)
  rays : ∀ t ∈ Icc (0:ℝ) 1, J.reg (p.line V P w sign T s t) ∧
    ∀ r ∈ Icc (0:ℝ) 1, J.ok (r • p.line V P w sign T s t)
  pert : J.size (P-V) ≤ p.D*s^2*Real.exp (p.μ*(z-T))
  tail : J.size (w-V) ≤ p.E*Real.exp (-p.κ*(z-T))
  L : ℝ
  radius : ℝ
  small : p.C*L*radius ≤ p.k
  bumpBound : J.size (p.bump T s) ≤ L*p.bump T s x z
  radiusBound : ∀ t ∈ Icc (0:ℝ) 1, J.size (p.line V P w sign T s t) ≤ radius

variable {Q : Graph Γ → Graph Γ} {V P w : Graph Γ} {sign T s : ℝ} {x : Γ} {z : ℝ}

theorem linear_bump (h : p.SmallBox Q V P w sign T s x z) :
    h.J.d 0 (p.bump T s) = -(p.σ^2)*p.bump T s x z := by
  have diff : ∀ t, HasDerivAt (p.bump T s x) (-p.σ*p.bump T s x t) t := by
    intro t
    have d := (((hasDerivAt_id' t).sub_const T).const_mul (-p.σ)).exp.const_mul (p.amp*s^2*p.e x)
    unfold bump
    convert d using 1
    ring
  have dd : deriv (p.bump T s x) = fun t => -p.σ*p.bump T s x t :=
    funext fun t => (diff t).deriv
  have e : (fun y => p.bump T s y z) =
      (p.amp*s^2*Real.exp (-p.σ*(z-T))) • p.e := by
    funext y; simp [bump]; ring
  rw [h.linearize _ h.rb,e,h.kernel,dd,((diff z).const_mul (-p.σ)).deriv]
  ring

theorem unsigned_patch (h : p.SmallBox Q V P w sign T s x z) :
    PatchBound (fun i j => sign*Q (rectangle V P w i j) x z)
      (p.C*h.J.size (P-V)*h.J.size (w-V)) := by
  have top : ∀ (i j : ℝ), V + j • (w-V) + i • (P-V) = rectangle V P w i j := by
    intro i j; funext y t; simp [rectangle]; ring
  have side : ∀ (i j : ℝ), V + i • (P-V) + j • (w-V) = rectangle V P w i j := by
    intro i j; rfl
  refine ⟨fun i j => sign*h.J.d (rectangle V P w i j) (P-V),?_,?_⟩
  · intro i hi j hj
    have a := h.J.first (V + j • (w-V)) (P-V) i h.rp (by rw [top]; exact h.square i hi j hj)
    simp_rw [top] at a
    exact a.const_mul _
  · intro i hi
    have ex := fun j (hj : j ∈ Icc (0:ℝ) 1) =>
      h.J.second (V + i • (P-V)) (P-V) (w-V) j h.rp h.rwv
        (by rw [side]; exact h.square i (Ioo_subset_Icc_self hi) j hj)
    choose! a ha using ex
    refine ⟨fun j => sign*a j,fun j hj => ⟨(ha j hj).1.const_mul _,?_⟩⟩
    rw [abs_mul,h.unit,one_mul]
    exact (ha j hj).2

theorem jet_test (h : p.SmallBox Q V P w sign T s x z) (hz : T ≤ z) :
    p.JetTest (fun g y t => sign*Q g y t) V P w sign T s x z := by
  let H := p.line V P w sign T s
  let B := p.bump T s
  have pos : 0 ≤ B x z := (mul_nonneg (mul_nonneg p.amp_pos.le (sq_nonneg s))
    (Real.exp_pos _).le).trans (p.bump_range s x hz).1
  have unit : sign * sign = 1 := by
    rw [← sq,← sq_abs,h.unit,one_pow]
  refine ⟨⟨_,h.J.nn _,_,h.J.nn _,h.pert,h.tail,p.unsigned_patch h⟩,
    fun t => h.J.d (H t) B,?_⟩
  intro t ht
  have rays := (h.rays t ht).2
  have ok : h.J.ok (H t) := by simpa using rays 1 ⟨zero_le_one,le_rfl⟩
  constructor
  · have lineEq : ∀ r : ℝ, P + w - V + r • (sign • B) = H r := by
      intro r; funext y q; simp [H,line,B,mul_assoc]
    have a := h.J.first (P+w-V) (sign • B) t h.rs (by rw [lineEq]; exact ok)
    simp_rw [lineEq] at a
    have u := a.const_mul sign
    rw [h.J.scalar _ _ _ h.rb ok,← mul_assoc,unit,one_mul] at u
    exact u
  · have ex := fun r (hr : r ∈ Icc (0:ℝ) 1) =>
      h.J.second 0 B (H t) r h.rb (h.rays t ht).1 (by rw [zero_add]; exact rays r hr)
    choose! a ha using ex
    obtain ⟨r,hr,eq⟩ := unit_mvt (g:=a) (fun r hr => (ha r hr).1)
    simp only [zero_add,one_smul,zero_smul] at eq
    change h.J.d (H t) B - h.J.d 0 (p.bump T s) = a r at eq
    rw [p.linear_bump h,← h.scale,neg_mul,sub_neg_eq_add] at eq
    rw [eq]
    apply (ha r (Ioo_subset_Icc_self hr)).2.trans
    calc
      _ ≤ p.C * h.J.size B * h.radius :=
        mul_le_mul_of_nonneg_left (h.radiusBound t ht) (mul_nonneg p.hc (h.J.nn _))
      _ ≤ p.C * (h.L*B x z) * h.radius :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.bumpBound p.hc)
          ((h.J.nn _).trans (h.radiusBound t ht))
      _ = p.C*h.L*h.radius*B x z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.small pos
end Rates
end BartnikCheck
