import BartnikCheck.Windows

open Filter Topology Set
noncomputable section
namespace BartnikCheck

abbrev PhasePair := ℝ × ℝ
def flipB (p : PhasePair) : PhasePair := (p.1,-p.2)

variable {X Z Y B Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Y] [NormedAddCommGroup B]

/-- X,Z are the bilateral weighted spaces of orders 8,6. The homogeneous
extension H carries the two scalar initial data. L is the zero-data inverse. -/
structure Bilateral (X Z Γ : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Z] where
  D : X →+ Z
  N : X → Z
  L : Z → X
  H : PhasePair → X
  init : X → PhasePair
  right : ∀ p f, D (H p + L f) = f
  trace : ∀ p f, init (H p + L f) = p
  left : ∀ x, H (init x) + L (D x) = x
  C : ℝ
  ε : ℝ
  hc : 0 ≤ C
  he : 0 ≤ ε
  small : C*ε < 1
  lin : ∀ f g, dist (L f) (L g) ≤ C*dist f g
  η : ℝ
  hη : 0 < η
  windows : Windows bilateralIndex η ε N
  τ : ℝ → X → X
  rev : X → X
  shiftSolve : ∀ x, D x = N x → ∀ t, D (τ t x) = N (τ t x)
  revSolve : ∀ x, D x = N x → D (rev x) = N (rev x)
  shift0 : ∀ x, τ 0 x = x
  addTime : ∀ x t s, τ s (τ t x) = τ (t+s) x
  reverse : ∀ x t, τ t (rev x) = rev (τ (-t) x)
  revInit : ∀ x, init (rev x) = flipB (init x)
  read : X → Γ → ℝ
  accel : X → ℝ
  evenRead : ∀ x, read (rev x) = read x
  evenAccel : ∀ x, accel (rev x) = accel x
  d1 : ∀ x t, HasDerivAt (fun s => (init (τ s x)).1) (init (τ t x)).2 t
  d2 : ∀ x t, HasDerivAt (fun s => (init (τ s x)).2) (accel (τ t x)) t

namespace Bilateral
variable (b : Bilateral X Z Γ)
def step (p : PhasePair) (x : X) := b.H p + b.L (b.N x)
def factor : NNReal := ⟨b.C*b.ε,mul_nonneg b.hc b.he⟩

theorem contraction (p : PhasePair) : ContractingWith b.factor (b.step p) := by
  refine ⟨b.small,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  unfold step
  rw [dist_add_left]
  apply (b.lin _ _).trans
  change b.C * _ ≤ b.C*b.ε*dist x y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (window_lip b.windows bilateral_ratio b.hη.le b.he x y) b.hc

variable [CompleteSpace X]
def core (p : PhasePair) := (b.contraction p).fixedPoint (b.step p)
def flow (t : ℝ) (p : PhasePair) := b.init (b.τ t (b.core p))
def U (p : PhasePair) := b.read (b.core p)
def F (p : PhasePair) := b.accel (b.core p)

theorem core_spec (p : PhasePair) :
    b.D (b.core p) = b.N (b.core p) ∧ b.init (b.core p) = p := by
  have h : b.H p + b.L (b.N (b.core p)) = b.core p :=
    (b.contraction p).fixedPoint_isFixedPt
  exact ⟨(congrArg b.D h.symm).trans (b.right _ _),
    (congrArg b.init h.symm).trans (b.trace _ _)⟩

theorem identify {x : X} (h : b.D x = b.N x) : b.core (b.init x) = x := by
  symm
  apply (b.contraction (b.init x)).fixedPoint_unique
  change b.H (b.init x) + b.L (b.N x) = x
  rw [← h,b.left]

theorem dependence (p q : PhasePair) :
    (1-b.C*b.ε)*dist (b.core p) (b.core q) ≤ dist (b.H p) (b.H q) := by
  let x := b.core p
  let y := b.core q
  have hx : b.step p x = x := (b.contraction p).fixedPoint_isFixedPt
  have hy : b.step q y = y := (b.contraction q).fixedPoint_isFixedPt
  have stepD : dist (b.step p y) (b.step q y) = dist (b.H p) (b.H q) := by
    unfold step; rw [dist_add_right]
  have h := dist_triangle (b.step p x) (b.step p y) (b.step q y)
  have estimate : dist (b.step p x) (b.step p y) ≤ b.C*b.ε*dist x y :=
    (b.contraction p).2.dist_le_mul x y
  have e := h.trans (add_le_add estimate stepD.le)
  rw [hx,hy] at e
  change (1-b.C*b.ε)*dist x y ≤ _
  linarith

theorem shifted_core (p : PhasePair) (t : ℝ) : b.core (b.flow t p) = b.τ t (b.core p) :=
  b.identify (b.shiftSolve _ (b.core_spec p).1 t)

theorem centre_group (p : PhasePair) (t s : ℝ) :
    b.flow 0 p = p ∧ b.flow s (b.flow t p) = b.flow (t+s) p := by
  constructor
  · unfold flow; rw [b.shift0,(b.core_spec p).2]
  · change b.init (b.τ s (b.core (b.flow t p))) = _
    rw [b.shifted_core,b.addTime]; rfl

theorem reversible (p : PhasePair) :
    b.core (flipB p) = b.rev (b.core p) ∧ b.U (flipB p) = b.U p ∧ b.F (flipB p) = b.F p := by
  have h := b.identify (b.revSolve _ (b.core_spec p).1)
  rw [b.revInit,(b.core_spec p).2] at h
  exact ⟨h,(congrArg b.read h).trans (b.evenRead _),
    (congrArg b.accel h).trans (b.evenAccel _)⟩

theorem reflect_turn {x : X} (sol : b.D x = b.N x) {t : ℝ}
    (turn : (b.init (b.τ t x)).2 = 0) (y : ℝ) :
    (b.init (b.τ (2*t-y) x)).1 = (b.init (b.τ y x)).1 := by
  have st := b.shiftSolve x sol t
  have h : b.rev (b.τ t x) = b.τ t x := by
    rw [← b.identify (b.revSolve _ st),b.revInit]
    have eq : flipB (b.init (b.τ t x)) = b.init (b.τ t x) :=
      Prod.ext rfl (by simp [flipB,turn])
    rw [eq,b.identify st]
  have r := b.reverse (b.τ t x) (t-y)
  rw [h,b.addTime,b.addTime,show t+(t-y) = 2*t-y by ring,show t+ -(t-y)=y by ring] at r
  rw [r,b.revInit]; rfl

theorem centre_ode (p : PhasePair) (t : ℝ) :
    HasDerivAt (fun s => (b.flow s p).1) (b.flow t p).2 t ∧
    HasDerivAt (fun s => (b.flow s p).2) (b.F (b.flow t p)) t ∧
    b.U (b.flow t p) = b.read (b.τ t (b.core p)) := by
  refine ⟨b.d1 _ _,?_,congrArg b.read (b.shifted_core p t)⟩
  unfold F
  rw [b.shifted_core]
  exact b.d2 _ _
end Bilateral

/-- Y,B are the one-sided spaces. Only differences of the cutoff are in B.
The background h need not be in Y. -/
structure OneSide (b : Bilateral X Z Γ) (Y B : Type*)
    [NormedAddCommGroup Y] [NormedAddCommGroup B] where
  D : Y → B
  J : B → Y
  emb : Y →+ X
  inc : B →+ Z
  delta : Y → B
  h : X
  r : B
  intertwine : ∀ y, b.D (emb y) = inc (D y)
  residue : inc r = b.D h - b.N h
  diff : ∀ y, inc (delta y) = b.N (h + emb y) - b.N h
  right : ∀ z, D (J z) = z
  left : ∀ y, J (D y) = y
  C : ℝ
  ε : ℝ
  hc : 0 ≤ C
  he : 0 ≤ ε
  small : C*ε < 1
  lin : ∀ x y, dist (J x) (J y) ≤ C*dist x y
  κ : ℝ
  hκ : 0 < κ
  nested : κ < b.η
  windows : Windows oneSidedIndex κ ε delta

variable [CompleteSpace X] [CompleteSpace Y]
theorem corrected_centre {b : Bilateral X Z Γ} (s : OneSide b Y B) :
    ∃ d : Y, let x := s.h + s.emb d
             b.D x = b.N x ∧ ∀ t, b.core (b.init (b.τ t x)) = b.τ t x := by
  obtain ⟨d,h,_⟩ := tracking_correction s.J s.D s.delta s.r s.right s.left
    s.hc s.he s.small s.lin (window_lip s.windows forward_ratio s.hκ.le s.he)
  have sol : b.D (s.h + s.emb d) = b.N (s.h + s.emb d) := by
    rw [map_add,s.intertwine,h,map_sub,s.diff,s.residue]
    abel
  exact ⟨d,sol,fun t => b.identify (b.shiftSolve _ sol t)⟩

end BartnikCheck
