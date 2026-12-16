import BartnikCheck.Positive
open Filter Topology Set
noncomputable section
namespace BartnikCheck

/-- Local positive-volume tests. On a closed tail, relatively open sets
meeting its lower boundary still contain open sets in the interior. -/
structure Volume (X : Type*) [TopologicalSpace X] where
  vol : Set X → ℝ
  positive : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < vol U

variable {X : Type*} [TopologicalSpace X]
/-- Only bounded sets inside one small ball are used. vol can be capped
at 1 on unbounded sets. The upper estimate is weak Harnack, and the
lower estimate is monotonicity of the local integral. -/
def WeakMean (g : X → ℝ) :=
  ∃ μ : Volume X, ∀ p, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ J C : ℝ, J ≤ C*g p ∧
    ∀ V : Set X, IsOpen V → V ⊆ U → ∀ a > (0:ℝ), (∀ x ∈ V, a ≤ g x) → a*μ.vol V ≤ J

theorem WeakMean.propagate {g : X → ℝ} (w : WeakMean g) (h : Continuous g)
    (nn : ∀ x, 0 ≤ g x) (p : X) (hp : g p = 0) : ∀ᶠ q in 𝓝 p, g q = 0 := by
  obtain ⟨μ,a⟩ := w
  obtain ⟨U,op,mem,J,C,up,lo⟩ := a p
  rw [hp,mul_zero] at up
  filter_upwards [op.mem_nhds mem] with q hq
  by_contra bad
  have pos := half_pos (lt_of_le_of_ne (nn q) (Ne.symm bad))
  let V := U ∩ {x | g q/2 < g x}
  have ov : IsOpen V := op.inter (isOpen_lt continuous_const h)
  have nz : V.Nonempty := ⟨q,hq,by change g q/2 < g q;linarith⟩
  exact (mul_pos pos (μ.positive V ov nz)).not_ge
    ((lo V ov inter_subset_left _ pos (fun _ x => x.2.le)).trans up)

variable {Γ : Type} [TopologicalSpace Γ] {u v : Graph Γ} {Z T d lam : ℝ}

def restrictTail (Z : ℝ) (g : Graph Γ) (p : Γ × Ici Z) := g p.1 p.2.val

theorem closed_zero_sets {w : Graph Γ} (cw : Joint w) (cu : Joint u)
    (a : WeakMean (restrictTail Z w)) (b : WeakMean (restrictTail Z w - restrictTail Z u))
    (ord : ∀ x z, Z ≤ z → 0 ≤ u x z)
    (f : ℕ → Graph Γ) (R : ℕ → ℝ) (grow : Tendsto R atTop atTop)
    (strip : ∀ n x z, z ∈ Icc Z (R n) → u x z ≤ f n x z)
    (lim : ∀ x z, Z ≤ z → Tendsto (fun n => f n x z) atTop (𝓝 (w x z))) :
    (∀ p : Γ × Ici Z, w p.1 p.2.val = 0 → ∀ᶠ q : Γ × Ici Z in 𝓝 p, w q.1 q.2.val = 0) ∧
    (∀ p : Γ × Ici Z, u p.1 p.2.val = w p.1 p.2.val →
      ∀ᶠ q : Γ × Ici Z in 𝓝 p, u q.1 q.2.val = w q.1 q.2.val) := by
  have c1 : Continuous (restrictTail Z w) := cw.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have c2 : Continuous (restrictTail Z u) := cu.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have le (p : Γ × Ici Z) : restrictTail Z u p ≤ restrictTail Z w p := by
    exact ge_of_tendsto (lim p.1 p.2 p.2.property) ((tendsto_atTop.1 grow p.2.val).mono
      fun n hn => strip n _ _ ⟨p.2.property,hn⟩)
  refine ⟨a.propagate c1 (fun p => (ord _ _ p.2.property).trans (le p)),?_⟩
  intro p hp
  exact (b.propagate (c1.sub c2) (fun q => sub_nonneg.mpr (le q)) p
    (sub_eq_zero.mpr hp.symm)).mono fun q h => (sub_eq_zero.mp h).symm

def crossed (u v : Graph Γ) (d : ℝ) : Graph Γ := fun x z => max (u x (z-d)-v x z) 0

/-- Quadratic forms on a common class of tests. The weighted mass controls
positive open patches on the interior of the half-cylinder. -/
structure Forms (Γ : Type) [TopologicalSpace Γ] (T lam : ℝ) where
  μ : Volume (Γ × ℝ)
  test : Graph Γ → Prop
  c : ℝ
  hc : 0 < c
  G : Graph Γ → ℝ
  M : Graph Γ → ℝ
  H : Graph Γ → ℝ
  lin : Graph Γ → ℝ
  pair : Graph Γ → ℝ
  bump : ∀ V : Set (Γ × ℝ), IsOpen V → V.Nonempty → (∀ p ∈ V, T < p.2) →
    ∃ g, test g ∧ ∃ U : Set (Γ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∧
      ∀ p ∈ U, 1 ≤ g p.1 p.2
  nonneg : ∀ g, test g → 0 ≤ G g ∧ 0 ≤ M g ∧ 0 ≤ H g
  base : ∀ g, test g → 2*(lin g-lam*M g) - 2*G g = 0
  control : ∀ g, test g → c*H g ≤ G g+M g
  perturb : ∀ g, test g → lin g-pair g ≤ min 1 lam*c/2*H g
  mass : ∀ g, test g → ∀ V : Set (Γ × ℝ), IsOpen V → ∀ a > (0:ℝ),
    (∀ p ∈ V, T < p.2 ∧ a ≤ g p.1 p.2) → a^2*μ.vol V ≤ H g

theorem Forms.nontrivial (F : Forms Γ T lam) [Nonempty Γ] :
    ∃ g, F.test g ∧ 0 < F.H g := by
  let V := {p : Γ × ℝ | T < p.2}
  have op : IsOpen V := isOpen_lt continuous_const continuous_snd
  obtain ⟨g,h,U,u,nz,sub,k⟩ := F.bump V op ⟨(Classical.arbitrary Γ,T+1),lt_add_one T⟩
    (fun _ h => h)
  have le := F.mass g h U u 1 one_pos (fun p hp => ⟨sub hp,k p hp⟩)
  exact ⟨g,h,lt_of_lt_of_le (mul_pos (by norm_num) (F.μ.positive _ u nz)) le⟩

structure CutTest (u v : Graph Γ) (T d lam : ℝ) where
  F : Forms Γ T lam
  g : ℝ → Graph Γ
  admissible : ∀ R, F.test (g R)
  core : ∀ R x z, T ≤ z → z ≤ R → g R x z = crossed u v d x z
  q : ℝ → CutForm
  pairing : ∀ R, F.pair (g R) = (q R).tested
  C : ℝ
  hc : 0 < C
  cutoff : ∀ R ≥ T, 1 ≤ R → ∀ e > (0:ℝ), (∀ x z, R ≤ z → u x (z-d) ≤ e) →
    (q R).square + (q R).left - (q R).right ≤ C*(4/R+2)*e^2

theorem CutTest.energy (A : CutTest u v T d lam) (cu : Joint u) (cv : Joint v)
    (bottom : ∀ x, u x (T-d) < v x T) : Nonempty (TubeEnergy u v T d lam) := by
  refine ⟨⟨A.F.c,A.C,A.F.hc,A.hc,A.q,A.F.G ∘ A.g,A.F.M ∘ A.g,A.F.H ∘ A.g,A.F.lin ∘ A.g,
    fun R _ => (A.F.nonneg _ (A.admissible R)).2.2,
    fun R _ => (A.F.nonneg _ (A.admissible R)).1,
    fun R _ => (A.F.nonneg _ (A.admissible R)).2.1,
    fun R _ => A.F.base _ (A.admissible R), fun R _ => A.F.control _ (A.admissible R),
    fun R _ => by rw [← A.pairing];exact A.F.perturb _ (A.admissible R),A.cutoff,?_⟩⟩
  intro x z hz gt
  have h : T < z := hz.lt_of_ne (by rintro rfl;exact (bottom x).asymm gt)
  obtain ⟨a,ha,hg⟩ := exists_between (sub_pos.mpr gt)
  let V := {p : Γ × ℝ | T < p.2} ∩ {p | p.2 < z+1} ∩ {p | a < u p.1 (p.2-d)-v p.1 p.2}
  have op : IsOpen V := ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)).inter
    (isOpen_lt continuous_const ((cu.comp (continuous_fst.prodMk
      (continuous_snd.sub continuous_const))).sub cv))
  have nz : V.Nonempty := ⟨(x,z),⟨h,lt_add_one z⟩,hg⟩
  refine ⟨a^2*A.F.μ.vol V,mul_pos (by positivity) (A.F.μ.positive V op nz),?_⟩
  filter_upwards [eventually_ge_atTop (z+1)] with R hR
  apply A.F.mass _ (A.admissible R) V op a ha
  intro p hp
  refine ⟨hp.1.1,?_⟩
  rw [A.core _ _ _ hp.1.1.le (hp.1.2.le.trans hR)]
  exact hp.2.le.trans (le_max_left _ _)
end BartnikCheck
