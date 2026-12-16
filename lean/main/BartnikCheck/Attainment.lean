import BartnikCheck.Crossing
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ} {b : X → ℝ}
  {S K : Set X} {B C E : ℝ}

/-- Either side of the slice. The second branch is used only if the
original unnormalized distance is positive. -/
def SliceMove (f : ℕ → X → ℝ) (b : X → ℝ) (S : Set X) :=
  ∀ y : X, ∃ L : Set X, IsCompact L ∧ L ⊆ S ∧
    ∃ c : ℕ → ℝ, Tendsto c atTop atTop ∧
      ∃ N : ℕ, ∀ᶠ z in 𝓝 y, ∀ i ≥ N, 0 < f i z + c i → ∃ x ∈ L, ∃ d : ℝ,
        (f i z = f i x + d ∧ d ≤ b z - b x) ∨
        (f i z + d ≤ f i x ∧ b x = b z + d)

theorem slice_move_transfer (hb : Continuous b) (h : SliceMove f b S) :
    Transfer (fun i x => f i x - b x) S := by
  intro y k
  obtain ⟨L,hl,sub,c,grow,N₀,ev⟩ := h y
  obtain ⟨U,hu,op,hy⟩ := mem_nhds_iff.mp
    (ev.and (hb.continuousAt.eventually (lt_mem_nhds (show b y - 1 < b y by linarith))))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (grow.eventually (eventually_ge_atTop (1-b y-k)))
  refine ⟨L,hl,sub,U,op,hy,max N₀ N,fun i hi z hz gt => ?_⟩
  obtain ⟨a,hz'⟩ := hu hz
  obtain ⟨x,hx,d,move⟩ := a i ((le_max_left _ _).trans hi) (by linarith [hN i ((le_max_right _ _).trans hi)])
  exact ⟨x,hx,by rcases move with h|h <;> linarith [h.1,h.2]⟩

def EscapingTubes (f : ℕ → X → ℝ) (b : X → ℝ) (E : ℝ) (S : Set X) :=
  ∀ y : ℕ → X, (∀ n, y n ∈ S) →
    (∀ L : Set X, IsCompact L → ∃ N, ∀ n ≥ N, y n ∉ L) →
    ∃ (Γ : Type) (_ : TopologicalSpace Γ) (_ : CompactSpace Γ) (_ : PreconnectedSpace Γ),
      Nonempty (Tube f b E y Γ)

theorem attain (hb : Continuous b) (move : SliceMove f b S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (norm : ∀ i, ∃ y ∈ K, B ≤ f i y - b y)
    (defE : E = sSup (levels (fun i x => f i x - b x) S))
    (geo : EscapingTubes f b E S) :
    (∀ w a, Hyp f w a → a ≤ E + b w) ∧ ∃ y, Hyp f y (E + b y) := by
  apply sequence_contact hb (slice_move_transfer hb move) sb hk norm defE
  intro y hy esc
  obtain ⟨Γ,t,k,p,⟨A⟩⟩ := geo y hy esc
  refine ⟨Γ,A.Y,A.v,A.R,A.Z,A.axes,A.time,A.inv,?_,A.shift⟩
  intro N T
  obtain ⟨n,hn,x,z,hz,hZ,⟨step⟩⟩ := A.meet N T
  refine ⟨n,hn,x,z,hz,fun a ha => ?_⟩
  have h := step.transport a ha
  rwa [(A.inv x z hZ).2] at h

theorem joint_support {i : ℕ → ℕ} {x : ℕ → X} {p : X} {a : ℝ}
    (hi : Tendsto i atTop atTop) (hx : Tendsto x atTop (𝓝 p))
    (ha : Tendsto (fun n => f (i n) (x n)) atTop (𝓝 a)) : Hyp f p a := by
  intro l hl U hU hp N
  obtain ⟨n,hn,hn',lt⟩ := ((hi.eventually (eventually_ge_atTop N)).and
    ((hx.eventually (hU.eventually_mem hp)).and (ha.eventually (lt_mem_nhds hl)))).exists
  exact ⟨i n,hn,x n,hn',lt⟩
end BartnikCheck
