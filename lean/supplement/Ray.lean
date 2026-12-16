import Mathlib.Topology.MetricSpace.Contracting
open Filter Topology Set
noncomputable section
namespace Key
variable {X : Type} [MetricSpace X]
def past (d : X → X → ℝ) (r : ℕ → X) : Set X := {x | ∃ k, 0 < d x (r k)}

/-- The compactness input is independent of any deficit bound. All fixed
future levels converge along a single subsequence. -/
def Levels (P : Set X) (d : X → X → ℝ) (β : ℕ → X) (TIP : Set X → Prop)
    (x : ℕ → X) :=
  ∀ m : ℕ → ℕ, Tendsto m atTop atTop → ∀ i : ℕ → ℕ, Tendsto i atTop atTop →
    (∀ n, 0 < d (x (m n)) (β (i n))) →
    ∃ (j : ℕ → ℕ) (r : ℕ → X) (q : ℕ → ℕ → X),
     Tendsto j atTop atTop ∧ TIP (past d r) ∧
     ∀ k, Tendsto (q k) atTop (𝓝 (r k)) ∧
      ∀ᶠ n in atTop, q k n ∈ P ∧
        d (x (m (j n))) (β (i (j n))) = d (x (m (j n))) (q k n) + d (q k n) (β (i (j n))) ∧
        0 < d (q k n) (β (i (j n)))

theorem ray_boundary {P : Set X} {d : X → X → ℝ} {β : ℕ → X}
    {TIP : Set X → Prop} {y : X} {x : ℕ → X} {b : X → ℝ}
    (out : y ∉ P) (lim : Tendsto x atTop (𝓝 y)) (inside : ∀ n, x n ∈ P)
    (cd : Continuous (fun p : X × X => d p.1 p.2)) (nn : ∀ a c, 0 ≤ d a c)
    (rev : ∀ a c e, 0 < d a c → 0 < d c e → d a c + d c e ≤ d a e)
    (pastP : ∀ a c, c ∈ P → 0 < d a c → a ∈ P)
    (minimal : ∀ R, TIP R → R ⊆ P → P ⊆ R)
    (belongs : ∀ k, β k ∈ P)
    (unit : ∀ k j : ℕ, k ≤ j → d (β k) (β j) = (j:ℝ) - k)
    (levels : Levels P d β TIP x)
    (value : ∀ a ∈ P, Tendsto (fun j : ℕ => (j:ℝ) - d a (β j)) atTop (𝓝 (b a))) :
    Tendsto (fun n => b (x n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro L
  by_contra bad
  have pick (n : ℕ) : ∃ m ≥ n, b (x m) < L := by
    by_contra! h
    exact bad ((eventually_ge_atTop n).mono fun m hm => h m hm)
  choose m hm low using pick
  have mt := tendsto_atTop_mono hm tendsto_id
  obtain ⟨K,hK⟩ := exists_nat_gt (L+1)
  have pickI (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ K ≤ i ∧ (i:ℝ)-d (x (m n)) (β i) < L+1 := by
    exact ((eventually_ge_atTop n).and ((eventually_ge_atTop K).and
      ((value _ (inside (m n))).eventually (gt_mem_nhds (show b (x (m n)) < L+1 by
        linarith [low n]))))).exists
  choose i hi hKi hL using pickI
  have pos (n : ℕ) : 0 < d (x (m n)) (β (i n)) := by
    have le : (K:ℝ) ≤ i n := Nat.cast_le.mpr (hKi n)
    linarith [hL n]
  obtain ⟨j,r,q,jt,tip,line⟩ := levels m mt i (tendsto_atTop_mono hi tendsto_id) pos
  have sub : past d r ⊆ P := by
    rintro a ⟨k,hk⟩
    have e := (cd.tendsto (a,r k)).comp (tendsto_const_nhds.prodMk_nhds (line k).1)
    obtain ⟨n,hn,h⟩ := ((line k).2.and (e.eventually (lt_mem_nhds hk))).exists
    exact pastP a _ hn.1 h
  obtain ⟨k,hk⟩ := minimal _ tip sub (belongs K)
  have zero : d y (r k) = 0 :=
    le_antisymm (le_of_not_gt fun h => out (sub (show y ∈ past d r from ⟨k,h⟩))) (nn _ _)
  have first := (cd.tendsto (y,r k)).comp (((lim.comp mt).comp jt).prodMk_nhds (line k).1)
  have second := (cd.tendsto (β K,r k)).comp (tendsto_const_nhds.prodMk_nhds (line k).1)
  obtain ⟨n,⟨_,eq,last⟩,tiny,join⟩ := ((line k).2.and
    ((first.eventually (gt_mem_nhds (show d y (r k) < (K:ℝ)-(L+1) by linarith))).and
      (second.eventually (lt_mem_nhds hk)))).exists
  change d (x (m (j n))) (q k n) < (K:ℝ)-(L+1) at tiny
  change 0 < d (β K) (q k n) at join
  have step := rev _ _ _ join last
  rw [unit _ _ (hKi (j n))] at step
  linarith [hL (j n)]
#print axioms ray_boundary
end Key
