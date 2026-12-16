import BartnikCheck.CriticalEnd

open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*}

/-- N188b. Record the actual sign of the derivative, not merely strict
monotonicity, and the weighted minimum with a common threshold. -/
theorem tracked_limits {w : Graph Γ} (o : Tracked w) :
    Slow (fun z => min (o.a z) (-o.b z)) ∧
    ∀ᶠ z in atTop, 0 < o.a z ∧ o.b z < 0 ∧ ∀ x, deriv (w x) z < 0 := by
  obtain ⟨sa,sb,_⟩ := tracked_descent o
  constructor
  · intro c hc
    apply tendsto_atTop.2
    intro M
    filter_upwards [tendsto_atTop.1 (sa c hc) M,tendsto_atTop.1 (sb c hc) M] with z ha hb
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
    exact le_min ha hb
  obtain ⟨e,he,L,jet⟩ := o.jet
  have small : Tendsto (fun z => L * |o.db z|) atTop (𝓝 0) := by
    simpa using o.dbz.abs.const_mul L
  filter_upwards [jet,exp_dominated sa o.hk 0,exp_dominated sb o.hk 0,
    small.eventually (gt_mem_nhds he),exp_dominated sb o.hk (o.C/e)] with z h ha hb hs hr
  simp only [zero_mul, neg_pos] at ha hb
  refine ⟨ha,hb,fun x => ?_⟩
  obtain ⟨A,B,r,hA,hB,hR,d⟩ := h x
  rw [d.deriv]
  have h1 := mul_le_mul_of_nonpos_right hA hb.le
  have h2 : B*o.db z ≤ e*(-o.b z) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right hB (abs_nonneg _)).trans
    rw [abs_of_neg hb,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hs.le (neg_nonneg.mpr hb.le)
  rw [div_mul_eq_mul_div,div_lt_iff₀ he] at hr
  linarith [(le_abs_self _).trans hR]

variable [TopologicalSpace Γ] [PreconnectedSpace Γ]

/-- N187 §§3–4. A compactly converging subsequence is supplied by
elliptic regularity. At any fixed height no uniform bound up to the far
Dirichlet boundary is needed. Apply on a slightly smaller closed tail. -/
theorem exhausted_order {u v w : Graph Γ} {Z : ℝ}
    (f : ℕ → Graph Γ) (R : ℕ → ℝ) (grow : Tendsto R atTop atTop)
    (onStrip : ∀ n x z, z ∈ Icc Z (R n) → u x z ≤ f n x z ∧ f n x z ≤ v x z)
    (lim : ∀ x z, Z ≤ z → Tendsto (fun n => f n x z) atTop (𝓝 (w x z)))
    (cw : Joint w) (cu : Joint u)
    (ordered : ∀ x z, Z ≤ z → 0 ≤ u x z ∧ u x z < v x z)
    (pos : ∃ x z, Z ≤ z ∧ 0 < u x z)
    (h0 : ∀ p : Γ × Ici Z, w p.1 p.2.val = 0 →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, w q.1 q.2.val = 0)
    (hu : ∀ p : Γ × Ici Z, u p.1 p.2.val = w p.1 p.2.val →
          ∀ᶠ q : Γ × Ici Z in 𝓝 p, u q.1 q.2.val = w q.1 q.2.val) :
    (∀ x z, Z ≤ z → 0 < w x z ∧ u x z ≤ w x z ∧ w x z ≤ v x z) ∧
    ((∀ x z, Z ≤ z → u x z < w x z) ∨ (∀ x z, Z ≤ z → w x z < v x z)) := by
  letI : PreconnectedSpace (Ici Z) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  let X := Γ × Ici Z
  let W := fun p : X => w p.1 p.2.val
  let U := fun p : X => u p.1 p.2.val
  let V := fun p : X => v p.1 p.2.val
  have cW : Continuous W := cw.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have cU : Continuous U := cu.comp (continuous_fst.prodMk continuous_snd.subtype_val)
  have middle : ∀ x z, Z ≤ z → u x z ≤ w x z ∧ w x z ≤ v x z := by
    intro x z hz
    have ev := (tendsto_atTop.1 grow z).mono fun n hn => onStrip n x z ⟨hz,hn⟩
    exact ⟨ge_of_tendsto (lim x z hz) (ev.mono fun _ he => he.1),
      le_of_tendsto (lim x z hz) (ev.mono fun _ he => he.2)⟩
  have lower : ∀ p, U p ≤ W p := fun p => (middle _ _ p.2.property).1
  have strict : ∀ p, U p < V p := fun p => (ordered _ _ p.2.property).2
  have cl : IsClopen {p | W p = 0} :=
    ⟨isClosed_eq cW continuous_const,isOpen_iff_mem_nhds.mpr h0⟩
  constructor
  · intro x z hz
    refine ⟨lt_of_le_of_ne ((ordered x z hz).1.trans (middle x z hz).1) ?_,middle x z hz⟩
    intro eq
    obtain ⟨y,t,ht,hp⟩ := pos
    have all := cl.eq_univ ⟨(x,⟨z,hz⟩),eq.symm⟩
    have bad : w y t = 0 := Set.eq_univ_iff_forall.mp all (y,⟨t,ht⟩)
    exact (hp.trans_le (middle y t ht).1).ne bad.symm
  · rcases strict_side cU cW lower strict hu with h|h
    · exact Or.inl fun x z hz => h (x,⟨z,hz⟩)
    · exact Or.inr fun x z hz => h (x,⟨z,hz⟩)
end BartnikCheck
