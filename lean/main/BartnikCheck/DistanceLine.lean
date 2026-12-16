import BartnikCheck.Attainment
open Filter Topology Set
noncomputable section
namespace BartnikCheck

variable {X : Type*} [MetricSpace X] {f : ℕ → X → ℝ} {b : X → ℝ}
    {S K : Set X} {B C E : ℝ} {d : X → X → ℝ}

/-- Realize a finite top level of the joint upper limit without assuming
equicontinuity or pointwise convergence of the normalized distances. -/
theorem Hyp.recover {a : ℝ} {p : X} (h : Hyp f p a)
    (top : ∀ r, Hyp f p r → r ≤ a) :
    ∃ (i : ℕ → ℕ) (y : ℕ → X), Tendsto i atTop atTop ∧
      Tendsto y atTop (𝓝 p) ∧ Tendsto (fun n => f (i n) (y n)) atTop (𝓝 a) := by
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0 < e n := by unfold e;positivity
  have ev : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose i hi y hy hv using fun n : ℕ => h (a-e n) (by linarith [pos n])
    (Metric.ball p (e n)) Metric.isOpen_ball (Metric.mem_ball_self (pos n)) n
  have iy : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have yy : Tendsto y atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [ev.eventually (gt_mem_nhds he)] with n hn
    exact (Metric.mem_ball.mp (hy n)).trans hn
  refine ⟨i,y,iy,yy,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro l hl
    filter_upwards [ev.eventually (gt_mem_nhds (sub_pos.mpr hl))] with n hn
    linarith [hv n]
  · intro r hr
    obtain ⟨s,hs,lt⟩ := exists_between hr
    have bad : ¬ Hyp f p s := fun z => hs.not_ge (top _ z)
    unfold Hyp at bad
    push Not at bad
    obtain ⟨l,hl,U,op,hp,N,hN⟩ := bad
    filter_upwards [iy.eventually (eventually_ge_atTop N), yy.eventually (op.eventually_mem hp)]
      with n hn h
    exact (hN (i n) hn (y n) h).trans_lt (hl.trans lt)

/-- Both curves are supplied by the geometric limit and calibration lemmas.
This theorem proves simultaneous maximizing equalities for all segments. -/
theorem maximizing_pair (hb : Continuous b) (move : SliceMove f b S)
    (sb : SliceBound (fun i x => f i x - b x) S C)
    (hk : IsCompact K) (norm : ∀ i, ∃ y ∈ K, B ≤ f i y - b y)
    (defE : E = sSup (levels (fun i x => f i x - b x) S))
    (geo : EscapingTubes f b E S)
    (cd : Continuous (fun p : X × X => d p.1 p.2))
    (RayPair : X → (ℝ → X) → (ℝ → X) → Prop)
    (rays : ∀ y : X, ∀ (i : ℕ → ℕ) (p : ℕ → X),
      Tendsto i atTop atTop → Tendsto p atTop (𝓝 y) →
      Tendsto (fun n => f (i n) (p n)) atTop (𝓝 (E+b y)) →
      ∃ (α β : ℝ → X), RayPair y α β ∧
        (∀ s > (0:ℝ), ∃ (j : ℕ → ℕ) (x : ℕ → X),
          Tendsto j atTop atTop ∧ Tendsto x atTop (𝓝 (α s)) ∧
          ∀ᶠ n in atTop, f (i (j n)) (p (j n)) =
            f (i (j n)) (x n) + d (x n) (p (j n))) ∧
        (∀ s > (0:ℝ), d (α s) y ≤ b y - b (α s)) ∧
        (∀ t > (0:ℝ), b (β t) = b y + t) ∧
        (∀ s > (0:ℝ), ∀ t > (0:ℝ), d (α s) (β t) ≤ b (β t) - b (α s) ∧
          d (α s) y + t ≤ d (α s) (β t))) :
    ∃ (y : X) (α β : ℝ → X), RayPair y α β ∧ Hyp f y (E+b y) ∧
      ∀ s > (0:ℝ), ∀ t > (0:ℝ), b y - b (α s) = d (α s) y ∧
        d (α s) (β t) = d (α s) y + t := by
  obtain ⟨up,y,hit⟩ := attain hb move sb hk norm defE geo
  obtain ⟨i,p,hi,hp,v⟩ := hit.recover (up y)
  obtain ⟨α,β,pair,back,steep,cal,tri⟩ := rays y i p hi hp v
  refine ⟨y,α,β,pair,hit,fun s hs t ht => ?_⟩
  obtain ⟨j,x,hj,hx,eq⟩ := back s hs
  have dx : Tendsto (fun n => d (x n) (p (j n))) atTop (𝓝 (d (α s) y)) :=
    (cd.tendsto _).comp (hx.prodMk_nhds (hp.comp hj))
  have fx : Tendsto (fun n => f (i (j n)) (x n)) atTop (𝓝 (E+b y-d (α s) y)) := by
    apply ((v.comp hj).sub dx).congr'
    filter_upwards [eq] with n hn
    simp only [Function.comp_apply,hn,add_sub_cancel_right]
  exact interior_contact up (joint_support (hi.comp hj) hx fx) (steep s hs)
    (tri s hs t ht).1 (cal t ht) (tri s hs t ht).2
end BartnikCheck
