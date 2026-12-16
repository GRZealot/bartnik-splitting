import BartnikCheck.UniformSlide
import BartnikCheck.Orbit
import BartnikCheck.Iteration

open Filter Topology Set
namespace BartnikCheck
variable {Γ : Type*}

/-- Inputs supplied by elliptic estimates, reversible reduction and differentiating
the centre graph. No sign of b or monotonicity of w is assumed. -/
structure Tracked (w : Γ → ℝ → ℝ) where
  m : ℝ → ℝ
  mp : ℝ → ℝ
  mpp : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  db : ℝ → ℝ
  T : ℝ
  C : ℝ
  κ : ℝ
  hk : 0 < κ
  dm : ∀ z ≥ T, HasDerivAt m (mp z) z
  dmp : ∀ z ≥ T, HasDerivAt mp (mpp z) z
  positive : ∀ z ≥ T, 0 < m z
  quadratic : ∀ z ≥ T, mpp z ≤ C * m z ^ 2
  mz : Tendsto m atTop (𝓝 0)
  mpz : Tendsto mp atTop (𝓝 0)
  az : Tendsto a atTop (𝓝 0)
  track : ∀ᶠ z in atTop, |a z - m z| ≤ C * Real.exp (-κ*z)
  da : ∀ z ≥ T, HasDerivAt a (b z) z
  cb : ContinuousOn b (Ici T)
  dbz : Tendsto db atTop (𝓝 0)
  reflect : ∀ t ≥ T, b t = 0 → ∀ y ∈ Icc T t, a (2*t-y) = a y
  phase : (∀ᶠ z in atTop, 0 < a z) → (∀ᶠ z in atTop, b z < 0) →
    ∃ G p q, FlatSpeed G p q ∧ ∀ᶠ z in atTop, HasDerivAt b (db z) z ∧
      b z ^ 2 = G (a z) ∧ 2 * db z = p (a z)
  jet : ∃ e > (0:ℝ), ∃ L : ℝ, ∀ᶠ z in atTop, ∀ x, ∃ A B r : ℝ,
    2*e ≤ A ∧ |B| ≤ L * |b z| ∧ |r| ≤ C * Real.exp (-κ*z) ∧
    HasDerivAt (w x) (A*b z + B*db z + r) z

theorem tracked_descent {w : Γ → ℝ → ℝ} (o : Tracked w) :
    Slow o.a ∧ Slow (fun z => -o.b z) ∧
    ∀ᶠ T in atTop, ∀ x, StrictAntiOn (w x) (Ici T) := by
  have slow := slow_of_bounds (projected_lower _ _ _ _ _ o.dm o.dmp o.positive
    o.quadratic o.mz o.mpz)
  obtain ⟨sa,pa⟩ := centre_slow slow o.hk o.track
  have nb := eventual_descent o.da o.cb o.az pa o.reflect
  obtain ⟨G,p,q,flat,orbit⟩ := o.phase pa nb
  have sb := speed_slow flat o.az nb orbit
  refine ⟨sa,sb,?_⟩
  obtain ⟨e,he,L,jet⟩ := o.jet
  have small : Tendsto (fun z => L * |o.db z|) atTop (𝓝 0) := by
    simpa using o.dbz.abs.const_mul L
  have all : ∀ᶠ z in atTop, ∀ x, ∃ d < (0 : ℝ), HasDerivAt (w x) d z := by
    filter_upwards [jet,nb,small.eventually (gt_mem_nhds he),
      exp_dominated sb o.hk (o.C / e)] with z hz hn hs hr
    intro x
    obtain ⟨A,B,r,hA,hB,hR,d⟩ := hz x
    have h1 := mul_le_mul_of_nonpos_right hA hn.le
    have h2 : B * o.db z ≤ e * (-o.b z) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right hB (abs_nonneg _)).trans
      rw [abs_of_neg hn,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hs.le (neg_nonneg.mpr hn.le)
    have h3 : r < e * (-o.b z) := by
      apply (le_abs_self _).trans_lt
      apply hR.trans_lt
      rw [div_mul_eq_mul_div,div_lt_iff₀ he] at hr
      rwa [mul_comm e]
    exact ⟨_,by linarith,d⟩
  obtain ⟨S,hS⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop S] with T ht
  intro x
  apply strictAntiOn_of_deriv_neg (convex_Ici T)
  · intro z hz
    obtain ⟨d,_,hd⟩ := hS z (ht.trans hz) x
    exact hd.continuousAt.continuousWithinAt
  · intro z hz
    obtain ⟨d,h,hd⟩ := hS z (ht.trans (interior_subset hz)) x
    rwa [hd.deriv]

variable [TopologicalSpace Γ] [CompactSpace Γ] [PreconnectedSpace Γ]

/-- The analytic assumptions left by N187 and N189. The propagation input
is local on a section, restricted from the surrounding open cylinder. -/
structure Intermediate (u v w : Γ → ℝ → ℝ) : Prop where
  cont : Joint w
  order : ∀ᶠ z in atTop, ∀ x, u x z ≤ w x z ∧ w x z ≤ v x z ∧ u x z < v x z
  harnack : ∀ᶠ z in atTop, ∀ x, u x z = w x z → ∀ᶠ y in 𝓝 x, u y z = w y z
  strips : ∀ᶠ T in atTop, Nonempty (LowerData v w T) ∧ Nonempty (UpperData u w T)

/-- N189a with explicit outstanding analytic inputs. One d covers all x and
all sufficiently high z. Neither a uniform gap at infinity nor a slide
of the limiting graphs is a hypothesis. -/
theorem critical_slide {u v w : Γ → ℝ → ℝ} (cu : Joint u) (cv : Joint v)
    (nn : ∀ᶠ z in atTop, ∀ x, 0 ≤ u x z) (zero : UniformZero u)
    (mono : ∀ x, Antitone (u x)) (i : Intermediate u v w) (o : Tracked w) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∃ M : ℝ, ∀ x z, M ≤ z → u x (z-d) ≤ v x z := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (i.order.and nn)
  obtain ⟨T,⟨⟨ht,propag⟩,⟨⟨l⟩,⟨h⟩⟩⟩,dec⟩ :=
    ((((eventually_ge_atTop Z).and i.harnack).and i.strips).and
      (tracked_descent o).2.2).exists
  have base := (hZ T ht).1
  have c1 : Continuous (fun x => u x T) := cu.comp (continuous_id.prodMk continuous_const)
  have c2 : Continuous (fun x => w x T) := i.cont.comp (continuous_id.prodMk continuous_const)
  rcases strict_side (v:=fun x => v x T) c1 c2 (fun x => (base x).1)
    (fun x => (base x).2.2) propag with left|right
  · obtain ⟨d,hd,slide⟩ := upper_slide cu i.cont zero mono left h
    exact ⟨d,hd,T,fun x z hz => (slide x z hz).trans (((hZ z (ht.trans hz)).1 x).2.1)⟩
  · have wp := fun x => ((hZ T ht).2 x).trans (base x).1
    have vp : ∀ x z, T ≤ z → 0 < v x z :=
      fun x z hz => ((hZ z (ht.trans hz)).2 x).trans_lt (((hZ z (ht.trans hz)).1 x).2.2)
    obtain ⟨d,hd,slide⟩ := lower_slide cv i.cont wp vp
      (fun x z hz => (dec x).antitoneOn self_mem_Ici hz hz) right l
    refine ⟨d,hd,T+d,fun x z hz => ?_⟩
    have hzd : T ≤ z-d := by linarith
    have bound := (((hZ (z-d) (ht.trans hzd)).1 x).1).trans (slide x _ hzd)
    rwa [sub_add_cancel] at bound
end BartnikCheck
