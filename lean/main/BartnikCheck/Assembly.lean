import BartnikCheck.Excursions

open Filter Topology Set
noncomputable section
namespace BartnikCheck
variable {X Z Γ : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z] [CompleteSpace X]
  {b : Bilateral X Z Γ} {Q : Graph Γ → Graph Γ} [TopologicalSpace Γ]
  {c : Chart b Q} {good : Graph Γ → ℝ → Prop} {p : Rates Γ}
  {V w : Graph Γ} {a v : ℝ → ℝ} {T γ : ℝ} {r s : ℕ → ℝ}

theorem assemble [Nonempty Γ]
    (ce : Continuous p.e) (cw : Joint w) (cv : Joint V)
    (eqV : ∀ x z, T < z → Q V x z = 0) (eqW : ∀ x z, T < z → Q w x z = 0)
    (nn : ∀ x z, T ≤ z → 0 ≤ V x z)
    (az : Tendsto a atTop (𝓝 0)) (ct : ContinuousOn v (Ici T))
    (neg : ∀ z ≥ T, v z < 0) (cg : 0 < γ)
    (approx : ∀ x z, T ≤ z → |w x z - V x z| ≤ p.E*Real.exp (-p.κ*(z-T)))
    (rel : ∀ x z, T ≤ z → |w x z - V x z| ≤ γ*a z/4)
    (pos : ∀ n, 0 < s n) (lim : Tendsto s atTop (𝓝 0))
    (one : ∀ n, (p.E*(p.D/γ)^2+p.cap)*s n < γ)
    (two : ∀ n, p.cap*(s n)^2 ≤ γ*r n/4)
    (e : ∀ n, Excursion c good p V w a v T γ (r n) (s n)) :
    Nonempty (Outgoing Q (StripSmooth good) w T s) ∧
    Nonempty (Returning Q (StripSmooth good) w T (a T) s r) := by
  have sep := fun n => separated (e n) cg nn
  have plus := escape_plus (div_pos p.hd cg) p.hu pos lim sep
  have minus := escape_minus p.hd p.hu lim ct neg (fun n => (e n).minus.hr)
    (fun n => by
      have h := (abs_le.mp ((e n).velocity _ ⟨(e n).minus.hr,le_rfl⟩)).2
      linarith [(e n).up])
  have B : ∀ n x z, T ≤ z → p.bump T (s n) x z ≤ p.cap*(s n)^2 :=
    fun n x z hz => (p.bump_range _ _ hz).2
  constructor
  · let L : Family Q (StripSmooth good) w T s := {
      R := fun n => (e n).plus.R
      f := fun n => p.line V (liftGraph b (e n).plus.orbit) w 1 T (s n) 1
      grow := plus
      cont := fun n => p.line_joint cv (e n).plus.cont cw ce _ _ _
      smooth := fun n => (e n).plus.admitTest
      box := fun n => by simpa only [one_mul] using path_box eqV eqW (e n).plus
      close := ⟨_,(add_pos p.hd p.cap_pos).le,_,p.hu.le,
        fun n x z hz => p.line_dist (by norm_num : |(1:ℝ)|=1) hz.1 ((e n).plus.difference x z hz)⟩ }
    refine ⟨⟨L,?_,?_⟩⟩
    · refine ⟨fun z => (p.D+γ/4)*a z,fun n => p.D*s n+p.cap*(s n)^2,?_,?_,?_⟩
      · simpa using az.const_mul (p.D+γ/4)
      · simpa using (lim.const_mul p.D).add ((lim.pow 2).const_mul p.cap)
      intro n x z hz
      change p.line V _ w 1 T (s n) 1 x z ≤ _
      unfold Rates.line
      linarith [(e n).small x z hz,(abs_le.mp (rel x z hz.1)).2,B n x z hz.1]
    · refine ⟨p.μ,p.κ,p.D/γ,p.E,p.cap,γ,p.gap,p.he,cg,fun n =>
        ⟨(e n).plus.hr,sep n,one n,?_⟩⟩
      intro x
      let R := (e n).plus.R
      change p.line V _ w 1 T (s n) 1 x R ≤ -γ*s n+p.E*Real.exp (-p.κ*(R-T))+p.cap*(s n)^2
      unfold Rates.line
      linarith [(e n).terminal x,(abs_le.mp (approx x R (e n).plus.hr)).2,B n x R (e n).plus.hr]
  · let H : Family (fun g x z => -Q g x z) (StripSmooth good) w T s := {
      R := fun n => (e n).minus.R
      f := fun n => p.line V (liftGraph b (e n).minus.orbit) w (-1) T (s n) 1
      grow := minus
      cont := fun n => p.line_joint cv (e n).minus.cont cw ce _ _ _
      smooth := fun n => (e n).minus.admitTest
      box := fun n => by simpa only [neg_one_mul] using path_box eqV eqW (e n).minus
      close := ⟨_,(add_pos p.hd p.cap_pos).le,_,p.hu.le,
        fun n x z hz => p.line_dist (by norm_num : |(-1:ℝ)|=1) hz.1 ((e n).minus.difference x z hz)⟩ }
    refine ⟨⟨H,fun n z => ((e n).minus.orbit z).1,fun n => ⟨(e n).minus.hr,(e n).returned⟩,
      γ,cg,?_⟩⟩
    intro n x z hz
    have pair := (e n).comparison z hz
    refine ⟨pair.1,a z,liftGraph b (e n).minus.orbit x z,w x z-V x z,p.bump T (s n) x z,
      pair.2,(e n).shape x z hz,rel x z hz.1,(B n x z hz.1).trans (two n),?_⟩
    change p.line V _ w (-1) T (s n) 1 x z = _
    unfold Rates.line; ring

theorem build_shooting [Nonempty Γ] {f : ScalarFlow b.F}
    (raw : Launch c good w a v f T) (cw : Joint w)
    (cv : Joint (liftGraph b (fun z => (a z,v z))))
    (eqV : ∀ x z, T < z → Q (liftGraph b (fun t => (a t,v t))) x z = 0)
    (eqW : ∀ x z, T < z → Q w x z = 0)
    (az : Tendsto a atTop (𝓝 0)) (ct : ContinuousOn v (Ici T))
    (neg : ∀ z ≥ T, v z < 0) (pa : 0 < a T)
    (pg : ∀ y ∈ Ioc 0 (a T), 0 < f.G y) :
    Nonempty (Shooting Q (StripSmooth good) w T (a T)) := by
  refine ⟨⟨f.X (a T),f.P (a T),pa,(f.shot_zero _).1,(f.shot_zero _).2,
    (fun r _ => (f.xderiv _ r).continuousAt.continuousWithinAt),
    (fun r hr => f.shot_pos _ (pg r hr)),
    (fun r _ => (f.xderiv _ r).differentiableAt),
    (fun r _ => f.shot_root _ r),(fun _ _ _ _ h => f.shot_sign h),?_⟩⟩
  intro r ξ hr hξ simple
  have pos := fun n => (simple n).2.1
  let s := fun n => Real.sqrt (ξ n)
  have sp : ∀ n, 0 < s n := fun n => Real.sqrt_pos.mpr (pos n)
  have sl : Tendsto s atTop (𝓝 0) := by simpa [s] using hξ.sqrt
  let K := raw.p.E*(raw.p.D/raw.γ)^2+raw.p.cap
  have limit : Tendsto (fun n => K*s n) atTop (𝓝 0) := by simpa using sl.const_mul K
  have penalty := root_penalty f (a T) hr (fun n => (simple n).1.1)
    (fun n => (simple n).2.2.1) raw.p.cap_pos raw.cg
  obtain ⟨N,cut⟩ := eventually_atTop.mp (((hξ.eventually (gt_mem_nhds raw.dp)).and
    (limit.eventually (gt_mem_nhds raw.cg))).and penalty)
  have keep : ∀ n : ℕ, ξ (n+N) < raw.δ ∧ K*s (n+N) < raw.γ ∧
      raw.p.cap*(s (n+N))^2 ≤ raw.γ*r (n+N)/4 := by
    intro n
    obtain ⟨⟨h1,h2⟩,h3⟩ := cut (n+N) (Nat.le_add_left _ _)
    exact ⟨h1,h2,by simpa [s,Real.sq_sqrt (pos (n+N)).le] using h3⟩
  refine ⟨N,assemble (c:=c) (good:=good) (p:=raw.p) (s:=fun n => s (n+N)) (r:=fun n => r (n+N)) raw.ce cw cv eqV eqW raw.kernel az ct neg raw.cg raw.approx raw.relative
    (fun n => sp (n+N)) (sl.comp (tendsto_add_atTop_nat N))
    (fun n => (keep n).2.1) (fun n => (keep n).2.2) ?_⟩
  intro n
  obtain ⟨ir,px,root,slope,above⟩ := simple (n+N)
  exact Classical.choice (raw.launch _ ir _ ⟨px,(keep n).1⟩ root slope above)

end BartnikCheck
