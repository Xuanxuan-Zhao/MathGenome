import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AnalyticODE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GermTransfer
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
open Filter Metric Topology Set
open scoped NNReal
namespace FourVolumes.EQ01.AnalyticODE

variable {I : Type} [Fintype I]

private theorem smallRadius (L : ℝ≥0) (a B : ℝ) (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧ B * r < a ∧ (L : ℝ) * r < 1/2 := by
  have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < a ∧ B*r < a ∧ (L : ℝ)*r < 1/2 :=
    (show ∀ᶠ r : ℝ in 𝓝 0, r < a from gt_mem_nhds ha).and
      (((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (show B * (0 : ℝ) < a by simpa))).and
       ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (show (L : ℝ) * 0 < 1/2 by norm_num))))
  exact (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0 ∧ _).exists

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℂ} {a r : ℝ} {w : E} {H : ℂ × E → E} {L : ℝ≥0}

private theorem stepBound (hr : 0 < r) (hl : (L : ℝ)*r < 1/2)
    (lip : ∀ z ∈ ball s r, ∀ x ∈ closedBall w a, ∀ y ∈ closedBall w a,
      dist (H (z,x)) (H (z,y)) ≤ L * dist x y)
    {f g u v : ℂ → E} (h0 : u s = v s)
    (hu : ∀ z ∈ ball s r, HasDerivAt u (H (z,f z)) z)
    (hv : ∀ z ∈ ball s r, HasDerivAt v (H (z,g z)) z)
    (hf : MapsTo f (ball s r) (closedBall w a))
    (hg : MapsTo g (ball s r) (closedBall w a))
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ z ∈ ball s r, dist (f z) (g z) ≤ C) :
    ∀ z ∈ ball s r, dist (u z) (v z) ≤ C * (1/2) := by
  intro z hz
  have b := (convex_ball s r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u - v) (f' := fun t => H (t,f t) - H (t,g t))
    (fun t ht => ((hu t ht).sub (hv t ht)).hasDerivWithinAt)
    (C := L * C) (fun t ht => by
      rw [← dist_eq_norm]
      exact (lip t ht _ (hf ht) _ (hg ht)).trans (by gcongr; exact h t ht))
    (mem_ball_self hr) hz
  simp only [Pi.sub_apply, h0, sub_self, sub_zero, ← dist_eq_norm] at b
  exact b.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hz).le (by positivity :
    0 ≤ (L : ℝ) * C)).trans (by rw [mul_comm (L : ℝ), mul_assoc]; gcongr))

private theorem geometricZero {d C : ℝ} (h : ∀ n : ℕ, d ≤ C * (1/2)^n) : d ≤ 0 := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).const_mul C
  rw [mul_zero] at t
  exact le_of_tendsto_of_tendsto tendsto_const_nhds t (Eventually.of_forall h)

variable [CompleteSpace E]

private theorem diskExist (hr : 0 < r) (ha : 0 < a) (hl : (L : ℝ)*r < 1/2)
    {B : ℝ} (hb : 0 ≤ B) (hbr : B*r < a)
    (bound : ∀ z ∈ ball s r, ∀ x ∈ closedBall w a,
      AnalyticAt ℂ H (z,x) ∧ ‖H (z,x)‖ ≤ B)
    (lip : ∀ z ∈ ball s r, ∀ x ∈ closedBall w a, ∀ y ∈ closedBall w a,
      dist (H (z,x)) (H (z,y)) ≤ L * dist x y) :
    ∃ f : ℂ → E, f s = w ∧ AnalyticAt ℂ f s ∧
      ∀ᶠ z in 𝓝 s, HasDerivAt f (H (z,f z)) z := by
  let D := ball s r
  have hs : s ∈ D := mem_ball_self hr
  let A := {f : ℂ → E // f s = w ∧ DifferentiableOn ℂ f D ∧ MapsTo f D (closedBall w a)}
  have next (f : A) : ∃ g : A, ∀ z ∈ D, HasDerivAt g.val (H (z,f.val z)) z := by
    have dh : DifferentiableOn ℂ (fun z => H (z,f.val z)) D := by
      intro z hz
      exact ((bound z hz _ (f.property.2.2 hz)).1.differentiableAt.comp z
        (differentiableAt_id.prodMk (f.property.2.1.differentiableAt
          (isOpen_ball.mem_nhds hz)))).differentiableWithinAt
    obtain ⟨g,hg,dg⟩ := dh.isExactOn_ball.with_val_at s w
    refine ⟨⟨g,hg,fun z hz => (dg z hz).differentiableAt.differentiableWithinAt, ?_⟩,dg⟩
    intro z hz
    have b := (convex_ball s r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => H (t,f.val t)) (C := B)
      (fun t ht => (dg t ht).hasDerivWithinAt)
      (fun t ht => (bound t ht _ (f.property.2.2 ht)).2) hs hz
    rw [hg, ← dist_eq_norm, ← dist_eq_norm] at b
    exact b.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hz).le hb).trans hbr.le)
  choose T dT using next
  let u : ℕ → A := Nat.rec ⟨fun _ => w,rfl,differentiableOn_const w,
    fun _ _ => mem_closedBall_self ha.le⟩ (fun _ f => T f)
  let F : ℕ → ℂ → E := fun n => (u n).val
  have d (n : ℕ) : ∀ z ∈ D, HasDerivAt (F (n+1)) (H (z,F n z)) z := dT (u n)
  have diff (n : ℕ) : ∀ z ∈ D, dist (F (n+1) z) (F n z) ≤ a * (1/2)^n := by
    induction n with
    | zero =>
      simp only [pow_zero, mul_one]
      exact fun z hz => (u 1).property.2.2 hz
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact stepBound hr hl lip ((u (n+2)).property.1.trans (u (n+1)).property.1.symm)
        (d (n+1)) (d n) (u (n+1)).property.2.2 (u n).property.2.2 (by positivity) ih
  let G := fun n z => F (n+1) z - F n z
  let f := fun z => (∑' n, G n z) + F 0 z
  have conv : TendstoUniformlyOn F f atTop D := by
    have h := tendstoUniformlyOn_tsum_nat (f := G) (s := D)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left a)
      (fun n z hz => by simpa only [G, dist_eq_norm] using diff n z hz)
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε he
    filter_upwards [h ε he] with n hn z hz
    have e : ∑ i ∈ Finset.range n, G i z = F n z - F 0 z :=
      Finset.sum_range_sub (fun k => F k z) n
    simpa only [f, e, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm] using hn z hz
  have c := conv.tendstoLocallyUniformlyOn
  have df : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) D :=
    Eventually.of_forall fun n => (u n).property.2.1
  have hd := c.differentiableOn df isOpen_ball
  refine ⟨f,tendsto_nhds_unique (conv.tendsto_at hs)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (u n).property.1.symm)),
    hd.analyticAt (ball_mem_nhds _ hr), ?_⟩
  filter_upwards [ball_mem_nhds s hr] with z hz
  have mem : f z ∈ closedBall w a := isClosed_closedBall.mem_of_tendsto
    (conv.tendsto_at hz) (Eventually.of_forall fun n => (u n).property.2.2 hz)
  have t := (bound z hz _ mem).1.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (conv.tendsto_at hz))
  have e : deriv f z = H (z,f z) := tendsto_nhds_unique
    (((c.deriv df isOpen_ball).tendsto_at hz).comp (tendsto_add_atTop_nat 1))
    (t.congr' (Eventually.of_forall fun n => (d n z hz).deriv.symm))
  rw [← e]
  exact (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt

private theorem solveComplex (h : AnalyticAt ℂ H (s,w)) :
    ∃ f : ℂ → E, f s = w ∧ AnalyticAt ℂ f s ∧
      (∀ᶠ z in 𝓝 s, HasDerivAt f (H (z,f z)) z) ∧
      ∀ g : ℂ → E, g s = w → AnalyticAt ℂ g s →
        (∀ᶠ z in 𝓝 s, HasDerivAt g (H (z,g z)) z) → g =ᶠ[𝓝 s] f := by
  obtain ⟨K,U,hU,hK⟩ := h.contDiffAt.exists_lipschitzOnWith
  let B := ‖H (s,w)‖ + 1
  have hb : 0 ≤ B := by unfold B; positivity
  have near : ∀ᶠ p in 𝓝 (s,w), p ∈ U ∧ AnalyticAt ℂ H p ∧ ‖H p‖ < B :=
    (eventually_mem_set.mpr hU).and (h.eventually_analyticAt.and
      (h.continuousAt.norm.eventually (gt_mem_nhds (by unfold B; linarith))))
  obtain ⟨a,ha,ha'⟩ := eventually_nhds_iff_ball.mp near
  obtain ⟨r,hr,hra,hbr,hl⟩ := smallRadius K a B ha
  have m (z) (hz : z ∈ ball s r) (x) (hx : x ∈ closedBall w (a/2)) :=
    ha' (z,x) (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt ((mem_ball.mp hz).trans hra) ((mem_closedBall.mp hx).trans_lt (half_lt_self ha)))
  obtain ⟨ρ,hρ,hρr,hB,hL⟩ := smallRadius K (a/2) B (by positivity)
  let R := min r ρ
  have hR : 0 < R := lt_min hr hρ
  have hr' : R ≤ r := min_le_left _ _
  have hl' : (K : ℝ)*R < 1/2 := lt_of_le_of_lt (by gcongr) hl
  have lip : ∀ z ∈ ball s R, ∀ x ∈ closedBall w (a/2), ∀ y ∈ closedBall w (a/2),
      dist (H (z,x)) (H (z,y)) ≤ K * dist x y := by
    intro z hz x hx y hy
    have t := m z (ball_subset_ball hr' hz)
    simpa [Prod.dist_eq] using hK.dist_le_mul _ (t x hx).1 _ (t y hy).1
  obtain ⟨f,hf,af,df⟩ := diskExist (H := H) hR (by positivity : 0 < a/2) hl' hb
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right r ρ) hb) hB)
    (fun z hz x hx => (m z (ball_subset_ball hr' hz) x hx).2.imp_right le_of_lt) lip
  refine ⟨f,hf,af,df,?_⟩
  intro g hg ag dg
  have mf := af.continuousAt.eventually (closedBall_mem_nhds (f s) (by positivity : 0 < a/2))
  have mg := ag.continuousAt.eventually (closedBall_mem_nhds (g s) (by positivity : 0 < a/2))
  rw [hf] at mf
  rw [hg] at mg
  obtain ⟨b,hb',p⟩ := eventually_nhds_iff_ball.mp (df.and (dg.and (mf.and mg)))
  let q := min b R
  have hq : 0 < q := lt_min hb' hR
  have e := fun z (hz : z ∈ ball s q) => p z (ball_subset_ball (min_le_left b R) hz)
  have lq : (K : ℝ)*q < 1/2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right b R) K.coe_nonneg) hl'
  have d (n : ℕ) : ∀ z ∈ ball s q, dist (g z) (f z) ≤ a * (1/2)^n := by
    induction n with
    | zero =>
      intro z hz
      obtain ⟨_,_,x,y⟩ := e z hz
      simp only [pow_zero,mul_one]
      exact (dist_triangle_right _ _ w).trans (by
        have := mem_closedBall.mp x
        have := mem_closedBall.mp y
        linarith)
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact stepBound hq lq (fun z hz => lip z (ball_subset_ball (min_le_right b R) hz))
        (hg.trans hf.symm) (fun z hz => (e z hz).2.1) (fun z hz => (e z hz).1)
        (fun {z} hz => (e z hz).2.2.2) (fun {z} hz => (e z hz).2.2.1) (by positivity) ih
  filter_upwards [ball_mem_nhds s hq] with z hz
  exact dist_le_zero.mp (geometricZero fun n => d n z hz)
end

theorem complexODE : Spec.complexType := by
  intro I _ s w H h
  exact solveComplex h

private theorem uniqueCurve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s : ℝ} {w : E} {V : E → E} (h : AnalyticAt ℝ V w)
    {u v : ℝ → E} (u0 : u s = w) (v0 : v s = w)
    (du : ∀ᶠ t in 𝓝 s, HasDerivAt u (V (u t)) t)
    (dv : ∀ᶠ t in 𝓝 s, HasDerivAt v (V (v t)) t) : u =ᶠ[𝓝 s] v := by
  obtain ⟨K,U,hU,hK⟩ := h.contDiffAt.exists_lipschitzOnWith
  exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => U)
    (Eventually.of_forall fun _ => hK)
    (du.and (du.self_of_nhds.continuousAt.eventually (by rw [u0]; exact hU)))
    (dv.and (dv.self_of_nhds.continuousAt.eventually (by rw [v0]; exact hU)))
    (u0.trans v0.symm)

private theorem realExist {s : ℝ} {w : I → ℝ} {H : ℝ × (I → ℝ) → I → ℝ}
    (h : AnalyticAt ℝ H (s,w)) :
    ∃ u : ℝ → I → ℝ, u s = w ∧ ∀ᶠ t in 𝓝 s, HasDerivAt u (H (t,u t)) t := by
  have a : AnalyticAt ℝ (fun p => ((1 : ℝ),H p)) (s,w) := analyticAt_const.prod h
  obtain ⟨x,x0,r,hr,dx⟩ :=
    a.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s
  have d : ∀ᶠ t in 𝓝 s, HasDerivAt x (1,H (x t)) t :=
    (eventually_mem_set.mpr (Ioo_mem_nhds (show s-r < s by linarith)
      (show s < s+r by linarith))).mono dx
  have e : (fun t => (x t).1) =ᶠ[𝓝 s] id :=
    uniqueCurve (V := fun _ : ℝ => 1) analyticAt_const (congrArg Prod.fst x0)
      rfl (d.mono fun t ht =>
        (ContinuousLinearMap.fst ℝ ℝ (I → ℝ)).hasFDerivAt.comp_hasDerivAt t ht)
      (Eventually.of_forall fun t => hasDerivAt_id t)
  refine ⟨fun t => (x t).2,congrArg Prod.snd x0,?_⟩
  filter_upwards [d,e] with t ht et
  change (x t).1 = t at et
  rw [← show x t = (t, (x t).2) by exact Prod.ext et rfl]
  exact (ContinuousLinearMap.snd ℝ ℝ (I → ℝ)).hasFDerivAt.comp_hasDerivAt t ht

private def pack {K : Type} (p : K × (I → K)) : Option I → K
  | none => p.1
  | some i => p.2 i

private theorem packAnalytic {K : Type} [RCLike K] (p : K × (I → K)) :
    AnalyticAt K pack p := by
  apply AnalyticAt.pi (f := fun i q => pack q i)
  rintro (_|i)
  · exact (ContinuousLinearMap.fst K K (I → K)).analyticAt _
  · exact ((ContinuousLinearMap.proj i : (I → K) →L[K] K).analyticAt _).comp
      ((ContinuousLinearMap.snd K K (I → K)).analyticAt _)

private theorem extendField {s : ℝ} {w : I → ℝ} {H : ℝ × (I → ℝ) → I → ℝ}
    (h : AnalyticAt ℝ H (s,w)) :
    ∃ G : ℂ × (I → ℂ) → I → ℂ, AnalyticAt ℂ G (s,fun i => w i) ∧
      ∀ᶠ p in 𝓝 (s,w), G (p.1,fun i => p.2 i) = fun i => (H p i : ℂ) := by
  let q : (Option I → ℝ) → ℝ × (I → ℝ) := fun y => (y none,fun i => y (some i))
  let x := pack (s,w)
  have aq : AnalyticAt ℝ q x :=
    ((ContinuousLinearMap.proj none : (Option I → ℝ) →L[ℝ] ℝ).analyticAt _).prod
      (AnalyticAt.pi (f := fun (i : I) (y : Option I → ℝ) => y (some i)) fun i =>
        (ContinuousLinearMap.proj (some i) : (Option I → ℝ) →L[ℝ] ℝ).analyticAt _)
  have ah : AnalyticAt ℝ (H ∘ q) x := AnalyticAt.comp (f := q) h aq
  choose F aF eF cF using fun i => GermTransfer.complexify x (fun y => H (q y) i)
    (((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp ah)
  have ep (p : ℝ × (I → ℝ)) :
      pack ((p.1 : ℂ),fun i => (p.2 i : ℂ)) = fun i => (pack (K := ℝ) p i : ℂ) := by
    funext i
    cases i <;> rfl
  refine ⟨fun p i => F i (pack p), ?_, ?_⟩
  · apply AnalyticAt.pi (f := fun i p => F i (pack p))
    intro i
    apply AnalyticAt.comp (f := pack) _ (packAnalytic _)
    rw [ep (s,w)]
    exact aF i
  · have e : ∀ᶠ y in 𝓝 x, ∀ i, F i (fun j => (y j : ℂ)) = (H (q y) i : ℂ) :=
      eventually_all.mpr eF
    filter_upwards [(packAnalytic (s,w)).continuousAt.eventually e] with p hp
    funext i
    rw [ep p]
    exact hp i

theorem realODE : Spec.realType := by
  intro I _ s w H h
  obtain ⟨G,aG,eG⟩ := extendField h
  obtain ⟨f,f0,af,df,_⟩ := solveComplex aG
  let V : ℂ × (I → ℂ) → ℂ × (I → ℂ) := fun p => (1,G p)
  let p : ℂ × (I → ℂ) := (s,fun i => w i)
  have av : AnalyticAt ℝ V p := (show AnalyticAt ℂ V p from
    analyticAt_const.prod aG).restrictScalars
  let X : ℝ → ℂ × (I → ℂ) := fun t => (t,f t)
  have X0 : X s = p := Prod.ext rfl f0
  have dt (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have dX : ∀ᶠ t in 𝓝 s, HasDerivAt X (V (X t)) t := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually df] with t ht
    exact (dt t).prodMk (hasDerivAt_pi.mpr fun i =>
      (hasDerivAt_pi.mp ht i).comp_ofReal)
  let g : ℝ → I → ℝ := fun t i => (f t i).re
  have ag : AnalyticAt ℝ g s := by
    have ar : AnalyticAt ℝ (fun t : ℝ => f t) s :=
      AnalyticAt.comp (f := Complex.ofRealCLM) af.restrictScalars
        (Complex.ofRealCLM.analyticAt s)
    apply AnalyticAt.pi (f := fun i t => (f (t : ℝ) i).re)
    intro i
    exact (Complex.reCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj i : (I → ℂ) →L[ℝ] ℂ).analyticAt _).comp ar)
  have compare (u : ℝ → I → ℝ) (u0 : u s = w)
      (du : ∀ᶠ t in 𝓝 s, HasDerivAt u (H (t,u t)) t) : u =ᶠ[𝓝 s] g := by
    let Y : ℝ → ℂ × (I → ℂ) := fun t => (t,fun i => u t i)
    have Y0 : Y s = p := by simp [Y,p,u0]
    have tc : Tendsto (fun t => (t,u t)) (𝓝 s) (𝓝 (s,w)) := by
      rw [← u0]
      exact tendsto_id.prodMk_nhds du.self_of_nhds.continuousAt
    have dY : ∀ᶠ t in 𝓝 s, HasDerivAt Y (V (Y t)) t := by
      filter_upwards [tc.eventually eG,du] with t ht dt'
      change G ((t : ℂ), fun i => (u t i : ℂ)) = _ at ht
      unfold V Y
      rw [ht]
      exact (dt t).prodMk (hasDerivAt_pi.mpr fun i =>
        (hasDerivAt_pi.mp dt' i).ofReal_comp)
    filter_upwards [uniqueCurve av Y0 X0 dY dX] with t ht
    exact funext fun i => congrArg (fun q : ℂ × (I → ℂ) => (q.2 i).re) ht
  obtain ⟨u,u0,du⟩ := realExist h
  have e := compare u u0 du
  exact ⟨u,u0,ag.congr e.symm,du,fun v v0 _ dv => (compare v v0 dv).trans e.symm⟩

/-- The one-component specialization, with the state represented by a scalar. -/
theorem scalarODE {K : Type} [RCLike K] (ode : Spec.localODE K)
    (s w : K) (H : K × K → K) (h : AnalyticAt K H (s,w)) :
    ∃ f : K → K, f s = w ∧ AnalyticAt K f s ∧
      (∀ᶠ t in 𝓝 s, HasDerivAt f (H (t,f t)) t) ∧
      ∀ g : K → K, g s = w → AnalyticAt K g s →
        (∀ᶠ t in 𝓝 s, HasDerivAt g (H (t,g t)) t) → g =ᶠ[𝓝 s] f := by
  let P : (Unit → K) →L[K] K := ContinuousLinearMap.proj ()
  let q : K × (Unit → K) → K × K := fun x => (x.1, P x.2)
  let x : K × (Unit → K) := (s,fun _ => w)
  have aq : AnalyticAt K q x :=
    ((ContinuousLinearMap.fst K K (Unit → K)).analyticAt _).prod
      ((P.analyticAt _).comp ((ContinuousLinearMap.snd K K (Unit → K)).analyticAt _))
  have a : AnalyticAt K (H ∘ q) x := AnalyticAt.comp (f := q) h aq
  obtain ⟨u,u0,au,du,hu⟩ := ode s x.2 (fun y (_ : Unit) => H (q y))
    (AnalyticAt.pi (f := fun _ : Unit => H ∘ q) fun _ => a)
  refine ⟨fun t => u t (),congrFun u0 (),(P.analyticAt _).comp au,
    du.mono (fun t ht => hasDerivAt_pi.mp ht ()),?_⟩
  intro g g0 ag dg
  have e := hu (fun t _ => g t) (by rw [g0]) (AnalyticAt.pi (f := fun _ : Unit => g)
    fun _ => ag) (dg.mono fun t ht => hasDerivAt_pi.mpr fun _ => ht)
  exact e.mono fun _ ht => congrFun ht ()

end FourVolumes.EQ01.AnalyticODE
