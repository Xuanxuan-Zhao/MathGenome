import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClCover
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTranslation
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Algebra.Group.End

open Set Function Filter Topology Metric
open scoped Topology

noncomputable section

namespace YeChenII.ClTranslation

open ClTranslationSpec
open ClCurveSpec
open YeChenII.ClCurve (chart_covers transition_analytic omega_compatible)
open YeChenII.ClCover (omega_holomorphic_nonzero)

variable {s : Roots}

private theorem base_mem (c : PrimitiveChart s) {x : Curve s} (hx : x ∈ c.chart.source) :
    x ∈ c.base.chart.source := hx.1

private theorem coord_mem (c : PrimitiveChart s) {x : Curve s} (hx : x ∈ c.chart.source) :
    c.base.chart x ∈ c.coord.source := hx.2

private theorem coord_target (c : PrimitiveChart s) {u : ℂ} (hu : u ∈ c.chart.target) :
    u ∈ c.coord.target := hu.1

theorem primitive_chart_covers : primitive_chart_covers_type := by
  intro s x
  obtain ⟨c, hx⟩ := chart_covers s x
  let z := c.chart x
  have hz : z ∈ c.chart.target := c.chart.map_source hx
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp c.chart.open_target z hz
  have ha := (omega_holomorphic_nonzero s c).1
  obtain ⟨f, hf⟩ := (ha.differentiableOn.mono hsub).isExactOn_ball
  have hfa : AnalyticOnNhd ℂ f (ball z R) :=
    (show DifferentiableOn ℂ f (ball z R) from
      fun u hu => (hf u hu).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hfz := hfa z (mem_ball_self hR)
  have hn : deriv f z ≠ 0 := by
    rw [(hf z (mem_ball_self hR)).deriv]
    exact (omega_holomorphic_nonzero s c).2 z hz
  let H := hfz.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
  let E := H.toOpenPartialHomeomorph f
  have hE : (E : ℂ → ℂ) = f := H.toOpenPartialHomeomorph_coe
  have hzE : z ∈ E.source := H.mem_toOpenPartialHomeomorph_source
  have hInv : AnalyticAt ℂ E.symm (f z) := hfz.analyticAt_localInverse hn
  -- Restrict the inverse on its open analyticity locus, then the primitive to the disk.
  let B := E.symm.restrOpen {u | AnalyticAt ℂ E.symm u} (isOpen_analyticAt ℂ E.symm)
  let e := B.symm.restrOpen (ball z R) isOpen_ball
  have hforward : (e : ℂ → ℂ) = f := hE
  have hinverse : (e.symm : ℂ → ℂ) = E.symm := rfl
  have hzin : z ∈ e.source := by
    refine ⟨⟨hzE, ?_⟩, mem_ball_self hR⟩
    change AnalyticAt ℂ E.symm (E z)
    rwa [hE]
  let p : PrimitiveChart s :=
    ⟨c, e, fun _ hu => hsub hu.2, fun u hu => hforward ▸ hf u hu.2,
      fun u hu => by rw [hinverse]; exact hu.1.2⟩
  exact ⟨p, hx, hzin⟩

private theorem transition_deriv (b : Chart s) (c : PrimitiveChart s) {u : ℂ}
    (hu : u ∈ b.chart.target) (hx : b.chart.symm u ∈ c.chart.source) :
    HasDerivAt (c.chart ∘ b.chart.symm) (omega b u) u := by
  have hdom : u ∈ transitionDomain b c.base := ⟨hu, base_mem c hx⟩
  have h₁ := (transition_analytic s b c.base u hdom).differentiableAt.hasDerivAt
  have h₂ := c.primitive _ (coord_mem c hx)
  have h := h₂.comp u h₁
  have heq := omega_compatible s b c.base hdom
  change omega b u = omega c.base (transition b c.base u) *
    deriv (transition b c.base) u at heq
  change HasDerivAt (c.chart ∘ b.chart.symm)
    (omega c.base (transition b c.base u) * deriv (transition b c.base) u) u at h
  rwa [← heq] at h

private theorem inverse_transition_analytic (c : PrimitiveChart s) (d : Chart s) {u : ℂ}
    (hu : u ∈ c.chart.target) (hx : c.chart.symm u ∈ d.chart.source) :
    AnalyticAt ℂ (d.chart ∘ c.chart.symm) u := by
  have hdom : c.coord.symm u ∈ transitionDomain c.base d :=
    ⟨c.source_subset (c.coord.map_target (coord_target c hu)), hx⟩
  exact (transition_analytic s c.base d _ hdom).comp (c.inverse_analytic u (coord_target c hu))

private theorem primitive_transition_deriv (c d : PrimitiveChart s) {u : ℂ}
    (hu : u ∈ c.chart.target) (hx : c.chart.symm u ∈ d.chart.source) :
    HasDerivAt (d.chart ∘ c.chart.symm) 1 u := by
  let v := c.coord.symm u
  have hv : v ∈ c.coord.source := c.coord.map_target (coord_target c hu)
  have hcv : c.coord v = u := c.coord.right_inv (coord_target c hu)
  have h₁ := (c.inverse_analytic u (coord_target c hu)).differentiableAt.hasDerivAt
  have h₂ := c.primitive v hv
  have h := h₂.comp u h₁
  have hId : c.coord ∘ c.coord.symm =ᶠ[𝓝 u] id :=
    Filter.mem_of_superset (c.coord.open_target.mem_nhds (coord_target c hu))
      fun w hw => c.coord.right_inv hw
  have heq := (h.congr_of_eventuallyEq hId.symm).unique (hasDerivAt_id u)
  have hh := (transition_deriv c.base d (c.source_subset hv) hx).comp u h₁
  change HasDerivAt (d.chart ∘ c.chart.symm)
    (omega c.base v * deriv c.coord.symm u) u at hh
  rwa [heq] at hh

theorem primitive_transition : primitive_transition_type := by
  intro s c d x hc hd
  let u := c.chart x
  have hu : u ∈ c.chart.target := c.chart.map_source hc
  have hxu : c.chart.symm u = x := c.chart.left_inv hc
  let U := c.chart.target ∩ c.chart.symm ⁻¹' d.chart.source
  have hU : IsOpen U :=
    c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target d.chart.open_source
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU u ⟨hu, by change c.chart.symm u ∈ d.chart.source; rwa [hxu]⟩
  have hr : u ∈ ball u R := mem_ball_self hR
  let g : ℂ → ℂ := fun w => w + (d.chart x - u)
  have hg (w : ℂ) : HasDerivAt g 1 w := (hasDerivAt_id w).add_const _
  have hf (w : ℂ) (hw : w ∈ ball u R) : HasDerivAt (d.chart ∘ c.chart.symm) 1 w :=
    primitive_transition_deriv c d (hsub hw).1 (hsub hw).2
  have heq := isOpen_ball.eqOn_of_deriv_eq (convex_ball u R).isPreconnected
    (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt) (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv.trans (hg w).deriv.symm) hr
    (show d.chart (c.chart.symm u) = g u by rw [hxu]; dsimp [g]; abel)
  have hh : ∀ᶠ y in 𝓝 x, y ∈ c.chart.source ∧ c.chart y ∈ ball u R :=
    (c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball).mem_nhds
      ⟨hc, hr⟩
  filter_upwards [hh] with y hy
  have hy' := heq hy.2
  change d.chart (c.chart.symm (c.chart y)) = c.chart y + (d.chart x - u) at hy'
  rw [c.chart.left_inv hy.1] at hy'
  rw [hy']
  dsimp [u]
  abel


private theorem uniform_chart (s : Roots) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Curve s, ∃ c : PrimitiveChart s,
      x ∈ c.chart.source ∧ ball (c.chart x) r ⊆ c.chart.target := by
  classical
  let := YeChenII.ClCover.compact s
  choose c hc using primitive_chart_covers s
  have hRadius (x : Curve s) : ∃ R : ℝ, 0 < R ∧
      ball ((c x).chart x) (2 * R) ⊆ (c x).chart.target := by
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (c x).chart.open_target _
      ((c x).chart.map_source (hc x))
    exact ⟨ε / 2, by positivity, by rwa [show 2 * (ε / 2) = ε by ring]⟩
  choose R hR hsub using hRadius
  let U (x : Curve s) := (c x).chart.source ∩ (c x).chart ⁻¹' ball ((c x).chart x) (R x)
  have ho (x) : IsOpen (U x) :=
    (c x).chart.continuousOn.isOpen_inter_preimage (c x).chart.open_source isOpen_ball
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hc x, mem_ball_self (hR x)⟩)
  have hmin (S : Finset (Curve s)) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ R x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert y S hy ih =>
      obtain ⟨r, hr, hsmall⟩ := ih
      refine ⟨min r (R y), lt_min hr (hR y), ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hsmall x hx)
  obtain ⟨r, hr, hsmall⟩ := hmin T
  refine ⟨r, hr, fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  refine ⟨c y, hx.1, fun w hw => hsub y ?_⟩
  change dist w ((c y).chart x) < r at hw
  have hh : dist ((c y).chart x) ((c y).chart y) < R y := hx.2
  exact (dist_triangle w ((c y).chart x) ((c y).chart y)).trans_lt (by linarith [hsmall y hy])

private theorem segment_in_ball {z a : ℂ} {r t : ℝ}
    (ha : ‖a‖ < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    z + (t : ℂ) * a ∈ ball z r := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg a) ht.2).trans_lt ha

private theorem admissible_of_ball {c : PrimitiveChart s} {x : Curve s} {a : ℂ} {r : ℝ}
    (hx : x ∈ c.chart.source) (hB : ball (c.chart x) r ⊆ c.chart.target)
    (ha : ‖a‖ < r) : Admissible c x a :=
  ⟨hx, fun _ ht => hB (segment_in_ball ha ht)⟩

private theorem endpoint_mem {c : PrimitiveChart s} {x : Curve s} {a : ℂ}
    (h : Admissible c x a) : c.chart x + a ∈ c.chart.target := by
  simpa using h.2 1 (right_mem_Icc.mpr zero_le_one)

private theorem endpoint_unique {c d : PrimitiveChart s} {x : Curve s} {a : ℂ}
    (hc : Admissible c x a) (hd : Admissible d x a) :
    c.chart.symm (c.chart x + a) = d.chart.symm (d.chart x + a) := by
  let := YeChenII.ClCover.hausdorff s
  let I := Icc (0 : ℝ) 1
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp
    (convex_Icc (0 : ℝ) 1).isPreconnected
  let line (e : PrimitiveChart s) (t : I) := e.chart x + (t.val : ℂ) * a
  have hl (e : PrimitiveChart s) : Continuous (line e) := by
    dsimp [line]
    fun_prop
  let path (e : PrimitiveChart s) := e.chart.symm ∘ line e
  have hp (e : PrimitiveChart s) (he : Admissible e x a) : Continuous (path e) :=
    e.chart.continuousOn_symm.comp_continuous (hl e) fun t => he.2 t.val t.property
  have him (e : PrimitiveChart s) (he : Admissible e x a) (t : I) :
      path e t ∈ e.chart.source := e.chart.map_target (he.2 t.val t.property)
  have hcoord (e : PrimitiveChart s) (he : Admissible e x a) (t : I) :
      e.chart (path e t) = line e t := e.chart.right_inv (he.2 t.val t.property)
  let S : Set I := {t | path c t = path d t}
  have hclosed : IsClosed S := isClosed_eq (hp c hc) (hp d hd)
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht => by
    have ht' : path c t = path d t := ht
    have he := primitive_transition s c d (path c t) (him c hc t) (ht'.symm ▸ him d hd t)
    have hm := (hp c hc).continuousAt.eventually_mem
      (d.chart.open_source.mem_nhds (ht'.symm ▸ him d hd t))
    filter_upwards [(hp c hc).continuousAt.tendsto.eventually he, hm] with u hu hu'
    apply d.chart.injOn hu' (him d hd u)
    rw [hcoord c hc u, hcoord c hc t, ht', hcoord d hd t] at hu
    rw [hcoord d hd u]
    dsimp [line] at hu ⊢
    linear_combination hu
  have h0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : I) ∈ S := by
    change c.chart.symm (c.chart x + ((0 : ℝ) : ℂ) * a) =
      d.chart.symm (d.chart x + ((0 : ℝ) : ℂ) * a)
    simpa using (c.chart.left_inv hc.1).trans (d.chart.left_inv hd.1).symm
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : I) ∈ S :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, h0⟩).symm ▸ mem_univ _
  change c.chart.symm (c.chart x + ((1 : ℝ) : ℂ) * a) =
    d.chart.symm (d.chart x + ((1 : ℝ) : ℂ) * a) at h1
  simpa using h1


private def LocalFormula (F : ℂ → Curve s → Curve s) (a : ℂ) (x : Curve s) : Prop :=
  ∃ c d : PrimitiveChart s, x ∈ c.chart.source ∧ F a x ∈ d.chart.source ∧
    ∀ᶠ p : ℂ × Curve s in 𝓝 (a, x),
      F p.1 p.2 = d.chart.symm
        (d.chart (F a x) + (p.1 - a) + (c.chart p.2 - c.chart x))

private theorem chart_continuousAt (e : OpenPartialHomeomorph (Curve s) ℂ)
    {x : Curve s} (hx : x ∈ e.source) : ContinuousAt e x :=
  e.continuousOn.continuousAt (e.open_source.mem_nhds hx)

private theorem LocalFormula.continuousAt {F : ℂ → Curve s → Curve s} {a x}
    (h : LocalFormula F a x) : ContinuousAt (fun p : ℂ × Curve s => F p.1 p.2) (a, x) := by
  obtain ⟨c, d, hc, hd, hf⟩ := h
  let g (p : ℂ × Curve s) := d.chart (F a x) + (p.1 - a) + (c.chart p.2 - c.chart x)
  have hg : ContinuousAt g (a, x) := by
    have hchart := (chart_continuousAt c.chart hc).comp (continuousAt_snd (p := (a,x)))
    dsimp [g]
    fun_prop
  have hval : g (a, x) = d.chart (F a x) := by simp [g]
  have hi := d.chart.continuousOn_symm.continuousAt
    (d.chart.open_target.mem_nhds (hval.symm ▸ d.chart.map_source hd))
  exact (hi.comp hg).congr (hf.mono fun _ hp => hp.symm)

private theorem jointly_of_formula {U : Set ℂ} {F : ℂ → Curve s → Curve s}
    (h : ∀ a ∈ U, ∀ x, LocalFormula F a x) : JointlyHolomorphic U F := by
  refine ⟨fun p hp => (h p.1 hp.1 p.2).continuousAt.continuousWithinAt, ?_⟩
  intro b e a u ha hu he
  let x := b.chart.symm u
  obtain ⟨c, d, hc, hd, hf⟩ := h a ha x
  let v : ℂ × ℂ → ℂ := fun p =>
    d.chart (F a x) + (p.1 - a) + ((c.chart ∘ b.chart.symm) p.2 - c.chart x)
  have hv : v (a, u) = d.chart (F a x) := by simp [v, x]
  have hca : AnalyticAt ℂ (c.chart ∘ b.chart.symm) u := by
    have ha₁ := c.primitive
    have ha₂ : AnalyticOnNhd ℂ c.coord c.coord.source :=
      (show DifferentiableOn ℂ c.coord c.coord.source from fun w hw =>
        (ha₁ w hw).differentiableAt.differentiableWithinAt).analyticOnNhd c.coord.open_source
    change AnalyticAt ℂ (c.coord ∘ transition b c.base) u
    exact (ha₂ (transition b c.base u) (coord_mem c hc)).comp
      (transition_analytic s b c.base u ⟨hu, base_mem c hc⟩)
  have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => (c.chart ∘ b.chart.symm) p.2) (a,u) := by
    change AnalyticAt ℂ ((c.chart ∘ b.chart.symm) ∘ (Prod.snd : ℂ × ℂ → ℂ)) (a,u)
    exact hca.comp analyticAt_snd
  have hva : AnalyticAt ℂ v (a, u) :=
    (analyticAt_const.add (analyticAt_fst.sub analyticAt_const)).add (h₂.sub analyticAt_const)
  have hda : AnalyticAt ℂ (e.chart ∘ d.chart.symm) (v (a, u)) := by
    rw [hv]
    apply inverse_transition_analytic d e (d.chart.map_source hd)
    rwa [d.chart.left_inv hd]
  have hcont : ContinuousAt (fun p : ℂ × ℂ => (p.1, b.chart.symm p.2)) (a, u) :=
    continuousAt_fst.prodMk ((b.chart.continuousOn_symm.continuousAt
      (b.chart.open_target.mem_nhds hu)).comp continuousAt_snd)
  apply (hda.comp hva).congr
  exact (hcont.tendsto.eventually hf).mono fun p hp => congrArg e.chart hp.symm

private theorem stay_in_ball {c : PrimitiveChart s} {x y : Curve s} {a : ℂ} {r : ℝ}
    (hy : y ∈ c.chart.source) (hB : ball (c.chart x) r ⊆ c.chart.target)
    (h : ‖c.chart y - c.chart x‖ + ‖a‖ < r) : Admissible c y a := by
  refine ⟨hy, fun t ht => hB ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith [mul_le_of_le_one_left (norm_nonneg a) ht.2]

private theorem local_formula_at {r : ℝ} {τ : ℂ → Curve s → Curve s}
    (hball : ∀ x : Curve s, ∃ c : PrimitiveChart s,
      x ∈ c.chart.source ∧ ball (c.chart x) r ⊆ c.chart.target)
    (hτ : ∀ a x c, ‖a‖ < r → Admissible c x a → τ a x = c.chart.symm (c.chart x + a))
    {a : ℂ} (ha : ‖a‖ < r) (x : Curve s) : LocalFormula τ a x := by
  obtain ⟨c, hc, hB⟩ := hball x
  have had := admissible_of_ball hc hB ha
  have hax := hτ a x c ha had
  have hmem : τ a x ∈ c.chart.source := hax ▸ c.chart.map_target (endpoint_mem had)
  have hs : c.chart (τ a x) = c.chart x + a := hax ▸ c.chart.right_inv (endpoint_mem had)
  refine ⟨c, c, hc, hmem, ?_⟩
  have hchart := (chart_continuousAt c.chart hc).comp
    (continuousAt_snd (p := (a, x)))
  have hcont : ContinuousAt (fun p : ℂ × Curve s => ‖c.chart p.2 - c.chart x‖ + ‖p.1‖) (a, x) := by
    fun_prop
  have hp := hcont.eventually_lt continuousAt_const (show ‖c.chart x - c.chart x‖ + ‖a‖ < r by simpa)
  have hsrc := (continuousAt_snd (p := (a,x))).eventually_mem (c.chart.open_source.mem_nhds hc)
  filter_upwards [hp, hsrc] with p hp hpy
  have hp' : ‖p.1‖ < r := by
    change ‖c.chart p.2 - c.chart x‖ + ‖p.1‖ < r at hp
    linarith [norm_nonneg (c.chart p.2 - c.chart x)]
  rw [hτ _ _ _ hp' (stay_in_ball hpy hB hp), hs]
  congr 1
  abel

private theorem local_data (s : Roots) :
    ∃ (r : ℝ) (τ : ℂ → Curve s → Curve s), 0 < r ∧
    (∀ x : Curve s, ∃ c : PrimitiveChart s,
      x ∈ c.chart.source ∧ ball (c.chart x) r ⊆ c.chart.target) ∧
    (∀ (a : ℂ) (x : Curve s) (c : PrimitiveChart s), ‖a‖ < r → Admissible c x a →
      τ a x = c.chart.symm (c.chart x + a)) ∧
    (∀ x, τ 0 x = x) ∧
    (∀ (a b : ℂ) (x : Curve s), ‖a‖ + ‖b‖ < r → τ (a + b) x = τ b (τ a x)) := by
  classical
  obtain ⟨r, hr, hb⟩ := uniform_chart s
  choose c hc hB using hb
  let τ (a : ℂ) (x : Curve s) := (c x).chart.symm ((c x).chart x + a)
  have ht (a : ℂ) (x : Curve s) (d : PrimitiveChart s) (ha : ‖a‖ < r)
      (hd : Admissible d x a) : τ a x = d.chart.symm (d.chart x + a) :=
    endpoint_unique (admissible_of_ball (hc x) (hB x) ha) hd
  refine ⟨r, τ, hr, (fun x => ⟨c x, hc x, hB x⟩), ht, fun x => ?_, fun a b x hab => ?_⟩
  · simpa [τ] using (c x).chart.left_inv (hc x)
  · have ha : ‖a‖ < r := by linarith [norm_nonneg b]
    have hbb : ‖b‖ < r := by linarith [norm_nonneg a]
    have he := endpoint_mem (admissible_of_ball (hc x) (hB x) ha)
    have hy : τ a x ∈ (c x).chart.source := (c x).chart.map_target he
    have hcoord : (c x).chart (τ a x) = (c x).chart x + a := (c x).chart.right_inv he
    have hstay : ‖(c x).chart (τ a x) - (c x).chart x‖ + ‖b‖ < r := by
      simpa only [hcoord, add_sub_cancel_left] using hab
    rw [ht _ _ (c x) hbb (stay_in_ball hy (hB x) hstay), hcoord]
    simp [τ, add_assoc]

theorem local_translations : local_translations_type := by
  intro s
  obtain ⟨r, τ, hr, hb, hτ, h0, hadd⟩ := local_data s
  exact ⟨r, τ, hr, jointly_of_formula (fun a ha =>
    local_formula_at hb hτ (by simpa [dist_zero_right] using ha)),
    fun a x ha => by
      obtain ⟨c, hc, hB⟩ := hb x
      exact ⟨c, admissible_of_ball hc hB ha⟩,
    hτ, h0, hadd⟩


private theorem subdivide {X : Type*} {r : ℝ} (hr : 0 < r) (τ : ℂ → X → X)
    (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ (a b : ℂ) x, ‖a‖ + ‖b‖ < r → τ (a + b) x = τ b (τ a x)) :
    ∃ F : ℂ → X → X,
      (∀ (a : ℂ) (n : ℕ), 0 < n → ‖a‖ < (n : ℝ) * r →
        F a = (τ (a / (n : ℂ)))^[n]) ∧
      (∀ x, F 0 x = x) ∧ (∀ a b x, F (a + b) x = F a (F b x)) := by
  classical
  have hnat (A : ℝ) (hA : 0 ≤ A) : ∃ n : ℕ, 0 < n ∧ A < (n : ℝ) * r := by
    obtain ⟨n, hn⟩ := exists_nat_gt (A / r)
    exact ⟨n, Nat.cast_pos.mp ((div_nonneg hA hr.le).trans_lt hn), (div_lt_iff₀ hr).mp hn⟩
  have hpow (u : ℂ) (k : ℕ) (hk : (k : ℝ) * ‖u‖ < r) :
      τ ((k : ℂ) * u) = (τ u)^[k] := by
    induction k with
    | zero =>
      funext x
      simpa using h0 x
    | succ k ih =>
      have hsmall : (k : ℝ) * ‖u‖ + ‖u‖ < r := by simpa [Nat.cast_succ, add_mul] using hk
      have hh : ‖(k : ℂ) * u‖ + ‖u‖ < r := by simpa [norm_mul, Complex.norm_natCast] using hsmall
      funext x
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ _ hh,
        ih (by linarith [norm_nonneg u]), iterate_succ_apply']
  have hstep (a : ℂ) (n : ℕ) (hn : 0 < n) (ha : ‖a‖ < (n : ℝ) * r) :
      ‖a / (n : ℂ)‖ < r := by
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact ha
  have hrefine (a : ℂ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (ha : ‖a‖ < (n : ℝ) * r) :
      (τ (a / (n : ℂ)))^[n] = (τ (a / ((m * n : ℕ) : ℂ)))^[m * n] := by
    let u := a / ((m * n : ℕ) : ℂ)
    have hup : (m : ℂ) * u = a / (n : ℂ) := by
      dsimp [u]
      push_cast
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    have hmu : (m : ℝ) * ‖u‖ < r := by
      simpa only [norm_mul, Complex.norm_natCast] using
        (show ‖(m : ℂ) * u‖ < r by rw [hup]; exact hstep a n hn ha)
    rw [iterate_mul, ← hpow u m hmu, hup]
  choose n hn using fun a : ℂ => hnat ‖a‖ (norm_nonneg a)
  let F (a : ℂ) := (τ (a / (n a : ℂ)))^[n a]
  have hF (a : ℂ) (m : ℕ) (hm : 0 < m) (ha : ‖a‖ < (m : ℝ) * r) :
      F a = (τ (a / (m : ℂ)))^[m] := by
    unfold F
    rw [hrefine a (n a) m (hn a).1 hm (hn a).2,
      hrefine a m (n a) hm (hn a).1 ha, Nat.mul_comm m (n a)]
  refine ⟨F, hF, fun x => ?_, fun a b x => ?_⟩
  · have h1 : ‖(0 : ℂ)‖ < ((1 : ℕ) : ℝ) * r := by simpa using hr
    rw [hF 0 1 Nat.one_pos h1]
    simpa using h0 x
  · obtain ⟨k, hk, hsum⟩ := hnat (‖a‖ + ‖b‖) (by positivity)
    have ha : ‖a‖ < (k : ℝ) * r := by linarith [norm_nonneg b]
    have hb : ‖b‖ < (k : ℝ) * r := by linarith [norm_nonneg a]
    have hab := (norm_add_le a b).trans_lt hsum
    rw [hF a k hk ha, hF b k hk hb, hF (a + b) k hk hab, add_div]
    let u := a / (k : ℂ)
    let v := b / (k : ℂ)
    have hsmall : ‖u‖ + ‖v‖ < r := by
      change ‖a / (k : ℂ)‖ + ‖b / (k : ℂ)‖ < r
      rw [norm_div, norm_div, ← add_div, Complex.norm_natCast,
        div_lt_iff₀ (Nat.cast_pos.mpr hk), mul_comm]
      exact hsum
    let P : Function.End X := τ u
    let Q : Function.End X := τ v
    have hc : Commute P Q := by
      show P * Q = Q * P
      funext y
      change τ u (τ v y) = τ v (τ u y)
      rw [← hadd u v y hsmall, ← hadd v u y (by rwa [add_comm]), add_comm]
    have hcomp : (τ (u + v) : Function.End X) = P * Q := by
      funext y
      change τ (u + v) y = τ u (τ v y)
      rw [add_comm u v]
      exact hadd v u y (by rwa [add_comm])
    exact congrArg (fun g : Function.End X => g x)
      ((congrArg (fun g : Function.End X => g ^ k) hcomp).trans (hc.mul_pow k))


private theorem action_formula {r : ℝ} (hr : 0 < r) {F : ℂ → Curve s → Curve s}
    (hb : ∀ x : Curve s, ∃ c : PrimitiveChart s,
      x ∈ c.chart.source ∧ ball (c.chart x) r ⊆ c.chart.target)
    (hF : ∀ a x c, ‖a‖ < r → Admissible c x a → F a x = c.chart.symm (c.chart x + a))
    (hadd : ∀ a b x, F (a + b) x = F a (F b x)) (a : ℂ) (x : Curve s) :
    LocalFormula F a x := by
  obtain ⟨c, hc, hBc⟩ := hb x
  obtain ⟨d, hd, hBd⟩ := hb (F a x)
  refine ⟨c, d, hc, hd, ?_⟩
  let k (p : ℂ × Curve s) := c.chart p.2 - c.chart x
  let t (p : ℂ × Curve s) := (p.1 - a) + k p
  have hchart := (chart_continuousAt c.chart hc).comp (continuousAt_snd (p := (a,x)))
  have hk : ContinuousAt k (a, x) := by dsimp [k]; fun_prop
  have ht : ContinuousAt t (a, x) := by dsimp only [t]; fun_prop
  have hkv : k (a, x) = 0 := sub_self _
  have htv : t (a, x) = 0 := by simp [t, hkv]
  have hk' := hk.norm.eventually_lt continuousAt_const (by simpa only [hkv, norm_zero] using hr)
  have ht' := ht.norm.eventually_lt continuousAt_const (by simpa only [htv, norm_zero] using hr)
  have hsrc := (continuousAt_snd (p := (a,x))).eventually_mem (c.chart.open_source.mem_nhds hc)
  filter_upwards [hk', ht', hsrc] with p hp hq hpx
  have hy : F (k p) x = p.2 := by
    rw [hF _ _ _ hp (admissible_of_ball hc hBc hp)]
    convert c.chart.left_inv hpx using 2
    dsimp [k]
    abel
  have hta : t p + a = p.1 + k p := by dsimp [t]; abel
  calc
    F p.1 p.2 = F (p.1 + k p) x := by rw [hadd, hy]
    _ = F (t p) (F a x) := by rw [← hadd, hta]
    _ = _ := by rw [hF _ _ _ hq (admissible_of_ball hd hBd hq)]; dsimp [t, k]; congr 1; abel

private theorem transitive {r : ℝ} (hr : 0 < r) {F : ℂ → Curve s → Curve s}
    (hb : ∀ x : Curve s, ∃ c : PrimitiveChart s,
      x ∈ c.chart.source ∧ ball (c.chart x) r ⊆ c.chart.target)
    (hF : ∀ a x c, ‖a‖ < r → Admissible c x a → F a x = c.chart.symm (c.chart x + a))
    (h0 : ∀ x, F 0 x = x)
    (hadd : ∀ a b x, F (a + b) x = F a (F b x)) (x y : Curve s) :
    ∃ a, F a x = y := by
  let := YeChenII.ClCover.connected s
  have hn (z : Curve s) : ∀ᶠ w in 𝓝 z, ∃ b, F b z = w := by
    obtain ⟨c, hc, hB⟩ := hb z
    have hsmall : ∀ᶠ w in 𝓝 z, w ∈ c.chart.source ∧ c.chart w ∈ ball (c.chart z) r :=
      (c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball).mem_nhds
        ⟨hc, mem_ball_self hr⟩
    filter_upwards [hsmall] with w hw
    have hd : ‖c.chart w - c.chart z‖ < r := by simpa only [mem_ball, dist_eq_norm] using hw.2
    refine ⟨c.chart w - c.chart z, ?_⟩
    rw [hF _ _ _ hd (admissible_of_ball hc hB hd)]
    convert c.chart.left_inv hw.1 using 2
    abel
  let S := range (fun a => F a x)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨a, ha⟩ := hz
    filter_upwards [hn z] with w hw
    obtain ⟨b, hb'⟩ := hw
    exact ⟨b + a, by simpa only [hadd, ha] using hb'⟩
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [hn z] with w hw
    obtain ⟨b, hb'⟩ := hw
    intro hw'
    obtain ⟨a, ha⟩ := hw'
    apply hz
    refine ⟨-b + a, ?_⟩
    change F (-b + a) x = z
    rw [hadd, show F a x = w from ha, ← hb', ← hadd, neg_add_cancel, h0]
  exact show y ∈ S from (IsClopen.eq_univ ⟨hc, ho⟩ ⟨x, 0, h0 x⟩).symm ▸ mem_univ y

private theorem orbit_velocity {F : ℂ → Curve s → Curve s} {a : ℂ} {x : Curve s}
    (hf : LocalFormula F a x) (e : Chart s) (he : F a x ∈ e.chart.source) :
    HasDerivAt (fun b => e.chart (F b x)) (1 / omega e (e.chart (F a x))) a := by
  obtain ⟨c, d, hc, hd, hform⟩ := hf
  let y := F a x
  let u := d.chart y
  have hu := d.chart.map_source hd
  have he' : d.chart.symm u ∈ e.chart.source := by rwa [d.chart.left_inv hd]
  let g : ℂ → ℂ := e.chart ∘ d.chart.symm
  have hg : HasDerivAt g (deriv g u) u :=
    (inverse_transition_analytic d e hu he').differentiableAt.hasDerivAt
  have hgu : g u = e.chart y := congrArg e.chart (d.chart.left_inv hd)
  have hf' := transition_deriv e d (e.chart.map_source he)
    (show e.chart.symm (e.chart y) ∈ d.chart.source by rwa [e.chart.left_inv he])
  have hcomp : HasDerivAt ((d.chart ∘ e.chart.symm) ∘ g)
      (omega e (e.chart y) * deriv g u) u :=
    (show HasDerivAt (d.chart ∘ e.chart.symm) (omega e (e.chart y)) (g u)
      by rwa [hgu]).comp u hg
  have heq : id =ᶠ[𝓝 u] (d.chart ∘ e.chart.symm) ∘ g := by
    have hm : ∀ᶠ v in 𝓝 u, v ∈ d.chart.target ∧ d.chart.symm v ∈ e.chart.source :=
      (d.chart.continuousOn_symm.isOpen_inter_preimage d.chart.open_target
        e.chart.open_source).mem_nhds ⟨hu, he'⟩
    filter_upwards [hm] with v hv
    change v = d.chart (e.chart.symm (e.chart (d.chart.symm v)))
    rw [e.chart.left_inv hv.2, d.chart.right_inv hv.1]
  have hprod := (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id u)
  have hne := (omega_holomorphic_nonzero s e).2 (e.chart y) (e.chart.map_source he)
  have hg' : deriv g u = 1 / omega e (e.chart y) :=
    (eq_div_iff hne).mpr (by rwa [mul_comm])
  let L : ℂ → ℂ := fun b => u + (b - a)
  have hL : L a = u := by simp [L]
  have hD : HasDerivAt L 1 a :=
    ((hasDerivAt_id a).sub_const a).const_add u
  have hG := (show HasDerivAt g (deriv g u) (L a) by rwa [hL]).comp a hD
  rw [mul_one, hg'] at hG
  apply hG.congr_of_eventuallyEq
  have hh : ContinuousAt (fun b : ℂ => (b, x)) a :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hh.tendsto.eventually hform] with b hb
  change e.chart (F b x) = e.chart (d.chart.symm (L b))
  exact congrArg e.chart (by simpa [L, u, y] using hb)

theorem translation_action : translation_action_type := by
  intro s
  obtain ⟨r, τ, hr, hb, hτ, hτ0, hτadd⟩ := local_data s
  obtain ⟨F, hsub, h0, hadd⟩ := subdivide hr τ hτ0 hτadd
  have hF (a : ℂ) (ha : ‖a‖ < r) : F a = τ a := by
    simpa using hsub a 1 Nat.one_pos (by simpa using ha)
  have hlocal (a : ℂ) (x : Curve s) (c : PrimitiveChart s)
      (ha : ‖a‖ < r) (hc : Admissible c x a) : F a x = c.chart.symm (c.chart x + a) := by
    rw [hF a ha, hτ a x c ha hc]
  have hformula := action_formula hr hb hlocal hadd
  refine ⟨r, τ, F, hr, ?_, hτ, hsub, h0, hadd, jointly_of_formula (fun a _ => hformula a),
    transitive hr hb hlocal h0 hadd, ?_, ?_⟩
  · intro a x ha
    obtain ⟨c, hc, hBc⟩ := hb x
    exact ⟨c, admissible_of_ball hc hBc ha⟩
  · intro x d a ha
    rw [pullCoefficient, (orbit_velocity (hformula a x) d ha).deriv, mul_one_div_cancel]
    exact (omega_holomorphic_nonzero s d).2 _ (d.chart.map_source ha)
  · refine ⟨fun v _ => ⟨fun x => by simpa using h0 x, ?_, ?_⟩, ?_⟩
    · intro t u x
      rw [Complex.ofReal_add, add_mul, hadd]
    · intro x d t ht
      have hvel := orbit_velocity (hformula ((t : ℂ) * v) x) d ht
      have hv := (hasDerivAt_id (t : ℂ)).mul_const v
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
        (hvel.comp (t : ℂ) hv).comp_ofReal
    · intro t u x
      rw [← hadd, ← hadd, add_comm]

end YeChenII.ClTranslation
