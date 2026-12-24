import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.SmoothResolvent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Resolvent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Metric Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace YeChenII.SmoothResolvent

open DiskSpec MultiplierL2Spec ResolventSpec MollifySpec QcSpec

open private smooth_global kernelLp iterPartial_smooth iterPartial_support
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem smallRadii_neBot : NeBot SmallRadii := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨r / 2, by positivity⟩, hsub ?_⟩
  change dist (r / 2) 0 < r
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r / 2)]
  linarith

private theorem small_radius {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ r : radius in SmallRadii, r.1 < δ :=
  tendsto_comap.eventually (gt_mem_nhds hδ)

private theorem smooth_vanishes {K : Set ℂ} {u : ℂ → ℂ}
    (hu : ∀ᵐ w ∂planeArea, w ∉ K → u w = 0) {r : radius} {z : ℂ}
    (hz : ∀ w ∈ K, r.1 < dist z w) : smooth r u z = 0 := by
  unfold smooth
  rw [← integral_zero (α := ℂ) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hu] with w hw
  by_cases hk : w ∈ K
  · have hker : kernel r (z - w) = 0 := by
      apply notMem_support.mp
      intro hs
      have hb := (YeChenII.Mollify.kernel_properties r).2.2.2.1 (subset_tsupport _ hs)
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm] at hb
      exact (not_lt_of_ge hb) (hz w hk)
    rw [hker, zero_smul]
  · rw [hw hk, smul_zero]

private theorem support_smooth_ball {K : Set ℂ} {u : ℂ → ℂ} {R : ℝ}
    (hu : ∀ᵐ w ∂planeArea, w ∉ K → u w = 0) (hK : K ⊆ closedBall 0 R)
    {r : radius} (hr : r.1 < 1) :
    tsupport (smooth r u) ⊆ closedBall 0 (R + 1) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hout
  apply (mem_support.mp hz)
  apply smooth_vanishes hu
  intro w hw
  have hw' := mem_closedBall.mp (hK hw)
  have hz' : R + 1 < dist z 0 := lt_of_not_ge (fun h => hout (mem_closedBall.mpr h))
  linarith [dist_triangle z w (0 : ℂ)]

private theorem locIntegrable_l2 (u : PlaneL2) : LocallyIntegrable u planeArea :=
  (Lp.memLp u).locallyIntegrable (by norm_num)

private theorem globally_commutes {u v : PlaneL2} {e : ℂ}
    (h : HasWeakPartial univ e u v) (r : radius) :
    planePartial e (smooth r u) = smooth r v := by
  funext z
  have hz : z ∈ MollifySpec.interior univ r := ⟨r.1 + 1, by linarith, subset_univ _⟩
  simpa [localized] using YeChenII.Mollify.commute_weak_partial h r z hz

private theorem iterates_as_mollifications (es : List ℂ) (u : PlaneL2)
    (h : HasSobolevOrder es.length u) :
    ∃ v : PlaneL2, ∀ r : radius, iterPartial es (smooth r u) = smooth r v := by
  induction es using List.reverseRecOn generalizing u with
  | nil => exact ⟨u, fun _ => rfl⟩
  | append_singleton es e ih =>
    obtain ⟨v, hv, horder⟩ := (show HasSobolevOrder (es.length + 1) u from
      by simpa using h) e
    obtain ⟨w, hw⟩ := ih v horder
    refine ⟨w, fun r => ?_⟩
    have hsplit (l : List ℂ) (f : ℂ → ℂ) :
        iterPartial (l ++ [e]) f = iterPartial l (planePartial e f) := by
      induction l with
      | nil => rfl
      | cons d l ih' => simp only [List.cons_append, iterPartial, ih']
    rw [hsplit, globally_commutes hv, hw]

private theorem lineDeriv {f : ℂ → ℂ} (hf : Differentiable ℝ f) (a e : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (a + s • e)) (planePartial e f (a + t • e)) t := by
  have hl : HasDerivAt (fun s : ℝ => a + s • e) e t := by
    simpa using (((1 : ℝ →L[ℝ] ℝ).smulRight e).hasDerivAt (x := t)).const_add a
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hl

/-- Integrating from the two lower edges of a square enclosing the support bounds
the value by the plane integral of the mixed derivative. -/
private theorem norm_le_integral_mixed {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hs : tsupport f ⊆ closedBall 0 R) (z : ℂ) :
    ‖f z‖ ≤ ∫ w, ‖iterPartial [1, Complex.I] f w‖ ∂planeArea := by
  let fy := planePartial Complex.I f
  let g := iterPartial [1, Complex.I] f
  have hg := iterPartial_smooth hf [1, Complex.I]
  have hgs := (iterPartial_support f [1, Complex.I]).trans hs
  have hgi : Integrable (fun w => ‖g w‖) planeArea :=
    (hg.continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) hgs)).norm
  by_cases hz : z ∈ closedBall (0 : ℂ) R
  swap
  · rw [show f z = 0 from image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), norm_zero]
    exact integral_nonneg fun _ => norm_nonneg _
  let a := -R - 1
  have habx : a ≤ z.re := by
    have hr := Complex.abs_re_le_norm z
    rw [mem_closedBall, dist_zero_right] at hz
    linarith [neg_abs_le z.re]
  have haby : a ≤ z.im := by
    have hr := Complex.abs_im_le_norm z
    rw [mem_closedBall, dist_zero_right] at hz
    linarith [neg_abs_le z.im]
  let coord (x y : ℝ) : ℂ := (x : ℂ) + y • Complex.I
  have hre (x y : ℝ) : (coord x y).re = x := by simp [coord]
  have him (x y : ℝ) : (coord x y).im = y := by simp [coord]
  have hleft (y : ℝ) : fy (coord a y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hn := mem_closedBall.mp ((iterPartial_support f [Complex.I]).trans hs h)
    rw [dist_zero_right] at hn
    have hx := Complex.abs_re_le_norm (coord a y)
    rw [hre] at hx
    linarith [neg_abs_le a]
  have hbottom : f (coord z.re a) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hn := mem_closedBall.mp (hs h)
    rw [dist_zero_right] at hn
    have hy := Complex.abs_im_le_norm (coord z.re a)
    rw [him] at hy
    linarith [neg_abs_le a]
  have hc (x y : ℝ) : Complex.measurableEquivRealProd.symm (x, y) = coord x y := by
    apply Complex.ext <;> simp [hre, him]
  have hc_y (x : ℝ) : Continuous (coord x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc_x (y : ℝ) : Continuous (fun x => coord x y) :=
    Complex.continuous_ofReal.add continuous_const
  have hfy : ContDiff ℝ ∞ fy := iterPartial_smooth hf [Complex.I]
  have hFTC_y : (∫ y in a..z.im, fy (coord z.re y)) = f z := by
    have heq : coord z.re z.im = z := by
      apply Complex.ext <;> simp [hre, him]
    have hy := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := a) (b := z.im)
      (fun y _ => lineDeriv (hf.differentiable (by simp)) (z.re : ℂ) Complex.I y)
      ((hfy.continuous.comp (hc_y z.re)).intervalIntegrable a z.im)
    change (∫ y in a..z.im, fy (coord z.re y)) = f (coord z.re z.im) - f (coord z.re a) at hy
    simpa only [heq, hbottom, sub_zero] using hy
  have hFTC_x (y : ℝ) : (∫ x in a..z.re, g (coord x y)) = fy (coord z.re y) := by
    have hx (x : ℝ) : HasDerivAt (fun t => fy (coord t y)) (g (coord x y)) x := by
      change HasDerivAt (fun t => fy (coord t y)) (planePartial 1 fy (coord x y)) x
      simpa [coord, add_comm, Complex.real_smul] using
        (lineDeriv (hfy.differentiable (by simp)) (y • Complex.I) 1 x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx x)
      ((hg.continuous.comp (hc_x y)).intervalIntegrable a z.re), hleft, sub_zero]
  let G : ℝ × ℝ → ℝ := fun p => ‖g (coord p.1 p.2)‖
  have hG : G = (fun w => ‖g w‖) ∘ Complex.measurableEquivRealProd.symm := by
    funext p
    simp [G, ← hc]
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hGi : Integrable G ((volume : Measure ℝ).prod volume) := by
    rw [hG]
    exact hmp.integrable_comp_of_integrable hgi
  rw [← hFTC_y, intervalIntegral.integral_of_le haby]
  calc
    ‖∫ y in Ioc a z.im, fy (coord z.re y)‖ ≤ ∫ y in Ioc a z.im, ‖fy (coord z.re y)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioc a z.im, ∫ x, G (x,y) := by
      apply setIntegral_mono_ae ((hfy.continuous.comp (hc_y z.re)).norm.integrableOn_Ioc)
        hGi.integral_prod_right.integrableOn
      filter_upwards [hGi.prod_left_ae] with y hy
      simp only [Function.comp_apply]
      rw [← hFTC_x y, intervalIntegral.integral_of_le habx]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => norm_nonneg _) hy)
    _ ≤ ∫ y, ∫ x, G (x,y) :=
      integral_mono_measure Measure.restrict_le_self
        (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) hGi.integral_prod_right
    _ = ∫ p, G p ∂((volume : Measure ℝ).prod volume) := (integral_prod_symm G hGi).symm
    _ = _ := by
      rw [hG]
      exact hmp.integral_comp' (fun w : ℂ => ‖g w‖)

private theorem ofReal_norm_le_l2 {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hs : tsupport f ⊆ closedBall 0 R) (z : ℂ) :
    ENNReal.ofReal ‖f z‖ ≤ eLpNorm (iterPartial [1, Complex.I] f) 2 planeArea *
      (planeArea (closedBall 0 R)) ^ (1 / 2 : ℝ) := by
  let g := iterPartial [1, Complex.I] f
  let B := closedBall (0 : ℂ) R
  have hg := iterPartial_smooth hf [1, Complex.I]
  have hgs : tsupport g ⊆ B := (iterPartial_support f _).trans hs
  have hgi : Integrable g planeArea :=
    hg.continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) hgs)
  have hnorm : (∫ w in B, ‖g w‖ ∂planeArea) = ∫ w, ‖g w‖ ∂planeArea := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    rw [image_eq_zero_of_notMem_tsupport (fun h => hw (hgs h)), norm_zero]
  calc
    ENNReal.ofReal ‖f z‖ ≤ ENNReal.ofReal (∫ w in B, ‖g w‖ ∂planeArea) := by
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal (norm_le_integral_mixed hf hs z)
    _ = eLpNorm g 1 (planeArea.restrict B) := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.continuous.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hgi.integrableOn]
    _ ≤ eLpNorm g 2 planeArea * (planeArea B) ^ (1 / 2 : ℝ) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := 1) (q := 2) (by norm_num)
        (hg.continuous.aestronglyMeasurable (μ := planeArea.restrict B))
      rw [Measure.restrict_apply_univ] at h
      norm_num at h ⊢
      exact h.trans (mul_le_mul_left (eLpNorm_mono_measure g Measure.restrict_le_self) _)

private theorem iterPartial_sub (es : List ℂ) {f g : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iterPartial es (f - g) = iterPartial es f - iterPartial es g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [iterPartial, ih]
    funext z
    simp [planePartial, fderiv_sub
      ((iterPartial_smooth hf es).differentiable (by simp) z)
      ((iterPartial_smooth hg es).differentiable (by simp) z)]

/-- Use two further weak derivatives to control the uniform difference between
mollifications of any iterated derivative. -/
private theorem cauchy_mollifications {u : PlaneL2} {K : Set ℂ} (hK : IsCompact K)
    (hs : ∀ᵐ z ∂planeArea, z ∉ K → u z = 0) (hu : ∀ n, HasSobolevOrder n u)
    (es : List ℂ) :
    UniformCauchySeqOn (fun r : radius => iterPartial es (smooth r u)) SmallRadii univ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let B := closedBall (0 : ℂ) (R + 1)
  let C := (planeArea B) ^ (1 / 2 : ℝ)
  have hC : C ≠ (⊤ : ℝ≥0∞) := by
    apply ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    exact ((isCompact_closedBall (0 : ℂ) (R + 1)).measure_lt_top (μ := (volume : Measure ℂ))).ne
  obtain ⟨v, hv⟩ := iterates_as_mollifications ([1, Complex.I] ++ es) u (hu _)
  let err (r : radius) := eLpNorm (smooth r v - (v : ℂ → ℂ)) 2 planeArea
  have herr : Tendsto err SmallRadii (𝓝 0) :=
    kernelLp (by norm_num) (by norm_num) (Lp.memLp v)
  have hprod : Tendsto (fun p : radius × radius => (err p.1 + err p.2) * C)
      (SmallRadii ×ˢ SmallRadii) (𝓝 0) := by
    have ha : Tendsto (fun p : radius × radius => err p.1 + err p.2)
        (SmallRadii ×ˢ SmallRadii) (𝓝 0) := by
      simpa using (herr.comp tendsto_fst).add (herr.comp tendsto_snd)
    simpa using ENNReal.Tendsto.mul ha (Or.inr hC) tendsto_const_nhds
      (Or.inr (by simp : (0 : ℝ≥0∞) ≠ ⊤))
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
  filter_upwards [hprod.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)),
    (small_radius zero_lt_one).prod_mk (small_radius zero_lt_one)] with p hp hsmall z _
  apply hεU
  rw [dist_eq_norm]
  let f := iterPartial es (smooth p.1 u)
  let g := iterPartial es (smooth p.2 u)
  have hf := iterPartial_smooth (smooth_global (locIntegrable_l2 u) p.1) es
  have hg := iterPartial_smooth (smooth_global (locIntegrable_l2 u) p.2) es
  have hfB := (iterPartial_support _ es).trans (support_smooth_ball hs hR hsmall.1)
  have hgB := (iterPartial_support _ es).trans (support_smooth_ball hs hR hsmall.2)
  have hfgB : tsupport (f - g) ⊆ B :=
    closure_minimal ((support_sub f g).trans (union_subset
      ((subset_tsupport _).trans hfB) ((subset_tsupport _).trans hgB))) isClosed_closedBall
  have hdiff : iterPartial [1, Complex.I] (f - g) = smooth p.1 v - smooth p.2 v := by
    rw [iterPartial_sub _ hf hg]
    exact congrArg₂ (· - ·) (hv p.1) (hv p.2)
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
  calc
    ENNReal.ofReal ‖(f - g) z‖ ≤ eLpNorm (smooth p.1 v - smooth p.2 v) 2 planeArea * C := by
      have h := ofReal_norm_le_l2 (f := f - g) (hf.sub hg) hfgB z
      rw [hdiff] at h
      exact h
    _ ≤ (err p.1 + err p.2) * C := by
      have heq : smooth p.1 v - smooth p.2 v =
          (smooth p.1 v - (v : ℂ → ℂ)) - (smooth p.2 v - (v : ℂ → ℂ)) := by abel
      rw [heq]
      exact mul_le_mul_left (eLpNorm_sub_le (by norm_num)) _
    _ < ENNReal.ofReal ε := hp

private def derivativeFromColumns : ℂ × ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).coprod
    (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.imCLM)

private theorem derivative_columns (L : ℂ →L[ℝ] ℂ) :
    derivativeFromColumns (L 1, L Complex.I) = L := by
  ext x
  have hx : x.re • (1 : ℂ) + x.im • Complex.I = x := by
    simp [Complex.real_smul]
  simpa [derivativeFromColumns] using
    (show x.re • L 1 + x.im • L Complex.I = L x by rw [← L.map_smul, ← L.map_smul, ← L.map_add, hx])

/-- The limits of the coordinate partials determine the Fréchet derivative. -/
private theorem limits_of_derivatives {F : radius → List ℂ → ℂ → ℂ}
    {G : List ℂ → ℂ → ℂ}
    (hsmooth : ∀ r es, ContDiff ℝ ∞ (F r es))
    (hpartial : ∀ r e es, planePartial e (F r es) = F r (e :: es))
    (hlim : ∀ es, TendstoUniformly (fun r => F r es) (G es) SmallRadii) :
    (∀ es, ContDiff ℝ ∞ (G es)) ∧ (∀ e es, planePartial e (G es) = G (e :: es)) := by
  let : NeBot SmallRadii := smallRadii_neBot
  let D (es : List ℂ) (z : ℂ) := derivativeFromColumns (G (1 :: es) z, G (Complex.I :: es) z)
  have hF (r : radius) (es : List ℂ) (z : ℂ) :
      fderiv ℝ (F r es) z = derivativeFromColumns (F r (1 :: es) z, F r (Complex.I :: es) z) := by
    rw [← hpartial, ← hpartial]
    exact (derivative_columns _).symm
  have hD (es : List ℂ) :
      TendstoUniformly (fun r => fderiv ℝ (F r es)) (D es) SmallRadii := by
    have heq : (fun r => fderiv ℝ (F r es)) =
        (fun r z => derivativeFromColumns (F r (1 :: es) z, F r (Complex.I :: es) z)) :=
      funext fun r => funext (hF r es)
    rw [heq]
    apply derivativeFromColumns.uniformContinuous.comp_tendstoUniformly
    intro U hU
    exact tendsto_diag.eventually (((hlim (1 :: es)).prodMk (hlim (Complex.I :: es))) U hU)
  have hder (es : List ℂ) (z : ℂ) : HasFDerivAt (G es) (D es z) z :=
    hasFDerivAt_of_tendstoUniformly (hD es)
      (fun r x => ((hsmooth r es).differentiable (by simp) x).hasFDerivAt)
      (fun x => (hlim es).tendsto_at x) z
  have hs (n : ℕ) : ∀ es, ContDiff ℝ n (G es) := by
    induction n with
    | zero =>
      intro es
      exact contDiff_zero.mpr ((hlim es).continuous (.of_forall fun r => (hsmooth r es).continuous))
    | succ n ih =>
      intro es
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hder es z).differentiableAt, by simp, ?_⟩
      have heq : fderiv ℝ (G es) = D es := funext fun z => (hder es z).fderiv
      rw [heq]
      exact derivativeFromColumns.contDiff.comp ((ih (1 :: es)).prodMk (ih (Complex.I :: es)))
  refine ⟨fun es => contDiff_infty.mpr (fun n => hs n es), fun e es => ?_⟩
  funext z
  have hpoint := (ContinuousLinearMap.apply ℝ ℂ e).continuous.tendsto (D es z)
  have ha := hpoint.comp ((hD es).tendsto_at z)
  have hb := (hlim (e :: es)).tendsto_at z
  have hmatch (r : radius) : fderiv ℝ (F r es) z e = F r (e :: es) z :=
    congrFun (hpartial r e es) z
  change fderiv ℝ (G es) z e = _
  rw [(hder es z).fderiv]
  exact tendsto_nhds_unique (ha.congr (fun r => hmatch r)) hb

theorem smooth_representative : SmoothResolventSpec.smooth_representative_type := by
  intro u K hK hs hu
  let : NeBot SmallRadii := smallRadii_neBot
  let : SmallRadii.IsCountablyGenerated :=
    inferInstanceAs (Filter.comap (Subtype.val : radius → ℝ) (𝓝 (0 : ℝ))).IsCountablyGenerated
  let F (r : radius) (es : List ℂ) := iterPartial es (smooth r u)
  have hc (es : List ℂ) : UniformCauchySeqOn (fun r => F r es) SmallRadii univ :=
    cauchy_mollifications hK hs hu es
  have hp (es : List ℂ) (z : ℂ) : ∃ w : ℂ, Tendsto (fun r => F r es z) SmallRadii (𝓝 w) :=
    cauchy_iff_exists_le_nhds.mp ((hc es).cauchy_map (mem_univ z))
  choose G hG using hp
  have hG' (es : List ℂ) : TendstoUniformly (fun r => F r es) (G es) SmallRadii :=
    tendstoUniformlyOn_univ.mp ((hc es).tendstoUniformlyOn_of_tendsto (fun z _ => hG es z))
  have ⟨hGsmooth, hGpartial⟩ :=
    limits_of_derivatives (F := F) (G := G)
      (fun r es => iterPartial_smooth (smooth_global (locIntegrable_l2 u) r) es)
      (fun _ _ _ => rfl) hG'
  have hform (es : List ℂ) : iterPartial es (G []) = G es := by
    induction es with
    | nil => rfl
    | cons e es ih => rw [iterPartial, ih, hGpartial]
  refine ⟨G [], hGsmooth [], ?_, ?_, fun es => ?_⟩
  · have hLp : Tendsto (fun r : radius => eLpNorm (smooth r u - (u : ℂ → ℂ)) 2 planeArea)
        SmallRadii (𝓝 0) := kernelLp (by norm_num) (by norm_num) (Lp.memLp u)
    obtain ⟨seq, hseq, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hLp).exists_seq_tendsto_ae'
    filter_upwards [hae] with z hz
    exact tendsto_nhds_unique ((hG [] z).comp hseq) hz
  · apply closure_minimal _ hK.isClosed
    intro z hz
    by_contra hout
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hout)
    have hzero : ∀ᶠ r : radius in SmallRadii, F r [] z = 0 := by
      filter_upwards [small_radius hδ] with r hr
      apply smooth_vanishes hs
      intro w hw
      have hn : δ ≤ dist w z := le_of_not_gt (fun h => hball (mem_ball.mpr h) hw)
      rw [dist_comm]
      exact hr.trans_le hn
    exact (mem_support.mp hz) (tendsto_nhds_unique (hG [] z) (tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)))
  · rw [hform]
    exact hG' es

theorem smooth_solution : SmoothResolventSpec.smooth_solution_type := by
  intro S hS b β k hb hb' hβ hβ' hk hk'
  obtain ⟨u, hu, huniq, hsupport, _⟩ := YeChenII.Resolvent.solve S hS b β k hb hb' hβ hβ' hk hk'
  obtain ⟨f, hf, hae, hfK, _⟩ :=
    smooth_representative u (tsupport b ∪ tsupport β) (hb'.union hβ') hsupport
      (YeChenII.Resolvent.all_orders S hS b β k hb hb' hβ hβ' hk hk' u hu)
  exact ⟨u, f, hu, huniq, hf, hae, hfK⟩

end YeChenII.SmoothResolvent
