import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_RADIAL
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialDifferential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonData
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace A056.Varifold

private def stepL (x d t : ℝ) := smoothTransition ((t-x)/d + 1)
private lemma stepC (x d : ℝ) : ContDiff ℝ 1 (stepL x d) :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun t => (t-x)/d + 1))
private lemma step0 {x d t : ℝ} (hd : 0 < d) (ht : t ≤ x-d) : stepL x d t = 0 :=
  smoothTransition.zero_of_nonpos (by rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ hd]; linarith)
private lemma step1 {x d t : ℝ} (hd : 0 < d) (ht : x ≤ t) : stepL x d t = 1 :=
  smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr ht) hd.le))
private lemma stepD {x d t : ℝ} (hd : 0 < d) (ht : t ∉ Icc (x-d) x) :
    deriv (stepL x d) t = 0 := by
  rcases not_and_or.mp ht with h|h
  · have he : stepL x d =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hy => step0 hd (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]
  · have he : stepL x d =ᶠ[𝓝 t] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hy => step1 hd (le_of_lt hy)
    rw [he.deriv_eq, deriv_const]

-- The derivative averages only values to the left of x and has integral one.
private lemma average {b r x : ℝ} {f : ℝ → ℝ} (hb : b < x) (hr : x ≤ r)
    (hi : IntegrableOn f (Icc b r)) (hc : ContinuousWithinAt f (Iio x) x) :
    Tendsto (fun d => ∫ t in Icc b r, deriv (stepL x d) t * f t) (𝓝[>] 0) (𝓝 (f x)) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min δ (x-b), lt_min hδ (sub_pos.mpr hb), fun d hd hd' => ?_⟩
  change 0 < d at hd
  rw [Real.dist_eq, sub_zero, abs_of_pos hd, lt_min_iff] at hd'
  have hdC := (contDiff_one_iff_deriv.mp (stepC x d)).2
  have hdI := hdC.integrableOn_Icc (μ := volume) (a := b) (b := r)
  have hm : Monotone (stepL x d) := fun t u htu =>
    smoothTransition.monotone (add_le_add_left (div_le_div_of_nonneg_right
      (sub_le_sub_right htu x) hd.le) _)
  have hone : (∫ t in Icc b r, deriv (stepL x d) t) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hb.le.trans hr),
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => (stepC x d).differentiable_one t) (hdC.intervalIntegrable _ _),
      step1 hd hr, step0 hd (by linarith [hd'.2]), sub_zero]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  calc
    _ = ‖∫ t in Icc b r, deriv (stepL x d) t * (f t - f x)‖ := by
      simp only [mul_sub]
      rw [integral_sub (IntegrableOn.continuousOn_mul hdC.continuousOn hi isCompact_Icc)
        (hdI.mul_const _), integral_mul_const, hone, one_mul]
    _ ≤ ∫ t in Icc b r, deriv (stepL x d) t * (ε/2) := by
      apply norm_integral_le_of_norm_le (hdI.mul_const _)
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, Real.norm_of_nonneg hm.deriv_nonneg]
      by_cases ht : t ∈ Icc (x-d) x
      · apply mul_le_mul_of_nonneg_left _ hm.deriv_nonneg
        rcases ht.2.eq_or_lt with he|he
        · rw [he, sub_self, norm_zero]; positivity
        rw [← dist_eq_norm]
        exact (h he (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr he)]; linarith [ht.1,hd'.1])).le
      simp [stepD hd ht]
    _ = _ := by rw [integral_mul_const, hone, one_mul]

private def cut (s r d t : ℝ) := stepL s d t - stepL r d t
private lemma cutC (s r d : ℝ) : ContDiff ℝ 1 (cut s r d) :=
  (stepC s d).sub (stepC r d)

variable {b s r d : ℝ}
private lemma cutS (hs : s < r) (hd : 0 < d) (hb : d < s-b) :
    tsupport (cut s r d) ⊆ Icc b r := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  apply ht
  unfold cut
  rcases not_and_or.mp h with h|h
  · rw [step0 hd (by linarith), step0 hd (by linarith), sub_self]
  rw [step1 hd (by linarith), step1 hd (by linarith), sub_self]

-- Pointwise convergence at both endpoints matters for atoms of the radial pushforward.
private lemma cutLimit {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ρ g : X → ℝ} (hρ : Measurable ρ) (hi : Integrable g μ) (hs : s < r) :
    Tendsto (fun d => ∫ z, cut s r d (ρ z) * g z ∂μ) (𝓝[>] 0)
      (𝓝 (∫ z in ρ ⁻¹' Ico s r, g z ∂μ)) := by
  rw [← integral_indicator (hρ measurableSet_Ico)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖g z‖) _ _ hi.norm
  · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    have he (x : ℝ) : ∀ᶠ d in 𝓝[>] (0 : ℝ), stepL x d (ρ z) = if x ≤ ρ z then 1 else 0 := by
      by_cases hx : x ≤ ρ z
      · filter_upwards [self_mem_nhdsWithin] with d hd
        exact (step1 hd hx).trans (ite_eq_left hx).symm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge hx)))] with d hd h
      exact (step0 hd (show ρ z ≤ x-d by linarith)).trans (ite_eq_right hx).symm
    filter_upwards [he s, he r] with d h₁ h₂
    unfold cut
    rw [h₁,h₂]
    simp only [indicator, mem_preimage, mem_Ico]
    split_ifs <;> grind
  · exact Eventually.of_forall fun d =>
      (((cutC s r d).continuous.measurable.comp hρ).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  · refine Eventually.of_forall fun d => Eventually.of_forall fun z => ?_
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold cut stepL
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [smoothTransition.le_one ((ρ z - r)/d+1), smoothTransition.nonneg ((ρ z - s)/d+1)]
    exact sub_le_self _ (smoothTransition.nonneg _ ) |>.trans (smoothTransition.le_one _)

variable {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) {R : ℝ}
  (lam : LocalVectorMeasure U (E N)) (W : RCOpen U)

private lemma momentBound {t : ℝ} (_ht : 0 < t) :
    ‖radialMoment lam W a t‖ ≤ t * ((lam.val W).variation {x : U | ‖x.val-a‖ < t}).toReal := by
  let S := {x : U | ‖x.val-a‖ < t}
  have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have : IsFiniteMeasure (lam.val W).variation := lam.property.1 W
  unfold radialMoment
  refine VectorMeasure.norm_integral_le_integral_norm.trans ?_
  refine (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) (norm_innerSL_le ℝ)).trans ?_
  have hi : Integrable (S.indicator fun _ => t) (lam.val W).variation :=
    (integrable_const _).indicator hs
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    change ‖S.indicator (fun y => y.val-a) x‖ ≤ S.indicator (fun _ => t) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact le_of_lt hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]
  exact le_rfl

private lemma momentInt (hb : 0 < b) (hr : b < r) :
    IntegrableOn (radialMoment lam W a) (Icc b r) := by
  have : IsFiniteMeasure (lam.val W).variation := lam.property.1 W
  have hm : StronglyMeasurable (radialMoment lam W a) := by
    unfold radialMoment
    apply StronglyMeasurable.integral_vectorMeasure_prod_right
    let S := {p : ℝ × U | ‖p.2.val-a‖ < p.1}
    have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_fst
    convert ((show Measurable (fun p : ℝ × U => p.2.val-a) by fun_prop).indicator hs).stronglyMeasurable using 1
    ext1 p
    simp [Function.uncurry, S, indicator]
  apply Integrable.of_bound hm.aestronglyMeasurable (r * ((lam.val W).variation univ).toReal)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' := hb.trans_le ht.1
  exact (momentBound a lam W ht').trans (mul_le_mul ht.2
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))
    ENNReal.toReal_nonneg (hb.trans hr).le)


private lemma localize {X : Type} [MeasurableSpace X] {μ : Measure X}
    {S T : Set X} {f g : X → ℝ} (hst : S ⊆ T)
    (hz : ∀ x ∉ S, f x = 0) (he : ∀ x, f x = g x) :
    (∫ x in T, f x ∂μ) = ∫ x in S, g x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (mt (@hst x) hx)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => (he x).symm.trans (hz x hx)),
    funext he]

private lemma defectInt (h : V.admissibleRadius a R) (hb : 0 < b) (hr : r < R)
    (e : ℝ → ℝ) (he : Continuous e) :
    IntegrableOn (fun z : GrassmannBundle U m =>
      e ‖z.1.val-a‖ / ‖z.1.val-a‖^m * radialDefect a z)
      {z | ‖z.1.val-a‖ ∈ Icc b r} V.val := by
  let ρ := fun z : GrassmannBundle U m => ‖z.1.val-a‖
  have hf : V.val (ρ ⁻¹' Icc b r) < ∞ := by
    have hj := V.ballMass_finite a h
    rw [ballMass_eq] at hj
    exact lt_of_le_of_lt (measure_mono fun z hz => lt_of_le_of_lt hz.2 hr) (lt_top_iff_ne_top.mpr hj)
  have : IsFiniteMeasure (V.val.restrict (ρ ⁻¹' Icc b r)) := ⟨by simpa using hf⟩
  have hc : ContinuousOn (fun t => e t / t^m) (Icc b r) :=
    he.continuousOn.div (continuousOn_id.pow m) (fun t ht => (pow_pos (hb.trans_le ht.1) _).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi : Integrable (fun z => e (ρ z) / ρ z ^ m) (V.val.restrict (ρ ⁻¹' Icc b r)) := by
    apply Integrable.of_bound ((he.measurable.comp (show Measurable ρ by unfold ρ; fun_prop)).div (by unfold ρ; fun_prop)).aestronglyMeasurable C
    filter_upwards [ae_restrict_mem ((show Measurable ρ by unfold ρ; fun_prop) measurableSet_Icc)] with z hz
    exact hC _ hz
  exact hi.mul_bdd (defect_measurable a).aestronglyMeasurable (Eventually.of_forall (defect_bound a))

private lemma diffExpand {f e : ℝ → ℝ} (hi : IntegrableOn f (Icc b r))
    (he : ContDiff ℝ 1 e) (s d : ℝ) :
    -(∫ t in Icc b r, deriv (fun t => cut s r d t * e t) t * f t) =
    (∫ t in Icc b r, deriv (stepL r d) t * (e t * f t)) -
    (∫ t in Icc b r, deriv (stepL s d) t * (e t * f t)) -
    ∫ t in Icc b r, cut s r d t * (deriv e t * f t) := by
  have H (g : ℝ → ℝ) (hg : Continuous g) := IntegrableOn.continuousOn_mul hg.continuousOn hi isCompact_Icc
  have I (x : ℝ) := IntegrableOn.continuousOn_mul
    (contDiff_one_iff_deriv.mp (stepC x d)).2.continuousOn (H _ he.continuous) isCompact_Icc
  have J := IntegrableOn.continuousOn_mul (cutC s r d).continuous.continuousOn
    (H _ (contDiff_one_iff_deriv.mp he).2) isCompact_Icc
  rw [← integral_sub (I r) (I s), ← integral_sub ((I r).sub' (I s)) J, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [deriv_fun_mul ((cutC s r d).differentiable_one t) (he.differentiable_one t)]
  unfold cut
  rw [deriv_fun_sub ((stepC s d).differentiable_one t) ((stepC r d).differentiable_one t)]
  ring

-- Test the distributional identity with cut times e, then pass to the left limits.
private lemma weighted (h : V.admissibleRadius a R) (hl : V.HasNegativeFirstVariation lam)
    (hw : {x : U | ‖x.val-a‖ < R} ⊆ W.val) (hs : 0 < s) (hsr : s < r) (hr : r < R)
    (e : ℝ → ℝ) (he : ContDiff ℝ 1 e) :
    e r * (V.massRatio a r).toReal - e s * (V.massRatio a s).toReal =
    (∫ z in {z : GrassmannBundle U m | ‖z.1.val-a‖ ∈ Ico s r},
      e ‖z.1.val-a‖ / ‖z.1.val-a‖^m * radialDefect a z ∂V.val) +
    ∫ t in Ico s r, e t / t^(m+1) * radialMoment lam W a t +
      deriv e t * (V.massRatio a t).toReal := by
  let b := s/2
  have hb : 0 < b := half_pos hs
  have hbs : b < s := half_lt_self hs
  have hbr := hbs.trans hsr
  have hk : Icc b r ⊆ Ioo 0 R := fun t ht => ⟨hb.trans_le ht.1, ht.2.trans_lt hr⟩
  have hj : Ico s r ⊆ Icc b r := fun t ht => ⟨hbs.le.trans ht.1, ht.2.le⟩
  let f := fun t => (V.massRatio a t).toReal
  let ρ := fun z : GrassmannBundle U m => ‖z.1.val-a‖
  obtain ⟨bv,cl⟩ := radial_regularity V a R h
  have fi : IntegrableOn f (Icc b r) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hbr.le).mp
    apply (bv b r (hk (left_mem_Icc.mpr hbr.le)) (hk (right_mem_Icc.mpr hbr.le))).intervalIntegrable
    rw [uIcc_of_le hbr.le]
    exact subset_inter hk Subset.rfl
  have ei := IntegrableOn.continuousOn_mul he.continuous.continuousOn fi isCompact_Icc
  have di := IntegrableOn.continuousOn_mul (contDiff_one_iff_deriv.mp he).2.continuousOn fi isCompact_Icc
  have mi := IntegrableOn.continuousOn_mul
    (he.continuous.continuousOn.div (continuousOn_id.pow (m+1))
      (fun t (ht : t ∈ Icc b r) => (pow_pos (hb.trans_le ht.1) _).ne'))
    (momentInt a lam W hb hbr) isCompact_Icc
  have L := (average hbr le_rfl ei (he.continuous.continuousWithinAt.mul
    (cl r ⟨hb.trans hbr,hr⟩))).sub (average hbs hsr.le ei
      (he.continuous.continuousWithinAt.mul (cl s ⟨hs,hsr.trans hr⟩)))
  have D := cutLimit measurable_id di hsr
  have M := cutLimit measurable_id mi hsr
  have Q := cutLimit (show Measurable ρ by unfold ρ; fun_prop) (defectInt V a h hb hr e he.continuous) hsr
  simp only [id_eq, preimage_id, Measure.restrict_restrict_of_subset hj] at D M
  erw [Measure.restrict_restrict_of_subset (preimage_mono (f := ρ) hj)] at Q
  erw [integral_add (mi.mono_set hj) (di.mono_set hj), ← add_assoc, ← sub_eq_iff_eq_add]
  apply tendsto_nhds_unique (L.sub D)
  refine (Q.add M).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr hbs))] with d hd hd'
  have hc := cutS hsr hd hd'
  let ψ := fun t => cut s r d t * e t
  have hp : tsupport ψ ⊆ Icc b r := tsupport_mul_subset_left.trans hc
  have H := radial_differential V a R h lam hl W hw ψ ((cutC s r d).mul he)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hp)) (hp.trans hk)
  try dsimp only [id_eq, Pi.div_apply, Pi.pow_apply]
  rw [← diffExpand fi he s d]
  symm
  refine Eq.trans (congrArg Neg.neg (localize (μ := volume) (f := fun t => deriv ψ t * f t)
    hk (fun t ht => by rw [image_eq_zero_of_notMem_tsupport (show t ∉ tsupport (deriv ψ) from fun ht₁ => ht (hp (tsupport_deriv_subset ht₁))), zero_mul])
    (fun _ => rfl))).symm ?_
  refine H.trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [← setIntegral_univ]
    apply localize (subset_univ _)
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport (mt (@hp (ρ z)) hz), zero_div, zero_mul]
    intro z
    unfold ψ ρ
    ring
  · apply localize hk
    · intro t ht
      rw [image_eq_zero_of_notMem_tsupport (mt (@hp t) ht), zero_div, zero_mul]
    intro t
    unfold ψ
    ring


theorem radial_identity : RadialSpec.identity := by
  intro N m U V a R h lam hl W hw s r hs hsr hr
  have H := weighted V a lam W h hl hw hs hsr hr (fun _ => 1) contDiff_const
  simp only [one_mul, deriv_const, zero_mul, add_zero] at H
  refine H.trans (congrArg₂ (· + ·) ?_ ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    unfold radialDefect
    dsimp only
    rw [pow_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  ring

private lemma ballOpen (h : V.admissibleRadius a R) :
    ∃ W : RCOpen U, {x : U | ‖x.val-a‖ < R} ⊆ W.val := by
  have hc : IsCompact ((Subtype.val : U → E N) ⁻¹' Metric.closedBall a R) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact isCompact_closedBall _ _
    rw [Subtype.range_val]; exact h.2.2.2
  refine ⟨⟨_, isOpen_lt (show Continuous (fun x : U => ‖x.val-a‖) by fun_prop)
    (continuous_const (y := R)), hc.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (Metric.isClosed_closedBall.preimage continuous_subtype_val))⟩, Subset.rfl⟩
  intro x hx
  change dist x.val a ≤ R
  rw [dist_eq_norm]
  exact le_of_lt hx


theorem radial_exponential : RadialSpec.exponential := by
  intro N m U V a R h lam hl A hA s hs r hr hsr
  rcases hsr.eq_or_lt with he|hsr
  · exact he ▸ le_rfl
  obtain ⟨W,hw⟩ := ballOpen V a h
  apply sub_nonneg.mp
  rw [weighted V a lam W h hl hw hs.1 hsr hr.2 (fun t => exp (A*t)) (by fun_prop)]
  apply add_nonneg
  · apply integral_nonneg
    intro z
    unfold radialDefect
    positivity
  apply setIntegral_nonneg measurableSet_Ico
  intro t ht
  have ht0 := hs.1.trans_le ht.1
  have htR := ht.2.trans hr.2
  have hB := momentBound a lam W ht0
  have hsub : {x : U | ‖x.val-a‖ < t} ⊆ W.val :=
    fun x hx => hw (lt_trans hx htR)
  rw [← LocalVectorMeasure.variation_restrict, Measure.restrict_apply
    (measurableSet_lt (by fun_prop) measurable_const), inter_eq_left.mpr hsub] at hB
  have hL := hB.trans (mul_le_mul_of_nonneg_left (hA t ⟨ht0,htR⟩) ht0.le)
  have hpos : 0 ≤ radialMoment lam W a t + t * (A * (V.ballMass a t).toReal) :=
    by rw [Real.norm_eq_abs] at hL; linarith [neg_le_abs (radialMoment lam W a t)]
  have hd : deriv (fun u : ℝ => exp (A*u)) t = exp (A*t)*A := by
    simpa using ((hasDerivAt_id' t).const_mul A).exp.deriv
  rw [hd, massRatio, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le]
  convert mul_nonneg (div_nonneg (exp_pos (A*t)).le (pow_pos ht0 (m+1)).le) hpos using 1
  rw [pow_succ]
  field_simp

end A056.Varifold


