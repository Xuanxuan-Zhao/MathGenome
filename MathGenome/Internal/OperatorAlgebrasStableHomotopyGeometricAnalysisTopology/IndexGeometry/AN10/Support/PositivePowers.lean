import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositivePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.UnboundedSpectral
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.RealNonnegativeSpectralCalculus
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.SpectralProductAndSumDomains

noncomputable section
open Filter Topology ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus MeasureTheory
open ExpandedFA.Semigroups.Stone FourVolumeAnalysis.AN09
open UnboundedNormalSpectralTheorem SpectralRepresentation
namespace IndexGeometry.AN10.PositivePowers
universe u v
variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {E : ProjectionValuedMeasure ℝ H} (C : BoundedRealization E)

theorem log_measurable : Measurable logSymbol :=
  Complex.measurable_ofReal.comp Real.measurable_log

theorem symbol_measurable (z : ℂ) : Measurable (symbol z) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul log_measurable)

theorem star_symbol (z : ℂ) : star (symbol z) = symbol (star z) := by
  funext r
  simp [symbol, logSymbol, ← Complex.exp_conj]

theorem nonpositive_null (hp : ∀ x : (measurableIntegral C Complex.ofReal).domain,
    0 ≤ (inner ℂ (x : H) (measurableIntegral C Complex.ofReal x)).re)
    (hi : Function.Injective (measurableIntegral C Complex.ofReal)) :
    E (Set.Iic 0) = 0 := by
  have hn := RealNonnegativeSpectralCalculus.SupportWork.negative_halfline_null C hp
  ext x
  have hz : E {0} x = 0 := by
    have g := localized_graph C Complex.measurable_ofReal (measurableSet_singleton (0 : ℝ))
      (M := 0) (by simp) x
    have hzero : ({0} : Set ℝ).indicator Complex.ofReal = 0 := by
      funext r; by_cases h : r = 0 <;> simp [h]
    rw [hzero, show C.integral 0 = 0 by simpa using C.smul 0 _ (BorelNormSpectrum.bounded_const 1)] at g
    obtain ⟨hx,he⟩ := (mem_graph_iff _ _).mp g
    exact congrArg Subtype.val (hi (he.trans (map_zero (measurableIntegral C Complex.ofReal).toFun).symm))
  have hm : C.measure x (Set.Iic 0) = 0 := by
    rw [← Set.Iio_union_right]
    apply measure_union_null
    · simp [C.measure_apply x _ measurableSet_Iio, hn]
    · simp [C.measure_apply x _ (measurableSet_singleton (0 : ℝ)), hz]
  rw [C.measure_apply x _ measurableSet_Iic, ENNReal.ofReal_eq_zero] at hm
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (E (Set.Iic 0) x)])

theorem bands_tendsto (h : E (Set.Iic 0) = 0) (x : H) :
    Tendsto (fun n => E (band n) x) atTop (𝓝 x) := by
  let a := fun n => (band n).indicator (fun _ => (1 : ℂ))
  have ha (n) : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (a n) :=
    BorelNormSpectrum.bounded_indicator _ measurableSet_Icc (BorelNormSpectrum.bounded_const 1)
  have hb : ∃ M : ℝ, ∀ n r, ‖a n r‖ ≤ M :=
    ⟨1, fun n r => by simp [a, Set.indicator]; split <;> simp⟩
  have hl : NormalSpectral.Spec.AlmostEverywhere E
      (fun r => Tendsto (fun n => a n r) atTop (𝓝 1)) := by
    refine ⟨Set.Iic 0, measurableSet_Iic, h, ?_⟩
    intro r hr
    have hr' : 0 < r := lt_of_not_ge hr
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r⁻¹)] with n hn hi
    exact (Set.indicator_of_mem (show r ∈ band n from
      ⟨by simpa using (inv_anti₀ (inv_pos.mpr hr') hi), hn⟩) (fun _ => (1 : ℂ))).symm
  have t := NormalSpectral.strong_convergence E _ a (BorelNormSpectrum.bounded_const 1) ha hb hl x
  simp only [a, BorelNormSpectrum.integral_indicator_one E _ (show MeasurableSet (band _) from
    measurableSet_Icc), E.spectralIntegral_one, one_apply_eq_self] at t
  exact t

theorem approximate (h : E (Set.Iic 0) = 0) {f : ℝ → ℂ} (hf : Measurable f)
    (hc : ContinuousOn f (Set.Ioi 0)) : Approximation E (measurableIntegral C f) := by
  constructor
  · intro n hn
    have hs : band n ⊆ Set.Ioi 0 := fun r hr => lt_of_lt_of_le (by positivity) hr.1
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hs)
    exact ⟨_, localized_graph C hf measurableSet_Icc hM⟩
  · intro x
    exact ⟨fun n => projection_commutes C hf (band n) measurableSet_Icc x,
      (bands_tendsto h _).prodMk_nhds (bands_tendsto h _)⟩

theorem power_one (h : E (Set.Iic 0) = 0) :
    power C 1 = measurableIntegral C Complex.ofReal := by
  apply C.measurableIntegral_congr_ae _ _ (symbol_measurable 1) Complex.measurable_ofReal
  intro x
  have ht : ∀ᵐ r ∂C.measure x, 0 < r := by
    rw [ae_iff]
    change C.measure x {r | ¬ 0 < r} = 0
    simp only [not_lt]
    exact (C.measure_apply x (Set.Iic 0) measurableSet_Iic).trans (by simp [h])
  filter_upwards [ht] with r hr
  simp [symbol, logSymbol, ← Complex.ofReal_exp, Real.exp_log hr]

theorem logarithm_selfAdjoint : SymmetricSpec.selfAdjoint (logarithm C) :=
  ⟨measurableIntegral_dense C log_measurable,
    (measurableIntegral_selfAdjoint C log_measurable (fun _ => rfl)).symm⟩

theorem imaginary_group :
    ∃ U : UnitaryGroup H, DerivativeGraph U (logarithm C) ∧
      ∀ t : ℝ, power C (Complex.I * t) =
        (U.operators t).toLinearEquiv.toLinearMap.toPMap ⊤ := by
  let L := C.map Real.log Real.measurable_log
  refine ⟨spectralGroup L, spectral_derivative H _ _ (logarithm_selfAdjoint C)
    ⟨_, L, rfl, fun _ => rfl⟩, ?_⟩
  intro t
  have hb : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable (symbol (Complex.I * t)) :=
    ⟨symbol_measurable _, 1, fun r => (norm_exponentialSymbol t (Real.log r)).le⟩
  rw [power, RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C _ hb]
  rfl

theorem calculus : Spec.calculus.{u} := by
  intro H _ _ _ D hD hp hi
  obtain ⟨_,_,E,C,hC,hpvm,hcalc,_⟩ := UnboundedSpectral.spectral D hD
  subst D
  have h := nonpositive_null C hp hi
  have hc : ContinuousOn logSymbol (Set.Ioi 0) := by
    intro r hr
    exact (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log (ne_of_gt hr))).continuousWithinAt
  refine ⟨E,C,rfl,h,hpvm,hcalc,logarithm_selfAdjoint C,power_one C h,?_,?_,
    imaginary_group C,bands_tendsto h,approximate C h log_measurable hc,?_⟩
  · intro z
    refine ⟨symbol_measurable z, ?_⟩
    rw [power, measurableIntegral_adjoint C (symbol_measurable z), star_symbol]
    rfl
  · intro z w
    have he : symbol z * symbol w = symbol (z+w) := by
      funext r
      simp [symbol, add_mul, Complex.exp_add]
    have hr := SpectralProductAndSumDomains.product_rule C _ _
      (symbol_measurable z) (symbol_measurable w)
    rw [he] at hr
    exact hr
  · intro z
    exact approximate C h (symbol_measurable z)
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hc))

section Anti
variable (J : H ≃ₗᵢ⋆[ℂ] K)

omit [CompleteSpace H] [CompleteSpace K] in
private theorem anti_inner (x y : H) :
    inner ℂ (J x) (J y) = star (inner ℂ x y) := by
  have hi : J (Complex.I • y) = -(Complex.I • J y) := by
    rw [J.map_smulₛₗ, Complex.conj_I, neg_smul]
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four x y]
  simp only [RCLike.I_to_complex]
  have hm : J (x - Complex.I • y) = J x + Complex.I • J y := by rw [map_sub, hi, sub_neg_eq_add]
  have hp : J (x + Complex.I • y) = J x - Complex.I • J y := by rw [map_add, hi, sub_eq_add_neg]
  rw [← hm, ← hp, ← map_add J, ← map_sub J]
  simp only [J.norm_map]
  simp
  ring

private def antiTransport (E : ProjectionValuedMeasure ℝ H) :
    ProjectionValuedMeasure ℝ K where
  toFun B := (J.toContinuousLinearEquiv.arrowCongrSL J.toContinuousLinearEquiv) (E B)
  univ := by
    rw [E.univ]
    ext x
    exact J.apply_symm_apply x
  selfAdjoint B hB := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    obtain ⟨x,rfl⟩ := J.surjective x
    obtain ⟨y,rfl⟩ := J.surjective y
    change inner ℂ (J (E B (J.symm (J x)))) (J y) =
      inner ℂ (J x) (J (E B (J.symm (J y))))
    rw [J.symm_apply_apply, J.symm_apply_apply, anti_inner, anti_inner]
    exact congrArg star ((E.selfAdjoint B hB).isSymmetric x y)
  inter B D hb hd := by
    ext x
    symm
    change J (E (B ∩ D) (J.symm x)) = J (E B (J.symm (J (E D (J.symm x)))))
    rw [J.symm_apply_apply, ← E.inter B D hb hd]
    rfl
  iUnion B hb hd x := (E.iUnion B hb hd (J.symm x)).map
    J.toContinuousLinearEquiv.toContinuousLinearMap J.continuous

variable (F : ProjectionValuedMeasure ℝ K)
    (h : ∀ B, MeasurableSet B → ∀ x, J (E B x) = F B (J x))
include h

theorem anti_bounded (f : ℝ → ℂ)
    (hf : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable f) (x : H) :
    J (E.spectralIntegral f x) = F.spectralIntegral (star f) (J x) := by
  obtain ⟨⟨a,ha⟩,hl⟩ := (boundedIntegral E).2 f hf
  have hs : TendstoUniformly (fun n => (star (a n) : SimpleFunc ℝ ℂ)) (star f) atTop :=
    Complex.isometry_conj.uniformContinuous.comp_tendstoUniformly ha
  have ce : Continuous (fun T : H →L[ℂ] H => J (T x)) := by fun_prop
  have cf : Continuous (fun T : K →L[ℂ] K => T (J x)) := by fun_prop
  have l := (ce.tendsto _).comp (hl a ha)
  have r := (cf.tendsto _).comp (F.spectralIntegral_tendsto (star f) hf.star _ hs)
  refine tendsto_nhds_unique (l.congr ?_) r
  intro n
  change J ((∑ c ∈ (a n).range, c • E (a n ⁻¹' {c})) x) =
    F.simpleIntegral ((a n).map star) (J x)
  rw [F.simpleIntegral_map_of_zero _ star (star_zero ℂ)]
  simp only [sum_apply, smul_apply, map_sum, map_smulₛₗ, starRingEnd_apply]
  exact Finset.sum_congr rfl fun c _ => congrArg (star c • ·)
    (h _ ((a n).measurableSet_fiber c) x)

theorem anti_graph (f : ℝ → ℂ) (hf : Measurable f) (x y : H) :
    (x,y) ∈ (pvmIntegral E f).graph ↔ (J x,J y) ∈ (pvmIntegral F (star f)).graph := by
  change (x,y) ∈ (limitOperator (fun n => E.spectralIntegral (truncation f n))).graph ↔
    (J x,J y) ∈ (limitOperator (fun n => F.spectralIntegral (truncation (star f) n))).graph
  rw [mem_limitOperator_graph_iff, mem_limitOperator_graph_iff]
  simp_rw [truncation_star, ← anti_bounded J F h _ (boundedMeasurable_truncation hf _) x]
  exact J.toHomeomorph.isInducing.tendsto_nhds_iff
end Anti

theorem covariance : Spec.covariance.{u,v} := by
  intro H K _ _ _ _ _ _ E F J h
  let G := antiTransport J E
  have hg (B : Set ℝ) (_ : MeasurableSet B) (x : H) : J (E B x) = G B (J x) := by
    change _ = J (E B (J.symm (J x)))
    rw [J.symm_apply_apply]
  have he : ∀ x y, (x,y) ∈ (pvmIntegral G Complex.ofReal).graph ↔
      (x,y) ∈ (pvmIntegral F Complex.ofReal).graph := by
    intro x y
    obtain ⟨x,rfl⟩ := J.surjective x
    obtain ⟨y,rfl⟩ := J.surjective y
    have ht := anti_graph J G hg _ Complex.measurable_ofReal x y
    rw [show star Complex.ofReal = Complex.ofReal by funext r; simp] at ht
    exact ht.symm.trans (h x y)
  have hu := (UnboundedSpectral.covariance G F (LinearIsometryEquiv.refl ℂ K) he).1
  have hp (B : Set ℝ) (hb : MeasurableSet B) (x : H) : J (E B x) = F B (J x) :=
    (hg B hb x).trans (hu B hb (J x))
  exact ⟨hp, anti_graph J F hp⟩

end IndexGeometry.AN10.PositivePowers
