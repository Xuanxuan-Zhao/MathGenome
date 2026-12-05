import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HilbertOperator
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.HilbertTransform
import MathGenome.Internal.FourierSobolev.P102.U3.RieszL2Multiplier

/-!
# The normalized Hilbert transform

The line multiplier and the principal-value pairing are transported with the
same coordinate isometry. In particular the associated Euclidean operator
satisfies the smooth-input hypothesis of the homogeneous convolution theorem.
-/

open MeasureTheory Filter Set Metric TopologicalSpace
open scoped Topology ContDiff Distributions

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)
open ExpandedFA.SingularIntegrals.StandardConvolution (Tests reflectedTest testL2)
open ExpandedFA.SingularIntegrals.HilbertTransform
open _root_.Specs.ExpandedFA.SingularIntegrals.HilbertTransform
  (HasStandardRealization fromEuclidean toEuclidean kernelFunction truncated)
open _root_.Specs.AN06.SingularIntegrals.HilbertOperator
  (lineCoordinatesType LineTest LineTestAction hilbertHomogeneousKernelType hilbertMultiplierType
    hilbertBoundedLinearType hilbertEuclideanActionType hilbertRealRestrictionType
    hilbertSmoothPrincipalValueType)

noncomputable section

/-- The coordinate map (x \mapsto (x)) with its native Euclidean norm. -/
abbrev hilbertLineIsometry : ℝ ≃ₗᵢ[ℝ] Euclidean 1 := lineIsometry

/-- The normalized kernel (1/(\pi t)), with value zero at the origin. -/
def hilbertKernel (t : ℝ) : ℂ := ((Real.pi * t : ℝ) : ℂ)⁻¹

def hilbertEuclideanKernel (z : Euclidean 1) : ℂ :=
  hilbertKernel (hilbertLineIsometry.symm z)

/-- The Hilbert transform defined by the native line Fourier transform on L². -/
abbrev hilbert : ComplexL2 → ComplexL2 := complexHilbert

theorem hilbert_line_coordinates : lineCoordinatesType :=
  ⟨fun x j => OrthonormalBasis.singleton_repr x j,
    hilbertLineIsometry.measurePreserving, hilbertLineIsometry.symm.measurePreserving⟩

private lemma hilbertEuclideanKernel_neg (z : Euclidean 1) :
    hilbertEuclideanKernel (-z) = -hilbertEuclideanKernel z := by
  simp [hilbertEuclideanKernel, hilbertKernel]

theorem hilbert_homogeneous_kernel : hilbertHomogeneousKernelType := by
  change HomogeneousKernel hilbertEuclideanKernel
  refine ⟨kernelFunction_contDiff ℂ, ?_, ?_⟩
  · intro r _ z _
    simp only [hilbertEuclideanKernel, hilbertKernel, map_smul, smul_eq_mul, pow_one,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv_rev]
    ring
  · open P102.U3.Riesz in
    have h := (sphereNeg_measurePreserving 1).integral_comp
      (sphereNeg 1).measurableEmbedding
      (fun z : sphere (0 : Euclidean 1) 1 => hilbertEuclideanKernel z)
    change (∫ z : sphere (0 : Euclidean 1) 1, hilbertEuclideanKernel (-z.val)
        ∂(volume : Measure (Euclidean 1)).toSphere) = _ at h
    simp only [hilbertEuclideanKernel_neg, integral_neg] at h
    linear_combination (-1 / 2 : ℂ) * h

private lemma multiplier_eq_sign (ξ : ℝ) :
    multiplier ξ = -Complex.I * (Real.sign ξ : ℂ) := by
  rcases lt_trichotomy ξ 0 with h | rfl | h
  · simp [multiplier, h.ne, h.not_gt, Real.sign_of_neg h]
  · simp [multiplier]
  · simp [multiplier, h.ne', h, Real.sign_of_pos h]

theorem hilbert_multiplier : hilbertMultiplierType := by
  refine ⟨multiplier_eq_sign, fun f => ?_⟩
  have h := multiplier_formula f
  change (Lp.fourierTransformₗᵢ ℝ ℂ (hilbert f) : ℝ → ℂ) =ᵐ[volume]
    fun ξ => multiplier ξ * Lp.fourierTransformₗᵢ ℝ ℂ f ξ at h
  simpa only [multiplier_eq_sign, Specs.AN06.SingularIntegrals.HilbertOperator.hilbert] using h

theorem hilbert_bounded_linear : hilbertBoundedLinearType :=
  ⟨operator, fun _ => rfl, isometry⟩

private def liftLineTest {𝕜 : Type} [RCLike 𝕜] (φ : LineTest 𝕜) : Tests 𝕜 1 where
  toFun z := φ (hilbertLineIsometry.symm z)
  contDiff' := φ.contDiff.comp hilbertLineIsometry.symm.toContinuousLinearEquiv.contDiff
  hasCompactSupport' := φ.hasCompactSupport.comp_isClosedEmbedding
    hilbertLineIsometry.symm.toHomeomorph.isClosedEmbedding
  tsupport_subset' := subset_univ _

private lemma fromEuclidean_liftLineTest {𝕜 : Type} [RCLike 𝕜] (φ : LineTest 𝕜) :
    fromEuclidean 2 (testL2 (liftLineTest φ)) =
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ := by
  apply Lp.ext
  filter_upwards [fromEuclidean_coe 2 (testL2 (liftLineTest φ)),
    hilbertLineIsometry.measurePreserving.quasiMeasurePreserving.ae
      (show (testL2 (liftLineTest φ) : Euclidean 1 → 𝕜) =ᵐ[volume] liftLineTest φ
        from MemLp.coeFn_toLp _),
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport).coeFn_toLp]
    with x hfrom hlift hφ
  rw [hfrom, hlift, hφ]
  change φ (hilbertLineIsometry.symm (hilbertLineIsometry x)) = φ x
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The distribution cutoff applied to a reflected test is the line cutoff
after the isometric change of coordinates. -/
private lemma lineTestAction_of_realization {𝕜 : Type} [RCLike 𝕜]
    {A : LineLp 𝕜 2 → LineLp 𝕜 2}
    (hA : HasStandardRealization 𝕜 A) : LineTestAction 𝕜 A := by
  obtain ⟨T, _, hlimit, htransport⟩ := hA
  intro φ
  let ψ := liftLineTest φ
  let image (x : ℝ) := T.distribution (reflectedTest ψ (hilbertLineIsometry x))
  have hlim (x : ℝ) : Tendsto (fun ε => truncated ε φ x) (𝓝[>] 0) (𝓝 (image x)) := by
    convert hlimit (reflectedTest ψ (hilbertLineIsometry x)) using 1
    ext ε
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    change _ * φ (x - t) =
      _ * φ (hilbertLineIsometry.symm (hilbertLineIsometry x - hilbertLineIsometry t))
    rw [map_sub hilbertLineIsometry.symm, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have hrep : A ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ) =
      fromEuclidean 2 (T.operator (testL2 ψ)) := by
    rw [← fromEuclidean_liftLineTest φ, ← htransport, coordinate_transport.2.2]
  refine ⟨?_, fun x => ?_, ?_⟩
  · intro x ε hε
    have hφ : MemLp (φ : ℝ → 𝕜) 2 volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hi := (cutKernel_memLp 𝕜 hε).integrable_mul
      (hφ.comp_measurePreserving (volume.measurePreserving_sub_left x))
    apply hi.integrableOn.congr_fun _ (isOpen_lt continuous_const continuous_abs).measurableSet
    intro t ht
    change ε < |t| at ht
    simp only [Pi.mul_apply, Function.comp_apply, cutKernel, ite_eq_left ht]
  · exact tendsto_nhds_limUnder ⟨_, hlim x⟩
  · rw [hrep]
    filter_upwards [fromEuclidean_coe 2 (T.operator (testL2 ψ)),
      hilbertLineIsometry.measurePreserving.quasiMeasurePreserving.ae (T.kernel_action ψ)]
      with x hfrom hx
    exact hfrom.trans (hx.trans (hlim x).limUnder_eq.symm)

theorem hilbert_smooth_principal_value : hilbertSmoothPrincipalValueType :=
  lineTestAction_of_realization complex_standard_realization

private lemma radialTruncation_eq_line (φ : Tests ℂ 1) (x : Euclidean 1) (ε : ℝ) :
    radialTruncation (convolutionKernel hilbertEuclideanKernel) φ ε x =
      ∫ t : ℝ in {t : ℝ | ε < |t|}, ((Real.pi * t : ℝ) : ℂ)⁻¹ *
        reflectedTest φ x (hilbertLineIsometry t) ∂volume := by
  let e := hilbertLineIsometry.toHomeomorph.trans (Homeomorph.subLeft x)
  have hm : MeasurePreserving e (volume : Measure ℝ) (volume : Measure (Euclidean 1)) :=
    (volume.measurePreserving_sub_left x).comp hilbertLineIsometry.measurePreserving
  have h := e.measurableEmbedding.setIntegral_map (μ := (volume : Measure ℝ))
    (fun y : Euclidean 1 => hilbertEuclideanKernel (x - y) * φ y) {y | ε < ‖x - y‖}
  have hcut : e ⁻¹' {y : Euclidean 1 | ε < ‖x - y‖} = {t : ℝ | ε < |t|} := by
    ext t
    change (ε < ‖x - (x - hilbertLineIsometry t)‖) ↔ ε < |t|
    rw [sub_sub_cancel, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rw [hm.map_eq, hcut] at h
  change (∫ y in {y : Euclidean 1 | ε < ‖x - y‖},
      hilbertEuclideanKernel (x - y) * φ y) = _
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  change hilbertEuclideanKernel (x - (x - hilbertLineIsometry t)) * φ (x - hilbertLineIsometry t) =
    ((Real.pi * t : ℝ) : ℂ)⁻¹ * φ (x - hilbertLineIsometry t)
  rw [sub_sub_cancel]
  simp [hilbertEuclideanKernel, hilbertKernel]

theorem hilbert_euclidean_action : hilbertEuclideanActionType := by
  obtain ⟨T, _, hlimit, htransport⟩ := complex_standard_realization
  refine ⟨T.operator, htransport, fun φ => ?_⟩
  filter_upwards [T.kernel_action φ] with x hx
  refine hx.trans ?_
  symm
  apply Tendsto.limUnder_eq
  exact (hlimit (reflectedTest φ x)).congr (fun ε => (radialTruncation_eq_line φ x ε).symm)

theorem hilbert_real_restriction : hilbertRealRestrictionType :=
  ⟨realOperator, real_restriction, lineTestAction_of_realization real_standard_realization⟩

end

end AN06.SingularIntegrals
