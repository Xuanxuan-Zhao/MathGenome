import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C04_02
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionSupport

open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Fundamental.Spec
open P102.U4 (cutoff SmoothCoefficient testMultiplier distributionMultiplier
  multiplierSupport coefficientTestProduct regular_pairing relativeSupport)
open scoped ContDiff
namespace FourVolumes.EQ01.C04_09

theorem solveOfFundamental {𝕜 : Type} [RCLike 𝕜]
    (h : C04_02.Spec.malgrangeEhrenpreisType 𝕜) : Spec.solvability 𝕜 := by
  intro n P hP c r
  obtain ⟨E, hE⟩ := h P hP
  obtain ⟨χ, _, U, hU, _, hχ⟩ := cutoff n ⊤
    ⟨Metric.closedBall c r, isCompact_closedBall c r⟩ (Set.subset_univ _)
  let a : Test 𝕜 (⊤ : Domain n) :=
    TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜) χ
  have ha (x) (hx : x ∈ Metric.ball c r) : a x = 1 := by
    change (χ x : 𝕜) = 1
    rw [hχ x (hU (Metric.ball_subset_closedBall hx)), RCLike.ofReal_one]
  constructor
  · intro F
    let b : SmoothCoefficient 𝕜 (⊤ : Domain n) := ⟨a, a.contDiff.contDiffOn⟩
    let G := distributionMultiplier b F
    have hc : IsCompact (relativeSupport G) := by
      apply a.hasCompactSupport.of_isClosed_subset (ConvolutionRules.Transport.closed G)
      intro x hx
      exact (multiplierSupport n 𝕜 ⊤ testMultiplier (fun _ _ _ => rfl) b F hx).1.2
    obtain ⟨hex, heq⟩ := C04_01.rightInverse P E hE G hc
    obtain ⟨u, hu, _⟩ := hex
    refine ⟨u, fun φ hφ => ?_⟩
    rw [heq u hu]
    change F (coefficientTestProduct b φ) = F φ
    congr 1
    ext x
    change a x * φ x = φ x
    by_cases hx : x ∈ tsupport φ
    · rw [ha x (hφ hx), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · intro f hf
    let ψ := coefficientTestProduct (Ω := (⊤ : Domain n)) ⟨f, hf.contDiffOn⟩ a
    obtain ⟨hg, _, heq⟩ := C04_01.smoothSolution P E hE ψ
    refine ⟨_, hg, fun φ hφ => ?_⟩
    rw [heq, P201.regularDistribution, P201Specs.regularDistribution,
      regular_pairing n 𝕜 ⊤ ψ (ψ.continuous.locallyIntegrable.locallyIntegrableOn _),
      regular_pairing n 𝕜 ⊤ f (hf.continuous.locallyIntegrable.locallyIntegrableOn _)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    change f x * a x * φ x = f x * φ x
    by_cases hx : x ∈ tsupport φ
    · rw [ha x (hφ hx), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem solveReal : Spec.realType :=
  solveOfFundamental C04_02.malgrangeEhrenpreisReal

theorem solveComplex : Spec.complexType :=
  solveOfFundamental C04_02.malgrangeEhrenpreisComplex

end FourVolumes.EQ01.C04_09
