import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.ConvolutionData
import MathGenome.Internal.FourierSobolev.P102.U2.CZLp

/-! Calderón–Zygmund convolution bounds on Euclidean Lebesgue spaces. -/

open scoped NNReal

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean coordinateBasis coordinateBasis_apply)

/-- The weak (1,1) and strong (p,p) convolution extensions, with uniform
bounds and agreement on the full intersections of their domains. -/
theorem full_extension :
    ∃ (C₁ : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0)
      (C : ℕ → Exponent → ℝ≥0 → ℝ≥0 → ℝ≥0),
      ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Euclidean d → ℂ) (A : ℝ≥0),
        KernelHypotheses T K A →
        ∃ (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
          Compatible T S ∧ WeakBound S (C₁ d A ‖T‖₊) ∧
          (∀ p, ‖R p‖ ≤ C d p A ‖T‖₊) ∧ (∀ p, Agrees T p (R p)) ∧
          PairwiseCompatible R ∧ EndpointCompatible S R := by
  obtain ⟨C₁, C, hext⟩ := P102.U2.CZLp.full_extension
  refine ⟨C₁, C, ?_⟩
  intro d hd T K A hK
  obtain ⟨_, S, R, hS, hWeak, _, _, _, _, hStrong, hR, hPairwise, hEndpoint⟩ :=
    hext d hd T K A hK
  exact ⟨S, R, hS, hWeak, hStrong, hR, hPairwise, hEndpoint⟩

/-- A C¹ kernel off zero with the stated gradient decay satisfies the
integrated Hörmander difference bound. -/
theorem smooth_difference :
    ∃ C : ℕ → ℝ≥0, ∀ (d : ℕ), 0 < d → ∀ (K : Euclidean d → ℂ) (B : ℝ≥0),
      ContDiffOn ℝ 1 K ({0}ᶜ : Set (Euclidean d)) →
      (∀ z ≠ 0, Real.sqrt (∑ j : Fin d, ‖fderiv ℝ K z (coordinateBasis d j)‖ ^ 2) ≤
        (B : ℝ) / ‖z‖ ^ (d + 1)) →
      DifferenceBound K (C d * B) := by
  obtain ⟨C, hC⟩ := P102.U2.CZLp.smooth_difference
  refine ⟨C, ?_⟩
  intro d hd K B hK hB
  apply hC d hd K B hK
  simpa only [P102.U2.CZLpData.gradientNorm,
    ExpandedFA.SingularIntegrals.StandardConvolution.kernelGradientNorm,
    ExpandedFA.Fourier.basisVector, coordinateBasis_apply] using hB

end AN06.SingularIntegrals
