import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.LinearPDE.P201Specs.Common.SpatialInterfaces

noncomputable section
open TopologicalSpace MeasureTheory VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.PDECoordinates.Spec

/-- Scalar coordinates on arbitrary opens. The same equivalence identifies
the test classes before closure and restricts to the zero boundary spaces. -/
def Identification : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)),
  ∃ e : H1 Ω 1 ≃L[ℝ] P201Specs.H ℝ Ω 1,
  ∃ e₀ : H1Zero Ω 1 ≃L[ℝ] P201Specs.H10 ℝ Ω,
    (∀ u, (e₀ u).val = e u.val) ∧
    (∀ u, P201Specs.hUnderlying Ω 1 (e u) =ᵐ[domainMeasure Ω]
      fun x => value Ω 1 Exponent.two u x 0) ∧
    (∀ u j, P201Specs.hFirstDerivative (e u) j =ᵐ[domainMeasure Ω]
      fun x => gradient Ω 1 Exponent.two u x (0,j)) ∧
    (∀ u, ∀ᵐ x ∂domainMeasure Ω, ∀ j, P201Specs.hGradient (e u) x j =
      gradient Ω 1 Exponent.two u x (0,j)) ∧
    (∀ u v, ∀ᵐ x ∂domainMeasure Ω,
      inner ℝ (P201Specs.hGradient (e u) x) (P201Specs.hGradient (e v) x) =
      frobenius (gradient Ω 1 Exponent.two u x) (gradient Ω 1 Exponent.two v x)) ∧
    (∀ u, u ∈ smoothSubmodule Ω 1 Exponent.two ↔
      P201Specs.hToW ℝ Ω 1 (e u) ∈ P102.U4.smoothSobolevSubmodule ℝ Ω 1 2) ∧
    (∀ φ : P201Specs.Test ℝ Ω, ∃ u,
      (fun x => value Ω 1 Exponent.two u x 0) =ᵐ[domainMeasure Ω] φ ∧
      P201Specs.hUnderlying Ω 1 (e u) = P102.U4.testToDomainLp Ω 2 φ) ∧
    (∀ u, u ∈ zeroSubmodule Ω 1 Exponent.two ↔ e u ∈ P201Specs.hZeroSubmodule ℝ Ω)

end FourVolumeAnalysis.AN17.PDECoordinates.Spec
