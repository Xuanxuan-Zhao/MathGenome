import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Polar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FormEquation

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
universe u

/-- The witness works in every realization of the polar identities of 9.1. -/
def resolvent : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
    ∀ b ∈ Set.centralizer (M : Set (Operator H)),
      ∃ x : M, (x.val Ω, b Ω - Complex.exp (Complex.I * θ) • x.val Ω) ∈ Delta H M Ω ∧
        ∀ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E) (J : H ≃ₗᵢ⋆[ℂ] H),
          IsPolar H M Ω J (power C (1/2)).graph →
          (∀ u v, (u,v) ∈ Sadj H M Ω ↔ (u,J v) ∈ (power C (-(1/2))).graph) →
          ∃ Y : H →L[ℂ] H, (∀ u, Y u = J (star x.val (J u))) ∧
            FormEquation.Spec.Holds C θ b Y

end IndexGeometry.AN10.D03.Spec
