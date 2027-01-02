import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Modular

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec
universe u

def commutantResolvent : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
    ∀ b ∈ Set.centralizer (M : Set (Operator H)),
      ∃ x : M, (x.val Ω, b Ω - Complex.exp (Complex.I * θ) • x.val Ω) ∈ Delta H M Ω

end IndexGeometry.AN10.D03.Spec
