import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.KMSExistence

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
universe u

def kmsUnique : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H) (h : Setting H M Ω)
    (φ : M →L[ℂ] ℂ), (∀ a, φ a = phi H M Ω a) →
    ∀ σ, modularGroup H M σ → implementsModular H M Ω σ →
    ∀ α, IsUpperKMS H M h.1 φ α →
      (∀ (t : ℝ) (x y : M), φ (α t x * σ t y) = φ (x * y)) ∧
      (∃ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E),
        E (Set.Iic 0) = 0 ∧
        Delta H M Ω = ((measurableIntegral C Complex.ofReal).graph : Set (H × H)) ∧
        ∀ (t : ℝ) (x : M), (α t x).val Ω =
          C.integral (symbol (Complex.I*t)) (x.val Ω)) ∧
      α = σ

end IndexGeometry.AN10.D03.Spec
