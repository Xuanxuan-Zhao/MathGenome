import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.Polar

namespace IndexGeometry.AN10.D03.Spec
open Modular.Spec Star.Spec PositivePowers ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus FourVolumeAnalysis.AN09
universe u

def tomitaInclusion : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)) (Ω : H), Setting H M Ω →
    ∀ (E : ProjectionValuedMeasure ℝ H) (C : BoundedRealization E) (J : H ≃ₗᵢ⋆[ℂ] H),
      let D := measurableIntegral C Complex.ofReal
      E (Set.Iic 0) = 0 → Delta H M Ω = (D.graph : Set (H × H)) →
      SymmetricSpec.selfAdjoint D → (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) →
      Function.Injective D → IsPolar H M Ω J (power C (1/2)).graph →
      (∀ x y, (x,y) ∈ Sadj H M Ω ↔ (x,J y) ∈ (power C (-(1/2))).graph) →
      ∀ b ∈ Set.centralizer (M : Set (Operator H)), ∀ t : ℝ,
        ∃ a : M, ∀ v : H, a.val v =
          J (C.integral (symbol (-(Complex.I*t))) (b (C.integral (symbol (Complex.I*t)) (J v))))

end IndexGeometry.AN10.D03.Spec
