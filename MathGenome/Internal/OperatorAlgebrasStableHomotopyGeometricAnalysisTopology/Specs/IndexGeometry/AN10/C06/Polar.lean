import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Monotone

namespace IndexGeometry.AN10.C06.Spec
open IndexGeometry.AN10.Star.Spec ExpandedFA.SpectralMeasure
open PolarDecomposition.Spec
open scoped ComplexOrder
universe u

/-- The positive spectral cut, using the real-axis order on complex numbers. -/
def IsSupport {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a p : Operator H) : Prop :=
  IsStarProjection p ∧ p.range = a.range.topologicalClosure ∧
    ∃ E : ProjectionValuedMeasure (spectrum ℂ a) H, NormalPVM.Spec.Resolves a E ∧
      p = E {z | 0 < (z : ℂ)}

def polarDecomposition : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), C05.Spec.isVonNeumann H M →
    ∀ x : Operator H, x ∈ M →
    modulusValue x ∈ M ∧ (modulusValue x).IsPositive ∧
    modulusValue x * modulusValue x = star x * x ∧
    ∃ v : Operator H, v ∈ M ∧ x = v * modulusValue x ∧ IsPartialIsometryValue v ∧
      IsSupport (modulusValue x) (star v * v) ∧
      (∀ w : Operator H, w ∈ M → x = w * modulusValue x → IsPartialIsometryValue w →
        IsSupport (modulusValue x) (star w * w) → w = v) ∧
      IsSupport (modulusValue (star x)) (v * star v) ∧
      (v * star v).range = x.range.topologicalClosure ∧
      ∀ p q : Operator H, IsStarProjection p → IsStarProjection q →
        x = q * x * p → star v * v ≤ p ∧ v * star v ≤ q

end IndexGeometry.AN10.C06.Spec
