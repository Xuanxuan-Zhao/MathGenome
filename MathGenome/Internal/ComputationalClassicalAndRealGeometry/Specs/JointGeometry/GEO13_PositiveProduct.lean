import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Finset.NoncommProd

namespace Specs.JointGeometry.GEO13_PositiveProduct

open Function

universe u v

/-- The finite product of pairwise commuting positive contractions on a real
Hilbert space is positive. `IsPositive` includes self-adjointness. -/
def positiveProductType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type v} (s : Finset ι) (T : ι → H →L[ℝ] H)
    (hcomm : (s : Set ι).Pairwise (Commute on T)),
    (∀ i ∈ s, (T i).IsPositive) →
    (∀ i ∈ s, ‖T i‖ ≤ 1) →
    (s.noncommProd T hcomm).IsPositive

end Specs.JointGeometry.GEO13_PositiveProduct
