import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace Specs.FourVolumeAnalysis.AN17

/-- AN17-C04-02. The open set witnesses that G is C¹ near K. -/
def regularValuesEqualDimensions : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    ∀ {K U : Set (EuclideanSpace ℝ (Fin n))}
      {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      IsCompact K → IsOpen U → K ⊆ U → ContDiffOn ℝ 1 G U →
      volume (G '' {x ∈ K | (fderiv ℝ G x).det = 0}) = 0

end Specs.FourVolumeAnalysis.AN17
