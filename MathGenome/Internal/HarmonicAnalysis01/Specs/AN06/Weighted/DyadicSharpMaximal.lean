import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic

open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

def DyadicSharpMaximalType :=
  ∀ {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
    DyadicGridData d → (Point d → E) → Point d → ℝ≥0∞

/-- The supremum of the mean oscillations over grid cubes containing the point. -/
noncomputable def dyadicSharpMaximalValue : DyadicSharpMaximalType :=
  fun G g x => ⨆ q : G.Index, ⨆ (_ : x ∈ dyadicBoxValue (G.cube q)),
    dyadicAbsAverageValue (fun y => g y - dyadicAverageValue g (G.cube q)) (G.cube q)

end Specs.AN06.Weighted
