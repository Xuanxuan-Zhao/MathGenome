import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open scoped ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- A Muckenhoupt weight admits a reverse Hölder exponent and a finite
constant, both uniform over all axis-parallel cubes. -/
def ApReverseHolder : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, isApValue p w →
    ∃ (r : ℝ) (C : ℝ≥0), 1 < r ∧
      ∀ Q : CubeValue d,
        (weightAverageValue (fun x => w x ^ r) Q) ^ (1 / r) ≤
          (C : ℝ≥0∞) * weightAverageValue w Q

end Specs.AN06.Weighted
