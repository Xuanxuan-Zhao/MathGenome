import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.MaximalNecessity

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry

/-- Weak type for the uncentered cube maximal operator characterizes (A_p),
including the endpoint (p = 1). -/
def CubeMaximalWeakBoundIff : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 ≤ p → isWeightValue w →
    (weakCubeMaximalBoundValue p w ↔ isApValue p w)

/-- Strong boundedness for the same operator characterizes (A_p) for (p>1). -/
def CubeMaximalStrongBoundIff : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ}, 1 < p → isWeightValue w →
    (strongCubeMaximalBoundValue p w ↔ isApValue p w)

/-- Under the strong-type hypotheses the maximal function represents an (L^p(w)) output. -/
def ApMemLpCubeMaximal : Prop :=
  ∀ {d : ℕ} {p : ℝ} {w : Point d → ℝ} {f : Point d → ℂ},
    1 < p → isApValue p w → MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
    MemLp (cubeMaximalValue f) (ENNReal.ofReal p) (weightMeasureValue w)

end Specs.AN06.Weighted
