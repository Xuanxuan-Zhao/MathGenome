import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Specs.AN06.Maximal

/-- The finite-family weak endpoint for the uncentered cube maximal operator.
The constant is chosen before the index type and the functions. -/
def cubeVectorMaximalWeakOneType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (q : ℝ), 1 < q → ∃ C : ℝ≥0,
    ∀ {ι : Type} [Fintype ι] (f : ι → Geometry.Point d → ℂ),
      (∀ j, Measurable (f j)) →
      let F : Geometry.Point d → ℝ := fun x => (∑ j, ‖f j x‖ ^ q) ^ (1 / q)
      Integrable F volume →
      ∀ (t : ℝ), 0 < t →
        volume {x | ENNReal.ofReal t <
          (∑ j, Geometry.cubeMaximalValue (f j) x ^ q) ^ (1 / q)} ≤
          (C : ℝ≥0∞) * eLpNorm F 1 volume / ENNReal.ofReal t

end Specs.AN06.Maximal
