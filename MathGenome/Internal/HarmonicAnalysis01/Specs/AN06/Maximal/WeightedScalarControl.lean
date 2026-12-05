import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Maximal

open Specs.AN06.Geometry

/-- The scalar weighted maximal estimate (8.1) for nonnegative locally integrable
weights, with the same uncentered cube maximal operator on the input and the weight. -/
def WeightedScalarControl : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (r : ℝ), 1 < r →
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : Point d → ℂ) (w : Point d → ℝ),
        LocallyIntegrable f volume → LocallyIntegrable w volume →
        (∀ᵐ x ∂(volume : Measure (Point d)), 0 ≤ w x) →
        (∫⁻ x, cubeMaximalValue f x ^ r * ENNReal.ofReal (w x)) ≤
          ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ r * cubeMaximalValue (fun y => (w y : ℂ)) x

end Specs.AN06.Maximal
