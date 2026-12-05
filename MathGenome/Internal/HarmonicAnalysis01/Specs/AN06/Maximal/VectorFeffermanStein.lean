import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Comparison
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Specs.AN06.Maximal

open Specs.AN06.Geometry

/-- The extended-valued pointwise sequence norm, including divergent sums. -/
noncomputable def vectorMagnitude {X ι : Type} (q : ℝ)
    (a : ι → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  (∑' j, a j x ^ q) ^ (1 / q)

/-- Fefferman–Stein's bound for one maximal operator. The input moment condition
is the (L^p) hypothesis. The estimate uses the full extended-valued output. -/
def VectorMaximalEstimateFor (inputMeasurable : ∀ {d : ℕ}, (Point d → ℂ) → Prop)
    (M : Geometry.CubeMaximalType) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (p q : ℝ), 1 < p → 1 < q →
    ∃ C : ℝ≥0, ∀ {ι : Type} [Countable ι] (f : ι → Point d → ℂ),
      (∀ j, inputMeasurable (f j)) →
      let F := vectorMagnitude q (fun j x => ‖f j x‖ₑ)
      let G := vectorMagnitude q (fun j => M (f j))
      (∫⁻ x, F x ^ p) < ∞ →
      Measurable G ∧ (∀ᵐ x ∂volume, G x < ∞) ∧
        (∫⁻ x, G x ^ p) ^ (1 / p) ≤ (C : ℝ≥0∞) * (∫⁻ x, F x ^ p) ^ (1 / p)

/-- Lebesgue-measurable inputs are represented by functions admitting an almost
everywhere equal Borel-measurable representative. -/
abbrev VectorMaximalEstimate (M : Geometry.CubeMaximalType) : Prop :=
  VectorMaximalEstimateFor (fun {_} f => AEMeasurable f volume) M

/-- The uncentered cube theorem and its three Euclidean variants. -/
def VectorFeffermanStein : Prop :=
  VectorMaximalEstimate Geometry.cubeMaximalValue ∧
    VectorMaximalEstimate (fun f => uncenteredBallMaximal f) ∧
    VectorMaximalEstimate (fun f => centeredBallMaximal f) ∧
    VectorMaximalEstimate centeredCubeMaximal

end Specs.AN06.Maximal
