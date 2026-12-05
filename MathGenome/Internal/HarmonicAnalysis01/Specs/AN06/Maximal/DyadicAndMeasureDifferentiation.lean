import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.DyadicStopping
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.RadonMeasureDifferentiation

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Specs.AN06.Maximal

open Specs.AN06.Geometry

/-- Differentiation of the averages on the standard half-open grid and approximate
continuity at the same almost-everywhere points, for every positive threshold. -/
def standardDyadicFunctionDifferentiationType : Prop :=
  ∀ {d : ℕ} [NeZero d] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : Point d → F), LocallyIntegrable f volume →
    let G := standardDyadicGridValue d
    ∀ᵐ x ∂volume,
      Tendsto (fun q : G.Index => dyadicAverageValue f (G.cube q))
        (𝓟 {q : G.Index | x ∈ dyadicBoxValue (G.cube q)} ⊓
          comap (fun q : G.Index => ((G.cube q).2 : ℝ)) (𝓝[>] (0 : ℝ)))
        (𝓝 (f x)) ∧
      ∀ η : ℝ, 0 < η →
        Tendsto (fun r : ℝ =>
          volume.real ({y | η < ‖f y - f x‖} ∩ ball x r) / volume.real (ball x r))
          (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- AN-06, Proposition 8.4. The measure conclusions include the ratios for both the
original measure and its singular part, on a single conull set for all admissible
Borel families and for the ball and cube specializations. -/
def dyadicAndMeasureDifferentiationType : Prop :=
  StandardDyadicMaximalWeakOne ∧
  standardDyadicFunctionDifferentiationType ∧
  positiveRadonDifferentiationType ∧
  signedRadonDifferentiationType ∧
  complexRadonDifferentiationType

end Specs.AN06.Maximal
