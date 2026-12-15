import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs
import Mathlib.Order.LiminfLimsup

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.PredictionSpec

noncomputable section

universe u

/-- The three continuous prediction tests of Theorem 1.10. -/
def continuousPredictionStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (E b ↔ P b) ∧ (P b ↔ PiecewisePrediction.{u} b)

/-- The trivial zero target mentioned in the global conventions. -/
def zeroPredictionStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b → E b ∧ P b ∧ PiecewisePrediction.{u} b

def correlation {k : ℕ} (b : ArithmeticSequence) (F : ExternalObservations k)
    (Φ : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℂ :=
  (∑ n ∈ LocalUniformity.initialSegment N, b n * Φ (F.point (n : ℤ))) / (N : ℂ)

def squaredLossDifference {k : ℕ} (b : ArithmeticSequence) (F : ExternalObservations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment N, (‖b n - G (F.point (n : ℤ))‖ ^ 2 -
    ‖b n‖ ^ 2)) / (N : ℝ)

def predictorEnergy {k : ℕ} (F : ExternalObservations k)
    (G : C(Fin k → ↥K, ℂ)) (N : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment N, ‖G (F.point (n : ℤ))‖ ^ 2) / (N : ℝ)

/-- The squared-loss expansion with a remainder tending to zero. -/
def squaredLossExpansionStatement : Prop :=
  ∀ (b : ArithmeticSequence) (k : ℕ) (F : ExternalObservations k),
    (∀ Φ : C(Fin k → ↥K, ℂ), Tendsto (correlation b F Φ) atTop (𝓝 0)) →
    ∀ G : C(Fin k → ↥K, ℂ),
      Tendsto (fun N => squaredLossDifference b F G N - predictorEnergy F G N) atTop (𝓝 0)

/-- For each fixed observation family, the squared-loss test is equivalent
to vanishing correlation with every continuous observable. -/
def squaredLossCriterionStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → ∀ (k : ℕ) (F : ExternalObservations k),
    (∀ Φ : C(Fin k → ↥K, ℂ), Tendsto (correlation b F Φ) atTop (𝓝 0)) ↔
    (∀ G : C(Fin k → ↥K, ℂ), 0 ≤ liminf (squaredLossDifference b F G) atTop)

end

end OrdinaryV89.PredictionSpec
