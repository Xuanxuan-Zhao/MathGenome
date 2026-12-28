import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.IteratedOperators
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory
open FourVolumeAnalysis.AN02.IteratedOperators

namespace FourVolumeAnalysis.AN02

/-- Iterated derivative with the outermost operator acting on the newest direction. -/
def operatorDerivative {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : P → Y) :
    (j : ℕ) → P → Operators P Y j :=
  Nat.rec (motive := fun j => P → Operators P Y j) f (fun _ g => fderiv ℝ g)

end FourVolumeAnalysis.AN02

open FourVolumeAnalysis.AN02
namespace Specs.FourVolumeAnalysis.AN02

def repeatedDominatedDifferentiation : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set P) (m : ℕ) (f : P → S → Y),
    IsOpen U →
    (∀ᵐ s ∂μ, ContDiffOn ℝ m (fun p => f p s) U) →
    (∀ j ≤ m, ∀ p ∈ U, AEStronglyMeasurable
      (fun s => operatorDerivative (fun q => f q s) j p) μ) →
    (∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∧
      ∀ j ≤ m, ∃ M : S → ℝ, Integrable M μ ∧
        ∀ᵐ s ∂μ, 0 ≤ M s ∧ ∀ p ∈ Metric.ball x r,
          ‖operatorDerivative (fun q => f q s) j p‖ ≤ M s) →
    ContDiffOn ℝ m (fun p => ∫ s, f p s ∂μ) U ∧
    ∀ j ≤ m, ∀ p ∈ U,
      Integrable (fun s => operatorDerivative (fun q => f q s) j p) μ ∧
      operatorDerivative (fun q => ∫ s, f q s ∂μ) j p =
        ∫ s, operatorDerivative (fun q => f q s) j p ∂μ

end Specs.FourVolumeAnalysis.AN02
