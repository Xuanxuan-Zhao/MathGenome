import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcConcavity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcModulation
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.IidJoining

open MeasureTheory

namespace ShiftLimits.ArcObservationsSpec

open ArcSpec EntropySpec ProcessSpec

/-- Weak continuity of the integrated bit entropy at each fixed word length. -/
abbrev wordEntropyContinuousStatement := ArcContinuitySpec.continuousArcWordEntropy

/-- The one-site entropy is unchanged by any fixed circle rotation. -/
abbrev entropyRotateStatement := ArcContinuitySpec.arcEntropyRotate

abbrev entropyStrictConcavityStatement := ArcConcavitySpec.arcEntropyStrictConcavityStatement

/-- The Jensen gap controls the mean squared Haar (L^2) distance
of the hit-probability functions to the hit function of the barycentre. -/
abbrev entropyBarycentreGapStatement.{u} := ArcConcavitySpec.arcEntropyBarycentreGapStatement.{u}

/-- A stationary process attains the one-site bound exactly when it is iid. -/
def rateOneSiteBoundStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ (μ : ProcessLaw Circle), Stationary μ →
    arcEntropyRate α μ ≤ arcEntropy α (marginal 0 μ) ∧
      (arcEntropyRate α μ = arcEntropy α (marginal 0 μ) ↔ μ = iid (marginal 0 μ))

/-- Removing a jointly stationary zero-entropy phase preserves the rate. -/
abbrev rateModulationStatement := ArcModulationSpec.arcEntropyRateModulationDivStatement

/-- A stationary joining of an iid process and a zero-entropy process
has the product law on the pair of full paths. -/
abbrev iidJoiningIndependentStatement.{u, v} := IidJoiningSpec.iidZeroEntropyJoiningStatement.{u, v}

/-- The one-site equality tests whether division by the proposed phase leaves
an iid process independent of the full phase path. -/
def backgroundTestStatement : Prop :=
  ∀ (α : ℝ), IsArcLength α → ∀ (P : ProcessLaw (Circle × Circle)),
    Stationary P → processEntropy (secondProcessMarginal P) = 0 →
    let Z := symbolCoding (fun z : Circle × Circle => z.1 / z.2)
    let μ := P.map Z
    let ν := marginal 0 μ
    arcEntropyRate α (firstProcessMarginal P) = arcEntropy α ν ↔
      μ = iid ν ∧
        (P : Measure (Path (Circle × Circle))).map (fun x => (Z x, fun i => (x i).2)) =
          (μ : Measure (Path Circle)).prod (secondProcessMarginal P : Measure (Path Circle))

end ShiftLimits.ArcObservationsSpec
