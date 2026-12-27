import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Approximable
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.ApproximationPropertyDefinitions

/-! AN08-C06-05. The compact tests make sense even before imposing completeness.
The real supremum of the empty error set is zero. -/
namespace JointAnalysis.AN08.Specs

def approximationPropertyType :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X], Prop

def lambdaBAPType :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X], ℝ → Prop

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def HasApproximationProperty : Prop :=
  ∀ K : Set X, IsCompact K → ∀ η : ℝ, 0 < η →
    ∃ F ∈ finiteRank 𝕜 X X, sSup ((fun x : X => ‖F x - x‖) '' K) < η

def HasLambdaBAP (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ K : Set X, IsCompact K → ∀ η : ℝ, 0 < η →
    ∃ F ∈ finiteRank 𝕜 X X, ‖F‖ ≤ L ∧ sSup ((fun x : X => ‖F x - x‖) '' K) < η

def HasBoundedApproximationProperty : Prop := ∃ L : ℝ, HasLambdaBAP 𝕜 X L

def HasMetricApproximationProperty : Prop := HasLambdaBAP 𝕜 X 1

def boundedApproximationProperty_iff_expandedFA : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    HasBoundedApproximationProperty 𝕜 X ↔ ExpandedFA.Compactness.HasBoundedApproximationProperty 𝕜 X

end JointAnalysis.AN08.Specs
