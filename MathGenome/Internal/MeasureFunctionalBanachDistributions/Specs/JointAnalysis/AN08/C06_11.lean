import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

namespace JointAnalysis.AN08.Specs

/-- AN08-C06-11, including lists of length zero and repeated entries. -/
def boundedTraceTest (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (f : Fin n → X →L[𝕜] 𝕜),
    ‖∑ i, f i (x i)‖ ≤ L * sSup ((fun F : X →L[𝕜] X => ‖∑ i, f i (F (x i))‖) ''
      {F | F ∈ finiteRank 𝕜 X X ∧ ‖F‖ ≤ 1})

def hasLambdaBAP_iff_boundedTraceTest : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : ℝ), 1 ≤ L → (HasLambdaBAP 𝕜 X L ↔ boundedTraceTest 𝕜 X L)

def hasMAP_iff_boundedTraceTest : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    HasMetricApproximationProperty 𝕜 X ↔ boundedTraceTest 𝕜 X 1

end JointAnalysis.AN08.Specs
