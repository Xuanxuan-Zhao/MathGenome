import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PartitionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Slices
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Topology

open MeasureTheory JointAnalysis.AN08
namespace Specs.JointAnalysis.AN08

universe u v

/-- Lebesgue probability on the half-open unit interval, in any domain universe. -/
def badMartingaleType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : Set X), S.Nonempty → Bornology.IsBounded S → IsClosed S →
    Convex ℝ S → ¬ Dentable S →
    let Ω := ULift.{v} (Set.Ico (0 : ℝ) 1)
    let μ := (volume : Measure ℝ).comap (fun t : Ω => t.down.val)
    ∃ (hμ : IsProbabilityMeasure μ) (d : PartitionMartingale μ X),
      ¬ Spec.ConvergesL1Value μ d.u ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ x ∈ S, x ∈ closedConvexHull ℝ (S \ Metric.ball x ε)) ∧
        ∀ n, ε / 2 ≤ ∫ t, ‖d.u (n+1) t - d.u n t‖ ∂μ

end Specs.JointAnalysis.AN08
