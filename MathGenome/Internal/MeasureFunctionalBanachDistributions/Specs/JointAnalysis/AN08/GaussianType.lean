import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TYPE_DEF

open MeasureTheory ProbabilityTheory
open Specs.JointAnalysis.AN08.Rademacher
namespace JointAnalysis.AN08.Specs
universe u

def gaussianTypeBounds : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Nontrivial X] {T C : ℝ}, hasType X 2 T → hasCotype X 2 C →
    1 ≤ T ∧ 1 ≤ C ∧ ∀ {n : ℕ} (x : Fin n → X),
      let G := ∫ g : EuclideanSpace ℝ (Fin n), ‖∑ i, g i • x i‖ ^ 2 ∂stdGaussian _
      (Real.sqrt (2 / Real.pi) / C) ^ 2 * (∑ i, ‖x i‖ ^ 2) ≤ G ∧
      G ≤ T ^ 2 * (∑ i, ‖x i‖ ^ 2)

end JointAnalysis.AN08.Specs
