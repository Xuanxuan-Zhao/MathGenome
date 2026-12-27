import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NetBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.JointAnalysis.AN08

universe u v w

def finiteNetControls : Prop :=
  netBounds.{u,v,w} ∧
  ∀ (k : ℕ) {δ : ℝ}, 0 < δ → δ < 1 →
    ∃ N : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ v ∈ N, ‖v‖ = 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∃ v ∈ N, ‖x - v‖ ≤ δ) ∧
      (N.card : ℝ) ≤ (1 + 2 / δ) ^ k

end Specs.JointAnalysis.AN08
