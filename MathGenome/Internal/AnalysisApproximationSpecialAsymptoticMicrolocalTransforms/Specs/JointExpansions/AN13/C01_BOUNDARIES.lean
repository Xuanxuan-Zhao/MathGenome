import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Operator.Basic

namespace Specs.JointExpansions.AN13
open ZeroAtInfty

/-- Coordinate n represents the paper's j = n + 1. -/
def boundaries : Prop :=
  (∃ (L : C₀(ℕ, ℝ) →L[ℝ] ℝ) (f : C₀(ℕ, ℝ)),
    (∀ x, HasSum (fun n : ℕ => (1 : ℝ) / 2 / 2 ^ n * x n) (L x)) ∧
    ‖L‖ = 1 ∧ (∀ x, ‖x‖ ≤ 1 → L x < 1) ∧
    (∀ n, f n = if n = 0 then 2 else 0) ∧ L f = 1 ∧
    IsCoatom L.ker ∧ IsClosed (L.ker : Set C₀(ℕ, ℝ)) ∧ f ∉ L.ker ∧
    Metric.infDist f (L.ker : Set C₀(ℕ, ℝ)) = 1 ∧
    ¬ ∃ v, IsBest f (L.ker : Set C₀(ℕ, ℝ)) v) ∧
  (let S : Set (ℝ × ℝ) := {p | p.2 = 0}
   Metric.infDist (0, 1) S = 1 ∧
   (∀ p, IsBest (0, 1) S p ↔ p.2 = 0 ∧ |p.1| ≤ 1) ∧
   ∃ p q, p ≠ q ∧ IsBest (0, 1) S p ∧ IsBest (0, 1) S q)

end Specs.JointExpansions.AN13
