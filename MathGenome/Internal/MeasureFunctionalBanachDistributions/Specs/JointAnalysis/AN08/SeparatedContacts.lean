import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

open scoped RealInnerProductSpace
namespace Specs.JointAnalysis.AN08.John

/-- A definite real seminorm is a norm. The ambient metric is Euclidean. -/
def separatedContacts : Prop :=
  ∀ {n : ℕ} [NeZero n] (p : Seminorm ℝ (Space n)),
    (∀ x, p x = 0 → x = 0) → IsJohnPosition {x | p x ≤ 1} →
    ∃ (m : ℕ) (v : Fin m → Space n), 3 * n ≤ 4 * m ∧
      (∀ i, v i ∈ frontier {x | p x ≤ 1} ∩ frontier (ball n)) ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, p (v i) = 1) ∧
      (∀ i j, i ≠ j → 1 / 2 ≤ dist (v i) (v j)) ∧
      ∀ i x, |⟪v i, x⟫| ≤ p x

end Specs.JointAnalysis.AN08.John
