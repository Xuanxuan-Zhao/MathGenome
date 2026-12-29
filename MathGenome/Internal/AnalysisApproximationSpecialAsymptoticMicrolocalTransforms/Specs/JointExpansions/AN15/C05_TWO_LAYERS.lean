import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_COMPARISON
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

namespace JointExpansions.AN15
open Set
local notation "J" => Icc (0 : ℝ) 1

/-- The reduced equation determines the profile independently of the two
boundary data. The full equation is written after multiplication by -1. -/
def TwoLayersSpec : Prop :=
  ∀ (q f : ℝ → ℝ) (m α β : ℝ), ContDiffOn ℝ 2 q J → ContDiffOn ℝ 2 f J →
    0 < m → (∀ x ∈ J, m ≤ q x) →
    let v := fun x => f x / q x
    (∀ u : ℝ → ℝ, (∀ x ∈ J, q x * u x = f x) ↔ EqOn u v J) ∧
    (∀ ε : ℝ, 0 < ε → ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y J ∧
      EqOn (scalarOp (ε^2) (fun _ => 0) (fun x => -q x) y) (fun x => -f x) J ∧
      y 0 = α ∧ y 1 = β) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : ℝ → ℝ,
      ContDiffOn ℝ 2 y J →
      EqOn (scalarOp (ε^2) (fun _ => 0) (fun x => -q x) y) (fun x => -f x) J →
      y 0 = α → y 1 = β → ∀ x ∈ J,
      |y x - (v x + (α - v 0) * Real.exp (-Real.sqrt (q 0) * x / ε)
        + (β - v 1) * Real.exp (-Real.sqrt (q 1) * (1-x) / ε))| ≤ C * ε

end JointExpansions.AN15
