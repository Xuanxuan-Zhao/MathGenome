import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_COMPARISON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LayerResidual

namespace JointExpansions.AN15
open Set InnerLayer
local notation "J" => Icc (0 : ℝ) 1
local notation "D" => fun g : ℝ → ℝ => derivWithin g J

/-- Theorem 5.2, with the polynomial recursion fixed and uniform threshold one. -/
def CompositeLayerSpec : Prop :=
  ∀ (N : ℕ) (a b f : ℝ → ℝ) (A α β : ℝ),
    ContDiffOn ℝ (N+1 : ℕ) a J → ContDiffOn ℝ (N+1 : ℕ) b J →
    ContDiffOn ℝ (N+1 : ℕ) f J → 0 < A →
    (∀ x ∈ J, A ≤ a x) → (∀ x ∈ J, b x ≤ 0) →
    ∃ v : ℕ → ℝ → ℝ,
      (∀ j ≤ N, ContDiffOn ℝ (N+2-j : ℕ) (v j) J) ∧
      v 0 1 = β ∧
      (∀ x ∈ J, a x * (D) (v 0) x + b x * v 0 x = f x) ∧
      (∀ j < N, v (j+1) 1 = 0 ∧ ∀ x ∈ J,
        a x * (D) (v (j+1)) x + b x * v (j+1) x = -(D) ((D) (v j)) x) ∧
      let d := fun j => (if j = 0 then α else 0) - v j 0
      let U := fun j => profile (a 0) (poly a b d j)
      (∀ s, U 0 s = (α - v 0 0) * Real.exp (-a 0 * s)) ∧
      (∀ j < N, U (j+1) 0 = -v (j+1) 0) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let V := fun x => ∑ j ∈ Finset.range (N+1), ε^j * (v j x + U j (x/ε))
        V 0 = α ∧ |V 1 - β| ≤ C * ε^(N+1) ∧
        ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y J ∧ EqOn (scalarOp ε a b y) f J ∧
          y 0 = α ∧ y 1 = β ∧
          (∀ z : ℝ → ℝ, ContDiffOn ℝ 2 z J → EqOn (scalarOp ε a b z) f J →
            z 0 = α → z 1 = β → EqOn z y J) ∧
          ∀ x ∈ J, |y x - V x| ≤ C * ε^(N+1)

end JointExpansions.AN15
