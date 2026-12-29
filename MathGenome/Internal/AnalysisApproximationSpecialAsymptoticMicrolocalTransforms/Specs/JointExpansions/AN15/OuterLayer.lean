import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace JointExpansions.AN15.ODE
open Set

/-- Outer terms of the composite expansion, with derivatives relative to [0,1]. -/
def OuterLayer : Prop :=
  ∀ (N : ℕ) (a b f : ℝ → ℝ) (aStar β : ℝ),
    let I := Icc (0 : ℝ) 1
    let D := fun g : ℝ → ℝ => derivWithin g I
    ContDiffOn ℝ (↑(N + 1 : ℕ)) a I →
    ContDiffOn ℝ (↑(N + 1 : ℕ)) b I →
    ContDiffOn ℝ (↑(N + 1 : ℕ)) f I →
    0 < aStar → (∀ x ∈ I, aStar ≤ a x) → (∀ x ∈ I, b x ≤ 0) →
    ∃ v : ℕ → ℝ → ℝ,
      (∀ j ≤ N, ContDiffOn ℝ (↑(N + 2 - j : ℕ)) (v j) I) ∧
      v 0 1 = β ∧
      (∀ x ∈ I, a x * D (v 0) x + b x * v 0 x = f x) ∧
      (∀ j < N, v (j+1) 1 = 0 ∧ ∀ x ∈ I,
        a x * D (v (j+1)) x + b x * v (j+1) x = -D (D (v j)) x) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        let V := fun x => ∑ j ∈ Finset.range (N+1), ε^j * v j x
        ∀ x ∈ I, ε * D (D V) x + a x * D V x + b x * V x - f x =
          ε^(N+1) * D (D (v N)) x

end JointExpansions.AN15.ODE
