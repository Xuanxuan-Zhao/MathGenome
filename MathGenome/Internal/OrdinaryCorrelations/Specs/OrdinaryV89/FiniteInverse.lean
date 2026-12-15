import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilDefs

open LocalUniformity (NilpotentLieGroup FilteredNilmanifold AdaptedIntegralBasis)
open LocalUniformity.AtomSpec (IsFixedObservable nilsequence)
open scoped BigOperators

namespace OrdinaryV89.FiniteInverse

/-- A model and observable chosen independently of the word and its length. -/
structure FixedTest (k : ℕ) where
  group : NilpotentLieGroup.{0, 0}
  space : FilteredNilmanifold group k
  dim : ℕ
  basis : AdaptedIntegralBasis space dim
  observable : space.Quotient → ℂ
  fixed : IsFixedObservable basis observable

/-- Fixed-threshold detection on zero-based words. The integer offset changes
the evaluation index of the polynomial, without changing the fixed tests. -/
def statement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < m₀ ∧
      ∃ (L : ℕ) (tests : Fin L → FixedTest (s - 1)),
        ∀ (m : ℕ), m₀ ≤ m → ∀ f : IntegerSequence,
          (∀ n ∈ (blockInterval m).integers, ‖f n‖ ≤ 1) →
          δ ≤ blockGowers s m f →
          ∀ a : ℤ, ∃ (i : Fin L) (p : (tests i).space.AdaptedPolynomial),
            c * (m : ℝ) ≤
              ‖∑ n ∈ (blockInterval m).integers, f n *
                nilsequence (tests i).observable p (n + a)‖

end OrdinaryV89.FiniteInverse
