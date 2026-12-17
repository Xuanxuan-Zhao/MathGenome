import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountableFieldEmbedding
import Mathlib.Algebra.MvPolynomial.Eval

namespace ArithmeticShiftLaws.Specs

universe u v

/-- Finite solvability over ℂ of a countable system of polynomial equations in countably
many variables over a countable subfield of ℂ implies simultaneous solvability over ℂ. -/
def complexCompactness : Prop :=
  ∀ (K : Subfield ℂ) [Countable K] (σ : Type u) [Countable σ]
    (ι : Type v) [Countable ι] (p : ι → MvPolynomial σ K),
    (∀ s : Finset ι, ∃ x : σ → ℂ, ∀ i ∈ s, MvPolynomial.aeval x (p i) = 0) →
    ∃ x : σ → ℂ, ∀ i, MvPolynomial.aeval x (p i) = 0

end ArithmeticShiftLaws.Specs
