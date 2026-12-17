import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core

namespace ArithmeticShiftLaws.FiniteRankSpec

open CoreSpec

/-- Finite coprime rank characterizes scalar observations of finite-dimensional
commutative algebra-valued multiplicative maps. -/
def finiteCoprimeRankIffInScalarClass : Prop :=
  ∀ F : ℕ → ℂ, coprimeRank F < ⊤ ↔ InScalarClass F

/-- Finite coprime rank characterizes finiteness of the least positive
representing dimension. -/
def finiteCoprimeRankIffFiniteMinimumDimension : Prop :=
  ∀ F : ℕ → ℂ, coprimeRank F < ⊤ ↔ minimumDimension F < ⊤

/-- For a function nonzero on the positive integers, the tail rank is positive
and bounded by the coprime rank and the least representing dimension. -/
def coprimeRankDimensionBounds : Prop :=
  ∀ F : ℕ → ℂ, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) →
    1 ≤ tailRank F ∧ tailRank F ≤ coprimeRank F ∧ coprimeRank F ≤ minimumDimension F

end ArithmeticShiftLaws.FiniteRankSpec
