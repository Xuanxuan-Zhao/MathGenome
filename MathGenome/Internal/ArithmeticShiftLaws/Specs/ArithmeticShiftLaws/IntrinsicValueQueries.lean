import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Germs

namespace ArithmeticShiftLaws.IntrinsicValueQueriesSpec

/-- Every finite prefix of the constant one function is shared by an eligible
function with a different first germ and for which 2 is exceptional. -/
def finite_prefix_cannot_determine_germ_or_regularityStatement : Prop :=
  (∃ n : ℕ, 0 < n ∧ (CoreSpec.constantOne (R := ℂ)) n ≠ 0) ∧
  CoreSpec.coprimeRank (CoreSpec.constantOne (R := ℂ)) < ⊤ ∧
  2 ∉ GermsSpec.exceptionalPrimes (CoreSpec.constantOne (R := ℂ)) ∧
  ∀ H : ℕ, ∃ F : ℕ → ℂ,
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) ∧
    CoreSpec.coprimeRank F < ⊤ ∧
    (∀ n : ℕ, 0 < n → n ≤ H → F n = CoreSpec.constantOne n) ∧
    GermsSpec.germRow F 1 ≠ GermsSpec.germRow (CoreSpec.constantOne (R := ℂ)) 1 ∧
    2 ∈ GermsSpec.exceptionalPrimes F

/-- The obstruction holds for any finite set of positive query indices. -/
def finite_values_cannot_determine_germ_or_regularityStatement : Prop :=
  ∀ S : Finset ℕ+, ∃ F : ℕ → ℂ,
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) ∧
    CoreSpec.coprimeRank F < ⊤ ∧
    (∀ n ∈ S, F n = CoreSpec.constantOne n) ∧
    GermsSpec.germRow F 1 ≠ GermsSpec.germRow (CoreSpec.constantOne (R := ℂ)) 1 ∧
    2 ∈ GermsSpec.exceptionalPrimes F

end ArithmeticShiftLaws.IntrinsicValueQueriesSpec
