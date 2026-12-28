import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

universe u

namespace JointFoundations.FND01.Specs

/-- The bisection construction in the converse direction of FND01-D02-01. -/
def bisectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ S : Set F, S.Nonempty → BddAbove S →
    ∃ a b : ℕ → F,
      (∀ n, ∃ s ∈ S, a n < s) ∧
      (∀ n, b n ∈ upperBounds S) ∧
      Monotone a ∧ Antitone b ∧
      (∀ n, let c := (a n + b n) / 2
            (c ∈ upperBounds S → a (n+1) = a n ∧ b (n+1) = c) ∧
            (c ∉ upperBounds S → a (n+1) = c ∧ b (n+1) = b n)) ∧
      (∀ n, b n - a n = (b 0 - a 0) / 2 ^ n) ∧
      FieldConverges (fun n => b n - a n) 0 ∧
      FieldCauchy a ∧ FieldCauchy b ∧
      ∀ x, FieldConverges a x → FieldConverges b x ∧ IsLUB S x

end JointFoundations.FND01.Specs
