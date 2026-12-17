import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.Subfield.Basic

namespace ArithmeticShiftLaws.Specs

universe u

/-- A countable extension of a countable subfield of ℂ embeds into ℂ over that subfield. -/
def countableFieldEmbedding : Prop :=
  ∀ (K : Subfield ℂ) [Countable K] (E : Type u) [Field E] [Algebra K E] [Countable E],
    Nonempty (E →ₐ[K] ℂ)

end ArithmeticShiftLaws.Specs
