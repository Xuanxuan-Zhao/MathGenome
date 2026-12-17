import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData

open Function MeasureTheory

namespace ArithmeticShiftLaws.HighestDifferenceSpec

/-- A finite path monomial is invariant, or a positive-order multiplicative
difference is invariant and has a law with no atoms. -/
def highestDifferenceStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I)
    (a : InvariantDataSpec.MonomialExponents I),
    BackgroundSpec.IsAllowedBackground μ →
    let S := @BackgroundSpec.backgroundShift I
    let P := (μ : Measure (BackgroundSpec.Point I))
    let M := InvariantDataSpec.pathMonomial a
    (M ∘ S =ᵐ[P] M) ∨
      ∃ d : ℕ, 1 ≤ d ∧
        let V := InvariantDataSpec.iteratedDifference S d M
        (V ∘ S =ᵐ[P] V) ∧ NullSingletonClass (Measure.map V P)

end ArithmeticShiftLaws.HighestDifferenceSpec
