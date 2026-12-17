import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set

namespace ArithmeticShiftLaws.BackgroundProjectionSpec

noncomputable section

def backgroundTest {I : Type*} (b : ℝ → ℂ) (k : ℤ) (q : ℕ+)
    (a : InvariantDataSpec.MonomialExponents I) (x : BackgroundSpec.Point I) : ℂ :=
  b x.2.1 * (InvariantDataSpec.residueCharacter k q x.1 : ℂ) *
    (InvariantDataSpec.pathMonomial a x : ℂ)

abbrev backgroundTestType := type_of% @backgroundTest

def denseBackgroundTests : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    let P := (μ : Measure (BackgroundSpec.Point I))
    Dense (Submodule.span ℂ {f : Lp ℂ 2 P | ∃ (b : ℝ → ℂ) (k : ℤ) (q : ℕ+)
      (a : InvariantDataSpec.MonomialExponents I),
      Measurable b ∧ (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) ∧
        (f : BackgroundSpec.Point I → ℂ) =ᵐ[P] backgroundTest b k q a} :
      Set (Lp ℂ 2 P))

def backgroundConditionalExpectation : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    ∀ (b : ℝ → ℂ) (k : ℤ) (q : ℕ+) (a : InvariantDataSpec.MonomialExponents I),
      Measurable b → (∃ C : ℝ, ∀ u, ‖b u‖ ≤ C) →
      let P := (μ : Measure (BackgroundSpec.Point I))
      let f := backgroundTest b k q a
      let keep := (∀ z, InvariantDataSpec.residueCharacter k q z = 1) ∧
        InvariantDataSpec.pathMonomial a ∘ BackgroundSpec.backgroundShift =ᵐ[P]
          InvariantDataSpec.pathMonomial a
      (keep → P[f | InvariantDataSpec.invariantDataField P ⊓ inferInstance] =ᵐ[P] f) ∧
      (¬ keep → P[f | InvariantDataSpec.invariantDataField P ⊓ inferInstance] =ᵐ[P] 0)

def backgroundInvariantField : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
    let P := (μ : Measure (BackgroundSpec.Point I))
    ComplexShiftLimits.EntropySpec.completedField P
      (InvariantDataSpec.invariantField P BackgroundSpec.backgroundShift) =
        InvariantDataSpec.invariantDataField P

end

end ArithmeticShiftLaws.BackgroundProjectionSpec
