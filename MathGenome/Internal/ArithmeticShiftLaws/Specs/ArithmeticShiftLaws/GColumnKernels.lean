import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnSupport

namespace ArithmeticShiftLaws.GColumnKernelsSpec

open LocalUniformity.Eisenstein
open ComplexShiftLimits.Companion
open SeparationSpec (join)
open SecondPoissonSpec (q qElement multiplier)

noncomputable section

abbrev firstKernelType := ColumnKernelsSpec.firstKernelType
abbrev secondKernelType := ColumnKernelsSpec.secondKernelType
abbrev windowType := ColumnKernelsSpec.windowType

def firstKernelValue : firstKernelType := ColumnKernelsSpec.firstKernelValue

def secondKernelValue : secondKernelType := ColumnKernelsSpec.secondKernelValue

def firstWindowValue : windowType := ColumnKernelsSpec.firstWindowValue

def secondWindowValue : windowType := ColumnKernelsSpec.secondWindowValue

def firstColumnSumType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    CompactRatios → Set (Ideal Integer) → FixedSpec.Character M hm →
      (ℝ → ℂ) → SchwartzMap ℂ ℂ → ℝ → ℝ →
        NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → Integer → ℂ

/-- The first independent column sum on the enlarged window. The application
uses `W` supported on `[u,v]` and positive column scale. -/
def firstColumnSumValue : firstColumnSumType := fun I S ξ W g H L C t d f h =>
  let point := FirstPoissonGroupedSpec.columnPoint L (C, t)
  let cols := ColumnSupportSpec.windowColumns S point (I.lower / 2) (2 * I.upper)
  let p := FirstPoissonGroupedSpec.columnFactorValue ξ C t d
    (FirstPoissonGroupedSpec.dualImage (f, h))
  let A := FirstPoissonGroupedSpec.rowParameter H L C d h
  ∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols, p x₁.val * star (p x₂.val) *
    firstKernelValue g W A (join (point x₁.val) (point x₂.val))

def secondColumnSumType :=
  ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
    CompactRatios → Set (Ideal Integer) → FixedSpec.Character M hm →
      SchwartzMap ℂ ℂ → (ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ →
        NonzeroIdeal → NonzeroIdeal → Integer → ℂ

/-- The second independent column sum at the common scale `X'` (here `X`).
The application uses `U` supported on `[u/2,2v]` and `1 ≤ X/X₀ < 4`. -/
def secondColumnSumValue : secondColumnSumType := fun I S ξ f U cI totalScale F H L X r f' k =>
  let X₀ := L / (q r * q f')
  let point := fun n => q n / X
  let cols := ColumnSupportSpec.windowColumns S point (I.lower / 16) (4 * I.upper)
  let p := multiplier ξ r f' k
  let A := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
  ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols, p n₁.val * star (p n₂.val) *
    secondKernelValue f U A (X / X₀) (join (point n₁.val) (point n₂.val))

end

end ArithmeticShiftLaws.GColumnKernelsSpec
