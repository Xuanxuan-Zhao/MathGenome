import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GColumnKernels

namespace ArithmeticShiftLaws.GColumnKernels

open LocalUniformity.Eisenstein
open ComplexShiftLimits.Companion
open SeparationSpec (join)
open SecondPoissonSpec (q qElement multiplier)

noncomputable section

/-- The zero-extended kernel in the first Poisson column coordinates. -/
def firstKernel := ColumnKernelsSpec.firstKernelValue

/-- The zero-extended kernel in the common second Poisson column coordinates. -/
def secondKernel := ColumnKernelsSpec.secondKernelValue

def firstWindow := ColumnKernelsSpec.firstWindowValue

def secondWindow := ColumnKernelsSpec.secondWindowValue

/-- The first double sum in the coordinates `qₓ / ℓ`. -/
def firstColumnSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm)
    (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ) (H L : ℝ)
    (C t d f : NonzeroIdeal) (h : Integer) : ℂ :=
  let point := FirstPoissonGroupedSpec.columnPoint L (C, t)
  let cols := ColumnSupportSpec.windowColumns S point (I.lower / 2) (2 * I.upper)
  let p := FirstPoissonGroupedSpec.columnFactorValue ξ C t d
    (FirstPoissonGroupedSpec.dualImage (f, h))
  let A := FirstPoissonGroupedSpec.rowParameter H L C d h
  ∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols, p x₁.val * star (p x₂.val) *
    firstKernel g W A (join (point x₁.val) (point x₂.val))

/-- The second double sum in the coordinates `qₙ / X`. The column set is
common across rows at fixed `X`, while the kernel uses the row scale `X₀`. -/
def secondColumnSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (ξ : FixedSpec.Character M hm)
    (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X : ℝ)
    (r f' : NonzeroIdeal) (k : Integer) : ℂ :=
  let X₀ := L / (q r * q f')
  let point := fun n => q n / X
  let cols := ColumnSupportSpec.windowColumns S point (I.lower / 16) (4 * I.upper)
  let p := multiplier ξ r f' k
  let A := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
  ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols, p n₁.val * star (p n₂.val) *
    secondKernel f U A (X / X₀) (join (point n₁.val) (point n₂.val))

end

end ArithmeticShiftLaws.GColumnKernels
