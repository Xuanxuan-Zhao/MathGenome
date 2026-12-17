import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GColumnKernels

namespace ArithmeticShiftLaws.GSupportSpec

open LocalUniformity.Eisenstein
open ComplexShiftLimits.Companion
open SeparationSpec (join jointOuter)
open ColumnSupportSpec (box)
open Set
open SecondPoissonSpec (q qElement multiplier kernel)
open GColumnKernelsSpec

noncomputable section

def firstKernelAtColumns : Prop :=
  ∀ (g : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (H L : ℝ)
    (C t d x₁ x₂ : NonzeroIdeal) (h : Integer), 0 < L →
    let z₁ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₁
    let z₂ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₂
    let A := FirstPoissonGroupedSpec.rowParameter H L C d h
    firstKernelValue g W A (join z₁ z₂) =
      W z₁ * star (W z₂) * FirstPoissonGroupedSpec.poissonKernel g A (join z₁ z₂)

def secondKernelAtColumns : Prop :=
  ∀ (g : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X X₀ : ℝ)
    (r n₁ n₂ : NonzeroIdeal) (k : Integer), 0 < X → 0 < X₀ →
    let A := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
    secondKernelValue g U A (X / X₀) (join (q n₁ / X) (q n₂ / X)) =
      kernel g U cI totalScale F H L r k (q n₁ / X₀) (q n₂ / X₀)

def firstSupport : Prop :=
  ∀ (I : CompactRatios) (g : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (A : ℝ),
    Function.support W ⊆ Icc I.lower I.upper →
    tsupport (firstKernelValue g W A) ⊆ box I.lower I.upper ∧
    box I.lower I.upper ⊆ jointOuter (firstWindowValue I) (firstWindowValue I)

def secondSupport : Prop :=
  ∀ (I : CompactRatios) (g : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (A scale : ℝ),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
    1 ≤ scale → scale < 4 →
    tsupport (secondKernelValue g U A scale) ⊆ box (I.lower / 8) (2 * I.upper) ∧
    box (I.lower / 8) (2 * I.upper) ⊆ jointOuter (secondWindowValue I) (secondWindowValue I)

/-- The independent first Poisson column sum equals the enlarged sum. -/
def firstSum : Prop :=
  ∀ (I : CompactRatios) (S : Set (Ideal Integer)) {M : NonzeroIdeal}
    {hm : M.val ≤ principal 3} (ξ : FixedSpec.Character M hm)
    (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ) (H L : ℝ) (C t d f : NonzeroIdeal)
    (h : Integer),
    Function.support W ⊆ Icc I.lower I.upper → 0 < L →
    FirstPoissonGroupedSpec.independentColumnSum S I ξ W g H L C t d f h =
      firstColumnSumValue I S ξ W g H L C t d f h

def secondUpper : Prop :=
  ∀ (I : CompactRatios) (g : SchwartzMap ℂ ℂ) (U : ℝ → ℂ)
    (A X X₀ : ℝ) (n₁ n₂ : NonzeroIdeal),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) → 0 < X → 0 < X₀ →
    secondKernelValue g U A (X / X₀) (join (q n₁ / X) (q n₂ / X)) ≠ 0 →
    q n₁ ≤ 2 * I.upper * X₀ ∧ q n₂ ≤ 2 * I.upper * X₀

/-- The two inner sums of the regrouped second Poisson sum equal
the enlarged column sum at the common scale X. -/
def secondSum : Prop :=
  ∀ (I : CompactRatios) (S : Set (Ideal Integer)) {M : NonzeroIdeal}
    {hm : M.val ≤ principal 3} (ξ : FixedSpec.Character M hm)
    (g : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X : ℝ)
    (r f' : NonzeroIdeal) (k : Integer),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) → 0 < L → 0 < X →
    let X₀ := L / (q r * q f')
    1 ≤ X / X₀ → X / X₀ < 4 →
    let cols := RowsSpec.columnIndices S (2 * I.upper * X₀) (fun _ => True)
    let p := multiplier ξ r f' k
    (∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols, p n₁.val * star (p n₂.val) *
      kernel g U cI totalScale F H L r k (q n₁.val / X₀) (q n₂.val / X₀)) =
      secondColumnSumValue I S ξ g U cI totalScale F H L X r f' k

end

end ArithmeticShiftLaws.GSupportSpec
