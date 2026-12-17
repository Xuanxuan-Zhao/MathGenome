import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnKernels
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoissonRegroup

namespace ComplexShiftLimits.Companion.ColumnSupportSpec

open LocalUniformity.Eisenstein
open SeparationSpec (Joint join)
open Set
open scoped BigOperators

noncomputable section

def box (l u : ℝ) : Set (Joint ℝ ℝ) :=
  WithLp.ofLp ⁻¹' (Icc l u ×ˢ Icc l u)

def windowColumns (S : Set (Ideal Integer)) (point : NonzeroIdeal → ℝ) (l u : ℝ) :
    Set NonzeroIdeal :=
  {n | RowsSpec.GoodSquarefree S n ∧ point n ∈ Icc l u}

def firstSupportStatement : Prop :=
  ∀ (I : CompactRatios) (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (A : ℝ),
    Function.support W ⊆ Icc I.lower I.upper →
    tsupport (ColumnKernelsSpec.firstKernelValue f W A) ⊆ box I.lower I.upper ∧
    box I.lower I.upper ⊆
      SeparationSpec.jointOuter (ColumnKernelsSpec.firstWindowValue I)
        (ColumnKernelsSpec.firstWindowValue I)

def secondSupportStatement : Prop :=
  ∀ (I : CompactRatios) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (A scale : ℝ),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
    1 ≤ scale → scale < 4 →
    tsupport (ColumnKernelsSpec.secondKernelValue f U A scale) ⊆
      box (I.lower / 8) (2 * I.upper) ∧
    box (I.lower / 8) (2 * I.upper) ⊆
      SeparationSpec.jointOuter (ColumnKernelsSpec.secondWindowValue I)
        (ColumnKernelsSpec.secondWindowValue I)

def firstSumStatement : Prop :=
  ∀ (I : CompactRatios) (S : Set (Ideal Integer)) {M : NonzeroIdeal}
    {hm : M.val ≤ principal 3} (ξ : FixedSpec.Character M hm)
    (W : ℝ → ℂ) (g : SchwartzMap ℂ ℂ) (H L : ℝ) (C t d f : NonzeroIdeal)
    (h : Integer),
    Function.support W ⊆ Icc I.lower I.upper → 0 < L →
    let point := FirstPoissonGroupedSpec.columnPoint L (C,t)
    let cols := windowColumns S point (I.lower / 2) (2 * I.upper)
    let p := FirstPoissonGroupedSpec.columnFactorValue ξ C t d
      (FirstPoissonGroupedSpec.dualImage (f,h))
    let A := FirstPoissonGroupedSpec.rowParameter H L C d h
    FirstPoissonGroupedSpec.independentColumnSum S I ξ W g H L C t d f h =
      ∑ᶠ x₁ : cols, ∑ᶠ x₂ : cols, p x₁.val * star (p x₂.val) *
        ColumnKernelsSpec.firstKernelValue g W A (join (point x₁.val) (point x₂.val))

open SecondPoissonSpec (q qElement multiplier kernel)

def secondUpperStatement : Prop :=
  ∀ (I : CompactRatios) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ)
    (A X X₀ : ℝ) (n₁ n₂ : NonzeroIdeal),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) → 0 < X → 0 < X₀ →
    ColumnKernelsSpec.secondKernelValue f U A (X / X₀) (join (q n₁ / X) (q n₂ / X)) ≠ 0 →
    q n₁ ≤ 2 * I.upper * X₀ ∧ q n₂ ≤ 2 * I.upper * X₀

/-- The two inner sums of the regrouped second Poisson sum at a row with data
r, f', k. The enlarged column set uses only the dyadic column scale X. -/
def secondSumStatement : Prop :=
  ∀ (I : CompactRatios) (S : Set (Ideal Integer)) {M : NonzeroIdeal}
    {hm : M.val ≤ principal 3} (ξ : FixedSpec.Character M hm)
    (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X : ℝ)
    (r f' : NonzeroIdeal) (k : Integer),
    Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) → 0 < L → 0 < X →
    let X₀ := L / (q r * q f')
    1 ≤ X / X₀ → X / X₀ < 4 →
    let old := RowsSpec.columnIndices S (2 * I.upper * X₀) (fun _ => True)
    let point := fun n => q n / X
    let cols := windowColumns S point (I.lower / 16) (4 * I.upper)
    let p := multiplier ξ r f' k
    let A := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
    (∑ᶠ n₁ : old, ∑ᶠ n₂ : old, p n₁.val * star (p n₂.val) *
      kernel f U cI totalScale F H L r k (q n₁.val / X₀) (q n₂.val / X₀)) =
      ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols, p n₁.val * star (p n₂.val) *
        ColumnKernelsSpec.secondKernelValue f U A (X / X₀) (join (point n₁.val) (point n₂.val))

def finiteCharactersStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)) (M : NonzeroIdeal)
    (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    Finite (FixedSpec.Character M hm)

def fixedCharacterFamilyStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      FixedSpec.AdmissibleModulus moduli S M ∧ Finite (FixedSpec.Character M hm)

end
end ComplexShiftLimits.Companion.ColumnSupportSpec
