import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic

namespace ComplexShiftLimits.Companion.PrimeStepBoundSpec

open CubeWindowsSpec (blockGowersValue groupGowersValue)
open LocalUniformity (primeBand)

open scoped BigOperators

/-- The prime-step estimate for a zero-based block and distinct nonzero signed slopes.
The bounds on the translated words are required at the addresses used in the sum. -/
def primeStepsStatement : Prop :=
  ∀ {l : ℕ} (d : Fin l → ℤ), 1 ≤ l → Function.Injective d →
    (∀ j, d j ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      ∀ (f : ℤ → ℂ) (v : Fin l → ℤ → ℂ),
        (∀ i ∈ Finset.Ico (0 : ℤ) (P : ℤ), ‖f i‖ ≤ 1) →
        (∀ j (i : ℤ), i ∈ Finset.Ico (0 : ℤ) (P : ℤ) →
          ∀ q ∈ primeBand P, ‖v j (i + d j * (q : ℤ))‖ ≤ 1) →
        (∑ q ∈ primeBand P,
          ‖(∑ i ∈ Finset.Ico (0 : ℤ) (P : ℤ),
            f i * ∏ j, v j (i + d j * (q : ℤ))) / (P : ℂ)‖) /
          ((primeBand P).card : ℝ) ≤ C * blockGowersValue (l + 1) P f

/-- The cyclic prime-weight estimate with a constant depending only on the cube order.
The lower threshold on the scale may depend on the slopes. -/
def uniformPrimeWeightStatement : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧
    ∀ d : Fin l → ℤ, (∀ j, d j ≠ 0) →
      ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
        let s := l + 1
        let D := Finset.univ.sup (fun j => (d j).natAbs)
        let M := 20 * (s + 1).factorial * (1 + D).factorial * P + 1
        ∀ w : ZMod M → ℂ,
          (∀ q, q.val ∉ primeBand P → w q = 0) →
          (∀ q, ‖w q‖ ≤ (P : ℝ) / ((primeBand P).card : ℝ)) →
          groupGowersValue s w ≤ C

end ComplexShiftLimits.Companion.PrimeStepBoundSpec
