import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeSieve
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws.D9PrimeStepsSpec

open ACubeDataSpec (blockGowersValue groupGowersValue)
open ComplexShiftLimits.Companion.CubeSieveSpec (primeCubeCountValue)
open LocalUniformity (primeBand)

/-- The average over primes of the absolute normalized correlation on the block. -/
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

/-- The count includes every integer cube with prime vertices in the band,
including cubes with repeated vertices. -/
def primeCubeSavingStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ,
    ∀ P : ℕ, P₀ ≤ P →
      (primeCubeCountValue s P : ℝ) ≤
        C * ((P : ℝ) ^ (s + 1) / Real.log (P : ℝ) ^ (2 ^ s : ℕ))

/-- The norm bound is uniform in the slopes for fixed order. The lower
threshold on the scale can depend on the slopes. -/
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

end ArithmeticShiftLaws.D9PrimeStepsSpec
