import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cubes
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.BiasMomentSpec

open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold NilpotentLieGroup)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open LocalUniformity.CubeSpec (intervalGowers)
open LocalUniformity.CubesSpec (meanMoment)
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

def measurableIntervalGowersStatement : Prop :=
  ∀ (j : ℕ) (H : ℝ) (b : IntegerSequence),
    Measurable (fun x : ℝ => intervalGowers j ⟨x, H⟩ b)

def measurableIntervalMomentStatement : Prop :=
  ∀ (j : ℕ) (H : ℝ) (b : IntegerSequence),
    Measurable (fun x : ℝ => intervalGowers j ⟨x, H⟩ b ^ (2 ^ j : ℕ))

/-- The omitted-corner estimate averaged on real windows for a fixed test.
The same coefficient works for every centre, length and one-bounded input. -/
def nilTestLeMeanGowersStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ (j : ℕ), 2 ≤ j → k ≤ j - 1 →
    ∀ ζ : ℝ, 0 < ζ → ζ < 1 →
      ∃ Q : ℝ, 0 < Q ∧ ∀ (g : ArithmeticSequence) (X H : ℝ),
        OneBounded g → 2 ≤ H → H ≤ X →
        localUniformity F g X H / (X * H) ≤ 2 * ζ + Q * meanLocalGowers j g X H

/-- A positive fixed normalized bias forces both the mean norm and its cube
moment to be bounded below, uniformly even when the input varies. -/
def positiveBiasMomentStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ (g : ArithmeticSequence) (X H : ℝ),
        OneBounded g → 2 ≤ H → H ≤ X →
        η * X * H ≤ localUniformity F g X H →
        δ ≤ meanLocalGowers (k + 1) g X H ∧ δ ≤ meanMoment (k + 1) g X H

/-- The forward implication of the fixed-order local criteria uses only
one-boundedness and is valid for each fixed test of degree at most j - 1. -/
def nilTestVanishesOfMeanGowersStatement.{u, v} : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (g : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m, OneBounded (g m)) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, H m ≤ X m) →
      Tendsto (fun m => meanLocalGowers j (g m) (X m) (H m)) atTop (𝓝 0) →
      ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
        (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
        IsFixedObservable B F → k ≤ j - 1 →
        Tendsto (fun m => localUniformity F (g m) (X m) (H m) / (X m * H m)) atTop (𝓝 0)

end OrdinaryV89.BiasMomentSpec
