import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ComplexShiftLimits.FixedMarginalSpec

noncomputable section

/-- The characteristic function of a centred geometric valuation. -/
def primeFactor (w : ShiftSpec.Phase) (m : ℕ) (p : Nat.Primes) : ℂ :=
  let a : ℂ := Complex.I * (m : ℂ) * (ResidueSpec.principalAngle w p : ℂ)
  let P : ℂ := (p.val : ℂ)
  Complex.exp (-a / (P - 1)) * (1 - 1 / P) / (1 - Complex.exp a / P)

abbrev primeFactorType := type_of% @primeFactor

def primeFactorBound : Prop :=
  ∀ (w : ShiftSpec.Phase) (m : ℕ) (p : Nat.Primes),
    primeFactor w m p ≠ 0 ∧
    ‖primeFactor w m p - 1‖ ≤
      (m : ℝ)^2 * (ResidueSpec.principalAngle w p)^2 *
        variance (fun z => (ResidueSpec.valuation p z : ℝ)) ResidueSpec.residueHaar / 2

def fixedMarginalMoment : Prop :=
  ∀ (r : ShiftSpec.Positive) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (t : ℝ) (η : Circle),
    PhaseModelSpec.IsAdmissiblePhaseModel (.fixed r χ w t η) →
    let m := orderOf χ.character
    let μ := PhaseModelSpec.phaseModelLaw (.fixed r χ w t η)
    let M := ∫ x : ShiftSpec.Path Circle, (x 0 : ℂ) ^ ((r : ℕ) * m) ∂(μ : Measure _)
    0 < m ∧ Multipliable (primeFactor w m) ∧
      M = ((η : ℂ) ^ m / (1 + Complex.I * (m : ℂ) * (t : ℂ))) *
        (∏' p, primeFactor w m p) ∧ M ≠ 0

end
end ComplexShiftLimits.FixedMarginalSpec
