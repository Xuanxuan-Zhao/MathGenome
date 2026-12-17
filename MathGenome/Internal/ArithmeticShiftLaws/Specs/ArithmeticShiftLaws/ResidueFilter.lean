import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates

open Filter MeasureTheory
open scoped Topology
open Classical

namespace ArithmeticShiftLaws.ResidueFilterSpec

open ResidueSpecs ShiftLawSpec

noncomputable section

/-- The term indexed by the positive divisor `k + 1`. -/
def divisorTerm (H : ℕ → ℂ) (k : ℕ) (z : profiniteIntValue) : ℂ :=
  haveI : NeZero (k + 1) := ⟨Nat.succ_ne_zero k⟩
  if dividesValue (k + 1) z then H (k + 1) else 0

abbrev residueFilterPathType := (ℕ → ℂ) → profiniteIntValue → Path ℂ
abbrev residueFilterLawType := (ℕ → ℂ) → ProcessLaw ℂ

/-- Read the divisor sum from the same Haar residue at all integer shifts. -/
def residueFilterPath (H : ℕ → ℂ) (z : profiniteIntValue) : Path ℂ :=
  fun h => ∑' k : ℕ, divisorTerm H k (translateValue h z)

def haarProbability : ProbabilityMeasure profiniteIntValue := ⟨haarValue, inferInstance⟩

def residueFilterLaw (H : ℕ → ℂ) : ProcessLaw ℂ :=
  haarProbability.map (residueFilterPath H)

def absoluteConvergenceStatement : Prop :=
  ∀ H : ℕ → ℂ, Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    ∀ᵐ z ∂haarValue, ∀ h : ℤ,
      Summable (fun k : ℕ => ‖divisorTerm H k (translateValue h z)‖)

def shiftConvergenceStatement : Prop :=
  ∀ H : ℕ → ℂ, Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    ∀ (default : ℂ) (N : ℕ → ℕ+), Tendsto (fun j => (N j : ℕ)) atTop atTop →
      IsOrdinaryShiftLimitAlong default
        (fun _ => CoreSpec.dirichletConvolution H CoreSpec.constantOne) N (residueFilterLaw H)

def zeroEntropyStatement : Prop :=
  ∀ H : ℕ → ℂ, Summable (fun d : ℕ => ‖H d‖ / (d : ℝ)) →
    Stationary (residueFilterLaw H) ∧
      ShiftLimits.EntropySpec.processEntropy (residueFilterLaw H) = 0

end
end ArithmeticShiftLaws.ResidueFilterSpec
