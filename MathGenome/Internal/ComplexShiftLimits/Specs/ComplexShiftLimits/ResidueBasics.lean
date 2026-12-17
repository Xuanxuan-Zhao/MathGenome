import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueHaar
import Mathlib.Probability.Moments.Variance

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.ResidueBasicsSpec

open ResidueSpec

/-- Finiteness holds on one conull set for every prime and every integral shift. -/
def valuationsFiniteStatement : Prop :=
  ∀ᵐ z ∂residueHaar, ∀ (p : Nat.Primes) (h : ℤ),
    extendedValuation p (translate h z) ≠ ⊤

def extendedValuationTailStatement : Prop :=
  ∀ (p : Nat.Primes) (h : ℤ) (j : ℕ),
    residueHaar {z | (j : WithTop ℤ) ≤ extendedValuation p (translate h z)} =
      ((p.val : ℝ≥0∞) ^ j)⁻¹

def valuationTailStatement : Prop :=
  ∀ (p : Nat.Primes) (h : ℤ) (j : ℕ),
    residueHaar {z | j ≤ valuation p (translate h z)} = ((p.val : ℝ≥0∞) ^ j)⁻¹

def valuationMomentsStatement : Prop :=
  ∀ (p : Nat.Primes) (h : ℤ),
    let V : ProfiniteInt → ℝ := fun z => (valuation p (translate h z) : ℝ)
    MemLp V 2 residueHaar ∧
      (∫ z, V z ∂residueHaar) = valuationMean p ∧
      variance V residueHaar = (p.val : ℝ) / ((p.val : ℝ) - 1)^2

def valuationsIndependentStatement : Prop :=
  ∀ h : ℤ, iIndepFun (fun p z => valuation p (translate h z)) residueHaar

end ComplexShiftLimits.ResidueBasicsSpec
