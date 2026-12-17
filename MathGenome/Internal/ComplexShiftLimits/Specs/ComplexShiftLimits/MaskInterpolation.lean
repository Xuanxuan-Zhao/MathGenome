import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CosetTest
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open scoped BigOperators
open Polynomial

namespace ComplexShiftLimits.MaskInterpolationSpec

/-- Integrality at every integer in a unit residue class modulo the mask. -/
def IsMaskIntegral (L : ℕ+) (R : ℝ[X]) : Prop :=
  ∀ n : ℤ, IsUnit (n : ZMod (L : ℕ)) → ∃ z : ℤ, R.eval (n : ℝ) = (z : ℝ)

/-- The index period for residues modulo (p^{s+1}). -/
def maskPeriod (L : ℕ+) (p s : ℕ) : ℕ :=
  if p ∣ (L : ℕ) then p ^ s * (p - 1) else p ^ (s + 1)

/-- The sum of the counts of complete index periods, with the zero tail omitted. -/
def maskWeight (L : ℕ+) (k p : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (k + 1), k / maskPeriod L p s

noncomputable def pureMaskPhasesStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase),
    (∀ p ∈ B, ¬ p.val ∣ (χ.level : ℕ)) →
    CosetTestSpec.comparisonPhases B k χ χ w w =
      {t | ∃ R : ℝ[X], R.natDegree ≤ k ∧
        IsMaskIntegral (CosetTestSpec.comparisonModulus B k χ χ) R ∧
        t = Circle.exp (2 * Real.pi * ((k.factorial : ℝ) * R.coeff k))}

def maskPolynomialRationalStatement : Prop :=
  ∀ (L : ℕ+) (k : ℕ) (R : ℝ[X]), R.natDegree ≤ k → IsMaskIntegral L R →
    ∃ S : ℚ[X], S.natDegree ≤ k ∧ S.map (Rat.castHom ℝ) = R

def maskInterpolationNodesStatement : Prop :=
  ∀ (L : ℕ+) (k p : ℕ), p.Prime →
    ∃ n : Fin (k + 1) → ℕ, Function.Injective n ∧
      (∀ i, IsUnit (n i : ZMod (L : ℕ))) ∧
      ∀ s i j, n i ≡ n j [MOD p ^ (s + 1)] ↔ i.val ≡ j.val [MOD maskPeriod L p s]

def maskCoefficientDenominatorStatement : Prop :=
  ∀ (L : ℕ+) (k p : ℕ) (S : ℚ[X]), p.Prime → S.natDegree ≤ k →
    IsMaskIntegral L (S.map (Rat.castHom ℝ)) →
    (S.coeff k).den.factorization p ≤ maskWeight L k p

abbrev IsMaskIntegralType := type_of% @IsMaskIntegral
abbrev maskPeriodType := type_of% @maskPeriod
abbrev maskWeightType := type_of% @maskWeight

end ComplexShiftLimits.MaskInterpolationSpec
