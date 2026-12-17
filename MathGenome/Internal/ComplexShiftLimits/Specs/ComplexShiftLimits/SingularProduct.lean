import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFactors
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits.SingularProductSpec

open AffineDataSpec AffineFactorsSpec ResidueSpec

noncomputable section

def affineValuationTailStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineForms k) (j : Fin k) (p : Nat.Primes),
    ¬ p.val ∣ (forms.slope j : ℕ) →
    ∀ a : ℕ, residueHaar {z | (a : WithTop ℤ) ≤
      extendedValuation p (profiniteAffineArgument forms j z)} =
      ((p.val : ℝ≥0∞) ^ a)⁻¹

def affineValuationsFiniteStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineForms k),
    ∀ᵐ z ∂residueHaar, ∀ (j : Fin k) (p : Nat.Primes),
      extendedValuation p (profiniteAffineArgument forms j z) ≠ ⊤

def affineSmallPrimeFactorsStatement : Prop :=
  ∀ {k : ℕ} {q₀ : ShiftSpec.Positive} (forms : AffineForms k)
    (row : AffineRow k q₀) (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (Y : ℕ),
    let F (j : Fin k) (z : ProfiniteInt) :=
      (localCharacter (χ j) (profiniteAffineArgument forms j z) : ℂ) *
        profiniteSmallPrimePart Y (affineUntwisted row χ t j) (profiniteAffineArgument forms j z)
    (∀ j, Measurable (F j) ∧ ∀ z, ‖F j z‖ ≤ 1) ∧
    Measurable (fun z => profiniteAffineWeight row z * ∏ j, F j z) ∧
    (∀ z, ‖profiniteAffineWeight row z * ∏ j, F j z‖ ≤ 1) ∧
    ‖affineSmallPrimeMean forms row χ t Y‖ ≤ 1

def affinePrimeMeanEstimateStatement : Prop :=
  ∀ (H : ShiftSpec.Positive → ℂ) (p : Nat.Primes), H 1 = 1 →
    (∀ n, ‖H n‖ ≤ 1) →
    ‖affinePrimeMean H p - 1‖ ≤ 2 / (p.val : ℝ) ∧
    (2 < p.val → affinePrimeMean H p ≠ 0)

def affinePrimeHitsExclusiveStatement : Prop :=
  ∀ {k K Y : ℕ} {q₀ : ShiftSpec.Positive} {C : ℝ} (forms : AffineForms k),
    AffineCutoffAdmissible forms q₀ K C Y →
    ∀ (p : Nat.Primes), Y < p.val →
    ∀ (z : ProfiniteInt) (i j : Fin k), i ≠ j →
      ¬ ((1 : WithTop ℤ) ≤ extendedValuation p (profiniteAffineArgument forms i z) ∧
         (1 : WithTop ℤ) ≤ extendedValuation p (profiniteAffineArgument forms j z))

def affineJointPrimeMeanStatement : Prop :=
  ∀ {k K Y : ℕ} {q₀ : ShiftSpec.Positive} {C : ℝ} (forms : AffineForms k),
    AffineCutoffAdmissible forms q₀ K C Y →
    ∀ (H : Fin k → ShiftSpec.Positive → ℂ), (∀ j, H j 1 = 1) →
    (∀ j n, ‖H j n‖ ≤ 1) → ∀ (p : Nat.Primes), Y < p.val →
    ∀ (θ : Fin k → ℝ),
    (∫ z, ∏ j,
      Complex.exp ((↑(-θ j / ((p.val : ℝ) - 1)) : ℂ) * Complex.I) *
      H j (affinePrimePower p (valuation p (profiniteAffineArgument forms j z)))
      ∂residueHaar) =
    Complex.exp ((↑(- (∑ j, θ j) / ((p.val : ℝ) - 1)) : ℂ) * Complex.I) *
      (1 + ∑ j, (affinePrimeMean (H j) p - 1))

def affineSingularFactorEstimateStatement : Prop :=
  ∀ k : ℕ, ∃ A : ℝ, 0 ≤ A ∧
    ∀ (H : Fin k → ShiftSpec.Positive → ℂ), (∀ j, H j 1 = 1) →
    (∀ j n, ‖H j n‖ ≤ 1) → ∀ (p : Nat.Primes), 3 < p.val →
      ‖affineSingularFactor H p - 1‖ ≤ A / (p.val : ℝ)^2

def affineSingularProductEstimateStatement : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (H : Fin k → ShiftSpec.Positive → ℂ), (∀ j, H j 1 = 1) →
    (∀ j n, ‖H j n‖ ≤ 1) → ∀ Y : ℕ, 3 ≤ Y →
    Multipliable (fun p : {p : Nat.Primes // Y < p.val} => affineSingularFactor H p.val) ∧
    ‖affineSingularProduct H Y‖ ≤ B ∧
    ∀ M : ℕ, Y ≤ M →
      ‖affineSingularProduct H Y -
        ∏ p ∈ (primesThrough M).filter (fun p => Y < p.val), affineSingularFactor H p‖ ≤
        B * ∑' p : {p : Nat.Primes // M < p.val}, ((p.val.val : ℝ)^2)⁻¹

end
end ComplexShiftLimits.SingularProductSpec
