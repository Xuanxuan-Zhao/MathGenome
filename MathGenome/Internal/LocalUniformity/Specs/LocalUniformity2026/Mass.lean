import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.MulChar.Duality

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.MassSpec

open TerminalDataSpec

noncomputable section

/-- The fixed choices that enter the two-band argument in §10.
The weight, interval and dilation parameters play no role here. -/
def IsBandParameters (t : TerminalParameters) : Prop :=
  2 ≤ t.bGraph ∧ 2 ≤ t.C ∧ 2 ≤ t.C₁ ∧
    t.bGraph + 100 * (G₀ t.C + t.C + 10) / rho ≤ t.b₁ ∧
    t.b₁ < t.B₁ ∧ t.B₁ < t.b₂ ∧ t.b₂ < t.B

def separatedMass (t : TerminalParameters) (X : ℝ) (a : ArithmeticSequence)
    {Q : ℕ} [NeZero Q] {J : ℕ} (χ : Fin J → DirichletCharacter ℂ Q)
    (v : Fin J → ℝ) (j : Fin 2) : ℝ :=
  ∑ k ∈ dyadicBlocks t X j,
    Real.log ((2 : ℝ) ^ k) *
      ∑ i, ‖primePolynomial t X j ((2 : ℝ) ^ k) a (χ i) (v i)‖ ^ 2

def jointMass (t : TerminalParameters) (X Y : ℝ) (a : ArithmeticSequence)
    (Q : ℕ) [NeZero Q] : ℝ :=
  open Classical in
  letI := Fintype.ofFinite (DirichletCharacter ℂ Q)
  ∑ χ : DirichletCharacter ℂ Q,
    ∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v *
          primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖

/-- The estimates hold with fixed constants and cutoff before choosing
the moving modulus, height, coefficients and separated sample. -/
def separatedMassStatement : Prop :=
  ∀ (t : TerminalParameters), IsBandParameters t → ∀ D : ℝ, 0 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (Y : ℝ), X * SpScaleSpec.L X ^ (-D) ≤ Y → Y ≤ X * SpScaleSpec.L X ^ D →
      ∀ (Q : ℕ) [NeZero Q], IsModulus t X Q →
      ∀ (a : ArithmeticSequence), PrimeCoefficientsBounded a →
      ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ),
        (∀ i, v i ∈ exceptionalFrequencies t X Y a (χ i)) →
        (∀ i i', i ≠ i' → χ i = χ i' → 1 ≤ |v i - v i'|) →
        ∀ j : Fin 2, separatedMass t X a χ v j ≤ K

/-- The joint integral is bounded by a fixed multiple of the product
of the two complete bands' harmonic masses. -/
def jointMassStatement : Prop :=
  ∀ (t : TerminalParameters), IsBandParameters t → ∀ D : ℝ, 0 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (Y : ℝ), X * SpScaleSpec.L X ^ (-D) ≤ Y → Y ≤ X * SpScaleSpec.L X ^ D →
      ∀ (Q : ℕ) [NeZero Q], IsModulus t X Q →
      ∀ (a : ArithmeticSequence), PrimeCoefficientsBounded a →
        jointMass t X Y a Q ≤ K * (mass t X 0 * mass t X 1)

end

end LocalUniformity.MassSpec
