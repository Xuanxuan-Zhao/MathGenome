import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.MulChar.Duality

open LocalUniformity MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.BandMassSpec

open TransferDataSpec hiding TerminalParameters

/-- The integral over the adopted exceptional set, with all characters and
all dyadic block pairs included. -/
noncomputable def jointMass (t : TerminalParameters) (X Y : ℝ) (a : ArithmeticSequence)
    (Q : ℕ) [NeZero Q] : ℝ :=
  open Classical in
  letI := Fintype.ofFinite (DirichletCharacter ℂ Q)
  ∑ χ : DirichletCharacter ℂ Q,
    ∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v *
          primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖

def jointMassType := type_of% @jointMass

/-- The two harmonic masses have positive lower bounds before the
moving scales, modulus and coefficients are chosen. -/
def bandMassLowerStatement : Prop :=
  ∀ t : TerminalParameters, IsAdmissible t →
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      Real.log (t.B₁ / t.b₁) / 2 ≤ mass t X 0 ∧
      Real.log (t.B / t.b₂) / 2 ≤ mass t X 1 ∧
      0 < mass t X 0 ∧ 0 < mass t X 1

/-- The total mass is bounded both before and after normalization.
The constants do not depend on the period, pieces or spectrum. -/
def bandMassStatement : Prop :=
  ∀ t : TerminalParameters, IsAdmissible t → ∀ E : ℝ, 0 ≤ E →
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
      ∀ X Y : ℝ, X₀ ≤ X → L X ^ (-E) ≤ Y / X → Y / X ≤ L X ^ E →
        ∀ (Q : ℕ) [NeZero Q], (Q : ℝ) ≤ L X ^ t.C →
          ∀ a : ArithmeticSequence, TerminalDataSpec.PrimeCoefficientsBounded a →
            jointMass t X Y a Q ≤ C ∧
            jointMass t X Y a Q / (mass t X 0 * mass t X 1) ≤ C

end OrdinaryV89.BandMassSpec
