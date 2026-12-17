import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped DualNumber

namespace ArithmeticShiftLaws.CountRepresentationSpec

open CoreSpec CountRowsSpec CountingFunctionsSpec

noncomputable section

/-- The base-two logarithm of the divisor count. -/
def logDivisorCount (n : ℕ) : ℝ := Real.logb 2 (divisorCount n : ℝ)

/-- The divisor sum normalized by its argument. -/
def normalizedDivisorSum (n : ℕ) : ℝ := (divisorSum n : ℝ) / n

/-- The six fixed-algebra coordinates of §20, in their original relative order. -/
def nonBandCountRow (N n : ℕ) : Fin 6 → ℂ :=
  if n = 0 then 0 else
    let B := countPrimeReciprocalSum N
    ![(centeredOmega N n : ℂ),
      ((((bigOmega n : ℝ) - B) / Real.sqrt B : ℝ) : ℂ),
      (((logDivisorCount n - B) / Real.sqrt B : ℝ) : ℂ),
      (((bigOmega n : ℝ) - (omega n : ℝ) : ℝ) : ℂ),
      ((logDivisorCount n - (omega n : ℝ) : ℝ) : ℂ),
      (normalizedDivisorSum n : ℂ)]

/-- The pair of coefficients of `1 + ω(n)ε`. -/
def omegaDualMap (n : ℕ) : ℂ[ε] := (1, (omega n : ℂ))

abbrev logDivisorCountType := type_of% @logDivisorCount
abbrev normalizedDivisorSumType := type_of% @normalizedDivisorSum
abbrev nonBandCountRowType := type_of% @nonBandCountRow
abbrev omegaDualMapType := type_of% @omegaDualMap

def logDivisorCount_additiveStatement : Prop := IsAdditive logDivisorCount

def normalizedDivisorSum_multiplicativeStatement : Prop := IsMultiplicative normalizedDivisorSum

def centeredOmega_dualRepresentationStatement : Prop :=
  Module.finrank ℂ ℂ[ε] = 2 ∧ IsMultiplicative omegaDualMap ∧
    ∃ L : ℕ → ℂ[ε] →ₗ[ℂ] ℂ,
      ∀ N : ℕ, EqOnPositive (fun n => (centeredOmega N n : ℂ)) (observe omegaDualMap (L N))

def nonBandCountRow_fixedRepresentationStatement : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A)
    (V : ℕ → A), IsMultiplicative V ∧
      ∃ L : ℕ → A →ₗ[ℂ] (Fin 6 → ℂ),
        ∀ N : ℕ, EqOnPositive (nonBandCountRow N) (observe V (L N))

end

end ArithmeticShiftLaws.CountRepresentationSpec
