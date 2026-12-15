import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OrdinaryV89.SexticSieveSymbols.Spec

open LocalUniformity.Eisenstein
open Classical
open scoped BigOperators

noncomputable section

/-- A primitive character on the stated modulus. Every strictly larger ideal
(a proper divisor of the modulus) fails to induce its character on units. -/
def HasPrimitiveCharacter (I : Ideal Integer) (f : Integer → ℂ) : Prop :=
  ∃ A : MulChar (Integer ⧸ I) ℂ,
    (∀ x, A (Ideal.Quotient.mk I x) = f x) ∧
    ∀ J : Ideal Integer, I < J →
      ∃ x : Integer, IsUnit (Ideal.Quotient.mk I x) ∧
        Ideal.Quotient.mk J x = 1 ∧ f x ≠ 1

/-- The representative of the local exponent of the first column minus the
local exponent of the second, taken in the range zero through five. -/
def differenceExponent (P : Ideal Integer) (b b' : NonzeroIdeal) : ℕ :=
  (idealValuation P b + 6 - idealValuation P b') % 6

def componentDecomposition : Prop :=
  ∀ b : NonzeroIdeal, SexticSieveDefs.Spec.sixthPowerFreeValue b →
    let admissible := fun a : Fin 5 → NonzeroIdeal =>
      (∀ j, CoeffSpec.Squarefree (a j)) ∧
      (∀ i j, i ≠ j → (a i).val ⊔ (a j).val = ⊤) ∧
      (∏ j : Fin 5, (a j).val ^ (j.val + 1)) = b.val
    (∃! a : Fin 5 → NonzeroIdeal, admissible a) ∧
      ∃ a : Fin 5 → NonzeroIdeal, admissible a ∧
        ∀ j, (a j).val = SexticSieveDefs.Spec.componentValue b j

def componentSymbol : Prop :=
  ∀ b : NonzeroIdeal, SexticSieveDefs.Spec.sixthPowerFreeValue b →
    ∀ a : Fin 5 → NonzeroIdeal, (∀ j, (a j).val = SexticSieveDefs.Spec.componentValue b j) →
      ∀ x : Integer, sexticSymbol b x =
        ∏ j : Fin 5, residueSymbolPower 6 (a j) (j.val + 1 : ℤ) x

def primitiveColumn : Prop :=
  ∀ moduli S b, ValidExclusions moduli S → IsGood S b.val →
    SexticSieveDefs.Spec.sixthPowerFreeValue b →
    HasPrimitiveCharacter (SexticSieveDefs.Spec.radicalValue b) (sexticSymbol b)

def commonRadicalSplit : Prop :=
  ∀ b b' : NonzeroIdeal,
    SexticSieveDefs.Spec.commonRadicalValue b b' =
      SexticSieveDefs.Spec.matchingRadicalValue b b' *
        SexticSieveDefs.Spec.differingRadicalValue b b'

def columnProduct : Prop :=
  ∀ moduli S b b', ValidExclusions moduli S → IsGood S b.val → IsGood S b'.val →
    SexticSieveDefs.Spec.sixthPowerFreeValue b → SexticSieveDefs.Spec.sixthPowerFreeValue b' →
    ∃ d : NonzeroIdeal,
      (∀ P, idealValuation P d = differenceExponent P b b') ∧
      SexticSieveDefs.Spec.conductorValue b b' = SexticSieveDefs.Spec.radicalValue d ∧
      IsGood S d.val ∧
      HasPrimitiveCharacter (SexticSieveDefs.Spec.conductorValue b b') (sexticSymbol d) ∧
      (b ≠ b' → SexticSieveDefs.Spec.conductorValue b b' ≠ ⊤ ∧
        ∃ x : Integer, IsUnit (Ideal.Quotient.mk (SexticSieveDefs.Spec.conductorValue b b') x) ∧
          sexticSymbol d x ≠ 1) ∧
      ∀ x : Integer, sexticSymbol b x * star (sexticSymbol b' x) =
        (if IsUnit (Ideal.Quotient.mk (SexticSieveDefs.Spec.matchingRadicalValue b b') x)
          then 1 else 0) * sexticSymbol d x

end

end OrdinaryV89.SexticSieveSymbols.Spec
