import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling

namespace ArithmeticShiftLaws.ResidueSpecs

open MeasureTheory Set

noncomputable section

def profiniteIntType := Type
abbrev profiniteIntValue : profiniteIntType := OrdinaryV89.ProfiniteInt

abbrev haarType := Measure profiniteIntValue
abbrev haarValue : haarType := ComplexShiftLimits.ResidueSpec.residueHaar

abbrev residueType := ∀ (d : ℕ) [NeZero d], profiniteIntValue →+* ZMod d
abbrev residueValue : residueType := @ComplexShiftLimits.ResidueSpec.residue

abbrev diagonalType := ℤ → profiniteIntValue
def diagonalValue : diagonalType := fun n => (n : OrdinaryV89.ProfiniteInt)

abbrev translateType := ℤ → profiniteIntValue → profiniteIntValue
def translateValue : translateType := fun h z => z + diagonalValue h

abbrev dividesType := ∀ (d : ℕ) [NeZero d], profiniteIntValue → Prop
def dividesValue : dividesType := fun d _ z => residueValue d z = 0

abbrev extendedValuationType := Nat.Primes → profiniteIntValue → WithTop ℤ
abbrev extendedValuationValue : extendedValuationType :=
  ComplexShiftLimits.ResidueSpec.extendedValuation

abbrev valuationType := Nat.Primes → profiniteIntValue → ℕ
abbrev valuationValue : valuationType := ComplexShiftLimits.ResidueSpec.valuation

abbrev positionMeasureType := Measure ℝ
def positionMeasureValue : positionMeasureType := volume.restrict (Icc 0 1)

abbrev residuePositionLawType := ProbabilityMeasure (profiniteIntValue × ℝ)
def residuePositionLawValue : residuePositionLawType :=
  ⟨haarValue.prod positionMeasureValue, by
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    infer_instance⟩

def residueCompatibleStatement : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (h : d ∣ m) (z : profiniteIntValue),
    ZMod.castHom h (ZMod d) (residueValue m z) = residueValue d z

def existsUniqueOfCompatibleStatement : Prop :=
  ∀ (r : ∀ (d : ℕ) [NeZero d], ZMod d),
    (∀ (d m : ℕ) [NeZero d] [NeZero m] (h : d ∣ m),
      ZMod.castHom h (ZMod d) (r m) = r d) →
    ∃! z : profiniteIntValue, ∀ (d : ℕ) [NeZero d], residueValue d z = r d

def residueDiagonalStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (n : ℤ), residueValue d (diagonalValue n) = (n : ZMod d)

def residueTranslateStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (h : ℤ) (z : profiniteIntValue),
    residueValue d (translateValue h z) = residueValue d z + (h : ZMod d)

def valuationsAtZeroStatement : Prop :=
  ∀ (p : Nat.Primes) (z : profiniteIntValue), z p = 0 →
    extendedValuationValue p z = ⊤ ∧ valuationValue p z = 0

def extendedValuationOfNonzeroStatement : Prop :=
  ∀ (p : Nat.Primes) (z : profiniteIntValue), z p ≠ 0 →
    extendedValuationValue p z = ((valuationValue p z : ℤ) : WithTop ℤ)

def leExtendedValuationIffDividesStatement : Prop :=
  ∀ (p : Nat.Primes) (z : profiniteIntValue) (k : ℕ),
    (k : WithTop ℤ) ≤ extendedValuationValue p z ↔ dividesValue (p.val ^ k) z

def positionMeasureOpenStatement : Prop :=
  positionMeasureValue = volume.restrict (Ioo 0 1)

def positionMeasureProbabilityStatement : Prop :=
  IsProbabilityMeasure positionMeasureValue

end

end ArithmeticShiftLaws.ResidueSpecs
