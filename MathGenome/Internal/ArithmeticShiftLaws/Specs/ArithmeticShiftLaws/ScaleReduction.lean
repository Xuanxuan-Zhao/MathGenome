import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings

namespace ArithmeticShiftLaws.ScaleReductionSpec

noncomputable section

/-- The positive numerator of the reading on the primitive argument. -/
def reducedScaleNumerator (c m d : ℕ+) : ℕ+ :=
  ⟨(c : ℕ) * ((m : ℕ) / (m : ℕ).gcd d),
    Nat.mul_pos c.pos (Nat.div_gcd_pos_of_pos_left d.val m.pos)⟩

/-- Only the common factor of the multiplier and the gate is removed. -/
def reducedScaleDenominator (m d : ℕ+) : ℕ+ :=
  ⟨(d : ℕ) / (m : ℕ).gcd d, Nat.div_gcd_pos_of_pos_right m.val d.pos⟩

def primitiveArgument_add_oneStatement : Prop :=
  ∀ (s : ℚ) (n : ℤ),
    ScaleReadingsSpec.primitiveArgument (s + 1) n =
      ScaleReadingsSpec.primitiveArgument s (n + 1)

def affine_eq_gcd_mul_primitiveArgumentStatement : Prop :=
  ∀ (a : ℕ+) (b : ℤ), let m := (a : ℕ).gcd b.natAbs
    0 < m ∧ ∀ n : ℤ, ((a : ℕ) : ℤ) * n + b =
      (m : ℤ) * ScaleReadingsSpec.primitiveArgument ((b : ℚ) / ((a : ℕ) : ℚ)) n

def reducedScaleNumerator_eqStatement : Prop :=
  ∀ c m d : ℕ+, (reducedScaleNumerator c m d : ℕ) =
    (c : ℕ) * (m : ℕ) / (m : ℕ).gcd d

def reducedScale_gateStatement : Prop :=
  ∀ (m d : ℕ+) (n : ℕ),
    (d : ℕ) ∣ (m : ℕ) * n ↔ (reducedScaleDenominator m d : ℕ) ∣ n

def scaleReading_mulStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (row : ℕ → E) (c m d : ℕ+) (n : ℕ),
    ScaleReadingsSpec.scaleReading c d row ((m : ℕ) * n) =
      ScaleReadingsSpec.scaleReading (reducedScaleNumerator c m d)
        (reducedScaleDenominator m d) row n

def signedScaleReading_mulStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (default : E) (row : ℕ → E) (c m d : ℕ+) (x : ℤ),
    ScaleReadingsSpec.signedScaleReading default c d row (((m : ℕ) : ℤ) * x) =
      ScaleReadingsSpec.signedScaleReading default (reducedScaleNumerator c m d)
        (reducedScaleDenominator m d) row x

def scaleReading_two_twoStatement.{u} : Prop :=
  ∀ {E : Type u} [Zero E] (row : ℕ → E) (n : ℕ),
    ScaleReadingsSpec.scaleReading 2 2 row n = if 2 ∣ n then row n else 0

def moebius_square_readingStatement : Prop :=
  ∀ (p : ℕ+), Nat.Prime (p : ℕ) →
    CoreSpec.moebius ((p : ℕ) ^ 2) = 0 ∧
    CoreSpec.moebius ((p : ℕ) ^ 4) = 0 ∧
    ScaleReadingsSpec.scaleReading 1 (p ^ 2) CoreSpec.moebius ((p : ℕ) ^ 2) = 1 ∧
    ScaleReadingsSpec.scaleReading 1 (p ^ 2) CoreSpec.moebius ((p : ℕ) ^ 4) = 0

/-- Three unit-valued coordinates, given by the parities of the valuations at 2, 3 and 5. -/
def valuationSigns (n : ℕ) (i : Fin 3) : ℂ :=
  (-1 : ℂ) ^ CoreSpec.primeExponent (![2, 3, 5] i) n

/-- The scalar observation sums the three coordinates. -/
def sumSignCoordinates : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, v i
  map_add' _v _w := Finset.sum_add_distrib
  map_smul' _a _v := Finset.mul_sum _ _ _ |>.symm

def valuationSigns_multiplicativeStatement : Prop :=
  CoreSpec.IsCompletelyMultiplicative valuationSigns ∧
    ∀ n : ℕ, IsUnit (valuationSigns n)

def valuationSigns_loseInformationStatement : Prop :=
  let row := CoreSpec.observe valuationSigns sumSignCoordinates
  row 2 = row 3 ∧ row 3 = row 5 ∧
    valuationSigns 2 ≠ valuationSigns 3 ∧ valuationSigns 2 ≠ valuationSigns 5 ∧
    valuationSigns 3 ≠ valuationSigns 5 ∧
    ScaleReadingsSpec.scaleReading 2 1 row 2 ≠ ScaleReadingsSpec.scaleReading 2 1 row 3 ∧
    ScaleReadingsSpec.scaleReading 2 1 row 2 ≠ ScaleReadingsSpec.scaleReading 2 1 row 5 ∧
    ScaleReadingsSpec.scaleReading 3 1 row 3 ≠ ScaleReadingsSpec.scaleReading 3 1 row 5

abbrev reducedScaleNumeratorType := type_of% @reducedScaleNumerator
abbrev reducedScaleDenominatorType := type_of% @reducedScaleDenominator
abbrev valuationSignsType := type_of% @valuationSigns
abbrev sumSignCoordinatesType := type_of% @sumSignCoordinates

end

end ArithmeticShiftLaws.ScaleReductionSpec
