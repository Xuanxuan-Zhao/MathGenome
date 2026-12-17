import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import Mathlib.Topology.Algebra.Group.Units

open MeasureTheory Set
open scoped ENNReal

namespace ArithmeticShiftLaws.ResidueQuotientSpec

open ResidueSpecs
open OrdinaryV89 (PrimeIntegers)

noncomputable section

abbrev Divisible (d : ℕ) [NeZero d] := {z : profiniteIntValue // dividesValue d z}

/-- Inverse to multiplication on the divisible residue class. -/
def divide (d : ℕ) [NeZero d] (z : Divisible d) : profiniteIntValue :=
  Function.invFun (fun x : profiniteIntValue => (d : profiniteIntValue) * x) z.val

abbrev divideType := type_of% @divide

/-- Apply the rescaling on the domain of the given denominator. -/
def rescale (c d : ℕ) [NeZero d] (z : Divisible d) : profiniteIntValue :=
  (c : profiniteIntValue) * divide d z

abbrev rescaleType := type_of% @rescale

/-- At each prime take the unit coefficient in the local ring. -/
def unitPart (z : profiniteIntValue) : profiniteIntValueˣ := by
  classical
  exact
  MulEquiv.piUnits.symm (fun p =>
    if h : z p = 0 then 1 else PadicInt.unitCoeff h)

abbrev unitPartType := type_of% unitPart

/-- The multiplicative extension to positive rationals. -/
def rationalUnitPart (r : ℚ) : profiniteIntValueˣ :=
  unitPart (r.num.natAbs : profiniteIntValue) / unitPart (r.den : profiniteIntValue)

abbrev rationalUnitPartType := type_of% rationalUnitPart

def divideContinuousStatement : Prop :=
  ∀ (d : ℕ) [NeZero d], Continuous (divide d)

def rescaleContinuousStatement : Prop :=
  ∀ (c d : ℕ) [NeZero d], Continuous (rescale c d)

def divideMulStatement : Prop :=
  ∀ (d : ℕ) [NeZero d] (z : Divisible d),
    (d : profiniteIntValue) * divide d z = z.val

def divideResidueStatement : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (z : Divisible d),
    letI : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
    (residueValue (d * m) z.val).val = d * (residueValue m (divide d z)).val

def rescaleNatStatement : Prop :=
  ∀ (c d n : ℕ) [NeZero d] (h : d ∣ n),
    rescale c d ⟨(n : profiniteIntValue), by
      change residueValue d (n : profiniteIntValue) = 0
      rw [map_natCast]
      exact (ZMod.natCast_eq_zero_iff n d).mpr h⟩ = (c * (n / d) : ℕ)

def rescaleInverseStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d], ∃ e : Divisible d ≃ₜ Divisible c,
    (∀ z, (e z).val = rescale c d z) ∧ (∀ z, (e.symm z).val = rescale d c z)

def affineClassMassStatement : Prop :=
  ∀ (a : ℕ) [NeZero a] (b : ℤ),
    haarValue {z | residueValue a z = (b : ZMod a)} = (a : ℝ≥0∞)⁻¹

def affinePushforwardStatement : Prop :=
  ∀ (a : ℕ) [NeZero a] (b : ℤ),
    Measure.map (fun z : profiniteIntValue => (a : profiniteIntValue) * z + diagonalValue b)
      haarValue =
    (a : ℝ≥0∞) • haarValue.restrict {z | residueValue a z = (b : ZMod a)}

def rescalePushforwardStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d],
    Measure.map (rescale c d) (haarValue.comap (Subtype.val : Divisible d → profiniteIntValue)) =
    ((d : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)) • haarValue.restrict {z | dividesValue c z}

def coordinatesNonzeroStatement : Prop :=
  ∀ᵐ z ∂haarValue, ∀ p : Nat.Primes, z p ≠ 0

def rescaleNonzeroStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d] (z : Divisible d) (p : Nat.Primes),
    z.val p ≠ 0 → rescale c d z p ≠ 0

def unitPartMeasurableStatement : Prop :=
  @Measurable _ _ inferInstance (borel (profiniteIntValueˣ)) unitPart

def unitPartPrimeStatement : Prop :=
  ∀ p : Nat.Primes, (unitPart (p.val : profiniteIntValue) : profiniteIntValue) p = 1

def rationalUnitPartDivStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d],
    rationalUnitPart ((c : ℚ) / (d : ℚ)) =
      unitPart (c : profiniteIntValue) / unitPart (d : profiniteIntValue)

def rationalUnitPartNatStatement : Prop :=
  ∀ (n : ℕ) [NeZero n],
    rationalUnitPart (n : ℚ) = unitPart (n : profiniteIntValue)

def rationalUnitPartMulStatement : Prop :=
  ∀ (r s : ℚ), 0 < r → 0 < s →
    rationalUnitPart (r * s) = rationalUnitPart r * rationalUnitPart s

def rescaleValuationStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d] (z : Divisible d) (p : Nat.Primes),
    z.val p ≠ 0 →
    (valuationValue p (rescale c d z) : ℤ) =
      (valuationValue p z.val : ℤ) + (c.factorization p.val : ℤ) - (d.factorization p.val : ℤ)

def rescaleUnitPartStatement : Prop :=
  ∀ (c d : ℕ) [NeZero c] [NeZero d] (z : Divisible d),
    (∀ p : Nat.Primes, z.val p ≠ 0) →
    unitPart (rescale c d z) = rationalUnitPart ((c : ℚ) / (d : ℚ)) * unitPart z.val

end
end ArithmeticShiftLaws.ResidueQuotientSpec
