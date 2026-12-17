import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayDivision
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DiskEncoding
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel

open MeasureTheory

namespace ComplexShiftLimits.Companion.ArrayModelSpec

open OrdinaryV89 (ArithmeticSequence K)
open OrdinaryV89.AffineRecords (Factors Record PositiveRecord time)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (PrefixData PrefixModel)
open DiskCodesSpec (encode decode)

noncomputable section

/-- The two representations have the same prefix and reference measures under
the indicated changes of coordinates. The maps also transport the fields
used to read observables in the coding argument. -/
structure Presentation {k : ℕ} {w : Factors k} (e : K ≃ᵐ Circle)
    (P : PrefixModel (PositiveRecord k)) (A : Model w) : Prop where
  encode_prefix : ∀ t, MeasurePreserving (encode e) (P.M t) (A.prefixModel.M t)
  decode_prefix : ∀ t, MeasurePreserving (decode e) (A.prefixModel.M t) (P.M t)
  encode_reference :
    MeasurePreserving (encode e) P.toPrefixData.reference A.prefixModel.toPrefixData.reference
  decode_reference :
    MeasurePreserving (decode e) A.prefixModel.toPrefixData.reference P.toPrefixData.reference
  left_inverse : Function.LeftInverse (decode (k := k) e) (encode e)
  right_inverse : ∀ᵐ y ∂A.prefixModel.toPrefixData.reference, encode e (decode e y) = y
  time_eq : ∀ y, A.prefixModel.u (encode e y) = P.u y
  residue_eq : ∀ y, A.prefixModel.z (encode e y) = P.z y
  phase_eq : ∀ (y : PositiveRecord k), (encode e y).val.2.2.1 = y.val.2.2.1
  shift_eq : ∀ y, A.prefixModel.S (encode e y) = encode e (P.S y)
  dilate_eq : ∀ c y, A.prefixModel.D c (encode e y) = encode e (P.D c y)
  reverse_eq : ∀ c (y : P.phase c), ∃ h : encode e y.val ∈ A.prefixModel.phase c,
    (A.prefixModel.dilationInverse c).R ⟨encode e y.val, h⟩ =
      encode e ((P.dilationInverse c).R y)
  encode_completed : Measurable[P.toPrefixData.completedSpace,
    A.prefixModel.toPrefixData.completedSpace] (encode e)
  decode_completed : Measurable[A.prefixModel.toPrefixData.completedSpace,
    P.toPrefixData.completedSpace] (decode e)
  encode_invariant : Measurable[P.toPrefixData.invariant,
    A.prefixModel.toPrefixData.invariant] (encode e)
  decode_invariant : Measurable[A.prefixModel.toPrefixData.invariant,
    P.toPrefixData.invariant] (decode e)
  encode_information : ∀ R, Measurable[P.toPrefixData.lowPrimeInformation R,
    A.prefixModel.toPrefixData.lowPrimeInformation R] (encode e)
  decode_information : ∀ R, Measurable[A.prefixModel.toPrefixData.lowPrimeInformation R,
    P.toPrefixData.lowPrimeInformation R] (decode e)
  expectation_decode : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : OrdinaryV89.CodingModelSpec.Cutoff) (f : PositiveRecord k → G),
    A.prefixModel.toPrefixData.expectation t (f ∘ decode e) =
      P.toPrefixData.expectation t f
  prefix_null_iff : ∀ s : Set (PositiveRecord k),
    A.prefixModel.toPrefixData.reference s = 0 ↔ ∀ t, A.prefixModel.M t s = 0

/-- A common Borel coding works for every real prefix of any simultaneous
limit of the given one-bounded array. -/
def modelStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (N : ℕ → ℕ)
    (h : ArrayDataSpec.ArrayHypothesis N v α) (M : ℝ → ProbabilityMeasure (Record k)),
    ArrayRecordsSpec.PrefixLimits α v h.2.2.1 N M →
    ∃ (e : K ≃ᵐ Circle) (P : PrefixModel (PositiveRecord k))
      (A : Model (ArrayRecordsSpec.multiplierFactors hk α)),
      Presentation e P A ∧
      (∀ y, P.u y = time y.val ∧ P.z y = y.val.2.1) ∧
      (∀ y, (P.S y).val = ArrayRecordsSpec.shift y.val ∧
        (P.S.symm y).val = ArrayRecordsSpec.shiftBy (-1) y.val) ∧
      (∀ c y, (P.D c y).val = ArrayRecordsSpec.dilate hk α c y.val) ∧
      (∀ c (y : P.phase c), ((P.dilationInverse c).R y).val =
        ArrayRecordsSpec.reverseDilation hk α c y.val.val) ∧
      (∀ t, Measure.map (Subtype.val ∘ decode e) (A.prefixModel.M t) =
        (M t.val : Measure (Record k)))

end

end ComplexShiftLimits.Companion.ArrayModelSpec
