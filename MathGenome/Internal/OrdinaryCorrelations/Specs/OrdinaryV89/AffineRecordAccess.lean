import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePartition
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReference

open Filter MeasureTheory

namespace OrdinaryV89.AffineRecordAccessSpec

open AffineRecords AffineModelSpec AffineCentreSpec AffineGroupsSpec AffineRecordCodeSpec

noncomputable section

variable {k r : ℕ} {v : Factors k} {A : Model v}

def shiftedResidue (A : Model v) (i : ℤ) (y : PositiveRecord k) : ProfiniteInt :=
  A.prefixModel.z y + (i : ProfiniteInt)

def probePosition (form : Reading) (e : ℕ+) (i : ℤ) : ℤ :=
  (e.val : ℤ) * form.intercept + (form.slope.val : ℤ) * i

def dividedSample (A : Model v) (e : ℕ+) (i : ℤ) (y : PositiveRecord k) : PositiveRecord k :=
  CodingRawSpec.inverse A.prefixModel.toPrefixData e (A.prefixModel.dilationInverse e)
    (AffineFieldsSpec.shiftAt A i y)

def divisionResidue (e q : ℕ+) (z : ZMod (e.val * q.val)) : ZMod q.val :=
  ((z.val / e.val : ℕ) : ZMod q.val)

def usable (R : ReadingFamily A r) (lambda₀ Y : ℝ) (T₀ : CodingModelSpec.Cutoff)
    (partition : PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (e : ℕ+) (i : ℤ) (y : PositiveRecord k) : Prop :=
  let zi := shiftedResidue A i y
  e ∈ eligibleDivisors (divisorSet (primeWindow lambda₀ Y) (productLength Y) T₀.val)
      (primeWindow lambda₀ Y) (cutoffCount lambda₀) zi ∧
    divisionGate partition R.forms e zi = 1

def flagsReadableStatement : Prop :=
  ∀ {k r : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A r)
    (lambda₀ Y F₀ : ℝ) (T₀ : CodingModelSpec.Cutoff) (n : ℕ) (i : Fin n)
    (partition : PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀)),
    (∀ p ∈ primeWindow lambda₀ Y, (p.val : ℝ) ≤ F₀) →
    let P := primeWindow lambda₀ Y
    let E := divisorSet P (productLength Y) T₀.val
    let b := cutoffCount lambda₀
    let zi := shiftedResidue A (i.val : ℤ)
    (∀ e ∈ E, MeasurableSet[information R lambda₀ Y T₀ n F₀] {y | e ∈ eligibleDivisors E P b (zi y)} ∧
      Measurable[information R lambda₀ Y T₀ n F₀] (divisionGate partition R.forms e ∘ zi)) ∧
    Measurable[information R lambda₀ Y T₀ n F₀] (eligibleCount E P b ∘ zi) ∧
    Measurable[information R lambda₀ Y T₀ n F₀] (gateAverage partition R.forms E b ∘ zi) ∧
    Measurable[information R lambda₀ Y T₀ n F₀] (centreWeight E P b ∘ zi)

def probeStatement : Prop :=
  ∀ {k r : ℕ} {v : Factors k} {A : Model v} (O : Observable A)
    (R : ReadingFamily A r) (lambda₀ Y : ℝ) (T₀ : CodingModelSpec.Cutoff)
    (n : ℕ) (i : Fin n)
    (partition : PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (e : ℕ+),
    let j := fun l => probePosition (R.forms l) e (i.val : ℤ)
    (∀ y, usable R lambda₀ Y T₀ partition e (i.val : ℤ) y →
      ∀ l, j l ∈ rowPositions T₀ n (R.forms l) ∧ RecordsAt R lambda₀ Y l (j l) y) ∧
    ∀ᵐ y ∂AffineFieldsSpec.reference A,
      usable R lambda₀ Y T₀ partition e (i.val : ℤ) y →
      let x := dividedSample A e (i.val : ℤ) y
      O.V x = O.V (AffineFieldsSpec.shiftAt A (i.val : ℤ) y) ∧
        ∀ l, readAt R l (R.forms l).intercept x = readAt R l (j l) y

def approximantReadableStatement : Prop :=
  ∀ {k r : ℕ} {v : Factors k} {A : Model v} (O : Observable A)
    (R : ReadingFamily A r) (lambda₀ Y F₀ : ℝ) (B T₀ : CodingModelSpec.Cutoff)
    (n : ℕ) (i : Fin n)
    (partition : PrimePartition (primeWindow lambda₀ Y) r (extraCount lambda₀))
    (e q₀ : ℕ+) (ε : ℝ) (f : PositiveRecord k → ℝ),
    Covers (primeWindow lambda₀ Y) q₀ F₀ → IsApproximant O R B q₀ ε f →
    e ∈ divisorSet (primeWindow lambda₀ Y) (productLength Y) T₀.val →
    letI : NeZero (e.val * q₀.val) := ⟨Nat.mul_ne_zero e.ne_zero q₀.ne_zero⟩
    let zi := shiftedResidue A (i.val : ℤ)
    let recoveredTime := fun y => scaledTime A B y / (e.val : ℝ)
    let recoveredPhases := fun (y : PositiveRecord k) (j : Fin k) =>
      phase v j e * y.val.2.2.1 j
    let recoveredResidue := fun y =>
      divisionResidue e q₀ (ProfiniteInt.residue (e.val * q₀.val) (zi y))
    Measurable[information R lambda₀ Y T₀ n F₀] recoveredTime ∧ Measurable[information R lambda₀ Y T₀ n F₀] recoveredPhases ∧
    Measurable[information R lambda₀ Y T₀ n F₀] (fun y => ProfiniteInt.residue (e.val * q₀.val) (zi y)) ∧
    Measurable[information R lambda₀ Y T₀ n F₀] recoveredResidue ∧
    ∃ g : PositiveRecord k → ℝ, Measurable[information R lambda₀ Y T₀ n F₀] g ∧
      ∀ᵐ y ∂AffineFieldsSpec.reference A,
        usable R lambda₀ Y T₀ partition e (i.val : ℤ) y →
        let x := dividedSample A e (i.val : ℤ) y
        scaledTime A B x = recoveredTime y ∧ x.val.2.2.1 = recoveredPhases y ∧
        (letI : NeZero q₀.val := ⟨q₀.ne_zero⟩
         ProfiniteInt.residue q₀.val (A.prefixModel.z x) = recoveredResidue y) ∧
        f x = g y

end
end OrdinaryV89.AffineRecordAccessSpec
