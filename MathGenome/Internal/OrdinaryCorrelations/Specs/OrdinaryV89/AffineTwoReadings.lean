import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConditionalHits
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordAccess
import Mathlib.Algebra.Field.ZMod

open Set Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineTwoReadingsSpec

open AffineRecords AffineModelSpec AffineFieldsSpec AffineCentreSpec AffineGroupsSpec
  AffineConditionalHitsSpec AffineRecordAccessSpec AffineRecordCodeSpec

noncomputable section

/-- Keep the two row indices even when the second form is copied from the first. -/
def forms (repeatFirst : Bool) (l : Fin 2) : Reading :=
  if l = 0 ∨ repeatFirst = true then ⟨1, 1, by decide⟩ else ⟨3, -2, by decide⟩

def formsType := Bool → Fin 2 → Reading

def address (e : ℕ+) (i : ℤ) (l : Fin 2) : ℤ :=
  if l = 0 then i + (e.val : ℤ) else 3 * i - 2 * (e.val : ℤ)

def argument (e : ℕ+) (z : ProfiniteInt) (l : Fin 2) : ProfiniteInt :=
  if l = 0 then z + (e.val : ProfiniteInt) else 3 * z - 2 * (e.val : ProfiniteInt)

def addressesStatement : Prop :=
  ∀ (e : ℕ+) (i : ℤ) (z : ProfiniteInt) (l : Fin 2),
    probePosition (forms false l) e i = address e i l ∧
    affineValue (forms false l) e z = argument e z l

def reportsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A 2),
    R.forms = forms false →
    ∀ (e : ℕ+) (i : ℕ),
      letI : NeZero e.val := ⟨e.ne_zero⟩
      ∀ᵐ y ∂reference A,
        ProfiniteInt.Divides e.val (shiftedResidue A (i : ℤ) y) →
        let x := dividedSample A e (i : ℤ) y
        readAt R 0 1 x = R.W 0 (shiftAt A ((i : ℤ) + (e.val : ℤ)) y) ∧
        readAt R 1 (-2) x =
          R.W 1 (shiftAt A (3 * (i : ℤ) - 2 * (e.val : ℤ)) (A.prefixModel.D 3 y))

def recordedStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A 2),
    R.forms = forms false →
    ∀ (lambda Y : ℝ) (T₀ : CodingModelSpec.Cutoff) (n : ℕ) (i : Fin n)
      (partition : PrimePartition (primeWindow lambda Y) 2 (extraCount lambda))
      (e : ℕ+) (y : PositiveRecord k),
      usable R lambda Y T₀ partition e (i.val : ℤ) y →
      ∀ l, address e (i.val : ℤ) l ∈ rowPositions T₀ n (R.forms l) ∧
        RecordsAt R lambda Y l (address e (i.val : ℤ) l) y

def factorsStatement : Prop :=
  ∀ (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ) (e : ℕ+) (z : ProfiniteInt),
    letI : NeZero e.val := ⟨e.ne_zero⟩
    ProfiniteInt.Divides e.val z →
      (∀ l, ProfiniteInt.Divides e.val (argument e z l)) ∧
      (e ∈ divisorSet P K T₀ →
        ∃ S : Finset Nat.Primes, S ⊆ P ∧ S.card = K ∧ primeProduct S = e ∧
          ∀ p ∈ S, ∀ l, primeDivides p (argument e z l))

/-- The first row tests -e and the second tests 2e/3 when the forms differ.
When the first form is repeated, both rows test -e. -/
def targetResidue (repeatFirst : Bool) (p : Nat.Primes) (e : ℕ+) (l : Fin 2) :
    ZMod (p.val ^ 1) :=
  letI : Fact (p.val ^ 1).Prime := ⟨by simpa using p.property⟩
  if l = 0 ∨ repeatFirst = true then -((e.val : ℕ) : ZMod (p.val ^ 1))
  else (2 : ZMod (p.val ^ 1)) * (e.val : ZMod (p.val ^ 1)) / (3 : ZMod (p.val ^ 1))

def residuesStatement : Prop :=
  ∀ (repeatFirst : Bool) (p : Nat.Primes) (l : Fin 2),
    (if repeatFirst then 1 else 3 : ℕ) < p.val →
    (∀ (e : ℕ+) (z : ProfiniteInt),
      primeDivides p (affineValue (forms repeatFirst l) e z) ↔
        localResidue p (z p) = targetResidue repeatFirst p e l) ∧
    (∀ e e' : ℕ+,
      targetResidue repeatFirst p e l = targetResidue repeatFirst p e' l ↔
        (p.val : ℤ) ∣ (e.val : ℤ) - (e'.val : ℤ))

def twoHitStatement : Prop :=
  ∀ (repeatFirst : Bool) (lambda : ℝ), 10 < lambda →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ Y : ℝ in atTop,
        let P := primeWindow lambda Y
        let h := extraCount lambda
        let β := beta lambda 2
        let c := gateConstant lambda 2
        ∀ (partition : PrimePartition P 2 h),
          (∀ g, |reciprocalSum (partition.groups g) - β| < δ) →
          ∀ (T₀ : ℝ) (z : ProfiniteInt),
            let E := divisorSet P (productLength Y) T₀
            let eligible := eligibleDivisors E P (cutoffCount lambda) z
            0 < ProfiniteInt.haar (valuationFiber P z) →
            ∀ e ∈ eligible, ∀ e' ∈ eligible, e ≠ e' →
              (∀ g : Fin 2 × Fin h,
                let J := partition.groups g \ dividingPrimes P z
                let M := fun d => misses J (forms repeatFirst g.1) d
                |conditionalProbability P z ((M e)ᶜ ∩ (M e')ᶜ) -
                  (1 - Real.exp (-β)) ^ 2| < ε) ∧
              |conditionalMean P z (fun t =>
                divisionGate partition (forms repeatFirst) e t *
                divisionGate partition (forms repeatFirst) e' t) - c ^ 2| < ε

def zeroInterceptStatement : Prop :=
  ∀ (a : ℕ+) (Y : ℝ) (p : Nat.Primes) (z : ProfiniteInt),
    (a.val : ℝ) < Y → Y < (p.val : ℝ) → ¬ primeDivides p z →
      ¬ primeDivides p ((a.val : ProfiniteInt) * z)

end
end OrdinaryV89.AffineTwoReadingsSpec
