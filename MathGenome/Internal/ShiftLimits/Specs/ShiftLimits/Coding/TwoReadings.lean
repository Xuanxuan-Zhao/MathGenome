import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineTwoReadings

open Set Filter MeasureTheory

namespace ShiftLimits.Coding.TwoReadingsSpec

open OrdinaryV89
open AffineRecords AffineModelSpec AffineFieldsSpec AffineCentreSpec AffineGroupsSpec
open AffineConditionalHitsSpec AffineRecordAccessSpec AffineRecordCodeSpec AffineTwoReadingsSpec

/-- The addresses and their arguments at the shifted residue `z`. -/
def Addresses : Prop :=
  ∀ (e : ℕ+) (i : ℤ) (z : ProfiniteInt) (l : Fin 2),
    probePosition (forms false l) e i = address e i l ∧
    affineValue (forms false l) e z = argument e z l

/-- Evaluate the two readings on the sample obtained by dividing at the centre. -/
def Reports : Prop :=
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

/-- An eligible division that passes the gate has a recorded address in each row. -/
def Recorded : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A 2),
    R.forms = forms false →
    ∀ (lambda Y : ℝ) (T₀ : CodingModelSpec.Cutoff) (n : ℕ) (i : Fin n)
      (partition : PrimePartition (primeWindow lambda Y) 2 (extraCount lambda))
      (e : ℕ+) (y : PositiveRecord k),
      usable R lambda Y T₀ partition e (i.val : ℤ) y →
      ∀ l, address e (i.val : ℤ) l ∈ rowPositions T₀ n (R.forms l) ∧
        RecordsAt R lambda Y l (address e (i.val : ℤ) l) y

/-- Each usable address supplies the reading on the divided sample, encoded by its successor. -/
def StoredReports : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (R : ReadingFamily A 2),
    R.forms = forms false →
    ∀ (lambda Y : ℝ) (T₀ : CodingModelSpec.Cutoff) (n : ℕ) (i : Fin n)
      (partition : PrimePartition (primeWindow lambda Y) 2 (extraCount lambda))
      (e : ℕ+),
      ∀ᵐ y ∂reference A,
        usable R lambda Y T₀ partition e (i.val : ℤ) y →
        ∀ l, ∃ hj : address e (i.val : ℤ) l ∈ rowPositions T₀ n (R.forms l),
          reports R lambda Y T₀ n y ⟨l, ⟨address e (i.val : ℤ) l, hj⟩⟩ =
            (readAt R l (R.forms l).intercept (dividedSample A e (i.val : ℤ) y)).succ

/-- Every prime in the squarefree product `e` divides both arguments. -/
def FactorsDivide : Prop :=
  ∀ (P : Finset Nat.Primes) (K : ℕ) (T₀ : ℝ) (e : ℕ+) (z : ProfiniteInt),
    letI : NeZero e.val := ⟨e.ne_zero⟩
    ProfiniteInt.Divides e.val z →
      (∀ l, ProfiniteInt.Divides e.val (argument e z l)) ∧
      (e ∈ divisorSet P K T₀ →
        ∃ S : Finset Nat.Primes, S ⊆ P ∧ S.card = K ∧ primeProduct S = e ∧
          ∀ p ∈ S, ∀ l, primeDivides p (argument e z l))

/-- The within-row targets are `-e` and `2e/3`, or both `-e` for a copy.
Two candidate targets in one row agree exactly when the candidates agree modulo the prime. -/
def Residues : Prop :=
  ∀ (repeatFirst : Bool) (p : Nat.Primes) (l : Fin 2),
    (if repeatFirst then 1 else 3 : ℕ) < p.val →
    (∀ (e : ℕ+) (z : ProfiniteInt),
      primeDivides p (affineValue (forms repeatFirst l) e z) ↔
        localResidue p (z p) = targetResidue repeatFirst p e l) ∧
    (∀ e e' : ℕ+,
      targetResidue repeatFirst p e l = targetResidue repeatFirst p e' l ↔
        (p.val : ℤ) ∣ (e.val : ℤ) - (e'.val : ℤ))

/-- Both candidates hit with limiting probability `(1 - exp (-β))²` in one
group and `c²` across all groups. The partition gives each row its own primes,
including when the second row copies the first form. -/
def TwoHit : Prop :=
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
              |AffineConditionalHitsSpec.conditionalMean P z (fun t =>
                divisionGate partition (forms repeatFirst) e t *
                divisionGate partition (forms repeatFirst) e' t) - c ^ 2| < ε

/-- An unused window prime cannot hit an affine test with zero intercept. -/
def ZeroIntercept : Prop :=
  ∀ (a : ℕ+) (Y : ℝ) (p : Nat.Primes) (z : ProfiniteInt),
    (a.val : ℝ) < Y → Y < (p.val : ℝ) → ¬ primeDivides p z →
      ¬ primeDivides p ((a.val : ProfiniteInt) * z)

end ShiftLimits.Coding.TwoReadingsSpec
