import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues

open scoped BigOperators

namespace OrdinaryV89.CodingRowsSpec

noncomputable section

def phaseType := ∀ (s : ℕ) [NeZero s], ProfiniteInt → Fin s
def rowIndicesType := ∀ (L s : ℕ) [NeZero s], ProfiniteInt → Finset (Fin L)
def phaseIndicesType := ∀ (L : ℕ) {s : ℕ}, Fin s → Finset (Fin L)
def rowAverageType := ∀ (K : Type*) [Field K] (L s : ℕ) [NeZero L] [NeZero s],
  ProfiniteInt → (Fin L → K) → K
def phaseAverageType := ∀ (K : Type*) [Field K] (L : ℕ) [NeZero L] {s : ℕ},
  Fin s → (Fin L → K) → K
def intervalAverageType := ∀ (K : Type*) [Field K] (L : ℕ) [NeZero L], (Fin L → K) → K
def divisibilityWeightType := ∀ (K : Type*) [Semiring K] (d : ℕ) [NeZero d],
  ProfiniteInt → ℕ → K
def primeWeightType := ∀ (K : Type*) [Field K] (F : Finset Nat.Primes),
  F.Nonempty → ProfiniteInt → K

/-- The representative of `-z mod s` in the half-open interval `[0,s)`. -/
def phase (s : ℕ) [NeZero s] (z : ProfiniteInt) : Fin s :=
  ⟨(-ProfiniteInt.residue s z).val, ZMod.val_lt _⟩

/-- The indices in the interval at which `z + i` is divisible by the step. -/
def rowIndices (L s : ℕ) [NeZero s] (z : ProfiniteInt) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun i => ProfiniteInt.Divides s (z + (i.val : ProfiniteInt))

/-- The indices of the row having a prescribed phase. -/
def phaseIndices (L : ℕ) {s : ℕ} (α : Fin s) : Finset (Fin L) :=
  Finset.univ.filter fun i => i.val % s = α.val

/-- The row sum with normalization `s / L`. The length can be the starred length. -/
def rowAverage (K : Type*) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K) : K :=
  ((s : K) / (L : K)) * ∑ i ∈ rowIndices L s z, F i

/-- The same normalization for a row with a prescribed phase. -/
def phaseAverage (K : Type*) [Field K] (L : ℕ) [NeZero L] {s : ℕ}
    (α : Fin s) (F : Fin L → K) : K :=
  ((s : K) / (L : K)) * ∑ i ∈ phaseIndices L α, F i

/-- The mean over the full interval, also used at the starred length. -/
def intervalAverage (K : Type*) [Field K] (L : ℕ) [NeZero L] (F : Fin L → K) : K :=
  (1 / (L : K)) * ∑ i : Fin L, F i

/-- The weight `U_d(i)` at the translated profinite point `z + i`. -/
def divisibilityWeight (K : Type*) [Semiring K] (d : ℕ) [NeZero d]
    (z : ProfiniteInt) (i : ℕ) : K := by
  classical
  exact if ProfiniteInt.Divides d (z + (i : ProfiniteInt)) then (d : K) else 0

/-- The uniform average of the prime divisibility weights over a nonempty family. -/
def primeWeight (K : Type*) [Field K] (F : Finset Nat.Primes)
    (_ : F.Nonempty) (x : ProfiniteInt) : K := by
  classical
  exact (1 / (F.card : K)) * ∑ p ∈ F, (if ProfiniteInt.Divides p.val x then (p.val : K) else 0)

def rowIndicesAtPhaseStatement : Prop :=
  ∀ (L s : ℕ) [NeZero s] (z : ProfiniteInt),
    rowIndices L s z = phaseIndices L (phase s z)

def rowAverageAtPhaseStatement : Prop :=
  ∀ (K : Type*) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
      (z : ProfiniteInt) (F : Fin L → K),
    rowAverage K L s z F = phaseAverage K L (phase s z) F

def divisibilityWeightOneStatement : Prop :=
  ∀ (K : Type*) [Semiring K] (z : ProfiniteInt) (i : ℕ), divisibilityWeight K 1 z i = 1

end

end OrdinaryV89.CodingRowsSpec
