import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Divisors

open scoped BigOperators

namespace OrdinaryV89

/-- All arguments of the finite family are positive from this index onward. -/
def affineCutoff {k : ℕ} (L : Fin k → AffineForm) : ℕ :=
  1 + Finset.univ.sup (fun i => (L i).c.natAbs)

namespace PositiveCutoffSpec

def affineCutoffType := ∀ {k : ℕ}, (Fin k → AffineForm) → ℕ

abbrev affineCutoffValue := @affineCutoff

def affineEvalPosStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (n : ℤ),
    (affineCutoff L : ℤ) ≤ n → ∀ i, 0 < (L i).eval n

/-- The weight envelope can be taken to be the supremum over positive inputs. -/
def affineCutoffErrorStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence)
    (_hf : ∀ i, OneBounded (f i)) (ψ : ArithmeticSequence) (M : ℝ)
    (_hψ : ∀ n : ℕ, 0 < n → ‖ψ n‖ ≤ M) (X : ℝ) (_hX : 0 < X),
    ‖positiveAffinePrefixAverage X L f ψ -
      (∑ n ∈ (prefixIndices X).filter (fun n => affineCutoff L ≤ n),
        ψ n * ∏ i, f i ((L i).eval n).toNat) / (X : ℂ)‖ ≤
      ((affineCutoff L - 1 : ℕ) : ℝ) * M / X

/-- A divisor identity on positive naturals applies also to an exact positive
quotient of a positive affine argument. Taking the divisor to be one covers
the affine argument itself. -/
def affineDivisorExpansionStatement : Prop :=
  ∀ (L : AffineForm) (b h v : ArithmeticSequence),
    (∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d)) →
    ∀ (n m : ℤ) (q : ℕ), 0 < (L.eval n) → 0 < q → (q : ℤ) * m = L.eval n →
      0 < m ∧ zeroExtend b m = ∑ d ∈ m.toNat.divisors, h d * v (m.toNat / d)

end PositiveCutoffSpec

end OrdinaryV89
