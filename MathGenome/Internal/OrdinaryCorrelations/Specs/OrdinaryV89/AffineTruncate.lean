import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineAbsTail

open scoped BigOperators ComplexConjugate

namespace OrdinaryV89

/-- The finite divisor coefficient, defined using integer divisibility so that
it is periodic even at the indices with nonpositive affine arguments. -/
noncomputable def truncatedAffineCoefficient (L : AffineForm)
    (h v : ArithmeticSequence) (D : ℕ) : ArithmeticSequence :=
  fun n => ∑ d ∈ (Finset.Icc 1 D).filter (fun d : ℕ => (d : ℤ) ∣ L.eval n),
    h d * conj (v d)

namespace AffineTruncateSpec

def truncatedAffineCoefficientType := AffineForm → ArithmeticSequence →
  ArithmeticSequence → ℕ → ArithmeticSequence

def affinePhaseExpansionStatement : Prop :=
  ∀ (L : AffineForm) (b h v : ArithmeticSequence),
    CompletelyMultiplicative v → (∀ m : ℕ, 0 < m → ‖v m‖ = 1) →
    (∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d)) →
    ∀ n : ℤ, 0 < L.eval n →
      b (L.eval n).toNat =
        v (L.eval n).toNat * ∑ d ∈ (L.eval n).toNat.divisors, h d * conj (v d)

def truncatedAffineCoefficientPeriodicStatement : Prop :=
  ∀ (L : AffineForm) (h v : ArithmeticSequence) (D : ℕ),
    BoundedPeriodic (truncatedAffineCoefficient L h v D)

def affineTruncationErrorStatement : Prop :=
  ∀ (L : AffineForm) (b h v : ArithmeticSequence),
    CompletelyMultiplicative v → (∀ m : ℕ, 0 < m → ‖v m‖ = 1) →
    (∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d)) →
    Summable (fun d : ℕ => ‖h d‖ / (d : ℝ)) →
    ∀ (D N : ℕ), 1 ≤ D → 0 < N → ∀ S : Finset ℕ, S ⊆ prefixIndices (N : ℝ) →
      (∀ n ∈ S, 0 < L.eval (n : ℤ)) →
      (∑ n ∈ S, ‖b (L.eval n).toNat -
        v (L.eval n).toNat * truncatedAffineCoefficient L h v D n‖) / (N : ℝ) ≤
      ((L.a : ℝ) + (L.c.natAbs : ℝ) / N) *
        (∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0)

def weightedAffineTruncationStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (b h v : Fin k → ArithmeticSequence),
    (∀ i, OneBounded (b i)) → (∀ i, CompletelyMultiplicative (v i)) →
    (∀ i m, 0 < m → ‖v i m‖ = 1) →
    (∀ i (m : ℕ), 0 < m → b i m = ∑ d ∈ m.divisors, h i d * v i (m / d)) →
    (∀ i, Summable (fun d : ℕ => ‖h i d‖ / (d : ℝ))) →
    ∀ ψ : ArithmeticSequence, BoundedPeriodic ψ → ∀ ε : ℝ, 0 < ε →
      ∃ D : Fin k → ℕ, (∀ i, 1 ≤ D i) ∧
        let ψD : ArithmeticSequence := fun n =>
          ψ n * ∏ i, truncatedAffineCoefficient (L i) (h i) (v i) (D i) n
        BoundedPeriodic ψD ∧ ∀ N : ℕ, 0 < N →
          (∑ n ∈ (prefixIndices (N : ℝ)).filter (fun n : ℕ => ∀ i, 0 < (L i).eval (n : ℤ)),
            ‖ψ n * (∏ i, b i ((L i).eval n).toNat) -
              ψD n * (∏ i, v i ((L i).eval n).toNat)‖) / (N : ℝ) ≤ ε

end AffineTruncateSpec
end OrdinaryV89
