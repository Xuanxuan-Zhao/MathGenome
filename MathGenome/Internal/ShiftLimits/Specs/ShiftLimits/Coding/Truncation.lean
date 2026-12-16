import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineTruncate
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter OrdinaryV89
open scoped BigOperators ComplexConjugate Topology

namespace ShiftLimits.Coding.Truncation.Specs

def phaseExpansion : Prop :=
  ∀ (L : AffineForm) (b h v : ArithmeticSequence),
    CompletelyMultiplicative v → (∀ m : ℕ, 0 < m → ‖v m‖ = 1) →
    (∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d)) →
    ∀ n : ℤ, 0 < L.eval n →
      b (L.eval n).toNat =
        v (L.eval n).toNat * ∑ d ∈ (L.eval n).toNat.divisors, h d * conj (v d)

def coefficientPeriodic : Prop :=
  ∀ (L : AffineForm) (h v : ArithmeticSequence) (D : ℕ),
    BoundedPeriodic (truncatedAffineCoefficient L h v D)

def truncationError : Prop :=
  ∀ (L : AffineForm) (b h v : ArithmeticSequence),
    CompletelyMultiplicative v → (∀ m : ℕ, 0 < m → ‖v m‖ = 1) →
    (∀ m : ℕ, 0 < m → b m = ∑ d ∈ m.divisors, h d * v (m / d)) →
    Summable (fun d : ℕ => ‖h d‖ / (d : ℝ)) →
    ∀ (D N : ℕ), 1 ≤ D → 0 < N →
    ∀ S : Finset ℕ, S ⊆ prefixIndices (N : ℝ) → (∀ n ∈ S, 0 < L.eval n) →
      (∑ n ∈ S, ‖b (L.eval n).toNat -
          v (L.eval n).toNat * truncatedAffineCoefficient L h v D n‖) / (N : ℝ) ≤
        ((L.a : ℝ) + (L.c.natAbs : ℝ) / N) *
          (∑' d : ℕ, if D < d then ‖h d‖ / (d : ℝ) else 0)

def weightedTruncation : Prop :=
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
          (∑ n ∈ (prefixIndices (N : ℝ)).filter (fun n : ℕ => ∀ i, 0 < (L i).eval n),
            ‖ψ n * (∏ i, b i ((L i).eval n).toNat) -
              ψD n * (∏ i, v i ((L i).eval n).toNat)‖) / (N : ℝ) ≤ ε

def cToE : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b →
    LocalUniformity.CoprimeMultiplicative b → C b → E b

/-- Condition (E) with the source's zero convention applied to every factor. -/
def cToEWithZeroFactors : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (b : Fin k → ArithmeticSequence),
    (∀ i, OneBounded (b i)) → (∀ i, LocalUniformity.CoprimeMultiplicative (b i)) →
    C (b ⟨0, Nat.zero_lt_of_lt hk⟩) →
    ∀ L : Fin k → AffineForm, Function.Injective (fun i => (L i).ratio) →
      Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (fun n => affineProduct L b n))
        atTop (𝓝 (0 : ℂ))

end ShiftLimits.Coding.Truncation.Specs
