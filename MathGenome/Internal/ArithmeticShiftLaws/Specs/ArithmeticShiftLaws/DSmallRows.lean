import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DTwoScaleData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.MarkedRowDescent

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Topology

namespace ArithmeticShiftLaws.DSmallRowsSpec

open OrdinaryV89 (K IntegerSequence)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open OrdinaryV89.AffineRecords (Factors residueWeight)
open ComplexShiftLimits.Companion.ArrayProjectionSpec (shiftedReading)
open ComplexShiftLimits.Companion.MarkedRowDescentSpec (markedMean)
open ACubeDataSpec (blockGowersValue)
open DTwoScaleDataSpec

/-- Average the marked mixed cube sums over the small primes and the blocks
of the same predicted word. Only the empty vertex uses the projected reading. -/
def smallPrimeRowsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}
    (hk : 2 ≤ k) (e : K ≃ᵐ Circle)
    {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
    {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
    (D : ∀ n, VectorPrediction A d₀ B (P n) (J n) (ν n)) (M : ℕ → ℕ+),
    Successful e D M →
    Tendsto (fun n =>
      Complex.ofReal (∫ x, (∑ b : Fin (J n).val,
          blockGowersValue k (P n).val
            (zeroExtendWord (firstBlock (D n) (by omega) x b)) ^ (2 ^ k : ℕ)) /
          ((J n).val : ℝ) ∂law A (P n) (ν n)) -
        ∫ x, primeMean ℂ (smallPrimes B (P n)) (fun r =>
          (1 / ((J n).val : ℂ)) * ∑ b : Fin (J n).val,
            markedMean e A ⟨0, by omega⟩ (P n) ⟨r.val, r.property.pos⟩
              (b.val * (P n).val) x.1 (zeroExtendWord (firstBlock (D n) (by omega) x b)))
          ∂law A (P n) (ν n)) atTop (𝓝 0)

/-- The expected absolute marked mean on each block and each small-prime row.
The other word can depend measurably on the entire sample. -/
def expectedMarkedBoundStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
      {Aux : Type} [MeasurableSpace Aux] (ν : Measure Aux) [IsProbabilityMeasure ν]
      (B : ℕ) (P J : ℕ+) (r : Nat.Primes) (b : Fin J.val),
      ∀ hB : AdmissibleB B, r ∈ smallPrimes B P →
      ∀ (m : ℕ), 1 ≤ m → 4 * m ≤ B →
      ∀ G : Sample k Aux → IntegerSequence,
        (∀ i, AEMeasurable (fun x => G x i) (law A P ν)) →
        (∀ᵐ x ∂law A P ν, ∀ i, 0 ≤ i → i < (P.val : ℤ) → ‖G x i‖ ≤ 1) →
        let j : Fin k := ⟨0, by omega⟩
        (∫ x, ‖markedMean e A j P ⟨r.val, r.property.pos⟩ (b.val * P.val) x.1 (G x)‖
            ∂law A P ν) ≤
          C₁ * (4 * A.prefixModel.toPrefixData.expectation
            ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
            (fun y => blockGowersValue k m (fun i => shiftedReading e A j i y)) +
            C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)

/-- The lower bound on the original prefix laws, with constants uniform in the
dyadic separation and the short window length. -/
def transferBandStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (h : Fin k → ℤ) (d₀ : ℕ+),
        Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
        ∃ C : ℝ, 0 < C ∧
          ∀ {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
            (d : CorrelationData k) (γ : ℂ),
            d.shifts = h → d.period = d₀ →
            A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
              (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
                ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (d.shifts j) y) = γ →
            γ ≠ 0 →
            let c := (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ)
            0 < c ∧ ∀ (B : ℕ) (hB : AdmissibleB B) (m : ℕ), 1 ≤ m → 4 * m ≤ B →
              c ≤ C₁ * (4 * A.prefixModel.toPrefixData.expectation
                ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
                (fun y => blockGowersValue k m
                  (fun i => shiftedReading e A ⟨0, by omega⟩ i y)) +
                C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)

end ArithmeticShiftLaws.DSmallRowsSpec
