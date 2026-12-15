import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffinePhaseAverageSpec

open AffinePredictionSpec AffineModelSpec AffineRecords

noncomputable section

/-- The two families in Section 20, with the larger primes selected by `true`. -/
def primeFamily (B : ℕ) (P : ℕ+) (large : Bool) : Finset Nat.Primes :=
  if large then largePrimes P else smallPrimes B P

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

/-- A decoder for the array at each prime and hypothetical message. -/
structure Arrays (C : PredictionContext A d₀ B P ν) (J : ℕ+) where
  value : Fin C.messageCount.val → Sample k Aux → Nat.Primes → Fin (P * J).val → ℂ
  measurable_value : ∀ m p i, Measurable[C.background] (fun x => value m x p i)

def error (C : PredictionContext A d₀ B P ν) {J : ℕ+} (F : Arrays C J)
    (large : Bool) : ℝ :=
  ∫ x, ‖primeMean ℂ (primeFamily B P large) (fun p =>
    rowMean ℂ P J p (A.prefixModel.z x.1) (F.value (C.message x) x p) -
      intervalMean ℂ P J (F.value (C.message x) x p))‖ ∂law A P ν

/-- Equation (phasefinal), under the background and message hypotheses of
the simultaneous vector prediction. The arrays may depend on the actual
message, and the auxiliary draw may vary with the scale. The rate is for an
almost sure bound on the number of conditionally possible labels. -/
def phaseAverageStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ), AdmissibleB B →
    ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (C : ∀ n, PredictionContext A d₀ B (P n) (ν n))
      (F : ∀ n, Arrays (C n) (J n)) (M : ℕ → ℕ+),
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n), (conditionalMessageSupport (C n) x).card ≤ (M n).val) →
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
      (∃ R : ℝ, ∀ n, ∀ᵐ x ∂law A (P n) (ν n), ∀ p i, ‖(F n).value ((C n).message x) x p i‖ ≤ R) →
      ∀ large : Bool, Tendsto (fun n => error (C n) (F n) large) atTop (𝓝 0)

end

end OrdinaryV89.AffinePhaseAverageSpec
