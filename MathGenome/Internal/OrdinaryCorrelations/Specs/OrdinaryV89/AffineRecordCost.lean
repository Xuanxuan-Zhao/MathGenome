import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates

open Filter MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.AffineRecordCostSpec

open AffineRecords AffineModelSpec CodingModelSpec AffineRecordCodeSpec
open AffineCentreSpec AffineGatesSpec

/-- The recording probability of any one address, under the rescaled prefix. -/
def recordingProbabilityStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r)
    (lambda₀ Y : ℝ) (B T₀ : Cutoff),
    AffineGroupsSpec.readingsBelow R.forms Y →
    ∀ (l : Fin r) (j : ℤ),
      (A.prefixModel.M (scaledCutoff B T₀)).real {y | RecordsAt R lambda₀ Y l j y} =
        countTail (primeWindow lambda₀ Y) (productLength Y + extraCount lambda₀)

/-- Conditional entropy costs a bounded number of nats per recorded reading in expectation. -/
def entropyBoundStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r),
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda₀ Y : ℝ) (B T₀ : Cutoff) (q₀ : ℕ+) (F₀ : ℝ),
        AffineGroupsSpec.readingsBelow R.forms Y →
        Covers (primeWindow lambda₀ Y) q₀ F₀ →
        ∀ n : ℕ, K₀ R lambda₀ Y B T₀ n F₀ ≤
          C * ((n : ℝ) + T₀.val + 1) *
            countTail (primeWindow lambda₀ Y) (productLength Y + extraCount lambda₀)

/-- After the reading family is fixed, sufficiently large cutoffs give the entropy
part of the initial weighted code. -/
def eventualEntropyStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {r : ℕ} (R : ReadingFamily A r)
    (B : Cutoff) (q₀ : ℕ+) (η : ℝ), 0 < η → η < 1 / 10 →
    ∃ L : ℝ, 10 < L ∧ ∀ lambda₀ : ℝ, L ≤ lambda₀ → ∀ c : ℝ, 0 < c →
      ∀ᶠ Y in atTop, ∀ T₀ : Cutoff, intervalMassBound c lambda₀ Y T₀.val →
        ∀ F₀ : ℝ, Covers (primeWindow lambda₀ Y) q₀ F₀ →
          ∀ᶠ n : ℕ in atTop,
            let K := productLength Y
            let E := divisorSet (primeWindow lambda₀ Y) K T₀.val
            let M₀ := weightCap E K (cutoffCount lambda₀)
            0 < n ∧ M₀ * (K₀ R lambda₀ Y B T₀ n F₀ + 1) / (n : ℝ) ≤ η

end OrdinaryV89.AffineRecordCostSpec
