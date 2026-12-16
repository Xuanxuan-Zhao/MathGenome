import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic

open Filter
open scoped Topology

namespace ShiftLimits.Coding.PredictionSpec

open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffinePredictionSpec (AdmissibleB combinedError messageRate)

/-- Lemma 28.1. At each scale a single vector word is decoded from the background
and one finite message. The witness includes the conditional product law of the
two families of phases. The full message alphabet bounds every conditional support. -/
def simultaneousVectorPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ),
    AdmissibleB B →
    ∃ (P J : ℕ → ℕ+)
      (D : ∀ n, OrdinaryV89.AffinePublicSpec.Prediction A d₀ B (P n) (J n)),
      Tendsto (fun n => (P n).val) atTop atTop ∧
      Tendsto (fun n => (J n).val) atTop atTop ∧
      Tendsto (fun n => messageRate (D n).vector.context) atTop (𝓝 0) ∧
      Tendsto (fun n => combinedError (D n).vector) atTop (𝓝 0)

end ShiftLimits.Coding.PredictionSpec
