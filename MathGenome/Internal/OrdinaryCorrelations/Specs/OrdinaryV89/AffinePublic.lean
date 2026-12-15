import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffinePublicSpec

open AffineModelSpec AffineRecords AffinePredictionSpec

/-- The auxiliary probability space may vary with the scale. -/
structure Prediction {k : ℕ} {v : Factors k} (A : Model v)
    (d₀ : ℕ+) (B : ℕ) (P J : ℕ+) where
  Aux : Type
  [auxiliarySpace : MeasurableSpace Aux]
  auxiliaryLaw : Measure Aux
  vector : VectorPrediction A d₀ B P J auxiliaryLaw

attribute [instance] Prediction.auxiliarySpace

/-- Lemma 20.1, with a common vector word and one message for both prime families. -/
def simultaneousVectorPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ),
    AdmissibleB B →
    ∃ (P J : ℕ → ℕ+) (D : ∀ n, Prediction A d₀ B (P n) (J n)),
      Tendsto (fun n => (P n).val) atTop atTop ∧
      Tendsto (fun n => (J n).val) atTop atTop ∧
      Tendsto (fun n => messageRate (D n).vector.context) atTop (𝓝 0) ∧
      Tendsto (fun n => combinedError (D n).vector) atTop (𝓝 0)

end OrdinaryV89.AffinePublicSpec
