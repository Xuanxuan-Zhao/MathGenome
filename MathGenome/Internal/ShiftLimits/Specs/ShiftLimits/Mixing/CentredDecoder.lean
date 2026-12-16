import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Centred

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.CentredDecoderSpec

open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffinePublicSpec (Prediction)
open ShiftLimits.VaryingRecordsSpec (Model)


/-- Lemma 28.1 for the general affine model. -/
def simultaneousVectorPredictionStatement : Prop :=
  OrdinaryV89.AffinePublicSpec.simultaneousVectorPredictionStatement

/-- The centred decoder keeps the original context and is measurable for each
hypothetical message in that context's background. -/
def centredDecoderStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} {A : Model k hk} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+}
    {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν),
    (CentredSpec.centrePrediction μ hμ D).context = D.context ∧
    ∀ m j i, Measurable[D.context.background]
      (fun x => (CentredSpec.centrePrediction μ hμ D).decode m x j i)

/-- Translating and dilating the first letter by the same affine map on both
sides of the comparison contracts the discrepancy at each site. -/
def discrepancyLeStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} {A : Model k hk} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+}
    {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val),
    CentredSpec.discrepancy μ hμ D x i ≤ discrepancy D x i

/-- The sum of the expected errors for the two prime families also contracts. -/
def combinedErrorBoundsStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} {A : Model k hk} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+}
    {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A d₀ B P J ν),
    0 ≤ CentredSpec.combinedError μ hμ D ∧
      CentredSpec.combinedError μ hμ D ≤ combinedError D

/-- The common prediction at the two prime scales controls both the original
error and the error measured against the centred projected readings. -/
def simultaneousCentredPredictionStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (B : ℕ),
    AdmissibleB B →
    ∃ (P J : ℕ → ℕ+) (D : ∀ n, Prediction A 1 B (P n) (J n)),
      CentredSpec.PredictionHypotheses A B P J D ∧
      Tendsto (fun n => CentredSpec.combinedError μ hμ (D n).vector) atTop (𝓝 0)

end ShiftLimits.CentredDecoderSpec
