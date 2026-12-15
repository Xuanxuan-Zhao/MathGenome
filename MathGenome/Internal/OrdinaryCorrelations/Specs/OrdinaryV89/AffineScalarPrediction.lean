import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode

open Filter MeasureTheory
open scoped Topology

namespace OrdinaryV89.AffineScalarPredictionSpec

open AffineRecords AffineModelSpec AffinePredictionSpec

noncomputable section

variable {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}

/-- Scalar prediction at the two prime scales on an independent product sample. -/
structure ScalarPrediction (A : Model v) (d₀ : ℕ+) (B : ℕ) (P J : ℕ+) where
  Aux : Type
  [auxiliarySpace : MeasurableSpace Aux]
  auxiliaryLaw : Measure Aux
  context : PredictionContext A d₀ B P auxiliaryLaw
  decode : Fin context.messageCount.val → Sample k Aux → Fin (P * J).val → ℝ
  decode_measurable : ∀ m i, Measurable[context.background] (fun x => decode m x i)
  decode_bounded : ∀ m x i, |decode m x i| ≤ 1

attribute [instance] ScalarPrediction.auxiliarySpace

variable {P J : ℕ+}

/-- The same real word is evaluated on both families. -/
def combinedError (O : AffineRecordCodeSpec.Observable A)
    (D : ScalarPrediction A d₀ B P J) : ℝ :=
  let δ := fun x : Sample k D.Aux => fun i : Fin (P * J).val =>
    |O.V (CodingObservableSpec.shift A.prefixModel (i.val : ℤ) x.1) -
      D.decode (D.context.message x) x i|
  (∫ x, primeMean ℝ (largePrimes P) (fun q =>
    rowMean ℝ P J q (A.prefixModel.z x.1) (δ x)) ∂law A P D.auxiliaryLaw) +
  (∫ x, primeMean ℝ (smallPrimes B P) (fun r =>
    rowMean ℝ P J r (A.prefixModel.z x.1) (δ x)) ∂law A P D.auxiliaryLaw)

/-- The scalar step in the proof of simultaneous vector prediction. -/
def scalarPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} (O : AffineRecordCodeSpec.Observable A)
    (d₀ : ℕ+) (B : ℕ), AdmissibleB B →
    ∃ (N P₀ P J : ℕ → ℕ+) (D : ∀ n, ScalarPrediction A d₀ B (P n) (J n))
        (c C K : ℝ),
      0 < c ∧ 0 < C ∧ 0 < K ∧
      (∀ n,
        (∃ b : ℕ, (P₀ n).val = 2 ^ b) ∧
        c * Real.log (N n).val ^ 5 ≤ Real.log (P₀ n).val ∧
        Real.log (P₀ n).val ≤ C * Real.log (N n).val ^ 5 ∧
        (P n).val = B * (P₀ n).val ∧
        (J n).val = (N n).val.sqrt / B ∧
        (A.prefixModel.toPrefixData.lowPrimeInformation (N n).val).comap
          (Prod.fst : Sample k (D n).Aux → PositiveRecord k) ≤ (D n).context.background ∧
        Real.log (D n).context.messageCount.val ≤
          K * (P n).val * ((N n).val : ℝ) ^ (-12 : ℝ)) ∧
      Tendsto (fun n => (N n).val) atTop atTop ∧
      Tendsto (fun n => (P n).val) atTop atTop ∧
      Tendsto (fun n => (J n).val) atTop atTop ∧
      Tendsto (fun n => ((P₀ n).val * (N n).val.sqrt : ℝ) / ((P n * J n).val : ℝ))
        atTop (𝓝 1) ∧
      Tendsto (fun n => messageRate (D n).context) atTop (𝓝 0) ∧
      Tendsto (fun n => combinedError O (D n)) atTop (𝓝 0)

/-- Deleting a terminal segment of a nonnegative word only changes the row sum
by deletion of terms and the ratio of the old length to the new length. -/
def truncateRowStatement : Prop :=
  ∀ (L L' s : ℕ+) (h : L'.val ≤ L.val) (z : ProfiniteInt)
    (F : Fin L.val → ℝ), (∀ i, 0 ≤ F i) →
    letI : NeZero L.val := ⟨L.property.ne'⟩
    letI : NeZero L'.val := ⟨L'.property.ne'⟩
    letI : NeZero s.val := ⟨s.property.ne'⟩
    CodingRowsSpec.rowAverage ℝ L'.val s.val z (F ∘ Fin.castLE h) ≤
      ((L.val : ℝ) / L'.val) * CodingRowsSpec.rowAverage ℝ L.val s.val z F

end
end OrdinaryV89.AffineScalarPredictionSpec
