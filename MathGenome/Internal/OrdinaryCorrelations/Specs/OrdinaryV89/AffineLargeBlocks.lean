import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeCorrelation
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.AffineLargeBlocksSpec

open AffineRecords AffineModelSpec AffinePredictionSpec AffineLargeCorrelationSpec

noncomputable section

/-- The expected uniform block mean of the (r)th power of the order-(k)
interval Gowers norm of the first predicted component. -/
def blockMoment {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (r : ℕ) : ℝ :=
  ∫ x, (∑ b : Fin J.val,
    blockGowers k P.val (zeroExtendWord (firstBlock D hk x b)) ^ r) / (J.val : ℝ)
    ∂law A P ν

def blockMomentType := ∀ {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
    {A : Model v} {d₀ : ℕ+} {B : ℕ} {P J : ℕ+} {ν : Measure Aux},
    VectorPrediction A d₀ B P J ν → 0 < k → ℕ → ℝ

/-- The quantitative full-mean estimate and (dense). The same constant works
for all scale separations, predictions, models and weights of the given period. -/
def largeBlocksStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℤ) (d₀ : ℕ+),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ (C : ℝ) (P₀ : ℕ), 0 < C ∧
      ∀ {v : Factors k} (A : Model v) (d : CorrelationData k),
        d.shifts = h → d.period = d₀ →
        (∀ {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
          (D : VectorPrediction A d.period B P J ν), P₀ ≤ P.val →
          ‖fullCorrelation d D‖ ≤ C * blockMoment D (by omega : 0 < k) 1) ∧
        ∀ (B : ℕ), AdmissibleB B →
          ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
            (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
            (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n))
            (M : ℕ → ℕ+) (γ : ℂ),
            correlation A d = γ → γ ≠ 0 →
            Tendsto (fun n => (P n).val) atTop atTop →
            Tendsto (fun n => (J n).val) atTop atTop →
            (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
              (conditionalMessageSupport (D n).context x).card ≤ (M n).val) →
            Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val)) atTop (𝓝 0) →
            Tendsto (fun n => combinedError (D n)) atTop (𝓝 0) →
            0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
              (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
                liminf (fun n => blockMoment (D n) (by omega : 0 < k) (2 ^ k)) atTop

end

end OrdinaryV89.AffineLargeBlocksSpec
