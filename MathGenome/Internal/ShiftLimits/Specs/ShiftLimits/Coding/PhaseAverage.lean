import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePhaseAverage

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.Coding.PhaseAverageSpec

open OrdinaryV89.AffineRecords OrdinaryV89.AffineModelSpec
open OrdinaryV89.AffinePredictionSpec OrdinaryV89.AffinePhaseAverageSpec

/-- Equation (phasefinal) of §28. At each scale the arrays use the background
and the actual message. The product-uniform phase law is conditional on the
background, as specified by `PredictionContext`. -/
def phaseAverageStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (A : Model v) (d₀ : ℕ+) (B : ℕ), AdmissibleB B →
    ∀ (Aux : ℕ → Type) [∀ n, MeasurableSpace (Aux n)]
      (P J : ℕ → ℕ+) (ν : ∀ n, Measure (Aux n))
      (C : ∀ n, PredictionContext A d₀ B (P n) (ν n))
      (F : ∀ n, Arrays (C n) (J n)) (M : ℕ → ℕ+),
      Tendsto (fun n => (P n).val) atTop atTop →
      Tendsto (fun n => (J n).val) atTop atTop →
      (∀ n, ∀ᵐ x ∂law A (P n) (ν n),
        (conditionalMessageSupport (C n) x).card ≤ (M n).val) →
      Tendsto (fun n => Real.log (M n).val / ((P n).val / Real.log (P n).val))
        atTop (𝓝 0) →
      (∃ R : ℝ, ∀ n, ∀ᵐ x ∂law A (P n) (ν n), ∀ p i,
        ‖(F n).value ((C n).message x) x p i‖ ≤ R) →
      ∀ large : Bool,
        Tendsto (fun n =>
          ∫ x, ‖primeMean ℂ (if large then largePrimes (P n) else smallPrimes B (P n))
            (fun p =>
              rowMean ℂ (P n) (J n) p (A.prefixModel.z x.1)
                ((F n).value ((C n).message x) x p) -
              intervalMean ℂ (P n) (J n) ((F n).value ((C n).message x) x p))‖
            ∂law A (P n) (ν n)) atTop (𝓝 0)

end ShiftLimits.Coding.PhaseAverageSpec
