import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The local weak-L¹ moment bound used in the proof of AN06-C05-04. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.SingularIntegrals.WeakMomentSpec

/-- The normalized moment bound with the constant obtained by integrating the
distribution estimate. The extended formulation includes zero and infinite weak size. -/
def LocalWeakL1Moment : Prop :=
  ∀ {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (v : X → F), AEMeasurable (fun x => ‖v x‖) μ →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (E : Set X), MeasurableSet E → 0 < μ E → μ E < ∞ →
      (∫⁻ x in E, ENNReal.ofReal (‖v x‖ ^ δ) ∂μ) / μ E ≤
        ENNReal.ofReal (1 / (1 - δ)) *
          (Interpolation.RearrangementSpec.weakSizeValue μ 1 v / μ E) ^ δ

/-- With finite weak size, the nonnegative moment is integrable on the set
and its ordinary integral satisfies the same normalized bound. -/
def LocalWeakL1MomentReal : Prop :=
  ∀ {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (μ : Measure X) (v : X → F), AEMeasurable (fun x => ‖v x‖) μ →
    Interpolation.RearrangementSpec.weakSizeValue μ 1 v < ∞ →
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
    ∀ (E : Set X), MeasurableSet E → 0 < μ E → μ E < ∞ →
      IntegrableOn (fun x => ‖v x‖ ^ δ) E μ ∧
        (∫ x in E, ‖v x‖ ^ δ ∂μ) / (μ E).toReal ≤
          (1 / (1 - δ)) *
            ((Interpolation.RearrangementSpec.weakSizeValue μ 1 v).toReal / (μ E).toReal) ^ δ

end AN06.SingularIntegrals.WeakMomentSpec
