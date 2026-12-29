import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Metric
open scoped ENNReal

namespace A056.BallGlueCoareaSpec

def statement : Prop :=
  ∀ {m : ℕ} {s G : Set (E (m+1))},
    NullMeasurableSet s (euclideanVolume (m+1)) →
    NullMeasurableSet G (euclideanVolume (m+1)) →
    ∀ z : E (m+1),
    let d := fun x => ENNReal.ofReal |characteristic s x - characteristic G x|
    let S := fun r : ℝ => ∫⁻ x in sphere z r, d x ∂H (m : ℝ)
    AEMeasurable S volume ∧
    (∀ᵐ r ∂volume, S r < ∞) ∧
    LocallyIntegrable (fun r => (S r).toReal) volume ∧
    ∀ w : ℝ → ℝ≥0∞, Measurable w →
      (∫⁻ x, w (dist x z) * d x ∂euclideanVolume (m+1)) =
        ∫⁻ r, w r * S r ∂volume

end A056.BallGlueCoareaSpec
