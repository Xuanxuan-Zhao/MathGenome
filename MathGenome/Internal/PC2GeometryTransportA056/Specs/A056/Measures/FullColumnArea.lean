import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData

open MeasureTheory
open scoped ENNReal
namespace A056.FullColumnAreaSpec

def fullColumnArea : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
  ∀ {U S : Set (E m)} {f : E m → E n}, IsOpen U → LocallyLipschitzOn U f →
  NullMeasurableSet S (euclideanVolume m) →
  S ⊆ (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Function.Injective (fderiv ℝ f x)} →
  AEMeasurable (fun y => ((fiber S f y).encard : ℝ≥0∞)) (H m) ∧
    (∫⁻ x in S, columnJacobianAtENNReal f x ∂euclideanVolume m) =
      ∫⁻ y, ((fiber S f y).encard : ℝ≥0∞) ∂H m

end A056.FullColumnAreaSpec
