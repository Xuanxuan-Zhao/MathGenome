import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.FiberData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData

open MeasureTheory Function
open scoped ENNReal NNReal
namespace A056.RegularCoareaSpec

def statement : Prop :=
  ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
  ∀ {U S : Set (E n)} {f : E n → E k}, IsOpen U → LocallyLipschitzOn U f →
  S ⊆ (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Surjective (fderiv ℝ f x)} →
  NullMeasurableSet S (euclideanVolume n) →
  (∫⁻ x in S, rowJacobianAtENNReal f x ∂euclideanVolume n) =
    (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) ∧
  ∀ y, ∃ (D : ℕ → Set (E (n-k))) (g : ℕ → E (n-k) → E n),
    (∀ i, LipschitzOnWith 2 (g i) (D i)) ∧ fiber S f y = ⋃ i, g i '' D i

end A056.RegularCoareaSpec
