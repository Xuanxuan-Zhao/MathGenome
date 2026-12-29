import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RegularCoarea
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal
namespace A056.CoareaSpec

/-- The domain measure is J_k(Df) dx on U. This also permits arbitrary
modifications on the zero-Jacobian stratum. -/
def statement : Prop :=
  ∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
  ∀ {U : Set (E n)} {f : E n → E k}, IsOpen U → LocallyLipschitzOn U f →
  let μ := ((euclideanVolume n).restrict U).withDensity (rowJacobianAtENNReal f)
  let d : ℝ := ↑(n-k)
  (∀ g : E n → ℝ≥0∞, AEMeasurable g μ →
    (∀ᵐ y ∂euclideanVolume k, AEMeasurable g ((H d).restrict (fiber U f y))) ∧
    AEMeasurable (sliceLIntegral d U f g) (euclideanVolume k) ∧
    (∫⁻ x, g x ∂μ) = ∫⁻ y, sliceLIntegral d U f g y ∂euclideanVolume k) ∧
  (∀ᵐ y ∂euclideanVolume k, ∃ (D : ℕ → Set (E (n-k))) (p : ℕ → E (n-k) → E n),
    (∀ i, LipschitzOnWith 2 (p i) (D i)) ∧
    (⋃ i, p i '' D i) ⊆ fiber U f y ∧
    H d (fiber U f y \ ⋃ i, p i '' D i) = 0) ∧
  (∀ g : E n → ℝ, Integrable g μ →
    (∀ᵐ y ∂euclideanVolume k, Integrable g ((H d).restrict (fiber U f y))) ∧
    Integrable (sliceIntegral d U f g) (euclideanVolume k) ∧
    (∫ x, g x ∂μ) = ∫ y, sliceIntegral d U f g y ∂euclideanVolume k)

end A056.CoareaSpec
