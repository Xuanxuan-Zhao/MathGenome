import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open MeasureTheory Filter
open scoped ENNReal
namespace A056

def bvVariationSpec : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ {u : E n → ℝ}, L1Loc Ω u →
    (IsBVLoc Ω u ↔ ∃ μ, RepresentsGradient Ω u μ) ∧
    (∀ μ, RepresentsGradient Ω u μ →
      IsRadon μ.variation ∧
      (∃ σ : Ω → E n, Measurable σ ∧ (∀ᵐ x ∂μ.variation, ‖σ x‖ = 1) ∧
        ∀ W, μ.val W = (μ.variation.restrict W.val).withDensityᵥ σ) ∧
      ∀ U, IsOpen U → U ⊆ Ω → bvVariation u U = μ.variation (Subtype.val ⁻¹' U)) ∧
    ∀ v, TendstoL1Loc Ω v u → ∀ U, IsOpen U → U ⊆ Ω →
      bvVariation u U ≤ liminf (fun j => bvVariation (v j) U) atTop

end A056
