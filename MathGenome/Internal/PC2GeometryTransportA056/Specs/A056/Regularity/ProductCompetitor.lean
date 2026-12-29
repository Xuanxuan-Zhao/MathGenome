import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.BVProduct

open MeasureTheory
namespace A056.ProductCompetitor

def spec : Prop :=
  ∀ {n k : ℕ} (L : Submodule ℝ (E n)) (J : E k ≃ₗᵢ[ℝ] ↥Lᗮ)
    (s : Set (E n)) (t : Set (E k)), GloballyMinimizesPerimeter s →
    characteristic s =ᵐ[volume] characteristic t ∘ BVProduct.projection L J →
    GloballyMinimizesPerimeter t

end A056.ProductCompetitor
