import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056

def layerVariationSpec : Prop :=
  ∀ {n : ℕ} {Ω U : Set (E n)} {u : E n → ℝ}, IsOpen Ω → IsBVLoc Ω u →
    IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
    Measurable (fun t : ℝ => perimeter (superlevel Ω u t) U) ∧
    bvVariation u U ≤ ∫⁻ t : ℝ, perimeter (superlevel Ω u t) U

def layerDistanceSpec : Prop :=
  ∀ {n : ℕ} {Ω U : Set (E n)} {u v : E n → ℝ}, MeasurableSet U → U ⊆ Ω →
    AEMeasurable u ((euclideanVolume n).restrict U) →
    AEMeasurable v ((euclideanVolume n).restrict U) →
    (∫⁻ t : ℝ, ∫⁻ x in U, ‖characteristic (superlevel Ω u t) x -
      characteristic (superlevel Ω v t) x‖ₑ ∂euclideanVolume n) =
    ∫⁻ x in U, ‖u x - v x‖ₑ ∂euclideanVolume n

end A056
