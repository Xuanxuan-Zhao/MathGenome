import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData

namespace A056.PerimeterStationaritySpec

def stationary : Prop :=
  ∀ {n m : ℕ} {U s : Set (E n)}, MinimizesPerimeter U s →
    ∀ {V : Varifold U m}, V.IsUnitBoundary s → V.Stationary

def similarity : Prop :=
  ∀ {n : ℕ} {U s : Set (E n)}, MinimizesPerimeter U s →
    ∀ (b : E n) (Q : E n ≃ₗᵢ[ℝ] E n) {r : ℝ}, 0 < r →
    let f := fun x => b + r • Q x
    MinimizesPerimeter (f '' U) (f '' s)

end A056.PerimeterStationaritySpec
