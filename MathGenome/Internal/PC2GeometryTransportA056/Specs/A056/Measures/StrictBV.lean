import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData
import Mathlib.Analysis.Calculus.Gradient.Basic

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace A056

def strictBVSpec : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)}, IsOpen Ω → ∀ {u : E n → ℝ},
    IntegrableOn u Ω → bvVariation u Ω < ⊤ →
    ∃ v : ℕ → E n → ℝ,
      (∀ j, ContDiffOn ℝ ∞ (v j) Ω ∧ MemW11 Ω (v j) ∧
        IntegrableOn (gradient (v j)) Ω ∧ HasWeakGradient Ω (v j) (gradient (v j))) ∧
      Tendsto (fun j => ∫ x in Ω, ‖v j x - u x‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x in Ω, ‖gradient (v j) x‖) atTop (𝓝 (bvVariation u Ω).toReal)

end A056
