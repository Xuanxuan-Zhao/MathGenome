import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.UniformSphere
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace
namespace A056.DirectionTrichotomySpec

/-- In U = Wᗮ the projection onto (W + ℝe)ᗮ subtracts the component along e.
The affine fiber condition says the U-coordinate lies in ℝe. -/
def directionTrichotomy : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ A : Set (E n), IsCompact A → H m A < ∞ →
    ∀ (x : E n) (δ : ℝ), 0 < δ → ∀ W : Submodule ℝ (E n),
    Module.finrank ℝ ↥Wᗮ = m + 1 →
    let σ : Measure (sphere (0 : ↥Wᗮ) 1) := H m
    let y := fun z => Wᗮ.orthogonalProjectionOnto (z - x)
    ∀ᵐ e ∂((σ univ)⁻¹ • σ),
      limsup (fun s : ℝ => ⨆ r ∈ Ioo 0 δ,
        H m {z ∈ A ∩ ball x r | ‖y z - ⟪e.val, y z⟫_ℝ • e.val‖ < s * ‖y z‖} /
          (ENNReal.ofReal r * ENNReal.ofReal s) ^ m) (𝓝[>] 0) ∈ ({0, ∞} : Set ℝ≥0∞) ∨
      ∃ z ∈ A ∩ ball x δ, z ≠ x ∧ ∃ a : ℝ, y z = a • e.val

end A056.DirectionTrichotomySpec
