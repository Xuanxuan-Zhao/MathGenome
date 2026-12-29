import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open MeasureTheory
open scoped ENNReal ContDiff
namespace A056.SmoothLevelsSpec

def statement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {U : Set (E n)}, IsOpen U → IsCompact (closure U) →
  ∀ {v : E n → ℝ}, ContDiffOn ℝ ∞ v U → MemW11 U v →
  let g := gradient v
  let d : ℝ := ↑(n - 1)
  (∀ᵐ t : ℝ ∂volume,
    let R := {x ∈ U | v x = t ∧ g x ≠ 0}
    H d {x ∈ U | v x = t ∧ g x = 0} = 0 ∧
    perimeter (superlevel U v t) U = H d R ∧ H d R < ⊤ ∧
    ∃ D : LocalVectorMeasure U (E n),
      RepresentsGradient U (characteristic (superlevel U v t)) D ∧
      D.variation.map Subtype.val = (H d).restrict R ∧
      ∀ W : RCOpen U, D.val W = (D.variation.restrict W.val).withDensityᵥ
        (fun x : U => ‖g x.val‖⁻¹ • g x.val)) ∧
  (∫⁻ t : ℝ, perimeter (superlevel U v t) U) =
    ∫⁻ x in U, ENNReal.ofReal ‖g x‖ ∂euclideanVolume n

end A056.SmoothLevelsSpec
