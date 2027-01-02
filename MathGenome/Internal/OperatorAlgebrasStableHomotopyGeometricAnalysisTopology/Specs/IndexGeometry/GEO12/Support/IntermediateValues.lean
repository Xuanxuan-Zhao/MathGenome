import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CylinderCompact

open MeasureTheory Set
namespace Specs.IndexGeometry.GEO12.IntermediateValues
open _root_.IndexGeometry.GEO12.WeakCylinders

/-- The normalized cylinders of D04.A09, with terminal time and spatial center zero. -/
def intermediateValues : Prop :=
  ∀ (n : ℕ) (l L D a b : ℝ), 0 < a → 0 < b →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : Diffusion n) (B : Field n) (u : Scalar n),
      Subsolution (Q (3/2) 0) l L D A B u →
      (∀ᵐ z ∂measureOn (Q (3/2) 0), u z ∈ Icc (0 : ℝ) 1) →
      ENNReal.ofReal a ≤ measureOn (Ioo (-2) (-1) ×ˢ Metric.ball (0 : Space n) 1)
        {z | u z = 0} →
      ENNReal.ofReal b ≤ measureOn (Q 1 0) {z | 1/2 ≤ u z} →
      ENNReal.ofReal δ ≤ measureOn (Q (3/2) 0) {z | 0 < u z ∧ u z < 1/2}

end Specs.IndexGeometry.GEO12.IntermediateValues
