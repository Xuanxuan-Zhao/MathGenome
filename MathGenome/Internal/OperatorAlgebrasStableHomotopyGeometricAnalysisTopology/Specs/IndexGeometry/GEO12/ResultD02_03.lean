import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeGain

open MeasureTheory P201Specs
open scoped ContDiff Matrix.Norms.Operator
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.WeakGaugeGain

/-- D02.03. Interior smoothness means a smooth representative of the Sobolev class. -/
def weakCoulombSmoothType : Prop :=
  ∀ {Ω : Domain 4} {r : ℕ} (G : StructureGroup r) (m : MetricField)
    (a : I → Coeff Ω 2 r 1), MetricOn Ω m → WeakCoulomb G m a → WeakYangMills G m a →
    ∃ b : X → I → Mat r, ContDiffOn ℝ ∞ b (Ω : Set X) ∧
      (∀ x ∈ Ω, ∀ i, b x i ∈ G.lie) ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i, b x i = value (a i) x

end Specs.IndexGeometry.GEO12
