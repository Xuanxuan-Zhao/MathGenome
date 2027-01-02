import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DoubleTrace

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceSpec
open GEO12 Geometry IntersectionSpec Set Filter
open scoped Manifold ContDiff Topology

def coordinates : Prop :=
  ∀ (d : Data), Generic d → ∀ x ∈ drops d,
    ∃ (n : ℕ) (e : OpenPartialHomeomorph d.X (E n)) (_hex : x ∈ e.source)
      (v : E n) (l : E n →L[ℝ] ℝ) (_hl : l v = 1)
      (A : E n → E n) (U : Set (E n)),
      IsOpen U ∧ e x ∈ U ∧ ContDiffOn ℝ ∞ A U ∧
      fderiv ℝ A (e x) v = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => fderiv ℝ A y v) (e x)) ∧
      ∀ᶠ p : d.X × d.X in 𝓝 (x,x),
        d.f p.1 = d.f p.2 ↔ (∃ t : ℝ, e p.1 - e p.2 = t • v) ∧ A (e p.1) = A (e p.2)

end IndexGeometry.TOP08.DoubleTraceSpec
