import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Gauge

open scoped Matrix
open IndexGeometry.GEO12 IndexGeometry.GEO12.Gauge

namespace Specs.IndexGeometry.GEO12

/-- In any unitary trivialization on an open set, of arbitrary rank.
The transformed connection is specified by all its tangent components. -/
def curvatureCovarianceBianchi : Prop :=
  ∀ {M : Manifold} {r : ℕ} {U : Set M}, IsOpen U →
  ∀ A : Form M r 1, Potential U A →
    ∃ F : Form M r 2, Curvature U A F ∧
      (∀ x ∈ U, ∀ v, F x v = exteriorD A x v + wedge A A x v) ∧
      (∀ g : M → Mat r, FrameChange U g →
        ∃ B : Form M r 1, (∀ x ∈ U, ∀ v, part B x v = transform A g x v) ∧
          ∀ x ∈ U, ∀ u v, curvatureAt B x u v = (g x)ᴴ * F x ![u,v] * g x) ∧
      (∀ x ∈ U, ∀ v, dA A F x v = 0)

end Specs.IndexGeometry.GEO12
