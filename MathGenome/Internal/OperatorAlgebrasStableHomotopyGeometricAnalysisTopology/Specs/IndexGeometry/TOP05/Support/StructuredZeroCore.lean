import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredZero

open Filter Topology
open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredZeroCoreSpec
open BordismSpec StructuredZeroSpec FramedCollapseSpec SpaceBridge

/-- At every hit, the slab map locally extends across the time boundaries
with transverse smooth bundle coordinates and continuous label. -/
def RegularSlab {G : StructureGroup} {r q d : ℕ} {X : TopCat.{0}}
    (K : C(I × S d, Target G r q X)) : Prop :=
  ∀ p : I × V d, Hit (K (p.1, ↑p.2)) →
    ∃ F : V (d+1) → Target G r q X, RegularAt F (Fin.snoc p.2 p.1.val) ∧
      ∀ᶠ y in 𝓝 p, K (y.1, ↑y.2) = F (Fin.snoc y.2 y.1.val)

def extraction : Prop := StructuredZeroSpec.extraction
def stabilization : Prop := StructuredZeroSpec.stabilization

end IndexGeometry.TOP05.StructuredZeroCoreSpec
