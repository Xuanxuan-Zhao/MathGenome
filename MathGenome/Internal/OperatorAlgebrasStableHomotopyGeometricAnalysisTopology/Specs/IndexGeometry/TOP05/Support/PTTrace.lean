import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTCoordinates

noncomputable section
open scoped OnePoint
namespace IndexGeometry.TOP05.PTTraceSpec
open BordismSpec StructuredZeroSpec

/-- Both collapses are expressed in the same finite coordinates.
Collapse includes the equalities transporting the cycle data. -/
def trace : Prop :=
  ∀ {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    {T : Trace G n K} {A B : Cycle G n K}, G ≠ .framed → 0 < T.r →
    Collar T A 0 → Collar T B 1 →
    ∀ {r q d : ℕ} {f g : Map G r q d K}, Collapse A f → Collapse B g →
      f.f.HomotopicRel g.f {∞}

def deformation : Prop :=
  ∀ {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    {A B : Cycle G n K}, G ≠ .framed → 0 < A.r → Deformation A B →
    ∀ {r q d : ℕ} {f g : Map G r q d K}, Collapse A f → Collapse B g →
      f.f.HomotopicRel g.f {∞}

end IndexGeometry.TOP05.PTTraceSpec
