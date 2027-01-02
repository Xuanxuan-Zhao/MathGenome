import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StructuredZeroCore

open scoped unitInterval OnePoint
namespace IndexGeometry.TOP05.StructuredTraceSpec
open BordismSpec StructuredZeroSpec StructuredZeroCoreSpec FramedCollapseSpec SpaceBridge

def traceOfRegularSlab : Prop :=
  ∀ G r q, Admissible G r q → ∀ (X : TopCat.{0}) [CompactSpace X] [T2Space X]
    n d (f g : Map G r q d X) (A B : Cycle G n X), Regular f → Regular g →
    Extracts f A → Extracts g B → ∀ K, Hom f g K →
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : I, ∀ x,
      (t.val < ε → K (t,x) = f.f x) ∧ (1-ε < t.val → K (t,x) = g.f x)) →
    RegularSlab K → ∃ T, Traces K T ∧ Collar T A 0 ∧ Collar T B 1

end IndexGeometry.TOP05.StructuredTraceSpec
