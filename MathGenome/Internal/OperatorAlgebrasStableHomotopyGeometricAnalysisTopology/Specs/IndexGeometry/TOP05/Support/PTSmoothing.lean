import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PTTrace

noncomputable section
open scoped OnePoint
namespace IndexGeometry.TOP05.PTSmoothingSpec
open BordismSpec Result41Spec StructuredZeroSpec

def recovery : Prop :=
  ∀ {G : StructureGroup} {n : ℕ} {K : TopCat.{0}} [CompactSpace K] [T2Space K]
    (A : Cycle G n K), G ≠ .framed → 0 < A.r →
    ∀ f : Map G A.r A.q A.d K, Collapse A f →
      ∃ (g : Map G A.r A.q A.d K) (B : Cycle G n K),
        Regular g ∧ f.f.HomotopicRel g.f {∞} ∧ Extracts g B ∧ cls B = cls A

end IndexGeometry.TOP05.PTSmoothingSpec
