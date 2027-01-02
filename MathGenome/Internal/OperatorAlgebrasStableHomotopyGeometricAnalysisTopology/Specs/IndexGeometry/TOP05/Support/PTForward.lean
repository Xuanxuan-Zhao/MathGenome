import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_4

namespace IndexGeometry.TOP05.PTForwardSpec
open BordismSpec Result41Spec StructuredZeroSpec Result44Spec

def forward : Prop :=
  ∀ (G : StructureGroup) (hg : G ≠ .framed) (n : ℕ) (X : TopCat.{0}) [T2Space X],
    ∃ c : Classes G n X → Stem G n X,
      ∀ (K : Labels) (i : C(K.K,X)) (A : Cycle G n K.K), 0 < A.r →
        (∃ f : Map G A.r A.q A.d K.K, Collapse A f) ∧
        ∀ f : Map G A.r A.q A.d K.K, Collapse A f →
          c (cls (relabel i A)) = entry ⟨K,i,A.r,A.q,A.d,A.size,
            ⟨hg,A.fits,A.unitaryStage⟩,f⟩

end IndexGeometry.TOP05.PTForwardSpec
