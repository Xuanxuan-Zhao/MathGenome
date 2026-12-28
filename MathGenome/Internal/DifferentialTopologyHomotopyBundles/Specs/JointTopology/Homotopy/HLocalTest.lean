import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HStageData
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCG

open P202.Cellular P202Specs.Topology
universe u v
namespace JointTopology.Homotopy.HLocalTest.Spec
open HCG.Spec

/-- Locality in the Postnikov coefficient change lemma. -/
def locality : Prop :=
  ∀ (B : Type v) [CommRing B] {Y : Type u} [TopologicalSpace Y]
    [CWStructure Y] [SimplyConnectedSpace Y] (y : Y) (hy : y ∈ skeleton Y 0),
    HStageData.Spec.localityCriterion B y hy →
    ∀ {U V : Type u} [TopologicalSpace U] [TopologicalSpace V]
      [CWStructure U] [CWStructure V] [ConnectedSpace U] [ConnectedSpace V]
      {a : U} {b : V}, a ∈ skeleton U 0 → b ∈ skeleton V 0 →
      ∀ f : PointedMap U V a b, HLocalData.Spec.homologyEquivalence B f →
        ∃ F : basedClasses b y → basedClasses a y,
          Function.Bijective F ∧ ∀ g : basedMap b y,
            F (Quotient.mk (basedSetoid b y) g) =
              Quotient.mk (basedSetoid a y)
                ⟨g.val.comp f.map, (congrArg g.val f.point).trans g.property⟩

end JointTopology.Homotopy.HLocalTest.Spec
