import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoConnected
noncomputable section
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains (Pair)
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
namespace JointTopology.Homotopy.HSerreCoComponents
open HSerreCoBasis HAttachBoundary
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open HSerreCoConnected
def Expected.components : Prop :=
  ∀ (r : pairsType.{0,v,u}) (η : Generators), (∀ n, HLayer.Fundamental n (η n)) →
    ∃ A : ∀ (X : TopCat.{u}) [CWStructure X] (L : integral.{v,u} X),
      Cellular r η X L,
    ∀ (X Y : TopCat.{u}) [CWStructure X] [CWStructure Y]
      (L : integral.{v,u} X) (K : integral.{v,u} Y),
      (A X L).maps (A Y K)
end JointTopology.Homotopy.HSerreCoComponents
