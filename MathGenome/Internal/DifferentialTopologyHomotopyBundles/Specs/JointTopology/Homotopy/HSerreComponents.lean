import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreConnected
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202.Cellular
open JointTopology.LocalSystems JointTopology.LocalHomology
universe u v
namespace JointTopology.Homotopy.HSerreComponents
open HSerreConnected
open HSerreH HLayer HAttachBoundary HSerreLifts
def Spec.allModels : Prop :=
  ∀ (r : Rules.{u,v}) (η : ChainsByDim), (∀ p, Fundamental p (η p)) →
  ∃ S : ∀ (B : TopCat.{u}) [CWStructure B]
    (L : integral.{max u v,u} B), SignedModel r η B L,
  ∀ (B Y : TopCat.{u}) [CWStructure B] [CWStructure Y]
    (L : integral.{max u v,u} B) (K : integral.{max u v,u} Y)
    (b : C(B,Y)) (c : CellularMap B Y) (J : b.Homotopy c.map)
    (α : L ⟶ pullback (TopCat.ofHom b) K), SignedMap (S B L) (S Y K) b c J α
end JointTopology.Homotopy.HSerreComponents
