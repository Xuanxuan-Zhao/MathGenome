import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural

noncomputable section
namespace JointTopology.Bundles.FrameNatural.ConeGeometry
open P202.Cellular P202Specs.Topology Loop Loop.Obstruction
open JointTopology.Homotopy HCellularCover P202.Homology.CellLocalization
open JointTopology.CellComparison JointTopology.CellQuotients
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

def comparisonType : Prop :=
  ∀ (n : ℕ) (Q : HObChange.Spec.Orientation (n+2)), ∃ e : Orientation.{u} (n+3),
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X) [CWStructure (HCover.Spec.Total x)]
    {B : Lifted (skeletalSubcomplex X (n+3)) x},
    (∀ (L : LocalSystems.integral.{0,u} X) (U : C3_7.Model B L)
      (v : U.co.X (n+3)), U.co.d (n+3) (n+4) v = 0 →
      ∀ (i : Index (skeletalSubcomplex X (n+3)) (n+3))
        (p : PathClass x (characteristic X (n+3) i.val (center _))),
      SubgroupCover.mkClass ⊥ p =
        characteristic (HCover.Spec.Total x) (n+3) (B.label _ (i,1)).val (center _) →
      (U.h _ (U.hom.hom.f _ v)).val
        ((Incidence.H (n+3)).map (diskMap B.sub _ (B.label _ (i,1))) (e 1)) =
      lifted L p (read (U.z _ v).val (characteristic X (n+3) i.val) Q.q)) ∧
    ∀ (U : C3_7.Model B (F X)) (v : U.co.X (n+3)), U.co.d (n+3) (n+4) v = 0 →
      ∀ i : Index (skeletalSubcomplex X (n+3)) (n+3),
      (U.h _ (U.hom.hom.f _ v)).val
        ((Incidence.H (n+3)).map (diskMap B.sub _ (B.label _ (i,1))) (e 1)) =
      read (U.z _ v).val (characteristic X (n+3) i.val) Q.q
end JointTopology.Bundles.FrameNatural.ConeGeometry
