import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoBasis
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLayerMap

noncomputable section
open P202.Cellular P202Specs.Topology SubgroupCover
open JointTopology.CellQuotients JointTopology.CellComparison
namespace JointTopology.Homotopy.HSerreCoPush
open HCover.Spec HCellularCover HSerreCoBasis
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def Expected.formula : Prop :=
  ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Subcomplex X} {B : Subcomplex Y} {x : X} {y : Y}
    [CWStructure (Total x)] [CWStructure (Total y)]
    {η : Generators} {D : Lifted A x} {E : Lifted B y}
    (L : LiftBasis η D) (R : LiftBasis η E),
    A.carrier = ∅ → B.carrier = ∅ →
    ∀ (b : CellularMap X Y) (l : CellularMap (Total x) (Total y))
      (hl : ∀ z, π y (l.map z) = b.map (π x z))
      (h : Set.MapsTo l.map D.sub.carrier E.sub.carrier)
      (p : ℕ) (a : Index A p) (g : Pi1 X x) (d : HLayerMap.Disks b.map p a.val),
    let j := D.label p (a,g)
    ∃ (r : PathClass y (b.map x)) (hc : ∀ i, d.c i ∉ B.cells p) (k : Fin d.n → Pi1 Y y),
      let t := fun i => E.label p (⟨d.c i,hc i⟩,k i)
      mkClass ⊥ r = l.map (mkClass ⊥ (Path.Homotopic.Quotient.refl x)) ∧
      (∀ i, ∃ w : Path (l.map (liftedCenter D p j)) (liftedCenter E p (t i)),
        ∀ s, π y (w s) = HLayerMap.route d i s) ∧
      (∀ i, centerPath E p ⟨d.c i,hc i⟩ (k i) =
        (r.trans ((centerPath D p a g).map b.map)).trans
          (Path.Homotopic.Quotient.mk (HLayerMap.route d i))) ∧
      layerPush D.sub E.sub l h p (L.b p j) = ∑ i, d.sign i • R.b p (t i)
end JointTopology.Homotopy.HSerreCoPush
