import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.UnitCoverData
open Incidence Homotopy.HCover.Spec P202Specs.Topology.SubgroupCover
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple
def statement : Prop :=
  ∀ {L M : Closed.{0} 2} {C : Cobordism L M} [ConnectedSpace C.W.X]
    (T : TwoLayer C 1) (i : {m // m ∈ T.lower.marks}) (m : {m // m ∈ blocks T.upper}),
    ∃ (base : C.W.X),
    let D := Total base
    let p : D → C.W.X := endpoint ⊥
    regularCover p ∧ ConnectedSpace D ∧
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    DegreewiseShortExact S ∧
    ∃ l : Handle 1 2 → D, Continuous l ∧ p ∘ l = j ∘ i.val.2 ∧
    ∃ u : diskPair 2 ⟶ liftedPair p (range id) V,
      ∀ x, p (u.map x).val = m.val.2 (axis 2 1 (OneLayer.coord 2 x))
end JointTopology.UnitCoverData
