import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckAction
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.AttachedCellPresentations
import Mathlib.Geometry.Manifold.IsManifold.Basic

noncomputable section
namespace IndexGeometry.TOP08.CoveringSpec
open JointTopology JointTopology.Homotopy P202.Cellular P202Specs.Topology
universe u v w

def universal : Prop := HCover.Spec.universalCoverType.{u,v}
def deck : Prop := Surgery.SDeckAction.Spec.universalDeckType.{u}
def lift : Prop := CriterionExpected.coveringLiftCriterion.{u,v,w}
def higher : Prop := Bundles.BHigherCover.Spec.higherType.{u,v}
def liftedCells : Prop := HCellCover.Spec.liftedStructure.{u,v}
def orbit : Prop := HCellCover.Spec.deckOrbit.{u}
def twoCell : Prop := AttachedCellPresentations.attachedTwoCell.{u}
def higherCell : Prop := AttachedCellPresentations.attachedHigherCell.{u}

def canonical {X : Type u} [TopologicalSpace X] (b : X) : Prop :=
  let p : HCover.Spec.Total b → X := SubgroupCover.endpoint ⊥
  SimplyConnectedSpace (HCover.Spec.Total b) ∧ Surgery.SDeckAction.Spec.regularCover p ∧
    ∃ e : Pi1 X b ≃* Surgery.SDeckAction.Spec.deckGroup p,
      ∀ g q, (e g).val q = HCover.Spec.prepend g q

def cw : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X],
    LocallyPathConnectedSpace X ∧ PathConnectedSpace X ∧ SemilocallySimplyConnected X ∧
    ∀ b : X, canonical b

def manifold : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H], ModelWithCorners ℝ E H →
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [ConnectedSpace X],
    LocallyPathConnectedSpace X ∧ PathConnectedSpace X ∧ SemilocallySimplyConnected X ∧
    ∀ b : X, canonical b

/-- Full inverse image in a universal cover, without a local hypothesis on A. -/
def restriction : Prop :=
  ∀ {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
    [SimplyConnectedSpace E] (p : E → X), Covering p →
    ∀ (A : Set X) [PathConnectedSpace A] (a : A),
    let i : PointedMap A X a a.val := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩
    Function.Bijective i.induced →
    Covering (A.restrictPreimage p) ∧ SimplyConnectedSpace (p ⁻¹' A : Set E)

abbrev Pull {X : Type u} {Y : Type v} {E : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X,Y)) (p : E → Y) :=
  {z : X × E // f z.1 = p z.2}

/-- Apply to each member of a pair. The comparison map is the second
projection, so it carries the full inverse image of each subspace back
to the original lifted subspace when the base map preserves the pair. -/
def transport : Prop :=
  ∀ {X : Type u} {Y : Type v} {E : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : ContinuousMap.HomotopyEquiv X Y) (p : E → Y), Covering p →
    Covering (fun z : Pull f.toFun p => z.val.1) ∧
    ∃ F : ContinuousMap.HomotopyEquiv (Pull f.toFun p) E, ∀ z, F z = z.val.2

end IndexGeometry.TOP08.CoveringSpec
