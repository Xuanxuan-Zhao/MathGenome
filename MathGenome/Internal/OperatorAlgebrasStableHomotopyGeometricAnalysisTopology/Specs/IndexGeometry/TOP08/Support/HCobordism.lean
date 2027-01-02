import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
namespace IndexGeometry.TOP08.Geometry

/-- The fixed oriented base of a marked cobordism. -/
structure IncomingManifold where
  M : Space
  closed : ClosedSpace M
  connected : ConnectedSpace M
  orientation : GEO12.Orientation M

/-- Chapter 3 uses ∂W = M₀ ⊔ (−M₁). The incoming parametrization
is part of the data. The outgoing face is presented by its own manifold.
The two collars are germs, so their representatives can be shrunk. -/
structure MarkedCobordism (base : IncomingManifold) where
  W : Space
  compact : CompactSpace W
  orientation : GEO12.Orientation W
  M₁ : Space
  closed₁ : ClosedSpace M₁
  orientation₁ : GEO12.Orientation M₁
  incoming : BoundaryMarking base.M W
  outgoing : BoundaryMarking M₁ W
  disjoint : Disjoint (Set.range incoming.incl) (Set.range outgoing.incl)
  boundary : W.model.boundary W = Set.range incoming.incl ∪ Set.range outgoing.incl
  incomingCollar : Collar incoming
  outgoingCollar : Collar outgoing
  incomingOrientation : BoundaryOrientation incoming orientation base.orientation
  outgoingOrientation : ∃ induced : GEO12.Orientation M₁,
    BoundaryOrientation outgoing orientation induced ∧
      ∀ x b, induced.sign x b = -orientation₁.sign x b

/-- The forward map must be the specified boundary inclusion. -/
def IsBoundaryEquivalence {B W : Space} (j : BoundaryMarking B W) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv B W, ∀ x, e.toFun x = j.incl x

def IsHCobordism {base : IncomingManifold} (C : MarkedCobordism base) : Prop :=
  IsBoundaryEquivalence C.incoming ∧ IsBoundaryEquivalence C.outgoing

abbrev HCobordism (base : IncomingManifold) :=
  {C : MarkedCobordism base // IsHCobordism C}

end IndexGeometry.TOP08.Geometry

namespace Specs.IndexGeometry.TOP08
open _root_.IndexGeometry.TOP08.Geometry

abbrev IncomingManifoldType := Type 1
abbrev MarkedCobordismType := IncomingManifold → Type 1
abbrev IsBoundaryEquivalenceType := {B W : Space} → BoundaryMarking B W → Prop
abbrev IsHCobordismType := {base : IncomingManifold} → MarkedCobordism base → Prop
abbrev HCobordismType := IncomingManifold → Type 1

def IncomingManifoldValue := IncomingManifold
def MarkedCobordismValue := MarkedCobordism

end Specs.IndexGeometry.TOP08
