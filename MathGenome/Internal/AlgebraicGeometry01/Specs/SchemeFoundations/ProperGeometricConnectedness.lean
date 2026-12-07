import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AssociatedAffineSheaves
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.ProperGeometricConnectedness

/-- A proper morphism over a locally Noetherian base with invertible canonical structure-sheaf
unit has geometrically connected fibres. -/
def geometricallyConnectedType : Prop :=
  ∀ {X Y : Scheme.{u}} (p : X ⟶ Y) [IsProper p] [IsLocallyNoetherian Y],
    IsIso (AssociatedAffineSheaves.structureMap p) → GeometricallyConnected p

end Specs.SchemeFoundations.ProperGeometricConnectedness
