import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixModels
import Mathlib.Topology.Connected.PathConnected

namespace Specs.GeoEleven.SORotations

open MatrixModels

/-- The real special orthogonal group with its inherited matrix topology. -/
def specialOrthogonal_pathConnectedType : Prop :=
  ∀ n : ℕ, 1 ≤ n → PathConnectedSpace (SOValue n)

/-- In dimension one the determinant-one condition forces the identity. -/
def specialOrthogonal_one_subsingletonType : Prop :=
  Subsingleton (SOValue 1)

end Specs.GeoEleven.SORotations
