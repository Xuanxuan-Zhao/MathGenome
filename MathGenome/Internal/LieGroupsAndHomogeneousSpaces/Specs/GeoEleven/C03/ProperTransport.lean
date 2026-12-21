import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SmoothActions
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

open scoped Pointwise

namespace Specs.GeoEleven.ProperTransport

open Specs.GeoEleven.SmoothActions

/-- A proper left action admits an open neighborhood of each point whose
transporters into itself lie in any prescribed open set containing the stabilizer. -/
def exists_open_neighborhood_transport_subsetType : Prop :=
  ∀ {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [TopologicalSpace M],
    ProperLeftActionValue G M →
    ∀ (x : M) (W : Set G), IsOpen W → (↑(leftStabilizerValue (G := G) x) : Set G) ⊆ W →
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∀ g : G, ((g • N) ∩ N).Nonempty → g ∈ W

end Specs.GeoEleven.ProperTransport
