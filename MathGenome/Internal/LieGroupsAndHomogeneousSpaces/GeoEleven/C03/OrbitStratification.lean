import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitStratification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.StratumCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.LocalFiniteness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Frontier

namespace GeoEleven

open Specs.GeoEleven.OrbitStratification

/-- The orbit-type stratification of a proper smooth action, in the quotient and
upstairs. -/
theorem orbitStratification : orbitStratificationType := by
  intro E G F M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hp
  obtain ⟨hquotient, habove⟩ := LocalFiniteness.orbitStrata_locallyFinite hs hp
  refine ⟨hquotient, habove, ?_, quotientOrbitStratum_frontier hs hp, orbitStratum_frontier hs hp⟩
  intro q
  obtain ⟨_, hHausdorff, hSecondCountable⟩ := StratumCharts.properOrbitQuotientTopology hp
  let := hHausdorff
  let := hSecondCountable
  exact ⟨inferInstance, inferInstance, StratumCharts.exists_orbitStratumManifold hs hp q⟩

end GeoEleven
