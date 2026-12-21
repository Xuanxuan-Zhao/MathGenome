import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CentralInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ElementInTorus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.MaximalToriConjugate

namespace GeoEleven.D02

/-- A central element lies in a maximal torus and is fixed by the conjugation
taking that torus to the prescribed one. -/
theorem center_le_maximalTorus :
    Specs.GeoEleven.CentralInTorus.center_le_maximalTorusType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT z hz
  obtain ⟨S, hS, hzS⟩ := exists_maximalTorus_containing_element (E := E) z
  obtain ⟨g, hg⟩ := C05.maximalToriConjugate (E := E) S T hS hT
  rw [← hg]
  refine Subgroup.mem_map.mpr ⟨z, hzS, ?_⟩
  change MulAut.conj g z = z
  rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hz g, mul_assoc, mul_inv_cancel, mul_one]

end GeoEleven.D02
