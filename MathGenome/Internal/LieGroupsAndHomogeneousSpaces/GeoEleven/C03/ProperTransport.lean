import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ProperTransport

open scoped Pointwise

namespace GeoEleven

open Specs.GeoEleven.ProperTransport

/-- Transport between two points sufficiently near `x` uses only elements
in the prescribed open neighborhood of the stabilizer of `x`. -/
theorem exists_open_neighborhood_transport_subset :
    exists_open_neighborhood_transport_subsetType := by
  intro G M _ _ _ _ hproper x W hW hstabilizer
  let actPair : G × M → M × M := fun p ↦ (p.1 • p.2, p.2)
  let bad : Set (M × M) := actPair '' (Wᶜ ×ˢ (Set.univ : Set M))
  have hclosed : IsClosed bad :=
    hproper.isProperMap_smul_pair.isClosedMap _ (hW.isClosed_compl.prod isClosed_univ)
  have hx : (x, x) ∉ bad := by
    rintro ⟨⟨g, y⟩, ⟨hg, _⟩, heq⟩
    obtain ⟨hsmul, rfl⟩ := Prod.mk.inj heq
    exact hg (hstabilizer (MulAction.mem_stabilizer_iff.mpr hsmul))
  obtain ⟨N, hN, hxN, hsub⟩ := exists_nhds_square (hclosed.isOpen_compl.mem_nhds hx)
  refine ⟨N, hN, hxN, ?_⟩
  intro g hinter
  by_contra hg
  obtain ⟨z, hz_smul, hz⟩ := hinter
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz_smul
  have hgood : (g • y, y) ∈ badᶜ := hsub ⟨hz, hy⟩
  exact hgood ⟨(g, y), ⟨hg, Set.mem_univ y⟩, rfl⟩

end GeoEleven
