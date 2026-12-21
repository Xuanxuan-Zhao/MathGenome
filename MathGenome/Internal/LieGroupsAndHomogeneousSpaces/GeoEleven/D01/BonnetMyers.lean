import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.BonnetMyers
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.LengthDistance
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0412

open Specs.GeoEleven.BonnetMyers
open Specs.GeoEleven.GenomeMetrics (PairingsAgree)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Holonomy.PartnerData (riemannianCurvatureValue)

namespace GeoEleven.BonnetMyers

theorem compact_of_ricci_lower_bound : compact_of_ricci_lower_boundType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC R hR hn κ hκ hRic hComplete
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, F, _, e, hL, _, _, hMetric, _, hCurvature⟩ :=
    GenomeCurvature.comparison a S hS
  obtain ⟨R', hR'⟩ := hCurvature g C hC
  have hCompare := hR'.ricci
  rw [← hR'.unique R hR] at hCompare
  have hPair : PairingsAgree L g (e g) := hMetric g
  have hLower : P202.MyersData.RicciLowerBound (e g) (riemannianCurvatureValue (e g)) κ := by
    intro p w
    let v := (L p).symm w
    have hImage : L p v = w := (L p).apply_symm_apply w
    have hRicci := hCompare p v v
    have hPairing := hPair p v v
    rw [hImage] at hRicci hPairing
    rw [hPairing, ← hRicci]
    exact hRic p v
  have hComplete' := (LengthDistance.complete_iff hS L hL g (e g) hPair).mp hComplete
  obtain ⟨_, _, hCompact, _⟩ := Geo0701.C0412.bonnet_myers S (e g)
    (leviCivitaConnectionValue (e g)) (Geo0702.leviCivitaConnection_spec (e g))
    (riemannianCurvatureValue (e g)) (Geo0702.riemannianCurvature_spec (e g))
    hn κ hκ hLower hComplete'
  exact ⟨hCompact⟩

end GeoEleven.BonnetMyers
