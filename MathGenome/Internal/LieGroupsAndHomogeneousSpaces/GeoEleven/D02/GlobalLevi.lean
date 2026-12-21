import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.GlobalLevi
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LeviCoverFactors
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LeviImage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LeviQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.RadicalMaximal

open Function
open scoped ContDiff Manifold Pointwise Topology

namespace GeoEleven.D02.GlobalLevi

open Specs.GeoEleven
open TangentLie (tangentLieRingValue tangentLieAlgebraValue)
open LieGroups (groupHomDifferentialValue)

set_option maxHeartbeats 1000000 in
theorem globalLevi : Specs.GeoEleven.D02.GlobalLevi.globalLeviType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ I V rad L e he
  let := tangentLieRingValue (E := E) (G := G)
  let := tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨U, gU, tU, t2U, scU, cU, mU, lU, simplyU, π, D,
    hcover, hloc, hD, hdisc, hcentral, hcoverQuotient,
    F, S, nF, sF, fF, gS, tS, t2S, scS, connS, simplyS, cS, mS, lS,
    p, i, markS, hp, hi, hsemi, hsplit, hsub, hemb, hclosedS,
    hcentralΔ, hclosedΔ, hdiscΔ, hpreSet, hpre, hnear,
    hclosedRG, hconnRG, hnormalRG, hsolvRG, hrad, hclosedR, hnormalR, hproduct⟩ :=
    LeviCoverFactors.leviCoverFactors (E := E) (G := G) L e he
  let := gU
  let := tU
  let := t2U
  let := scU
  let := cU
  let := mU
  let := lU
  let := simplyU
  let := tangentLieRingValue (E := E) (G := U)
  let := tangentLieAlgebraValue (E := E) (G := U)
  let := nF
  let := sF
  let := fF
  let := gS
  let := tS
  let := t2S
  let := scS
  let := connS
  let := simplyS
  let := cS
  let := mS
  let := lS
  let := tangentLieRingValue (E := F) (G := S)
  let := tangentLieAlgebraValue (E := F) (G := S)
  let RG := p.val.ker.map π
  let Δ := π.ker.map p.val
  let f := π.comp i.val
  let SG := f.range
  have hradDirections :
      (rad : Set V) ⊆ ClosedDirections.directionsValue RG := by
    obtain ⟨c, m, l, embedding, mark, hmark⟩ := hrad
    let A : Submodule ℝ E := rad.toSubmodule
    let : ChartedSpace A RG := c
    let : IsManifold 𝓘(ℝ, A) ∞ RG := m
    let : LieGroup 𝓘(ℝ, A) ∞ RG := l
    let : SecondCountableTopology RG := inferInstanceAs (SecondCountableTopology ↥(RG : Set G))
    let := tangentLieRingValue (E := A) (G := RG)
    let := tangentLieAlgebraValue (E := A) (G := RG)
    intro x hx t
    obtain ⟨v, hv⟩ := mark.surjective ⟨x, hx⟩
    have hd : groupHomDifferentialValue (E := A) (F := E) RG.subtype v = x :=
      (hmark v).symm.trans (congrArg Subtype.val hv)
    have h := (GeoEleven.Exponential.exp (E := A) (G := RG) (t • v)).property
    change RG.subtype (GeoEleven.Exponential.exp (E := A) (G := RG) (t • v)) ∈ RG at h
    have hmap := GeoEleven.Exponential.map_exp (E := A) (G := RG) (F := E) (H := G)
      RG.subtype embedding.1.1 (t • v)
    rw [map_smul, hd] at hmap
    rwa [hmap] at h
  have hmax (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
      (hc : IsConnected (N : Set G)) : N ≤ RG :=
    GeoEleven.RadicalMaximal.connectedSolvableNormal_le_of_radical_le
      (E := E) N RG hc hclosedRG hradDirections
  obtain ⟨hprod, hinter, himmersed⟩ := LeviImage.leviImage
    π p.val i.val L D markS hcover hloc hdisc hcentral hsplit hemb hD hi
  have hcenterSG : (RG ⊓ SG).comap SG.subtype ≤ Subgroup.center SG := by
    intro z hz
    have hz' : (z : G) ∈ RG ⊓ SG := hz
    rw [hinter] at hz'
    obtain ⟨s, hs, hsz⟩ := hz'
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨t, hty⟩ := y.property
    apply Subtype.ext
    change (y : G) * (z : G) = (z : G) * (y : G)
    rw [← hty, ← hsz, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hcentralΔ hs) t]
  have hquotient := LeviQuotient.leviQuotient π p.val i.val hcover.1.2.1 hloc hsub
    i.property hsplit hcentralΔ hnormalRG hclosedΔ hclosedRG hpre
  exact ⟨U, gU, tU, t2U, scU, cU, mU, lU, simplyU, π, D,
    hcover, hloc, hD, hdisc, hcentral, hcoverQuotient,
    F, S, nF, sF, fF, gS, tS, t2S, scS, connS, simplyS, cS, mS, lS,
    p, i, markS, hp, hi, hsemi, hsplit, hsub, hemb, hclosedS,
    hcentralΔ, hclosedΔ, hdiscΔ, hpreSet, hpre, hnear,
    hclosedRG, hconnRG, hnormalRG, hsolvRG, hmax, hrad,
    ⟨hprod, hinter, hcenterSG, himmersed⟩, hquotient, hclosedR, hnormalR, hproduct⟩

end GeoEleven.D02.GlobalLevi
