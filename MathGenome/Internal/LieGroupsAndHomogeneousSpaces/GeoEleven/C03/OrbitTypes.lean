import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.SmoothActions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.OrbitTypes

open scoped Pointwise

namespace GeoEleven

open Specs.GeoEleven.OrbitTypes

/-- Two subgroups are conjugate by an element of the ambient group. -/
abbrev stabilizerConjugate : stabilizerConjugateType := @stabilizerConjugateValue

/-- Some conjugate of the first subgroup is contained in the second. -/
abbrev subgroupSubconjugate : subgroupSubconjugateType := @subgroupSubconjugateValue

/-- The conjugacy classes of subgroups of the acting group. -/
abbrev OrbitType : OrbitTypeType := @OrbitTypeValue

/-- The conjugacy class represented by a subgroup. -/
abbrev orbitTypeOfSubgroup : orbitTypeOfSubgroupType := @orbitTypeOfSubgroupValue

/-- The subconjugacy relation on conjugacy classes. -/
abbrev orbitTypeSubconjugate : orbitTypeSubconjugateType := @orbitTypeSubconjugateValue

/-- Orbit type at a point of the original action space. -/
abbrev orbitType : orbitTypeType := @orbitTypeValue

/-- Stabilizer type of an orbit, independent of its representative. -/
abbrev quotientOrbitType : quotientOrbitTypeType := @quotientOrbitTypeValue

/-- The subset of the orbit space with a given stabilizer type. -/
abbrev orbitTypeLocus : orbitTypeLocusType := @orbitTypeLocusValue

/-- The connected component containing the orbit inside its type locus. -/
noncomputable abbrev quotientOrbitStratum : quotientOrbitStratumType := @quotientOrbitStratumValue

/-- All connected components of type loci in the quotient. -/
noncomputable abbrev quotientOrbitStrata : quotientOrbitStrataType := @quotientOrbitStrataValue

/-- All full inverse images of quotient strata under the orbit projection. -/
noncomputable abbrev orbitStrata : orbitStrataType := @orbitStrataValue

/-- The first stratum meets the closure of the second. -/
abbrev orbitFrontier : orbitFrontierType := @orbitFrontierValue

/-- The frontier relation between distinct strata. -/
abbrev strictOrbitFrontier : strictOrbitFrontierType := @strictOrbitFrontierValue

theorem orbitTypeOfSubgroup_eq_iff {G : Type*} [Group G] (H K : Subgroup G) :
    orbitTypeOfSubgroup H = orbitTypeOfSubgroup K ↔ stabilizerConjugate H K :=
  Quotient.eq

theorem orbitTypeSubconjugate_iff {G : Type*} [Group G] (H K : Subgroup G) :
    orbitTypeSubconjugate (orbitTypeOfSubgroup H) (orbitTypeOfSubgroup K) ↔
      subgroupSubconjugate H K := by
  constructor
  · rintro ⟨H', K', hH, hK, g, hg⟩
    obtain ⟨a, ha⟩ := (orbitTypeOfSubgroup_eq_iff H H').mp hH.symm
    obtain ⟨b, hb⟩ := (orbitTypeOfSubgroup_eq_iff K' K).mp hK
    refine ⟨b * (g * a), ?_⟩
    rw [map_mul, map_mul, mul_smul, mul_smul, ha, ← hb]
    exact Subgroup.map_mono hg
  · intro h
    exact ⟨H, K, rfl, rfl, h⟩

@[simp]
theorem quotientOrbitType_projection {G M : Type*} [Group G] [MulAction G M] (x : M) :
    quotientOrbitType (leftOrbitProjection (G := G) x) = orbitType x :=
  rfl

end GeoEleven
