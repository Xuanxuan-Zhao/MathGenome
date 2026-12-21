import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.Characters
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.ClassFunctionBasis
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CharacterMultiplicity

namespace GeoEleven.D03.Characters

universe u v w i s

open AN06.Groups
open MeasureTheory
open Specs.GeoEleven.D03.ComplexActions (unitaryToRepresentation)

private theorem classFunctionBasis : Specs.GeoEleven.D03.Characters.classFunctionBasisProp.{u} := by
  intro G _ _ _ _ _ _ _ _
  obtain ⟨U, hU⟩ := CharacterProjection.conjugationRepresentationExists (G := G)
  refine ⟨U, hU, CharacterProjection.mem_classFunctions U hU, ?_⟩
  let b (p : UnitaryDual G) := EuclideanSpace.basisFun (Fin p.dim) ℂ
  let ρ (p : UnitaryDual G) := p.representation.toUnitary (b p)
  have hρ (p : UnitaryDual G) :
      UnitarilyEquivalent (fun g x => ρ p g x) p.representation.act :=
    ⟨(b p).repr, fun g x => unitaryCoordinates_symm_act (b p) (p.representation g) x⟩
  obtain ⟨B, hB⟩ := ClassFunctionBasis.characterHilbertBasis G U hU
    (fun p => RepresentationSpace p.dim) ρ hρ
  refine ⟨B, fun p => (hB p).trans (Filter.Eventually.of_forall fun g => ?_)⟩
  have hmat : (ρ p).toMatrix (b p) = p.representation :=
    (representationCoordinates (b p)).apply_symm_apply p.representation
  change LinearMap.trace ℂ _ (unitaryToRepresentation (ρ p) g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (b p).toBasis]
  apply congrArg Matrix.trace
  apply Matrix.ext
  intro i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, ← hmat]
  exact (unitaryCoordinates_entry (b p) (ρ p g) i j).symm

theorem characters : Specs.GeoEleven.D03.Characters.charactersProp.{u, v, w, i, s} :=
  ⟨classFunctionBasis, CharacterMultiplicity.homFinrank,
    CharacterMultiplicity.irreducibleMultiplicity⟩

end GeoEleven.D03.Characters
