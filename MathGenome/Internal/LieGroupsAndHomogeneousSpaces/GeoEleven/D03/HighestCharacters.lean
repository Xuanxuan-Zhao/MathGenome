import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestCharacters

/-! The torus character conditions and representation classes used in D03.07. -/

open scoped Manifold TensorProduct

namespace GeoEleven.D03.HighestCharacters

open Specs.GeoEleven

noncomputable section

abbrev adjointWeightSpace := @Specs.GeoEleven.D03.HighestCharacters.adjointWeightSpace
abbrev roots := @Specs.GeoEleven.D03.HighestCharacters.roots
abbrev IsRegular := @Specs.GeoEleven.D03.HighestCharacters.IsRegular
abbrev positiveRoots := @Specs.GeoEleven.D03.HighestCharacters.positiveRoots
abbrev simpleRoots := @Specs.GeoEleven.D03.HighestCharacters.simpleRoots
abbrev corootVector := @Specs.GeoEleven.D03.HighestCharacters.corootVector
abbrev IsCoroot := @Specs.GeoEleven.D03.HighestCharacters.IsCoroot
abbrev IsDominant := @Specs.GeoEleven.D03.HighestCharacters.IsDominant
abbrev HasHighestVector := @Specs.GeoEleven.D03.HighestCharacters.HasHighestVector
abbrev IsHighestCharacter := @Specs.GeoEleven.D03.HighestCharacters.IsHighestCharacter
abbrev connectedTorusLift := @Specs.GeoEleven.D03.HighestCharacters.connectedTorusLift
abbrev IsHighestCharacterOnCover := @Specs.GeoEleven.D03.HighestCharacters.IsHighestCharacterOnCover
abbrev Descends := @Specs.GeoEleven.D03.HighestCharacters.Descends
abbrev IrreducibleModel := @Specs.GeoEleven.D03.HighestCharacters.IrreducibleModel
abbrev irreducibleModelSetoid := @Specs.GeoEleven.D03.HighestCharacters.irreducibleModelSetoid
abbrev IrreducibleClass := @Specs.GeoEleven.D03.HighestCharacters.IrreducibleClass

theorem mem_adjointWeightSpace_iff
    {E A G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] {T : Subgroup G} [ChartedSpace A T]
    (α : CharacterDefs.SmoothCharacterValue A T) (y : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) :
    y ∈ adjointWeightSpace (E := E) α ↔
      ∀ t : T,
        (show GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G from
          (Adjoint.adjointLinearValue (E := E) (t : G)).toLinearMap).baseChange ℂ y =
          (CharacterDefs.characterHomValue α t : ℂ) • y := by
  simp only [Specs.GeoEleven.D03.HighestCharacters.adjointWeightSpace, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem coe_connectedTorusLift
    {L G : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [Group G]
    (p : L →* G) (T : Subgroup G) :
    (connectedTorusLift p T : Set L) = connectedComponentIn (p ⁻¹' (T : Set G)) 1 := by
  exact (connectedComponentIn_eq_image ((T.comap p).one_mem)).symm

end

end GeoEleven.D03.HighestCharacters
