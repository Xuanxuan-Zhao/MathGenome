import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.AdjointWeights
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.RootDecomposition

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.CompactRootSpaces

open Complexification (space)
open ComplexLieBaseChange (map)
open AdjointWeights (complexSubalgebra)
open CharacterDefs
open D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition

open Classical in
/-- Nontrivial adjoint characters correspond by differentiation and restriction
to the roots of the complexified derived ideal. Root spaces are compared using
the scalar extension of the derived ideal's inclusion. -/
def compactRootSpacesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let Z := LieAlgebra.center ℝ L
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        ∃ hZ : Z.toLieSubalgebra ≤ A,
        let H := complexSubalgebra (A.comap D.incl)
        let j := map D.incl
        let F : Submodule ℝ E := A.toSubmodule
        ∃ atlas : ChartedSpace F T,
          letI := atlas
          ∃ (_ : LieGroup 𝓘(ℝ, F) ∞ T),
            GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G) ∧
            ∃ e : TangentSpace 𝓘(ℝ, F) (1 : T) ≃ₗ[ℝ] A,
              (∀ X, (e X : L) = LieGroups.groupHomDifferentialValue T.subtype X) ∧
            ∃ core : InnerProductSpace.Core ℂ (space L),
              letI := core.toNormedAddCommGroup
              letI := InnerProductSpace.ofCore core.toCore
              ∃ ρ : AN06.Groups.UnitaryRepresentation T (space L),
                (∀ (t : T) (z : ℂ) (x : L),
                  ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := E) (t : G) x) ∧
                let W := characterWeightSpaceValue (E := F) (unitaryToRepresentation ρ)
                let C := {χ : SmoothCharacterValue F T // χ ≠ 0 ∧ W χ ≠ ⊥}
                ∃ i : H →ₗ[ℂ] space A,
                  (∀ h, map A.incl (i h) = j (h : space D)) ∧
                  ∃ r : C ≃ rootSet_value H,
                    (∀ χ, (r χ : Module.Dual ℂ H) =
                      (complexCharacterDifferentialValue χ.val).comp
                        ((e.symm.toLinearMap.baseChange ℂ).comp i)) ∧
                    (∀ χ : C, ∀ z : Z, characterDifferentialValue χ.val
                      (e.symm ⟨(z : L), hZ z.property⟩) = 0) ∧
                    (∀ χ : C, (rootSpace_value H (r χ).val).map j.toLinearMap = W χ.val) ∧
                    (∀ χ : C, Module.finrank ℂ (W χ.val) = 1) ∧
                    (∀ α ∈ rootSet_value H, ∀ β ∈ rootSet_value H, ∀ c : ℂ, β = c • α → β = α ∨ β = -α)

end Specs.GeoEleven.C05.CompactRootSpaces
