import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.RealRootComparison

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.CompactTriple

open Complexification (space conjugation)
open ComplexLieBaseChange (map)
open AdjointWeights (complexSubalgebra)
open CharacterDefs
open D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RealRootSpace (realCartan)
open RealRootComparison (imaginaryCartan)

open Classical in
/-- The compact normalization of the root triple for each nontrivial adjoint
character, in the complexification of the derived ideal. -/
def compactTripleType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    letI : FiniteDimensional ℝ D :=
      FiniteDimensional.of_injective
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).toLinearEquiv.toLinearMap.comp D.incl.toLinearMap)
        ((tangentSpaceCastModel 𝓘(ℝ, E) (1 : G)).injective.comp Subtype.val_injective)
    letI : FiniteDimensional ℂ (space D) :=
      inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ T : Subgroup G, TorusDefs.IsMaximalTorusValue T →
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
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
                      (∀ χ : C, (rootSpace_value H (r χ).val).map j.toLinearMap = W χ.val) ∧
                      (∀ (χ : SmoothCharacterValue F T) (y : space L),
                        conjugation L y ∈ W (-χ) ↔ y ∈ W χ) ∧
                      realCartan H = imaginaryCartan (A.comap D.incl) ∧
                      ∀ χ : C,
                        let α := (r χ).val
                        let h := coroot_value H α
                        let τ := conjugation D
                        let B := Specs.LieAlgebrasAndRepresentations.TraceCriterion.killingForm_value ℂ (space D)
                        α h = 2 ∧ τ (h : space D) = -(h : space D) ∧
                        (∃ p : ℝ, 0 < p ∧ B (h : space D) (h : space D) = (p : ℂ)) ∧
                        (∀ x : space D, τ x ∈ rootSpace_value H (-α) ↔ x ∈ rootSpace_value H α) ∧
                        ∀ x ∈ rootSpace_value H α, x ≠ 0 →
                          (∃ b : ℝ, b < 0 ∧ B x (τ x) = (b : ℂ)) ∧
                          ∃ c : ℝ, 0 < c ∧
                            let u := (c : ℂ) • x
                            let v := -τ u
                            u ≠ 0 ∧ u ∈ rootSpace_value H α ∧ v ∈ rootSpace_value H (-α) ∧
                            ⁅(h : space D), u⁆ = (2 : ℂ) • u ∧
                            ⁅(h : space D), v⁆ = (-2 : ℂ) • v ∧
                            ⁅u, v⁆ = (h : space D) ∧ τ v = -u

end Specs.GeoEleven.C05.CompactTriple
