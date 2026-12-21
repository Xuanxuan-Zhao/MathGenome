import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRootSpaces
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLattices

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.C05.CompactRootsAndLattices

open Complexification (space)
open ComplexLieBaseChange (map)
open AdjointWeights (complexSubalgebra)
open CharacterDefs
open D03.ComplexActions (unitaryToRepresentation)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition

open Classical in
/-- The center and derived ideal of a compact connected Lie group, the roots
of the complexified derived ideal, and their realization in the perfectly
paired character and cocharacter lattices of each maximal torus. -/
def compactRootsAndLatticesType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let Z := LieAlgebra.center ℝ L
    IsCompl Z D ∧
    (∀ x : D, x ≠ 0 → killingForm ℝ D x x < 0) ∧
    LieAlgebra.radical ℝ D = ⊥ ∧
    LieAlgebra.radical ℂ (space D) = ⊥ ∧
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        ∃ hZ : Z.toLieSubalgebra ≤ A,
        let H := complexSubalgebra (A.comap D.incl)
        H.IsCartanSubalgebra ∧
        let j := map D.incl
        let F : Submodule ℝ E := A.toSubmodule
        letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.1.2.2 }
        ∃ atlas : ChartedSpace F T,
          letI := atlas
          ∃ hlie : LieGroup 𝓘(ℝ, F) ∞ T,
            letI := hlie
            ∃ hemb : GeoEleven.SmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (T.subtype : T → G),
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
                    (∀ α ∈ rootSet_value H, ∀ β ∈ rootSet_value H, ∀ c : ℂ,
                      β = c • α → β = α ∨ β = -α) ∧
                    letI : SecondCountableTopology T := hemb.2.secondCountableTopology
                    letI : CompactSpace T := isCompact_iff_compactSpace.mp hT.1.1
                    letI : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT.1.2.1
                    TorusLattices.characterLinearFormFor F T ∧
                    TorusLattices.characterDescentFor F T ∧
                    TorusLattices.cocharacterVelocityFor F T ∧
                    TorusLattices.cocharacterDescentFor F T ∧
                    TorusLattices.pairingIntegerFor F T ∧
                    TorusLattices.perfectPairingFor F T ∧
                    ∀ χ : C, ∃ l : F →ₗ[ℝ] ℝ,
                      (∀ x : F, characterHomValue χ.val (Exponential.expValue (G := T) x) =
                        Circle.exp (l x)) ∧
                      (r χ : Module.Dual ℂ H) =
                        (Complex.I • ((TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap.comp
                          (l.baseChange ℂ))).comp ((e.symm.toLinearMap.baseChange ℂ).comp i)

end Specs.GeoEleven.C05.CompactRootsAndLattices
