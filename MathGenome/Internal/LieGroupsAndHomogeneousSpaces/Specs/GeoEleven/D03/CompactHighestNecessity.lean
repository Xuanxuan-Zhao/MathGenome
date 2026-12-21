import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TorusDominance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SimpleHighestWeights

open scoped ContDiff Manifold TensorProduct IsMulCommutative

namespace Specs.GeoEleven.D03.CompactHighestNecessity

open CharacterDefs
open ComplexActions (ContinuousRepresentation RepresentationEquiv)
open C05.Complexification (space)
open C05.ComplexLieBaseChange (map)
open C05.AdjointWeights (complexSubalgebra)
open HighestCharacters (IsCoroot IsDominant IsHighestCharacter IsRegular positiveRoots simpleRoots
  adjointWeightSpace)
open RepresentationDifferential (complexDifferential)
open TorusDominance (centerInclusion)

universe uE uG uV uW

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Necessity and uniqueness in the highest-character classification for a
compact connected Lie group, including the differential on both summands. -/
def compactHighestNecessityType : Prop :=
  ∀ {E : Type uE} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let Z := LieAlgebra.center ℝ L
    let D := LieAlgebra.derivedSeries ℝ L 1
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        ∃ hZ : Z.toLieSubalgebra ≤ A,
        let H := complexSubalgebra (A.comap D.incl)
        let U : Submodule ℝ E := A.toSubmodule
        ∃ atlas : ChartedSpace U T,
          letI := atlas
          ∃ grp : LieGroup 𝓘(ℝ, U) ∞ T,
            letI := grp
            let F := TangentSpace 𝓘(ℝ, U) (1 : T)
            GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (T.subtype : T → G) ∧
            ∃ e : F ≃ₗ[ℝ] A,
              (∀ x, (e x : L) = LieGroups.groupHomDifferentialValue T.subtype x) ∧
              ∃ j : H →ₗ[ℂ] space F,
                (∀ h, map A.incl (e.toLinearMap.baseChange ℂ (j h)) =
                  map D.incl (h : space D)) ∧
                let k := ((e.symm.toLinearMap).comp (centerInclusion A hZ)).baseChange ℂ
                ∀ x : F, IsRegular (E := E) x →
                  ∃ c : ∀ α : simpleRoots (E := E) x,
                      {co : SmoothCocharacterValue U T // IsCoroot (E := E) α.val co},
                    (∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V]
                        [FiniteDimensional ℂ V] (ρ : ContinuousRepresentation G V),
                      ρ.toRepresentation.IsIrreducible →
                      ∃ χ : SmoothCharacterValue U T,
                        IsHighestCharacter (E := E) x ρ.toRepresentation χ ∧
                        (∀ ψ, IsHighestCharacter (E := E) x ρ.toRepresentation ψ → ψ = χ) ∧
                        IsDominant (E := E) c χ ∧
                        (∀ z : space Z, ∀ v : V,
                          complexDifferential ρ.toRepresentation (map Z.incl z) v =
                            complexCharacterDifferentialValue χ (k z) • v) ∧
                        ∃ v : V, v ≠ 0 ∧
                          (∀ w : V,
                            (w ∈ characterWeightSpaceValue (ρ.toRepresentation.comp T.subtype) χ ∧
                              ∀ α ∈ positiveRoots (E := E) x, ∀ y ∈ adjointWeightSpace (E := E) α,
                                complexDifferential ρ.toRepresentation y w = 0) ↔
                              ∃ a : ℂ, w = a • v) ∧
                          ∀ h : H,
                            complexDifferential ρ.toRepresentation (map D.incl (h : space D)) v =
                              complexCharacterDifferentialValue χ (j h) • v) ∧
                    ∀ {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℂ V]
                        [FiniteDimensional ℂ V]
                      {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
                        [FiniteDimensional ℂ W]
                      (ρ : ContinuousRepresentation G V) (σ : ContinuousRepresentation G W),
                      ρ.toRepresentation.IsIrreducible → σ.toRepresentation.IsIrreducible →
                      ∀ χ ψ : SmoothCharacterValue U T,
                        IsHighestCharacter (E := E) x ρ.toRepresentation χ →
                        IsHighestCharacter (E := E) x σ.toRepresentation ψ →
                        (Nonempty (RepresentationEquiv ρ.toRepresentation σ.toRepresentation) ↔ χ = ψ)

end Specs.GeoEleven.D03.CompactHighestNecessity
