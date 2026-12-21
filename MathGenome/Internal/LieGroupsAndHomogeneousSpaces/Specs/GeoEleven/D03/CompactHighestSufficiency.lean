import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.UniversalHighestModule
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.Unitarization

open scoped ContDiff Manifold IsMulCommutative

namespace Specs.GeoEleven.D03.CompactHighestSufficiency

open CharacterDefs HighestCharacters ComplexActions

/-- Each dominant character of the actual maximal torus is the highest character
of a smooth irreducible complex representation preserving a positive Hermitian form. -/
def compactHighestSufficiencyType.{uE, uG} : Prop :=
  ∀ {E : Type uE} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
      ∃ U : Submodule ℝ E,
        (U : Set E) = ClosedDirections.directionsValue T ∧
        ∃ atlas : ChartedSpace U T,
          letI := atlas
          ∃ grp : LieGroup 𝓘(ℝ, U) ∞ T,
            letI := grp
            GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, E) (T.subtype : T → G) ∧
            ∃ c : ∀ α : roots (E := E) U T,
                {co : SmoothCocharacterValue U T // IsCoroot (E := E) α.val co},
              ∀ x : TangentSpace 𝓘(ℝ, U) (1 : T), IsRegular (E := E) x →
                ∀ χ : SmoothCharacterValue U T,
                  IsDominant (E := E) (x := x) (fun α => c ⟨α.val, α.prop.1.1⟩) χ →
                  ∃ (V : Type uE) (_ : NormedAddCommGroup V)
                    (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
                    (ρ : ContinuousRepresentation G V) (b : InnerProductSpace.Core ℂ V),
                    RepresentationDifferential.IsSmooth (E := E) ρ.toRepresentation ∧
                    ρ.toRepresentation.IsIrreducible ∧
                    IsHighestCharacter (E := E) x ρ.toRepresentation χ ∧
                    ∀ g v w, b.inner (ρ g v) (ρ g w) = b.inner v w

end Specs.GeoEleven.D03.CompactHighestSufficiency
