import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestCharacters
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.ClosedDirections

open scoped ContDiff Manifold IsMulCommutative

namespace Specs.GeoEleven.D03.CompactHighestBijection

open CharacterDefs HighestCharacters

/-- The highest character gives a bijection from ordinary isomorphism classes
of continuous irreducibles to the dominant characters of the maximal torus.
A regular tangent direction specifies the positive roots. -/
def compactHighestBijectionType.{uE, uG} : Prop :=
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
                ∃ e : IrreducibleClass G ≃
                    {χ : SmoothCharacterValue U T //
                      IsDominant (E := E) (x := x) (fun α => c ⟨α.val, α.prop.1.1⟩) χ},
                  ∀ (a : IrreducibleModel G) (χ : SmoothCharacterValue U T),
                    IsHighestCharacter (E := E) x a.2.val.toRepresentation χ ↔
                      (e (Quotient.mk (irreducibleModelSetoid G) a)).val = χ

end Specs.GeoEleven.D03.CompactHighestBijection
