import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TorusDominance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ReductiveModules
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.IntegrateModule
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.DerivedRepresentation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.TorusCoverLie

open scoped ContDiff Manifold TensorProduct IsMulCommutative

namespace Specs.GeoEleven.D03.UniversalHighestModule
attribute [local instance 100] LieRing.ofAssociativeRing

open C05.Complexification (space)
open C05.ComplexLieBaseChange (map mapEquiv)
open C05.AdjointWeights (complexSubalgebra)
open CharacterDefs
open TorusDominance (centerInclusion)
open ReductiveModules (HasCentralCharacter IsSimple restrict)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)

noncomputable section


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The simply connected realization in the converse of D03.07. The cover carries
a smooth complex linear action, and the highest vector transforms by the pulled
back torus character on the connected torus lift. -/
def universalHighestModuleType.{uE, uG} : Prop :=
  ∀ {E : Type uE} {G : Type uG}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    letI := TangentLie.tangentLieRingValue (E := E) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let Z := LieAlgebra.center ℝ L
    letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ E›
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
      ∃ (A : LieSubalgebra ℝ L) (hZ : Z.toLieSubalgebra ≤ A),
        (A : Set L) = ClosedDirections.directionsValue T ∧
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
                let R := HighestCharacters.roots (E := E) U T
                ∃ r : R ≃ rootSet_value H,
                  (∀ α : R, (r α).val = (complexCharacterDifferentialValue α.val).comp j) ∧
                  ∃ c : ∀ α : R,
                      {co : SmoothCocharacterValue U T // HighestCharacters.IsCoroot (E := E) α.val co},
                    ∀ x : F, HighestCharacters.IsRegular (E := E) x →
                      ∃ φ : Direction H, Regular H φ ∧
                        (∀ α : R, α.val ∈ HighestCharacters.positiveRoots (E := E) x ↔
                          (r α).val ∈ positive H φ) ∧
                        ∀ χ : SmoothCharacterValue U T,
                          HighestCharacters.IsDominant (E := E) (x := x)
                            (fun α => c ⟨α.val, α.prop.1.1⟩) χ →
                          let weight := (complexCharacterDifferentialValue χ).comp j
                          let central := (complexCharacterDifferentialValue χ).comp k
                          ∃ (s : L ≃ₗ⁅ℝ⁆ (Z × D))
                            (V : Type uE) (_ : NormedAddCommGroup V)
                            (_ : NormedSpace ℂ V) (_ : FiniteDimensional ℂ V)
                            (π : space L →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V),
                            (∀ z d, s.symm (z, d) = (z : L) + (d : L)) ∧
                            HasCentralCharacter s π central ∧ IsSimple π ∧
                            IsSimple (restrict s π) ∧ v ≠ 0 ∧
                            (∀ h : H, restrict s π (h : space D) v = weight h • v) ∧
                            (∀ α ∈ positive H φ, ∀ y ∈ rootSpace_value H α,
                              restrict s π y v = 0) ∧
                            ∃ (M P : Type uE) (_ : NormedAddCommGroup M) (_ : NormedSpace ℝ M)
                              (_ : FiniteDimensional ℝ M) (_ : Group P) (_ : TopologicalSpace P)
                              (_ : T2Space P) (_ : SecondCountableTopology P)
                              (_ : ChartedSpace M P) (_ : IsManifold 𝓘(ℝ, M) ∞ P)
                              (_ : LieGroup 𝓘(ℝ, M) ∞ P) (_ : SimplyConnectedSpace P)
                              (p : P →* G),
                              GeoElevenSpecs.D02.BasedUniversalCover (p : P → G) 1 1 ∧
                              IsLocalDiffeomorph 𝓘(ℝ, M) 𝓘(ℝ, E) ∞ (p : P → G) ∧
                              let B := T.comap p
                              IsConnected (B : Set P) ∧ B.map p = T ∧
                              letI := TangentLie.tangentLieRingValue (E := M) (G := P)
                              letI := TangentLie.tangentLieAlgebraValue (E := M) (G := P)
                              ∃ m : GroupLieAlgebra 𝓘(ℝ, M) P ≃ₗ⁅ℝ⁆ L,
                                (∀ a, m a = LieGroups.groupHomDifferentialValue p a) ∧
                                ∃ ρ : Representation ℂ P V,
                                  RepresentationDifferential.IsSmooth (E := M) ρ ∧
                                  ρ.IsIrreducible ∧
                                  (∀ a w, RepresentationDifferential.complexDifferential
                                    (E := M) ρ a w = π (mapEquiv m a) w) ∧
                                  ∀ b : B, ρ b.val v =
                                    (characterHomValue χ ⟨p b.val, b.prop⟩ : ℂ) • v

end

end Specs.GeoEleven.D03.UniversalHighestModule
