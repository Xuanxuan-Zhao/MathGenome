import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestCharacters
import MathGenome.Internal.LieAlgebrasAndRepresentations.Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient

open scoped ContDiff Manifold TensorProduct IsMulCommutative

namespace Specs.GeoEleven.D03.TorusDominance

open CharacterDefs
open C05.Complexification (space ofReal)
open C05.ComplexLieBaseChange (map)
open C05.AdjointWeights (complexSubalgebra)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.VermaModules (Direction Regular)
open Specs.LieAlgebrasAndRepresentations.SerreRelations (positive simple)

noncomputable section

/-- The inclusion of the center into the real torus Lie algebra. -/
def centerInclusion {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A : LieSubalgebra ℝ L) (h : (LieAlgebra.center ℝ L).toLieSubalgebra ≤ A) :
    LieAlgebra.center ℝ L →ₗ[ℝ] A where
  toFun z := ⟨z.val, h z.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The character differential on the derived Cartan, with its central restriction
retained, identifies dominance for the actual torus with algebraic dominance. -/
def torusDominanceType : Prop :=
  ∀ {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, V) G
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    let Z := LieAlgebra.center ℝ L
    letI : FiniteDimensional ℝ L := ‹FiniteDimensional ℝ V›
    letI : FiniteDimensional ℂ (space D) := inferInstanceAs (FiniteDimensional ℂ (ℂ ⊗[ℝ] D))
    ∀ (T : Subgroup G) (hT : TorusDefs.IsMaximalTorusValue T),
      letI : IsMulCommutative T := ⟨⟨hT.1.2.2⟩⟩
      ∃ A : LieSubalgebra ℝ L,
        (A : Set L) = ClosedDirections.directionsValue T ∧
        ∃ hZ : Z.toLieSubalgebra ≤ A,
        let H := complexSubalgebra (A.comap D.incl)
        let U : Submodule ℝ V := A.toSubmodule
        ∃ atlas : ChartedSpace U T,
          letI := atlas
          ∃ grp : LieGroup 𝓘(ℝ, U) ∞ T,
            letI := grp
            let F := TangentSpace 𝓘(ℝ, U) (1 : T)
            GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, V) (T.subtype : T → G) ∧
            ∃ e : F ≃ₗ[ℝ] A,
              (∀ x, (e x : L) = LieGroups.groupHomDifferentialValue T.subtype x) ∧
              ∃ j : H →ₗ[ℂ] space F,
                (∀ h, map A.incl (e.toLinearMap.baseChange ℂ (j h)) =
                  map D.incl (h : space D)) ∧
                let k := ((e.symm.toLinearMap).comp (centerInclusion A hZ)).baseChange ℂ
                (∀ x : space F, ∃! p : space Z × H, x = k p.1 + j p.2) ∧
                let R := HighestCharacters.roots (E := V) U T
                ∃ r : R ≃ rootSet_value H,
                  (∀ α : R, (r α).val = (complexCharacterDifferentialValue α.val).comp j) ∧
                  ∃ c : ∀ α : R,
                      {co : SmoothCocharacterValue U T // HighestCharacters.IsCoroot (E := V) α.val co},
                    (∀ α : R,
                      let h := coroot_value H (r α).val
                      ∃ v : F, (1 : ℂ) ⊗ₜ[ℝ] v = Complex.I • j h ∧
                        ofReal L (LieGroups.groupHomDifferentialValue T.subtype v) =
                          Complex.I • map D.incl (h : space D) ∧
                        (∀ t : ℝ, cocharacterHomValue (c α).val (Circle.exp t) =
                          Exponential.expValue (G := T) (t • v)) ∧
                        ∀ χ : SmoothCharacterValue U T,
                          ((complexCharacterDifferentialValue χ).comp j) h =
                            (characterPairingValue χ (c α).val : ℂ)) ∧
                    (∀ χ : SmoothCharacterValue U T, ∀ z : space Z, ∀ h : H,
                      complexCharacterDifferentialValue χ (k z + j h) =
                        ((complexCharacterDifferentialValue χ).comp k) z +
                        ((complexCharacterDifferentialValue χ).comp j) h) ∧
                    ∀ x : F, HighestCharacters.IsRegular (E := V) x →
                      ∃ φ : Direction H, Regular H φ ∧
                        (∀ α : R, φ (r α).val = (characterDifferentialValue α.val x).im) ∧
                        (∀ α : R, α.val ∈ HighestCharacters.positiveRoots (E := V) x ↔
                          (r α).val ∈ positive H φ) ∧
                        (∀ α : R, α.val ∈ HighestCharacters.simpleRoots (E := V) x ↔
                          (r α).val ∈ simple H φ) ∧
                        ∀ χ : SmoothCharacterValue U T,
                          HighestCharacters.IsDominant (E := V) (x := x)
                            (fun α => c ⟨α.val, α.prop.1.1⟩) χ ↔
                          Specs.LieAlgebrasAndRepresentations.IntegrableHighestWeightQuotient.IsDominant
                            H φ ((complexCharacterDifferentialValue χ).comp j)

end

end Specs.GeoEleven.D03.TorusDominance
