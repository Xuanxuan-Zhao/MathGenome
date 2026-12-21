import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactCoroot
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylDefs

open scoped ContDiff Manifold Matrix TensorProduct Matrix.Norms.Operator
open Topology

namespace Specs.GeoEleven.C05.RootReflections

open CompactCoroot
open CompactRankOneLie (SU2Lie SL2Lie diagonal)
open Complexification (space ofReal)
open ComplexLieBaseChange (map)
open CharacterDefs WeylDefs
open QuaternionMatrices (SU₂ Mat₂)
open MatrixModels (subgroupMatrixValValue)
open Specs.LieAlgebrasAndRepresentations.Sl2Model (E F H)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open D03.ComplexActions (unitaryToRepresentation)
open AdjointWeights (complexSubalgebra)

noncomputable section

section
variable {V G U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G] [TopologicalSpace G]
  [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {T : Subgroup G} [ChartedSpace U T] [LieGroup 𝓘(ℝ, U) ∞ T]

/-- The action of the actual normalizer representative. The lattice equalities
are stated through evaluation of smooth homomorphisms. -/
def ReflectsRoot (hT : TorusDefs.IsTorusValue T)
    (α : SmoothCharacterValue U T)
    (v : TangentSpace 𝓘(ℝ, U) (1 : T)) (g : G) :
    letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
    SmoothCocharacterValue U T → Prop :=
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := hT.2.2 }
  fun c =>
    let d := LieGroups.groupHomDifferentialValue (E := U) (F := V) T.subtype
    (∀ X, characterDifferentialValue α X = 0 →
      Adjoint.adjointLinearValue (E := V) g (d X) = d X) ∧
    Adjoint.adjointLinearValue (E := V) g (d v) = -(d v) ∧
    ∃ hg : g ∈ Subgroup.normalizer (T : Set G),
      let w := weylGroupMkValue T ⟨g, hg⟩
      (∀ (χ : SmoothCharacterValue U T) (t : T),
        characterHomValue χ (weylTorusActionValue hT w⁻¹ t) =
          characterHomValue (χ - characterPairingValue χ c • α) t) ∧
      (∀ (η : SmoothCocharacterValue U T) (z : Circle),
        weylTorusActionValue hT w (cocharacterHomValue η z) =
          cocharacterHomValue (η - characterPairingValue α η • c) z)

end

set_option backward.isDefEq.respectTransparency false in
/-- The normalized compact root triples give Weyl representatives with the two lattice actions. -/
def rootReflectionsType : Prop :=
  ∀ {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace V G] [IsManifold 𝓘(ℝ, V) ∞ G] [LieGroup 𝓘(ℝ, V) ∞ G]
    [CompactSpace G] [ConnectedSpace G],
    let L := GroupLieAlgebra 𝓘(ℝ, V) G
    letI := TangentLie.tangentLieRingValue (E := V) (G := G)
    letI := TangentLie.tangentLieAlgebraValue (E := V) (G := G)
    let D := LieAlgebra.derivedSeries ℝ L 1
    ∃ sc : ChartedSpace SU2Model SU₂,
      letI := sc
      ∃ grp : LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂,
      letI := grp
      letI := TangentLie.tangentLieRingValue (E := SU2Model) (G := SU₂)
      letI := TangentLie.tangentLieAlgebraValue (E := SU2Model) (G := SU₂)
      ∃ δ : Circle →* SU₂, IsDiagonalCircle δ ∧
      ∃ s : GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂ ≃ₗ⁅ℝ⁆ SU2Lie,
        (∀ X, (s X).val = mfderiv 𝓘(ℝ, SU2Model) 𝓘(ℝ, Mat₂)
          (subgroupMatrixValValue SU₂) 1 X) ∧
        (∀ t : ℝ, δ (Circle.exp t) = Exponential.expValue (G := SU₂) (t • s.symm diagonal)) ∧
        ∃ n : SU₂, subgroupMatrixValValue SU₂ n = !![0, -1; 1, 0] ∧
        ∀ (T : Subgroup G) (hMax : TorusDefs.IsMaximalTorusValue T),
          ∃ A : LieSubalgebra ℝ L,
            (A : Set L) = ClosedDirections.directionsValue T ∧
            let B := complexSubalgebra (A.comap D.incl)
            let U : Submodule ℝ V := A.toSubmodule
            ∃ atlas : ChartedSpace U T,
              letI := atlas
              ∃ grpT : LieGroup 𝓘(ℝ, U) ∞ T,
                letI := grpT
                GeoEleven.SmoothEmbedding 𝓘(ℝ, U) 𝓘(ℝ, V) (T.subtype : T → G) ∧
                ∃ e : TangentSpace 𝓘(ℝ, U) (1 : T) ≃ₗ[ℝ] A,
                  (∀ X, (e X : L) = LieGroups.groupHomDifferentialValue T.subtype X) ∧
                  ∃ core : InnerProductSpace.Core ℂ (space L),
                    letI := core.toNormedAddCommGroup
                    letI := InnerProductSpace.ofCore core.toCore
                    ∃ ρ : AN06.Groups.UnitaryRepresentation T (space L),
                      (∀ (t : T) (z : ℂ) (x : L),
                        ρ t (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] Adjoint.adjointLinearValue (E := V) (t : G) x) ∧
                      let W := characterWeightSpaceValue (E := U) (unitaryToRepresentation ρ)
                      let C := {χ : SmoothCharacterValue U T // χ ≠ 0 ∧ W χ ≠ ⊥}
                      ∃ i : B →ₗ[ℂ] space A,
                        (∀ b, map A.incl (i b) = map D.incl (b : space D)) ∧
                        ∃ r : C ≃ rootSet_value B,
                          (∀ χ, (r χ : Module.Dual ℂ B) =
                            (complexCharacterDifferentialValue χ.val).comp
                              ((e.symm.toLinearMap.baseChange ℂ).comp i)) ∧
                          (∀ χ : C, (rootSpace_value B (r χ).val).map
                            (map D.incl).toLinearMap = W χ.val) ∧
                          ∀ χ : C,
                            let h := coroot_value B (r χ).val
                            (∃ u w, IsCompactTriple (h : space D) u w ∧
                              u ∈ rootSpace_value B (r χ).val ∧
                              w ∈ rootSpace_value B (-(r χ).val)) ∧
                            (letI : CommGroup T :=
                              { (inferInstance : Group T) with mul_comm := hMax.1.2.2 }
                             ∃ (v : TangentSpace 𝓘(ℝ, U) (1 : T))
                               (c : SmoothCocharacterValue U T),
                               ofReal L (LieGroups.groupHomDifferentialValue (E := U) (F := V)
                                 T.subtype v) = Complex.I • map D.incl (h : space D) ∧
                               (∀ t : ℝ, cocharacterHomValue c (Circle.exp t) =
                                 Exponential.expValue (G := T) (t • v)) ∧
                               characterPairingValue χ.val c = 2 ∧
                               ∀ u w, IsCompactTriple (h : space D) u w →
                                 u ∈ rootSpace_value B (r χ).val →
                                 w ∈ rootSpace_value B (-(r χ).val) →
                                 ∃ (p : SL2Lie →ₗ⁅ℂ⁆ space D) (q : SU2Lie →ₗ⁅ℝ⁆ L)
                                   (φ : LieGroups.SmoothGroupHomValue (E := SU2Model) (F := V) SU₂ G),
                                   p (E ℂ) = u ∧ p (F ℂ) = w ∧ p (H ℂ) = h ∧
                                   (∀ x : SU2Lie, ∀ y : SL2Lie, y.val = x.val →
                                     ofReal L (q x) = map D.incl (p y)) ∧
                                   (∀ X, LieGroups.groupHomDifferentialValue
                                     (E := SU2Model) (F := V) φ.val X = q (s X)) ∧
                                   (∀ z : Circle, φ.val (δ z) = (cocharacterHomValue c z : G)) ∧
                                   ReflectsRoot (V := V) hMax.1 χ.val v (φ.val n) c)


end

end Specs.GeoEleven.C05.RootReflections
