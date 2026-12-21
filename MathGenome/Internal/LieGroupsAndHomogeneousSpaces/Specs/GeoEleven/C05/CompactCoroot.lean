import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactRankOneLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SU2Sphere

open scoped ContDiff Manifold Matrix TensorProduct Matrix.Norms.Operator
open Topology

namespace Specs.GeoEleven.C05.CompactCoroot

open CompactRankOneLie (SU2Lie SL2Lie diagonal)
open Complexification (space ofReal conjugation)
open ComplexLieBaseChange (map)
open CharacterDefs
open QuaternionMatrices (SU₂ Mat₂)
open MatrixModels (subgroupMatrixValValue)
open Specs.LieAlgebrasAndRepresentations.Sl2Model (E F H)
open Specs.LieAlgebrasAndRepresentations.RootForm (coroot_value)
open Specs.LieAlgebrasAndRepresentations.RootDecomposition (rootSet_value rootSpace_value)
open D03.ComplexActions (unitaryToRepresentation)
open AdjointWeights (complexSubalgebra)

noncomputable section

abbrev SU2Model :=
  letI : StarModule ℝ Mat₂ := IsometryMatrices.realStarModule ℂ _
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryMatrices.IsometryModel Mat₂) - 1))

/-- The standard circle in the actual determinant-one unitary matrix group. -/
def IsDiagonalCircle (δ : Circle →* SU₂) : Prop :=
  ∀ z : Circle, subgroupMatrixValValue SU₂ (δ z) =
    !![(z : ℂ), 0; 0, ((z⁻¹ : Circle) : ℂ)]

def IsCompactTriple {D : Type*} [LieRing D] [LieAlgebra ℝ D] (h u w : space D) : Prop :=
  u ≠ 0 ∧ ⁅h, u⁆ = (2 : ℂ) • u ∧ ⁅h, w⁆ = (-2 : ℂ) • w ∧ ⁅u, w⁆ = h ∧
    conjugation D u = -w ∧ conjugation D w = -u ∧ conjugation D h = -h

section

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Group G] [TopologicalSpace G] [ChartedSpace V G] [LieGroup 𝓘(ℝ, V) ∞ G]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "L" => GroupLieAlgebra 𝓘(ℝ, V) G
local instance : LieRing L := TangentLie.tangentLieRingValue (E := V) (G := G)
local instance : LieAlgebra ℝ L := TangentLie.tangentLieAlgebraValue (E := V) (G := G)

local instance [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] :
    LieRing (GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂) :=
  TangentLie.tangentLieRingValue (E := SU2Model) (G := SU₂)
local instance [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] :
    LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂) :=
  TangentLie.tangentLieAlgebraValue (E := SU2Model) (G := SU₂)

/-- A single cocharacter works for every compatible normalized root triple. -/
def CorootFor (T : Subgroup G) (comm : ∀ x y : T, x * y = y * x) [ChartedSpace U T]
    [LieGroup 𝓘(ℝ, U) ∞ T]
    [ChartedSpace SU2Model SU₂] [LieGroup 𝓘(ℝ, SU2Model) ∞ SU₂] (δ : Circle →* SU₂)
    (s : GroupLieAlgebra 𝓘(ℝ, SU2Model) SU₂ ≃ₗ⁅ℝ⁆ SU2Lie)
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] (j : D →ₗ⁅ℝ⁆ L)
    (α : SmoothCharacterValue U T) (h : space D)
    (hT : space (TangentSpace 𝓘(ℝ, U) (1 : T))) : Prop :=
  letI : CommGroup T := { (inferInstance : Group T) with mul_comm := comm }
  ∃ v : TangentSpace 𝓘(ℝ, U) (1 : T),
    ofReal L (LieGroups.groupHomDifferentialValue (E := U) (F := V) (G := T) T.subtype v) =
      Complex.I • map j h ∧
    (1 : ℂ) ⊗ₜ[ℝ] v = Complex.I • hT ∧
    ∃ c : SmoothCocharacterValue U T,
      (∀ t : ℝ, cocharacterHomValue (E := U) (G := T) c (Circle.exp t) = Exponential.expValue (G := T) (t • v)) ∧
      (∀ t : ℝ, ((cocharacterHomValue (E := U) (G := T) c (Circle.exp t)) : G) =
        Exponential.expValue (G := G)
          (t • LieGroups.groupHomDifferentialValue (E := U) (F := V) (G := T) T.subtype v)) ∧
      (∀ χ : SmoothCharacterValue U T,
        (characterPairingValue (E := U) (G := T) χ c : ℂ) = complexCharacterDifferentialValue χ hT) ∧
      characterPairingValue (E := U) (G := T) α c = 2 ∧
      ∀ u w, IsCompactTriple h u w →
        ∃ (p : SL2Lie →ₗ⁅ℂ⁆ space D) (q : SU2Lie →ₗ⁅ℝ⁆ L)
          (φ : LieGroups.SmoothGroupHomValue (E := SU2Model) (F := V) SU₂ G),
          p (E ℂ) = u ∧ p (F ℂ) = w ∧ p (H ℂ) = h ∧
          (∀ x : SU2Lie, ∀ y : SL2Lie, y.val = x.val →
            ofReal L (q x) = map j (p y)) ∧
          (∀ X, LieGroups.groupHomDifferentialValue (E := SU2Model) (F := V) φ.val X = q (s X)) ∧
          ∀ z : Circle, φ.val (δ z) = (cocharacterHomValue (E := U) (G := T) c z : G)

end

set_option backward.isDefEq.respectTransparency false in
/-- Coroot cocharacters of the maximal torus, with the normalized Killing coroot
and the correspondence from the actual adjoint characters. -/
def compactCorootType : Prop :=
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
                            CorootFor T hMax.1.2.2 δ s D.incl χ.val (h : space D)
                              ((e.symm.toLinearMap.baseChange ℂ) (i h))

end

end Specs.GeoEleven.C05.CompactCoroot
