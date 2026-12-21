import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

open scoped ContDiff Manifold TensorProduct Specs.GeoEleven.MatrixGL

set_option linter.checkUnivs false
set_option linter.overlappingInstances false

noncomputable section

namespace Specs.GeoEleven.D03.RepresentationDifferential

attribute [local instance] LieRing.ofAssociativeRing

variable {E G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The given group representation, valued in the invertible complex endomorphisms. -/
def toGL (ρ : Representation ℂ G V) : G →* (V →L[ℂ] V)ˣ :=
  ((MatrixGL.endToContinuousValue (𝕜 := ℂ) (V := V)).toAlgHom.toMonoidHom.comp ρ).toHomUnits

/-- Smoothness in the real manifold structure on the complex general linear group. -/
def IsSmooth (ρ : Representation ℂ G V) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ (toGL ρ)

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G

/-- The ambient derivative of the representation at the identity, in algebraic endomorphisms. -/
def realDifferential (ρ : Representation ℂ G V) : 𝔤 →ₗ[ℝ] Module.End ℂ V :=
  let e := (MatrixGL.endToContinuousValue (𝕜 := ℂ) (V := V)).symm.toLinearEquiv
  (e.restrictScalars ℝ).toLinearMap.comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V)
        (fun g => (toGL ρ g : V →L[ℂ] V)) (1 : G)).toLinearMap

@[local instance]
private theorem lieGroup_minSmoothness [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤ℂ" => Specs.GeoEleven.C05.Complexification.space 𝔤

/-- Complex-linear extension of the identity differential. -/
def complexDifferential (ρ : Representation ℂ G V) : 𝔤ℂ →ₗ[ℂ] Module.End ℂ V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z : ℂ => z • realDifferential (E := E) ρ
      map_add' := fun a b => add_smul a b _
      map_smul' := by
        intro a b
        apply LinearMap.ext
        intro x
        exact mul_smul a b (realDifferential (E := E) ρ x) }

def complexDifferential_tmulType : Prop :=
  ∀ {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (z : ℂ) (x : GroupLieAlgebra 𝓘(ℝ, E) G),
    complexDifferential ρ (z ⊗ₜ[ℝ] x) = z • realDifferential ρ x

/-- The real differential is a Lie homomorphism into the commutator Lie algebra. -/
def realDifferential_map_lieType : Prop :=
  ∀ {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ x y : GroupLieAlgebra 𝓘(ℝ, E) G,
      realDifferential ρ ⁅x, y⁆ = ⁅realDifferential ρ x, realDifferential ρ y⁆

/-- The complex differential is a complex Lie homomorphism. -/
def complexDifferential_map_lieType : Prop :=
  ∀ {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    ∀ x y : Specs.GeoEleven.C05.Complexification.space (GroupLieAlgebra 𝓘(ℝ, E) G),
      complexDifferential ρ ⁅x, y⁆ = ⁅complexDifferential ρ x, complexDifferential ρ y⁆

/-- The complexified differential acts on the original representation space by evaluation. -/
def exists_differentialLieModuleType : Prop :=
  ∀ {E G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), IsSmooth (E := E) ρ →
    let L := Specs.GeoEleven.C05.Complexification.space (GroupLieAlgebra 𝓘(ℝ, E) G)
    ∃ m : LieRingModule L V, @LieModule ℂ L V _ _ _ _ _ m ∧
      ∀ (x : L) (v : V), @Bracket.bracket _ _ m.toBracket x v = complexDifferential ρ x v

def toGLType := type_of% (@toGL)
def IsSmoothType := type_of% (@IsSmooth)
def realDifferentialType := type_of% (@realDifferential)
def complexDifferentialType := type_of% (@complexDifferential)

end Specs.GeoEleven.D03.RepresentationDifferential
