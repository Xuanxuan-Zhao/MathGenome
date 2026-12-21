import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.Complexification
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.LinearAlgebra.TensorProduct.Tower

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.CharacterDefs

noncomputable section

section SmoothHom

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [CommGroup H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]

/-- Smooth homomorphisms into an abelian Lie group, under pointwise multiplication. -/
def smoothHomSubgroupValue : Subgroup (G →* H) where
  carrier := {f | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f}
  one_mem' := contMDiff_const
  mul_mem' hf hg := ContMDiff.mul hf hg
  inv_mem' hf := ContMDiff.inv hf

end SmoothHom

variable (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] [ChartedSpace E G]

section Character

variable [Group G]

/-- Smooth characters with the pointwise group law written additively. This
definition also applies to noncompact connected abelian Lie groups. -/
abbrev SmoothCharacterValue :=
  Additive ↥(smoothHomSubgroupValue (E := E) (F := EuclideanSpace ℝ (Fin 1))
    (G := G) (H := Circle))

variable {E G}

/-- Evaluation as a multiplicative homomorphism on the original Lie group. -/
def characterHomValue (χ : SmoothCharacterValue E G) : G →* Circle :=
  χ.toMul.val

end Character

section Cocharacter

variable [CommGroup G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Smooth cocharacters with the pointwise group law written additively. -/
abbrev SmoothCocharacterValue :=
  Additive ↥(smoothHomSubgroupValue (E := EuclideanSpace ℝ (Fin 1)) (F := E)
    (G := Circle) (H := G))

variable {E G}

def cocharacterHomValue (cochar : SmoothCocharacterValue E G) : Circle →* G :=
  cochar.toMul.val

/-- The convention using t in radians. -/
def IsCharacterPairingValue (χ : SmoothCharacterValue E G) (cochar : SmoothCocharacterValue E G)
    (n : ℤ) : Prop :=
  ∀ t : ℝ, characterHomValue χ (cocharacterHomValue cochar (Circle.exp t)) = Circle.exp ((n : ℝ) * t)

open Classical in
/-- The unique integer in the circle identity, with zero as the default. -/
def characterPairingValue (χ : SmoothCharacterValue E G) (cochar : SmoothCocharacterValue E G) : ℤ :=
  if h : ∃! n, IsCharacterPairingValue χ cochar n then h.exists.choose else 0

end Cocharacter

section Differential

/-- The imaginary axis inside the complex numbers as a real vector space. -/
def imaginaryAxisValue : Submodule ℝ ℂ := ℝ ∙ Complex.I

/-- The circle's tangent at one in its ambient complex coordinate. -/
def circleTangentInclusionValue : TangentSpace (𝓡 1) (1 : Circle) →L[ℝ] ℂ :=
  mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) 1

def circleTangentInclusion_rangeType : Prop :=
  circleTangentInclusionValue.toLinearMap.range = imaginaryAxisValue

def circleTangentInclusion_injectiveType : Prop :=
  Function.Injective circleTangentInclusionValue

def circleTangentInclusion_expType : Prop :=
  circleTangentInclusionValue (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = Complex.I

variable {E G} [Group G]

/-- The differential at the identity, expressed in the complex coordinate
of the circle inclusion. -/
def characterDifferentialValue (χ : SmoothCharacterValue E G) :
    TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun g => (characterHomValue χ g : ℂ)) 1

/-- Complex-linear extension of the differential of the character. -/
def complexCharacterDifferentialValue (χ : SmoothCharacterValue E G) :
    Specs.GeoEleven.C05.Complexification.space (TangentSpace 𝓘(ℝ, E) (1 : G)) →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z => z • (characterDifferentialValue χ).toLinearMap
      map_add' := fun z w => add_smul z w _
      map_smul' := fun z w => mul_smul z w _ }

end Differential

section Weight

variable {E G} [Group G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The simultaneous eigenspace for the given group character. -/
def characterWeightSpaceValue (ρ : G →* (V →ₗ[ℂ] V)) (χ : SmoothCharacterValue E G) :
    Submodule ℂ V where
  carrier := {v | ∀ g : G, ρ g v = (characterHomValue χ g : ℂ) • v}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro v w hv hw g
    rw [map_add, hv g, hw g, smul_add]
  smul_mem' := by
    intro z v hv g
    rw [map_smul, hv g, smul_comm z (characterHomValue χ g : ℂ) v]

end Weight

def smoothHomSubgroupType := type_of% @smoothHomSubgroupValue
def SmoothCharacterType := type_of% @SmoothCharacterValue
def characterHomType := type_of% @characterHomValue
def SmoothCocharacterType := type_of% @SmoothCocharacterValue
def cocharacterHomType := type_of% @cocharacterHomValue
def IsCharacterPairingType := type_of% @IsCharacterPairingValue
def characterPairingType := type_of% @characterPairingValue
def imaginaryAxisType := type_of% @imaginaryAxisValue
def circleTangentInclusionType := type_of% @circleTangentInclusionValue
def characterDifferentialType := type_of% @characterDifferentialValue
def complexCharacterDifferentialType := type_of% @complexCharacterDifferentialValue
def characterWeightSpaceType := type_of% @characterWeightSpaceValue

def mem_smoothHomSubgroupType : Prop :=
  ∀ {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [CommGroup H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H],
    ∀ f : G →* H, f ∈ smoothHomSubgroupValue (E := E) (F := F) ↔
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f

def characterHom_smoothType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ∀ χ : SmoothCharacterValue E G, ContMDiff 𝓘(ℝ, E) (𝓡 1) ∞ (characterHomValue χ)

def characterHom_addType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ∀ (χ ψ : SmoothCharacterValue E G) (g : G),
      characterHomValue (χ + ψ) g = characterHomValue χ g * characterHomValue ψ g

def cocharacterHom_smoothType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ c : SmoothCocharacterValue E G, ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (cocharacterHomValue c)

def cocharacterHom_addType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (c d : SmoothCocharacterValue E G) (z : Circle),
      cocharacterHomValue (c + d) z = cocharacterHomValue c z * cocharacterHomValue d z

def characterPairing_specType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ (χ : SmoothCharacterValue E G) (c : SmoothCocharacterValue E G),
      (∃! n, IsCharacterPairingValue χ c n) → IsCharacterPairingValue χ c (characterPairingValue χ c)

def characterDifferential_factorType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ∀ (χ : SmoothCharacterValue E G) (v : TangentSpace 𝓘(ℝ, E) (1 : G)),
      characterDifferentialValue χ v =
        circleTangentInclusionValue (mfderiv 𝓘(ℝ, E) (𝓡 1) (characterHomValue χ) 1 v)

def characterDifferential_memType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ∀ (χ : SmoothCharacterValue E G) (v : TangentSpace 𝓘(ℝ, E) (1 : G)),
      characterDifferentialValue χ v ∈ imaginaryAxisValue

def complexCharacterDifferential_tmulType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G],
    ∀ (χ : SmoothCharacterValue E G) (z : ℂ) (v : TangentSpace 𝓘(ℝ, E) (1 : G)),
      complexCharacterDifferentialValue χ (z ⊗ₜ[ℝ] v) = z * characterDifferentialValue χ v

def mem_characterWeightSpaceType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {V : Type*} [AddCommGroup V] [Module ℂ V],
    ∀ (ρ : G →* (V →ₗ[ℂ] V)) (χ : SmoothCharacterValue E G) (v : V),
      v ∈ characterWeightSpaceValue ρ χ ↔ ∀ g : G, ρ g v = (characterHomValue χ g : ℂ) • v

end

end Specs.GeoEleven.CharacterDefs
