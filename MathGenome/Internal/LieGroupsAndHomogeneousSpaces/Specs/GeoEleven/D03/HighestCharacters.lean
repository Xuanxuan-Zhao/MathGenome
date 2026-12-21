import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CharacterDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RepresentationDifferential
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Group.Subgroup

open scoped ContDiff Manifold TensorProduct

namespace Specs.GeoEleven.D03.HighestCharacters

open CharacterDefs
open ComplexActions (ContinuousRepresentation RepresentationEquiv)

noncomputable section

section Roots

variable {E A G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {T : Subgroup G} [ChartedSpace A T]

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "𝔤ℂ" => C05.Complexification.space 𝔤

/-- The adjoint weight space of a smooth character of the actual torus subgroup. -/
def adjointWeightSpace (α : SmoothCharacterValue A T) : Submodule ℂ 𝔤ℂ :=
  ⨅ t : T, LinearMap.ker
    ((show 𝔤 →ₗ[ℝ] 𝔤 from (Adjoint.adjointLinearValue (E := E) (t : G)).toLinearMap).baseChange ℂ -
      (characterHomValue α t : ℂ) • LinearMap.id)

/-- Roots are the nontrivial characters occurring in the complexified adjoint action. -/
def roots (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : Subgroup G) [ChartedSpace A T] : Set (SmoothCharacterValue A T) :=
  {α | α ≠ 0 ∧ adjointWeightSpace (E := E) α ≠ ⊥}

/-- A real tangent direction specifying an ordering of the roots. -/
def IsRegular (x : TangentSpace 𝓘(ℝ, A) (1 : T)) : Prop :=
  ∀ α ∈ roots (E := E) A T, (characterDifferentialValue α x).im ≠ 0

/-- The positive system of a regular direction, using the circle coordinate in radians. -/
def positiveRoots (x : TangentSpace 𝓘(ℝ, A) (1 : T)) : Set (SmoothCharacterValue A T) :=
  {α ∈ roots (E := E) A T | 0 < (characterDifferentialValue α x).im}

/-- The simple roots are the indecomposable positive roots. -/
def simpleRoots (x : TangentSpace 𝓘(ℝ, A) (1 : T)) : Set (SmoothCharacterValue A T) :=
  {α ∈ positiveRoots (E := E) x |
    ¬ ∃ β ∈ positiveRoots (E := E) x, ∃ γ ∈ positiveRoots (E := E) x, α = β + γ}

open scoped IsMulCommutative

variable [IsMulCommutative T] [LieGroup 𝓘(ℝ, A) ∞ T]

/-- The normalized complex coroot vector is the ambient velocity of the cocharacter
divided by (i). The curve uses the same radians convention as the pairing. -/
def corootVector (c : SmoothCocharacterValue A T) : 𝔤ℂ :=
  let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)
  let w := LieGroups.groupHomDifferentialValue (E := EuclideanSpace ℝ (Fin 1))
    (F := A) (cocharacterHomValue c) v
  (-Complex.I) ⊗ₜ[ℝ] LieGroups.groupHomDifferentialValue (E := A) (F := E) T.subtype w

variable [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G]

set_option backward.isDefEq.respectTransparency false in
/-- The coroot cocharacter paired with a root has the normalized Cartan element
of an (mathfrak{sl}_2) triple in the opposite adjoint root spaces. -/
def IsCoroot (α : SmoothCharacterValue A T) (c : SmoothCocharacterValue A T) : Prop :=
  letI : LieRing 𝔤 := TangentLie.tangentLieRingValue (E := E) (G := G)
  letI : LieAlgebra ℝ 𝔤 := TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  let h := corootVector (E := E) c
  α ∈ roots (E := E) A T ∧
    ∃ e ∈ adjointWeightSpace (E := E) α, ∃ f ∈ adjointWeightSpace (E := E) (-α),
      e ≠ 0 ∧ f ≠ 0 ∧ ⁅e, f⁆ = h ∧ ⁅h, e⁆ = (2 : ℂ) • e ∧ ⁅h, f⁆ = -(2 : ℂ) • f

/-- A character of (T) is dominant when its pairing with each simple coroot is
nonnegative. The indexing uses the actual simple roots of the chosen direction. -/
def IsDominant {x : TangentSpace 𝓘(ℝ, A) (1 : T)}
    (coroot : ∀ α : simpleRoots (E := E) x,
      {c : SmoothCocharacterValue A T // IsCoroot (E := E) α.val c})
    (χ : SmoothCharacterValue A T) : Prop :=
  ∀ α, 0 ≤ characterPairingValue χ (coroot α).val

end Roots

section Highest

variable {E A G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {T : Subgroup G} [ChartedSpace A T]

variable {F L V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group L] [TopologicalSpace L] [ChartedSpace F L]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- The joint eigenspace condition and positive-root annihilation can be used
with either the identity on the base Lie algebra or the complexified covering derivative. -/
def HasHighestVector {S : Type*} [Group S] [TopologicalSpace S] {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (x : TangentSpace 𝓘(ℝ, A) (1 : T)) (j : S →* L)
    (d : C05.Complexification.space (GroupLieAlgebra 𝓘(ℝ, F) L) →ₗ[ℂ]
      C05.Complexification.space (GroupLieAlgebra 𝓘(ℝ, E) G))
    (ρ : Representation ℂ L V) (χ : SmoothCharacterValue B S) : Prop :=
  ∃ v ∈ characterWeightSpaceValue (ρ.comp j) χ, v ≠ 0 ∧
    ∀ α ∈ positiveRoots (E := E) x, ∀ y,
      d y ∈ adjointWeightSpace (E := E) α →
        RepresentationDifferential.complexDifferential (E := F) ρ y v = 0

/-- The highest character condition on the original maximal torus. -/
def IsHighestCharacter (x : TangentSpace 𝓘(ℝ, A) (1 : T))
    (ρ : Representation ℂ G V) (χ : SmoothCharacterValue A T) : Prop :=
  HasHighestVector (E := E) x T.subtype LinearMap.id ρ χ

variable [IsTopologicalGroup L]

/-- The identity component of the full preimage of the torus, as a subgroup of
the covering group with its inherited topology. -/
def connectedTorusLift (p : L →* G) (T : Subgroup G) : Subgroup L :=
  (Subgroup.connectedComponentOfOne (T.comap p)).map (T.comap p).subtype

/-- The highest character condition upstairs, using preimages of the positive
adjoint root spaces under the complexified identity derivative of the cover. -/
def IsHighestCharacterOnCover (p : L →* G)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace B (connectedTorusLift p T)]
    (x : TangentSpace 𝓘(ℝ, A) (1 : T)) (ρ : Representation ℂ L V)
    (χ : SmoothCharacterValue B (connectedTorusLift p T)) : Prop :=
  HasHighestVector (E := E) x (connectedTorusLift p T).subtype
    ((LieGroups.groupHomDifferentialValue (E := F) (F := E) p).toLinearMap.baseChange ℂ) ρ χ

end Highest

section Classes

variable {G L : Type*} [Group G] [TopologicalSpace G] [Group L] [TopologicalSpace L]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous representation descends when it is isomorphic to a pullback
of a continuous representation on the base. A linear isomorphism allows the
descended representation to be transported to the same carrier. -/
def Descends (p : L →* G) (ρ : ContinuousRepresentation L V) : Prop :=
  ∃ σ : ContinuousRepresentation G V,
    Nonempty (RepresentationEquiv ρ.toRepresentation (σ.toRepresentation.comp p))

/-- Finite-dimensional continuous irreducibles in standard complex coordinates. -/
def IrreducibleModel (G : Type*) [Group G] [TopologicalSpace G] :=
  Σ n : ℕ, {ρ : ContinuousRepresentation G (Fin n → ℂ) // ρ.toRepresentation.IsIrreducible}

/-- The equivalence relation is by invertible complex intertwiners. -/
def irreducibleModelSetoid (G : Type*) [Group G] [TopologicalSpace G] :
    Setoid (IrreducibleModel G) where
  r a b := Nonempty (RepresentationEquiv a.2.val.toRepresentation b.2.val.toRepresentation)
  iseqv := by
    constructor
    · intro a
      exact ⟨⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩⟩
    · rintro a b ⟨⟨e, he⟩⟩
      refine ⟨⟨e.symm, fun g v => e.injective ?_⟩⟩
      rw [e.apply_symm_apply, he, e.apply_symm_apply]
    · rintro a b c ⟨⟨e, he⟩⟩ ⟨⟨f, hf⟩⟩
      exact ⟨⟨e.trans f, fun g v => by change f (e _) = _; rw [he, hf]; rfl⟩⟩

/-- Ordinary complex isomorphism classes of finite-dimensional continuous irreducibles. -/
def IrreducibleClass (G : Type*) [Group G] [TopologicalSpace G] :=
  Quotient (irreducibleModelSetoid G)

end Classes

def adjointWeightSpaceType := type_of% @adjointWeightSpace
def rootsType := type_of% @roots
def IsRegularType := type_of% @IsRegular
def positiveRootsType := type_of% @positiveRoots
def simpleRootsType := type_of% @simpleRoots
def corootVectorType := type_of% @corootVector
def IsCorootType := type_of% @IsCoroot
def IsDominantType := type_of% @IsDominant
def HasHighestVectorType := type_of% @HasHighestVector
def IsHighestCharacterType := type_of% @IsHighestCharacter
def connectedTorusLiftType := type_of% @connectedTorusLift
def IsHighestCharacterOnCoverType := type_of% @IsHighestCharacterOnCover
def DescendsType := type_of% @Descends
def IrreducibleModelType := type_of% @IrreducibleModel
def irreducibleModelSetoidType := type_of% @irreducibleModelSetoid
def IrreducibleClassType := type_of% @IrreducibleClass

end

end Specs.GeoEleven.D03.HighestCharacters
