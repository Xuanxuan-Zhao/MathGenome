import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.UnitaryRepresentationData
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.SetTheory.Cardinal.Basic

namespace Specs.GeoEleven.D03.ComplexActions

open AN06.Groups

universe u v w u'

/-- A finite-dimensional action with continuous orbits, in the unique Hausdorff
complex topological vector space topology on its carrier. -/
structure ContinuousRepresentation (G : Type u) (V : Type v) [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
    [FiniteDimensional ℂ V] where
  toRepresentation : Representation ℂ G V
  continuous_orbit : ∀ v : V, Continuous fun g => toRepresentation g v

section Algebraic

variable {G : Type u} {H : Type u'} {V : Type v} {W : Type w}
variable [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The algebraic Hom space, used for a finite-dimensional domain. -/
abbrev Hom (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :=
  Representation.IntertwiningMap ρ σ

/-- An invertible intertwiner, with underlying complex linear equivalence. -/
def RepresentationEquiv (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :=
  { e : V ≃ₗ[ℂ] W // ∀ g v, e (ρ g v) = σ g (e v) }

def actionEquiv (ρ : Representation ℂ G V) (g : G) : V ≃ₗ[ℂ] V :=
  { ρ g with
    invFun := ρ g⁻¹
    left_inv := fun v => by
      change (ρ g⁻¹ * ρ g) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    right_inv := fun v => by
      change (ρ g * ρ g⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl }

def restrict (ρ : Representation ℂ G V) (f : H →* G) : Representation ℂ H V :=
  ρ.comp f

noncomputable def character [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]

instance : CoeFun (ContinuousRepresentation G V) (fun _ => G → V →ₗ[ℂ] V) :=
  ⟨fun ρ => ρ.toRepresentation⟩

def restrictContinuous (ρ : ContinuousRepresentation G V) (f : H →ₜ* G) :
    ContinuousRepresentation H V :=
  ⟨restrict ρ.toRepresentation f.toMonoidHom,
    fun v => (ρ.continuous_orbit v).comp f.continuous⟩

end Algebraic

section Unitary

variable {G : Type u} {H : Type u'} {V : Type v} {W : Type w}
variable [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The underlying Mathlib representation of a strongly continuous unitary action. -/
def unitaryToRepresentation (ρ : UnitaryRepresentation G V) : Representation ℂ G V where
  toFun g := (ρ g).toLinearMap
  map_one' := by ext v; change ρ 1 v = v; simp
  map_mul' g h := by
    change (ρ.toMonoidHom (g * h)).toLinearMap = _
    rw [map_mul]
    rfl

def unitaryToContinuous [FiniteDimensional ℂ V] (ρ : UnitaryRepresentation G V) :
    ContinuousRepresentation G V :=
  ⟨unitaryToRepresentation ρ, ρ.continuous_orbit⟩

/-- Bounded complex intertwiners for representations on normed spaces. -/
def boundedIntertwiners (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Submodule ℂ (V →L[ℂ] W) where
  carrier := { T | ∀ g v, T (ρ g v) = σ g (T v) }
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU g v
    change T (ρ g v) + U (ρ g v) = σ g (T v + U v)
    rw [hT g v, hU g v, map_add]
  smul_mem' := by
    intro c T hT g v
    change c • T (ρ g v) = σ g (c • T v)
    rw [hT g v, map_smul]

abbrev BoundedIntertwiner (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :=
  ↥(boundedIntertwiners ρ σ)

noncomputable def homEquivBounded [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Hom ρ σ ≃ₗ[ℂ] BoundedIntertwiner ρ σ where
  toFun T := ⟨T.toLinearMap.toContinuousLinearMap, T.isIntertwining⟩
  invFun T := T.val.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ σ T.property
  left_inv _ := Representation.IntertwiningMap.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictUnitary [Group H] [TopologicalSpace H] (ρ : UnitaryRepresentation G V)
    (f : H →ₜ* G) : UnitaryRepresentation H V :=
  ⟨ρ.toMonoidHom.comp f.toMonoidHom, fun v => (ρ.continuous_orbit v).comp f.continuous⟩

/-- The paper uses the inner product linear in its first argument. -/
def paperInner (v w : V) : ℂ := inner ℂ w v

noncomputable def matrixCoefficient {ι : Type*} [Fintype ι] (ρ : UnitaryRepresentation G V)
    (b : OrthonormalBasis ι ℂ V) (i j : ι) (g : G) : ℂ :=
  paperInner (ρ g (b j)) (b i)

/-- In the invariant subspace the inverse is the restriction of the inverse action. -/
def subrepresentation (ρ : UnitaryRepresentation G V) (S : Submodule ℂ V)
    (hS : ρ.IsInvariant S) : UnitaryRepresentation G S := by
  let f (g : G) : S →ₗᵢ[ℂ] S :=
    ⟨(ρ g).toLinearMap.restrict (hS g), fun v => (ρ g).norm_map (v : V)⟩
  have mul_act (g h : G) (v : V) : ρ (g * h) v = ρ g (ρ h v) := by
    rw [map_mul]
    rfl
  have one_act (v : V) : ρ 1 v = v := by simp
  let e (g : G) : S ≃ₗᵢ[ℂ] S :=
    LinearIsometryEquiv.ofLinearIsometry (f g) (f g⁻¹).toLinearMap
      (by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change ρ g (ρ g⁻¹ (v : V)) = v
        rw [← mul_act, mul_inv_cancel, one_act])
      (by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change ρ g⁻¹ (ρ g (v : V)) = v
        rw [← mul_act, inv_mul_cancel, one_act])
  exact {
    toMonoidHom := {
      toFun := e
      map_one' := LinearIsometryEquiv.ext (fun v => Subtype.ext (one_act v))
      map_mul' := fun g h => LinearIsometryEquiv.ext (fun v => Subtype.ext (mul_act g h v)) }
    continuous_orbit := fun v =>
      (ρ.continuous_orbit (v : V)).subtype_mk (fun g => hS g v v.property) }

/-- All actual invariant copies of the specified unitary type contribute to the closed span. -/
def isotypicSubspace [CompleteSpace V] [CompleteSpace W]
    (ρ : UnitaryRepresentation G V) (σ : UnitaryRepresentation G W)
    (_ : σ.IsIrreducible) : Submodule ℂ V :=
  (⨆ S : { S : Submodule ℂ V // ∃ hS : ρ.IsInvariant S,
      (subrepresentation ρ S hS).Equivalent σ }, S.val).topologicalClosure

/-- Internal Hilbert direct sum into finite-dimensional irreducible subspaces.
The index is the set of summands, which may be empty or infinite. -/
structure HilbertDecomposition [CompleteSpace V] (ρ : UnitaryRepresentation G V) where
  summands : Set (Submodule ℂ V)
  finiteDimensional (S : summands) : FiniteDimensional ℂ S.val
  invariant (S : summands) : ρ.IsInvariant S.val
  irreducible (S : summands) : (subrepresentation ρ S.val (invariant S)).IsIrreducible
  orthogonal : OrthogonalFamily ℂ (fun S : summands => ↥S.val) (fun S => S.val.subtypeₗᵢ)
  dense : (⨆ S : summands, S.val).topologicalClosure = ⊤

def HilbertDecomposition.copies [CompleteSpace V] [CompleteSpace W]
    {ρ : UnitaryRepresentation G V} (D : HilbertDecomposition ρ)
    (σ : UnitaryRepresentation G W) :=
  { S : D.summands // (subrepresentation ρ S.val (D.invariant S)).Equivalent σ }

def HilbertDecomposition.multiplicity [CompleteSpace V] [CompleteSpace W]
    {ρ : UnitaryRepresentation G V} (D : HilbertDecomposition ρ)
    (σ : UnitaryRepresentation G W) : Cardinal.{v} :=
  Cardinal.mk (D.copies σ)

def subrepresentationApplyProp : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : UnitaryRepresentation G V) (S : Submodule ℂ V) (hS : ρ.IsInvariant S)
    (g : G) (v : S), (subrepresentation ρ S hS g v : V) = ρ g (v : V)

def matrixCoefficientToMatrixProp : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d : ℕ}
    (ρ : UnitaryRepresentation G V) (b : OrthonormalBasis (Fin d) ℂ V)
    (i j : Fin d) (g : G), matrixCoefficient ρ b i j g = (ρ.toMatrix b g).val i j

end Unitary

set_option linter.checkUnivs false in
section

def ContinuousRepresentationType := type_of% (@ContinuousRepresentation)
def RepresentationEquivType := type_of% (@RepresentationEquiv)
def actionEquivType := type_of% (@actionEquiv)
def restrictType := type_of% (@restrict)
def characterType := type_of% (@character)
def restrictContinuousType := type_of% (@restrictContinuous)
def unitaryToRepresentationType := type_of% (@unitaryToRepresentation)
def unitaryToContinuousType := type_of% (@unitaryToContinuous)
def HomType := type_of% (@Hom)
def boundedIntertwinersType := type_of% (@boundedIntertwiners)
def BoundedIntertwinerType := type_of% (@BoundedIntertwiner)
def homEquivBoundedType := type_of% (@homEquivBounded)
def restrictUnitaryType := type_of% (@restrictUnitary)
def paperInnerType := type_of% (@paperInner)
def matrixCoefficientType := type_of% (@matrixCoefficient)
def subrepresentationType := type_of% (@subrepresentation)
def isotypicSubspaceType := type_of% (@isotypicSubspace)
def HilbertDecompositionType := type_of% (@HilbertDecomposition)
def copiesType := type_of% (@HilbertDecomposition.copies)
def multiplicityType := type_of% (@HilbertDecomposition.multiplicity)

abbrev continuousRepresentationValue : ContinuousRepresentationType := @ContinuousRepresentation
abbrev hilbertDecompositionValue : HilbertDecompositionType := @HilbertDecomposition

end

end Specs.GeoEleven.D03.ComplexActions
