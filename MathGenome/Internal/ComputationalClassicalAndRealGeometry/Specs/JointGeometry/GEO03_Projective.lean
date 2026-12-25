import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Projective geometry conventions for GEO-03

The acting division ring is `K`. For a right space over `D` it is `Dᵐᵒᵖ`.
In coordinates we use the ordinary pointwise module structures, including the
right regular module `Module Dᵐᵒᵖ D` in each division-ring coordinate.
-/

open MulOpposite

namespace JointGeometry.ProjectiveSpec

-- The type aliases intentionally quantify over independent universes.
set_option linter.checkUnivs false

def pointSetType := ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V],
  Submodule K V → Set (Projectivization K V)

/-- The projective point set of a vector subspace. -/
def pointSet : pointSetType := by
  intro K V _ _ _ U
  exact {p | p.submodule ≤ U}

def dimensionType := ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V],
  Submodule K V → ℤ

/-- Projective dimension for finite-dimensional subspaces, including dimension -1 at zero. -/
noncomputable def dimension : dimensionType := by
  intro K V _ _ _ U
  exact (Module.finrank K U : ℤ) - 1

def subspacePredicateType := ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V],
  Submodule K V → Prop

def IsLine : subspacePredicateType := by
  intro K V _ _ _ U
  exact Module.finrank K U = 2

def IsPlane : subspacePredicateType := by
  intro K V _ _ _ U
  exact Module.finrank K U = 3

/-- A hyperplane has a one-dimensional vector quotient. -/
def IsHyperplane : subspacePredicateType := by
  intro K V _ _ _ U
  exact Module.finrank K (V ⧸ U) = 1

def projectivityType := ∀ {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
  (V ≃ₗ[K] W) → Projectivization K V → Projectivization K W

/-- The point map induced by an invertible linear map. -/
def projectivity : projectivityType := by
  intro K V W _ _ _ _ _ e
  exact Projectivization.map e.toLinearMap e.injective

def isProjectivityType := ∀ {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W],
  (Projectivization K V → Projectivization K W) → Prop

/-- A projectivity is a point map admitting a linear equivalence inducing it. -/
def IsProjectivity : isProjectivityType := by
  intro K V W _ _ _ _ _ f
  exact ∃ e, projectivity e = f

def projectivityBijective : Prop := ∀ {K V W : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W),
  Function.Bijective (projectivity e)

def rightSMulType := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
  V → D → V

/-- Multiplication of a vector by a scalar on its right. -/
def rightSMul : rightSMulType := by
  intro D V _ _ _ v a
  exact op a • v

def rightCoordinateSMul : Prop := ∀ {D ι : Type*} [DivisionRing D]
    (v : ι → D) (a : D) (i : ι), rightSMul v a i = v i * a

/-- Equality of homogeneous coordinates in the right-space convention. -/
def rightMkEqMk : Prop := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (v w : V) (hv : v ≠ 0) (hw : w ≠ 0),
  Projectivization.mk Dᵐᵒᵖ v hv = Projectivization.mk Dᵐᵒᵖ w hw ↔
    ∃ a : D, a ≠ 0 ∧ rightSMul w a = v

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).toRingHom
      (RingEquiv.toOpposite F).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite F)

local instance (F : Type*) [Field F] :
    RingHomInvPair (RingEquiv.toOpposite F).symm.toRingHom
      (RingEquiv.toOpposite F).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite F)

def fieldCoordinateEquivType :=
  ∀ (F ι : Type*) [Field F], (ι → F) ≃ₛₗ[(RingEquiv.toOpposite F).toRingHom] (ι → F)

/-- The identity on coordinate vectors, with scalars transported by `op`. -/
def fieldCoordinateEquiv : fieldCoordinateEquivType := by
  intro F ι _
  exact { Equiv.refl (ι → F) with
    map_add' := fun _ _ => rfl
    map_smul' := fun a v => funext fun i => mul_comm a (v i) }

def fieldCoordinateMapType := ∀ (F ι : Type*) [Field F],
  Projectivization F (ι → F) → Projectivization Fᵐᵒᵖ (ι → F)

/-- A homogeneous coordinate class passes to the same vector class in the right model. -/
def fieldCoordinateMap : fieldCoordinateMapType := by
  intro F ι _
  exact Projectivization.map (fieldCoordinateEquiv F ι).toLinearMap
    (fieldCoordinateEquiv F ι).injective

def fieldCoordinateMapBijective : Prop := ∀ (F ι : Type*) [Field F],
  Function.Bijective (fieldCoordinateMap F ι)

def fieldCoordinateMapMk : Prop := ∀ (F ι : Type*) [Field F] (v : ι → F) (hv : v ≠ 0),
  fieldCoordinateMap F ι (Projectivization.mk F v hv) = Projectivization.mk Fᵐᵒᵖ v hv

end JointGeometry.ProjectiveSpec
