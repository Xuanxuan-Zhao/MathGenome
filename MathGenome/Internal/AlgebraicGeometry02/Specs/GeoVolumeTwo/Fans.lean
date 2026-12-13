import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.GroupTheory.Index

/-! Shared lattice and fan conventions for the toric chapters.
Cones and collections are extensional sets. The ambient constructions also
make sense on abelian groups, so one can form the star before establishing
freeness of its quotient. A fan always includes the lattice condition. -/
noncomputable section
open scoped TensorProduct
namespace GeoVolumeTwo.Toric
universe u v

variable (N : Type u) [AddCommGroup N]

def IsLattice : Prop := Module.Finite ℤ N ∧ Module.Free ℤ N

abbrev Character := Module.Dual ℤ N

abbrev RealSpace := ℝ ⊗[ℤ] N

abbrev RealDual := Module.Dual ℝ (RealSpace N)

def toReal : N →ₗ[ℤ] RealSpace N := TensorProduct.mk ℤ ℝ N 1

def extendCharacter : Character N →ₗ[ℤ] RealDual N := Module.Dual.baseChange ℝ

variable {N} {P : Type v} [AddCommGroup P]

def pairing (m : RealDual N) (x : RealSpace N) : ℝ := m x

def realMap (f : N →ₗ[ℤ] P) : RealSpace N →ₗ[ℝ] RealSpace P :=
  f.baseChange ℝ

/-- Finite lists include the empty family, generating the zero cone. -/
def positiveSpan {r : ℕ} (w : Fin r → N) : Set (RealSpace N) :=
  {x | ∃ a : Fin r → ℝ, (∀ i, 0 ≤ a i) ∧ x = ∑ i, a i • toReal N (w i)}

def RationalPolyhedral (σ : Set (RealSpace N)) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → N, σ = positiveSpan w

def StronglyConvex (σ : Set (RealSpace N)) : Prop :=
  ∀ x ∈ σ, -x ∈ σ → x = 0

def IsCone (σ : Set (RealSpace N)) : Prop :=
  RationalPolyhedral σ ∧ StronglyConvex σ

def dualCone (σ : Set (RealSpace N)) : Set (RealDual N) :=
  {m | ∀ x ∈ σ, 0 ≤ pairing m x}

/-- The zero functional allows the whole cone as a face. -/
def FaceOf (τ σ : Set (RealSpace N)) : Prop :=
  ∃ m ∈ dualCone σ, τ = {x ∈ σ | pairing m x = 0}

def relint (σ : Set (RealSpace N)) : Set (RealSpace N) :=
  letI := moduleTopology ℝ (RealSpace N)
  intrinsicInterior ℝ σ

def ray (w : N) : Set (RealSpace N) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = t • toReal N w}

def Primitive (w : N) : Prop :=
  w ≠ 0 ∧ ∀ (d : ℕ) (z : N), w = d • z → d = 1

def primitiveRays (σ : Set (RealSpace N)) : Set N :=
  {w | Primitive w ∧ FaceOf (ray w) σ}

def Simplicial (σ : Set (RealSpace N)) : Prop :=
  ∃ r : ℕ, ∃ w : Fin r → N, σ = positiveSpan w ∧ LinearIndependent ℝ (toReal N ∘ w)

def Regular (σ : Set (RealSpace N)) : Prop :=
  ∃ n r : ℕ, ∃ b : Module.Basis (Fin n) ℤ N, ∃ i : Fin r ↪ Fin n,
    σ = positiveSpan (fun j => b (i j))

def spanLattice (σ : Set (RealSpace N)) : Submodule ℤ N :=
  ((Submodule.span ℝ σ).restrictScalars ℤ).comap (toReal N)

/-- Used on simplicial cones, including the zero cone. -/
def multiplicity (σ : Set (RealSpace N)) : ℕ :=
  (Submodule.span ℤ (primitiveRays σ)).toAddSubgroup.relIndex
    (spanLattice σ).toAddSubgroup

def chartMonoid (σ : Set (RealSpace N)) : AddSubmonoid (Character N) where
  carrier := {m | extendCharacter N m ∈ dualCone σ}
  zero_mem' := by
    change extendCharacter N 0 ∈ dualCone σ
    rw [map_zero]
    exact fun _ _ => le_rfl
  add_mem' := by
    intro a b ha hb
    change extendCharacter N (a + b) ∈ dualCone σ
    rw [map_add]
    exact fun x hx => add_nonneg (ha x hx) (hb x hx)

/-- Combinatorial collections can be empty. -/
def FanAxioms (Δ : Set (Set (RealSpace N))) : Prop :=
  Δ.Finite ∧ (∀ σ ∈ Δ, IsCone σ) ∧
  (∀ σ ∈ Δ, ∀ τ, FaceOf τ σ → τ ∈ Δ) ∧
  ∀ σ ∈ Δ, ∀ τ ∈ Δ, FaceOf (σ ∩ τ) σ ∧ FaceOf (σ ∩ τ) τ

def IsFan (Δ : Set (Set (RealSpace N))) : Prop :=
  IsLattice N ∧ FanAxioms Δ ∧ ({0} : Set (RealSpace N)) ∈ Δ

def support (Δ : Set (Set (RealSpace N))) : Set (RealSpace N) := ⋃₀ Δ

def star (Δ : Set (Set (RealSpace N))) (τ : Set (RealSpace N)) :
    Set (Set (RealSpace (N ⧸ spanLattice τ))) :=
  {ρ | ∃ σ ∈ Δ, FaceOf τ σ ∧ ρ = realMap (spanLattice τ).mkQ '' σ}

def Compatible (f : N →ₗ[ℤ] P) (Δ : Set (Set (RealSpace N)))
    (Γ : Set (Set (RealSpace P))) : Prop :=
  ∀ σ ∈ Δ, ∃ τ ∈ Γ, Set.MapsTo (realMap f) σ τ

/-- Refinement relation on collections, with the finer fan first. -/
def Subdivides (Δ Γ : Set (Set (RealSpace N))) : Prop :=
  (∀ σ ∈ Δ, ∃ τ ∈ Γ, σ ⊆ τ) ∧
  ∀ τ ∈ Γ, ∀ x ∈ τ, ∃ σ ∈ Δ, σ ⊆ τ ∧ x ∈ σ

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.FanTypes
universe u v

def IsLattice := type_of% (@Toric.IsLattice.{u})
def Character := type_of% (@Toric.Character.{u})
def RealSpace := type_of% (@Toric.RealSpace.{u})
def RealDual := type_of% (@Toric.RealDual.{u})
def toReal := type_of% (@Toric.toReal.{u})
def extendCharacter := type_of% (@Toric.extendCharacter.{u})
def pairing := type_of% (@Toric.pairing.{u})
def realMap := type_of% (@Toric.realMap.{u, v})
def positiveSpan := type_of% (@Toric.positiveSpan.{u})
def RationalPolyhedral := type_of% (@Toric.RationalPolyhedral.{u})
def StronglyConvex := type_of% (@Toric.StronglyConvex.{u})
def IsCone := type_of% (@Toric.IsCone.{u})
def dualCone := type_of% (@Toric.dualCone.{u})
def FaceOf := type_of% (@Toric.FaceOf.{u})
def relint := type_of% (@Toric.relint.{u})
def ray := type_of% (@Toric.ray.{u})
def Primitive := type_of% (@Toric.Primitive.{u})
def primitiveRays := type_of% (@Toric.primitiveRays.{u})
def Simplicial := type_of% (@Toric.Simplicial.{u})
def Regular := type_of% (@Toric.Regular.{u})
def spanLattice := type_of% (@Toric.spanLattice.{u})
def multiplicity := type_of% (@Toric.multiplicity.{u})
def chartMonoid := type_of% (@Toric.chartMonoid.{u})
def FanAxioms := type_of% (@Toric.FanAxioms.{u})
def IsFan := type_of% (@Toric.IsFan.{u})
def support := type_of% (@Toric.support.{u})
def star := type_of% (@Toric.star.{u})
def Compatible := type_of% (@Toric.Compatible.{u, v})
def Subdivides := type_of% (@Toric.Subdivides.{u})

end GeoVolumeTwo.FanTypes
