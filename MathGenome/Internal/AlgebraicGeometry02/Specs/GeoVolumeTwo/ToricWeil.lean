import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricOrbits
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors

noncomputable section
open AlgebraicGeometry CategoryTheory Order SchemeFoundations.DivisorSpecs
universe u
namespace GeoVolumeTwo.Toric

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
  {Δ : Set (Set (RealSpace N))}

abbrev FanRay (Δ : Set (Set (RealSpace N))) :=
  {v : N // Primitive v ∧ ray v ∈ Δ}

def rayWeight (v : N) : Character N →+ ℤ where
  toFun m := m v
  map_zero' := rfl
  map_add' _ _ := rfl

def rayPairing (Δ : Set (Set (RealSpace N))) :
    Character N →+ (FanRay Δ → ℤ) where
  toFun m v := m v.val
  map_zero' := rfl
  map_add' _ _ := rfl

variable (A : Model k Δ)
abbrev BoundaryPrime := {x : A.X.left // coheight x = 1 ∧ x ∉ Set.range A.embedding.left}

theorem Model.locNoeth : IsLocallyNoetherian A.X.left := by
  letI := A.finiteType.1
  exact LocallyOfFiniteType.isLocallyNoetherian A.X.hom

attribute [local instance] Model.integral Model.locNoeth Model.openT

def laurentGerm : Laurent k (Character N) →+* A.X.left.functionField := by
  let R := CommRingCat.of (Laurent k (Character N))
  let U := A.embedding.left ''ᵁ ⊤
  letI : Nonempty U := by
    obtain ⟨x⟩ := A.dense.nonempty
    exact ⟨⟨A.embedding.left x, x, trivial, rfl⟩⟩
  exact ((Scheme.ΓSpecIso R).inv ≫ (A.embedding.left.appIso ⊤).inv ≫
    A.X.left.germToFunctionField U).hom

def RayCenters (p : FanRay Δ ≃ BoundaryPrime A) : Prop :=
  ∀ v σ h, (p v).val ∈ Set.range (A.j σ h) ↔ ray v.val ⊆ σ

def RayOrders (p : FanRay Δ ≃ BoundaryPrime A) : Prop :=
  ∀ v (f : Laurent k (Character N)), f ≠ 0 →
    HasWeightOrder (rayWeight v.val) f (Scheme.ord (laurentGerm A f) (p v).val)

def BoundaryMap (p : FanRay Δ ≃ BoundaryPrime A)
    (D : (FanRay Δ → ℤ) →+ WeilDiv A.X.left) : Prop :=
  ∀ a, (∀ v, weilCoefficient (D a) (p v).val = a v) ∧
    ∀ x, x ∉ Set.range (fun v => (p v).val) → weilCoefficient (D a) x = 0

def Presentation (D : (FanRay Δ → ℤ) →+ WeilDiv A.X.left) : Prop :=
  (∀ m x, weilCoefficient (D (rayPairing Δ m)) x =
    Scheme.ord (laurentGerm A (chi k m)) x) ∧
  (∀ m, m ∈ (rayPairing Δ).ker ↔ ∀ v : FanRay Δ, m v.val = 0) ∧
  let q := (QuotientAddGroup.mk' (PrincipalWeil A.X.left)).comp D
  Function.Surjective q ∧ q.ker = (rayPairing Δ).range

end GeoVolumeTwo.Toric

namespace GeoVolumeTwo.ToricWeilSpec
open Toric

def boundary : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ),
    Finite (FanRay Δ) ∧ ∃ p, RayCenters A p ∧ RayOrders A p

def classes : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ),
    ∃ p, RayCenters A p ∧ RayOrders A p ∧ ∃ D, BoundaryMap A p D ∧ Presentation A D

end GeoVolumeTwo.ToricWeilSpec
