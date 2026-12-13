import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricCharts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section
open AlgebraicGeometry
namespace GeoVolumeTwo.ToricSmoothSpec
open Toric
universe u
variable {N : Type u} [AddCommGroup N]

def restriction (σ : Set (RealSpace N)) :
    Character N →+ Character (spanLattice σ) :=
  (LinearMap.lcomp ℤ ℤ (spanLattice σ).subtype).toAddMonoidHom

def transverse (σ : Set (RealSpace N)) :=
  (chartMonoid σ).map (restriction σ)

def Atom {S : Type u} [AddCommMonoid S] (a : S) : Prop :=
  a ≠ 0 ∧ ∀ x y, x + y = a → x = 0 ∨ y = 0

def splitting : Prop :=
  ∀ {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
    IsLattice (N ⧸ spanLattice σ) ∧
    (∀ x y : transverse σ, x + y = 0 → x = 0) ∧
    ∃ e : chartMonoid σ ≃+ (transverse σ × Character (N ⧸ spanLattice σ)),
      ∀ m, (e m).1.val = restriction σ m.val

def cotangent : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
    ∃ I : Ideal (MonoidRing k (transverse σ)), I.IsMaximal ∧
      (∀ f, f ∈ I ↔ f.coeff 0 = 0) ∧
      ∃ b : Module.Basis {a : transverse σ // Atom a} k I.Cotangent,
        ∀ a, ∃ x : I, x.val = AddMonoidAlgebra.single a.val 1 ∧ b a = I.toCotangent x

def coordinates : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ → Regular σ →
    ∃ r s : ℕ, r + s = Module.finrank ℤ N ∧
      Nonempty (chartRing k σ ≃ₐ[k] AddMonoidAlgebra k ((Fin r → ℕ) × (Fin s → ℤ)))

def chart : Prop :=
  ∀ (k : Type u) [Field k] {N : Type u} [AddCommGroup N], IsLattice N →
  ∀ {σ : Set (RealSpace N)}, IsCone σ →
    (Smooth (chartOver k σ).hom ↔ Regular σ)

def fan : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Atlas k Δ),
    Smooth A.X.hom ↔ ∀ σ ∈ Δ, Regular σ
end GeoVolumeTwo.ToricSmoothSpec
