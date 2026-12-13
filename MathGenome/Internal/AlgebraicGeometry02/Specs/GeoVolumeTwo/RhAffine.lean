import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopDelta
import Mathlib.LinearAlgebra.Finsupp.LSum

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.RH.Affine
open Differential DOP01 DopDelta
attribute [local instance] scalars

def zeroSpace (M : ModD) : Submodule ℂ M where
  carrier := {m | z • m = 0}
  zero_mem' := smul_zero _
  add_mem' := by intro x y hx hy; change z • (x+y) = 0; rw [smul_add, show z • x = 0 from hx, show z • y = 0 from hy, add_zero]
  smul_mem' := by
    intro c x hx
    change z • (algebraMap ℂ LineD c • x) = 0
    rw [← mul_smul, ← Algebra.commutes, mul_smul, show z • x = 0 from hx, smul_zero]

variable {X : Space}
abbrev Global (L : LeftModule X) := Sections L ⊤

def Represents (g : MvPolynomial (Fin 1) ℂ →+* Γ(X.left,⊤)) (D : Fin 1 → Op X ⊤)
    (L : LeftModule X) (M : ModD) (e : M ≃+ Global L) : Prop :=
  (∀ c : ℂ, ∀ m, e (algebraMap ℂ LineD c • m) = g (MvPolynomial.C c) • e m) ∧
  (∀ m, e (z • m) = g (MvPolynomial.X 0) • e m) ∧
  (∀ m, e (partialZ • m) = L.act (D 0) (e m)) ∧
  ∀ f : Γ(X.left,⊤),
    let U := X.left.basicOpen f
    (∀ s : Sections L U, ∃ n : ℕ, ∃ m : M,
      rest L (show U ≤ ⊤ from le_top) (e m) =
        (X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (f^n)) • s) ∧
    ∀ m : M, rest L (show U ≤ ⊤ from le_top) (e m) = 0 ↔
      ∃ n : ℕ, f^n • e m = 0

def DMap (L T : LeftModule X) (a : ∀ U, Sections L U →+ Sections T U) : Prop :=
  (∀ U V (h : V ≤ U) s, a V (rest L h s) = rest T h (a U s)) ∧
  ∀ U (P : Op X U) s, a U (L.act P s) = T.act P (a U s)

end GeoVolumeTwo.RH.Affine

namespace Specs.GeoVolumeTwo.RhAffine
open _root_.GeoVolumeTwo.Differential _root_.GeoVolumeTwo.DOP01 _root_.GeoVolumeTwo.DopDelta
open _root_.GeoVolumeTwo.RH _root_.GeoVolumeTwo.RH.Affine
attribute [local instance] scalars

def affine : Prop :=
  ∀ (X : Space) (g : MvPolynomial (Fin 1) ℂ →+* Γ(X.left,⊤)), chart X ⊤ 1 g → Function.Bijective g →
  ∀ D, partialFrame g D →
  (∀ L : LeftModule X, Coherent L →
    ∃ M : ModD, Module.Finite LineD M ∧ ∃ e, Represents g D L M e) ∧
  (∀ M : ModD, Module.Finite LineD M →
    ∃ L : LeftModule X, Coherent L ∧ ∃ e, Represents g D L M e) ∧
  ∀ (L T : LeftModule X) (M N : ModD) e u,
    Represents g D L M e → Represents g D T N u →
    (∀ f : M →ₗ[LineD] N, ∃! a, DMap L T a ∧ ∀ m, a ⊤ (e m) = u (f m)) ∧
    ∀ a, DMap L T a → ∃! f : M →ₗ[LineD] N, ∀ m, a ⊤ (e m) = u (f m)

def noetherian : Prop := IsNoetherianRing LineD

def subquotients : Prop :=
  ∀ (M : ModD) (C : TorusConnection), Restriction M C →
  ∀ (N : Submodule LineD M) (S : ModD) (f : N →ₗ[LineD] S), Function.Surjective f →
    ∃ B : TorusConnection, Restriction S B

/-- Direct sum form of C[∂] ⊗ ker z, using the polynomial identification
of Delta from DopDelta.deltaGraded. The vacuum in each copy maps to the
corresponding basis vector, hence its derivatives map to their derivatives. -/
def torsion : Prop :=
  ∀ M : ModD, PointSupported M →
    (∀ (ι : Type) (b : Module.Basis ι ℂ (zeroSpace M)),
      ∃ e : (ι →₀ Delta 1) ≃ₗ[LineD] M,
        ∀ i, e (Finsupp.single i (vacuum 1)) = (b i).val) ∧
    (Module.Finite LineD M → FiniteDimensional ℂ (zeroSpace M) ∧
      ∃ n : ℕ, Nonempty (M ≃ₗ[LineD] (Fin n → Delta 1))) ∧
    (IsSimpleModule LineD M → Nonempty (M ≃ₗ[LineD] Delta 1))

def delta : Prop :=
  PointSupported (ModuleCat.of LineD (Delta 1)) ∧ IsSimpleModule LineD (Delta 1) ∧
  ∀ f : Module.End LineD (Delta 1), ∃! c : ℂ, ∀ s, f s = c • s
end Specs.GeoVolumeTwo.RhAffine
