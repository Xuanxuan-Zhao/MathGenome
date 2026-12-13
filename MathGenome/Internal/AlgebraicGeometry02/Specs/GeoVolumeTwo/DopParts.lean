import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

noncomputable section
open TensorProduct
namespace GeoVolumeTwo.DopParts
variable (A : Type) [CommRing A] [Algebra ℂ A]

abbrev diag := KaehlerDifferential.ideal ℂ A
abbrev Parts (m : ℕ) := (A ⊗[ℂ] A) ⧸ (diag A ^ (m+1))
variable {A}
def diff (a : A) : A ⊗[ℂ] A := 1 ⊗ₜ[ℂ] a - a ⊗ₜ[ℂ] 1
def jet (m : ℕ) (a : A) : Parts A m :=
  Ideal.Quotient.mk _ (1 ⊗ₜ[ℂ] a)

def bracket (P : Module.End ℂ A) (b : A) : Module.End ℂ A :=
  P * LinearMap.mul ℂ A b - LinearMap.mul ℂ A b * P

def below : ℕ → Module.End ℂ A → Prop
  | 0, P => P = 0
  | k+1, P => ∀ b, below k (bracket P b)

abbrev Index (n m : ℕ) := {a : Fin n → ℕ // ∑ i, a i ≤ m}
variable {n : ℕ}
def mon (m : ℕ) (x : Fin n → A) (a : Fin n → ℕ) : Parts A m :=
  ∏ i, Ideal.Quotient.mk (diag A ^ (m+1)) (diff (x i)) ^ a i

def ordered (D : Fin n → Derivation ℂ A A) (a : Fin n → ℕ) : Module.End ℂ A :=
  ((List.ofFn fun i => (D i).toLinearMap ^ a i)).prod

def partials (x : Fin n → A) (D : Fin n → Derivation ℂ A A) : Prop :=
  ∀ i j, D i (x j) = if i = j then 1 else 0
end GeoVolumeTwo.DopParts

namespace Specs.GeoVolumeTwo.DopParts
open _root_.GeoVolumeTwo.DopParts

def duality : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (m : ℕ) (P : Module.End ℂ A),
    below (m+1) P ↔ ∃! L : Parts A m →ₗ[A] A, ∀ b, L (jet m b) = P b

def localization : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] (S : Submonoid A) [IsLocalization S B]
    (m : ℕ) (P : Module.End ℂ A), below (m+1) P →
    ∃! Q : Module.End ℂ B, below (m+1) Q ∧
      ∀ a, Q (algebraMap A B a) = algebraMap A B (P a)

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def derivations : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) [Algebra (Poly n) A]
    [IsScalarTower ℂ (Poly n) A] [Algebra.FormallyEtale (Poly n) A],
    let x := fun i => algebraMap (Poly n) A (MvPolynomial.X i)
    (∃! D, partials x D) ∧ ∀ D, partials x D →
      ∀ i j a, D i (D j a) = D j (D i a)

def coordinates : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) [Algebra (Poly n) A]
    [IsScalarTower ℂ (Poly n) A] [Algebra.FormallyEtale (Poly n) A] (m : ℕ),
    let x := fun i => algebraMap (Poly n) A (MvPolynomial.X i)
    ∃ b : Module.Basis (Index n m) A (Parts A m),
      (∀ a, b a = mon m x a.val) ∧
      ∀ D, partials x D → ∀ (a : Index n m) (z : A),
        b.repr (jet m z) a = ((∏ i, (a.val i).factorial : ℕ) : ℂ)⁻¹ • ordered D a.val z
end Specs.GeoVolumeTwo.DopParts
