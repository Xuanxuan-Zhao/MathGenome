import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopParts
import Mathlib.AlgebraicGeometry.Morphisms.Etale

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.DOP01
open Differential DopParts Specs.GeoVolumeTwo.DopParts

variable {X : Space} {U V : X.left.Opens} {n : ℕ}

def tangent (P : Op X U) : Prop :=
  SheafEnd P ∧ ∀ V (h : V ≤ U) (a b : Γ(X.left,V)),
    P ⟨V,h⟩ (a*b) = a * P ⟨V,h⟩ b + b * P ⟨V,h⟩ a

def powerWord {R : Type} [Monoid R] (D : Fin n → R) (a : Fin n → ℕ) : R :=
  (List.ofFn fun i => D i ^ a i).prod

def act (D : Fin n → Op X U) (c : (Fin n → ℕ) →₀ Γ(X.left,U)) : Op X U :=
  c.sum fun a f => mult f * powerWord D a

def total {n : ℕ} (a : Fin n → ℕ) := ∑ i, a i

def frame (D : Fin n → Op X U) : Prop :=
  (∀ i, tangent (D i)) ∧ (∀ i j, Commute (D i) (D j)) ∧
  ∀ P : Op X U, tangent P →
    ∃! c : Fin n → Γ(X.left,U), P = ∑ i, mult (c i) * D i

/-- In a tangent basis the symmetric algebra is the polynomial algebra.
These are the multiplication and restriction laws for the images of its
coefficient monomials. Each variable maps to the class of the corresponding
derivation, so this presentation uses the intrinsic degree-one map. -/
def symbolRules (D : Fin n → Op X U) : Prop :=
  (∀ (a b : Fin n → ℕ) (f g : Γ(X.left,U)),
    orderLE (((total a + total b : ℕ) : ℤ)-1)
      ((mult f * powerWord D a) * (mult g * powerWord D b) -
        mult (f*g) * powerWord D (a+b))) ∧
  ∀ V (h : V ≤ U) (a : Fin n → ℕ) (f : Γ(X.left,U)),
    res h (mult f * powerWord D a) =
      mult (X.left.presheaf.map (homOfLE h).op f) * powerWord (fun i => res h (D i)) a

/-- Present the symmetric algebra in a tangent frame. Degree m has the
monomial basis of weight m. The symbol map sends its elements to products
of the corresponding derivations modulo order m-1. -/
def gradedFrame (D : Fin n → Op X U) : Prop :=
  frame D ∧ symbolRules D ∧ ∀ (m : ℕ) (P : Op X U), orderLE m P →
    ∃! c : (Fin n → ℕ) →₀ Γ(X.left,U),
      (∀ a ∈ c.support, total a = m) ∧ orderLE ((m : ℤ)-1) (P - act D c)

def normal (D : Fin n → Op X U) : Prop :=
  ∀ (m : ℕ) (P : Op X U), orderLE m P ↔
    ∃! c : (Fin n → ℕ) →₀ Γ(X.left,U),
      (∀ a ∈ c.support, total a ≤ m) ∧ P = act D c

def chart (X : Space) (U : X.left.Opens) (n : ℕ) (g : Poly n →+* Γ(X.left,U)) : Prop :=
  IsAffineOpen U ∧ g.Etale ∧ ∀ c : ℂ, g (MvPolynomial.C c) = constant X U c

/-- An open with coordinates, tested on the affine basis. -/
def chartOn (X : Space) (U : X.left.Opens) (n : ℕ) (g : Poly n →+* Γ(X.left,U)) : Prop :=
  ∀ V (h : V ≤ U), IsAffineOpen V →
    chart X V n ((X.left.presheaf.map (homOfLE h).op).hom.comp g)

def sectionAlgebra (X : Space) (U : X.left.Opens) : Algebra ℂ Γ(X.left,U) :=
  ((X.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom.comp
    (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra

def partialFrame (g : Poly n →+* Γ(X.left,U)) (D : Fin n → Op X U) : Prop :=
  (∀ i, tangent (D i)) ∧ ∀ i j, D i ⟨U,show U ≤ U from le_rfl⟩ (g (MvPolynomial.X j)) =
    if i = j then 1 else 0

def pbw (a : (Fin n → ℕ) × (Fin n → ℕ)) : Weyl n :=
  powerWord coord a.1 * powerWord deriv a.2
end GeoVolumeTwo.DOP01

namespace Specs.GeoVolumeTwo.DOP01
open _root_.GeoVolumeTwo.Differential _root_.GeoVolumeTwo.DOP01
open _root_.GeoVolumeTwo.DopParts Specs.GeoVolumeTwo.DopParts

/-- The commutator drop makes the multiplication on homogeneous classes
commutative. Restriction and multiplication on representatives give the
intrinsic map from the symmetric algebra, evaluated locally in charts. -/
def filtration : Prop :=
  ∀ (X : Space) (_ : SmoothVariety X) (U : X.left.Opens),
    (∀ P : Op X U, orderLE (-1) P ↔ P = 0) ∧
    (∀ f : Γ(X.left,U), orderLE 0 (mult f)) ∧
    (∀ P : Op X U, tangent P → orderLE 1 P) ∧
    ∀ (m n : ℕ) (P Q : Op X U), orderLE m P → orderLE n Q →
      (m ≤ n → orderLE n P) ∧
      (m = n → orderLE m (P - Q)) ∧
      orderLE ((m : ℤ)+n) (P*Q) ∧
      orderLE ((m : ℤ)+n-1) (P*Q-Q*P) ∧
      ∀ V (h : V ≤ U), orderLE m (res h P) ∧
        res h (P*Q) = res h P * res h Q ∧ (tangent P → tangent (res h P))

def symbols : Prop :=
  ∀ (X : Space) (_ : SmoothVariety X),
    (∀ p : X.left, ∃ U, p ∈ U ∧ ∃ n g, chart X U n g) ∧
    ∀ U n g, chart X U n g ∨ chartOn X U n g →
      ∃! D, partialFrame g D ∧ ∀ V (h : V ≤ U),
        normal (fun i => res h (D i)) ∧ gradedFrame (fun i => res h (D i))

def affineComparison : Prop :=
  ∀ (X : Space) (U : X.left.Opens) (n : ℕ) (g : Poly n →+* Γ(X.left,U)), chart X U n g →
    letI := sectionAlgebra X U
    ∀ (m : ℕ) (T : Module.End ℂ Γ(X.left,U)), below (m+1) T ↔
      ∃! P : Op X U, orderLE m P ∧ ∀ a, P ⟨U,show U ≤ U from le_rfl⟩ a = T a

def weyl : Prop :=
  ∀ n : ℕ,
    (∃ b : Module.Basis ((Fin n → ℕ) × (Fin n → ℕ)) ℂ (Weyl n), ∀ a, b a = pbw a) ∧
    ∃ ρ : Weyl n →ₐ[ℂ] Module.End ℂ (Poly n), Function.Injective ρ ∧
      (∀ i, ρ (coord i) = LinearMap.mul ℂ _ (MvPolynomial.X i)) ∧
      (∀ i, ρ (deriv i) = (MvPolynomial.pderiv i).toLinearMap) ∧
      ∀ P, P ∈ Set.range ρ ↔ ∃ m : ℕ, below (m+1) P

end Specs.GeoVolumeTwo.DOP01
