import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.KoszulCochainResolution
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.BaseChange
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedFormalization AdvCommAlg.Koszul
open scoped TensorProduct
universe u
namespace GeoVolumeTwo.Koszul

variable {A : Type u} [CommRing A]

abbrev Power (a : List A) (n : ℕ) := ⋀[A]^n (Fin a.length → A)

def eps (a : List A) (x : Power a 0) : A ⧸ listIdeal a :=
  Ideal.Quotient.mk _ (exteriorPower.zeroEquiv A _ x)

/-- The product transported along the canonical cochain term identifications. -/
def product (a : List A) (p q : ℕ) (x : (koszulCochain a).X (-(p : ℤ)))
    (y : (koszulCochain a).X (-(q : ℤ))) : (koszulCochain a).X (-((p+q : ℕ) : ℤ)) :=
  (koszulCochainTermIso a (p+q)).inv (exteriorPower.wedge A _ p q
    ((koszulCochainTermIso a p).hom x) ((koszulCochainTermIso a q).hom y))

def Resolution (a : List A) : Prop :=
  QuasiIso (koszulCochainAugmentation a) ∧
  (∀ i : ℤ, Epi ((koszulCochainAugmentation a).f i)) ∧
  (∀ i : ℤ, Module.Free A ((koszulCochain a).X i) ∧ Module.Finite A ((koszulCochain a).X i)) ∧
  (∀ i : ℤ, i ∉ Set.Icc (-(a.length : ℤ)) 0 → IsZero ((koszulCochain a).X i))

namespace Specs

def model : Prop := ∀ {A : Type u} [CommRing A] (a : List A),
  (∀ n (x : Power a (n+1)),
    (koszulCochainTermIso a n).hom ((koszulCochain a).d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))
      ((koszulCochainTermIso a (n+1)).inv x)) = differential (listForm a) n x) ∧
  (∀ x : Power a 0, (singleObjXSelf (.up ℤ) 0 (ModuleCat.of A (A ⧸ listIdeal a))).hom
    ((koszulCochainAugmentation a).f 0 ((koszulCochainTermIso a 0).inv x)) = eps a x) ∧
  (∀ p q (x : Power a p) (y : Power a q),
    (koszulCochainTermIso a (p+q)).hom
      (product a p q ((koszulCochainTermIso a p).inv x) ((koszulCochainTermIso a q).inv y)) =
        exteriorPower.wedge A _ p q x y) ∧
  (∀ p q (x : Power a p) (y : Power a q),
    contraction (listForm a) (x.val * y.val) =
      contraction (listForm a) x.val * y.val + (-1 : A)^p • (x.val * contraction (listForm a) y.val))

def basis : Prop := ∀ {A : Type u} [CommRing A] (a b : List A)
    (e : (Fin a.length → A) ≃ₗ[A] (Fin b.length → A)),
  (listForm b).comp e.toLinearMap = listForm a →
  (∀ n, (differential (listForm b) n).comp (exteriorPower.map (n+1) e.toLinearMap) =
    (exteriorPower.map n e.toLinearMap).comp (differential (listForm a) n)) ∧
  (∃ h : listIdeal a = listIdeal b, ∀ x : Power a 0,
    Ideal.quotEquivOfEq h (eps a x) = eps b (exteriorPower.map 0 e.toLinearMap x))

def scalar : Prop := ∀ {A : Type u} [CommRing A] (B : Type u) [CommRing B] [Algebra A B]
    (a : List A), let b := a.map (algebraMap A B)
  (∀ n (z : B ⊗[A] Power a (n+1)),
    differential (listForm b) n (listScalarTermEquiv B a (n+1) z) =
      listScalarTermEquiv B a n ((differential (listForm a) n).baseChange B z)) ∧
  (∃ f : (A ⧸ listIdeal a) →+* (B ⧸ listIdeal b),
    (∀ r, f (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap A B r)) ∧
    ∀ (s : B) (x : Power a 0),
      eps b (listScalarTermEquiv B a 0 (s ⊗ₜ[A] x)) = s • f (eps a x))

def regular : Prop := ∀ {A : Type u} [CommRing A] (a : List A),
  RingTheory.Sequence.IsRegular A a → Resolution a

def empty : Prop := ∀ (A : Type u) [CommRing A], Resolution ([] : List A)

def unit : Prop := ∀ {A : Type u} [CommRing A] (a : List A),
  listIdeal a = ⊤ → ∀ i, (koszulCochain a).ExactAt i

end Specs
end GeoVolumeTwo.Koszul
