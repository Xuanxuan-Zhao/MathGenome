import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.SumProd

namespace IndexGeometry.TOP08.DeckSum.Spec

open Finsupp
local notation "Λ[" G "]" => MonoidAlgebra ℤ G
local notation "C[" G "," A "]" => (A →₀ Λ[G])

def linearize : Prop :=
  ∀ {G : Type*} [Group G] {A : Type*} {T : Type*}
    (F : C[G,A] →+ C[G,T]),
    (∀ (g : G) x, F (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • F x) →
    ∃ L : C[G,A] →ₗ[Λ[G]] C[G,T], ∀ x, L x = F x

def one : Prop :=
  ∀ {G : Type*} [Group G] {A : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T),
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    Function.Bijective i →
    ∃ e : C[G,A] ≃ₗ[Λ[G]] C[G,T],
      ∀ y, e y = I y

def two : Prop :=
  ∀ {G : Type*} [Group G] {A : Type*} {B : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T)
    (P : C[G,B] →+ C[G,T]) (j : B → T),
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    (∀ (g : G) x, P (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • P x) →
    (∀ x, P (single x 1) = single (j x) 1) →
    Function.Bijective (Sum.elim i j) →
    ∃ e : (C[G,A] × C[G,B]) ≃ₗ[Λ[G]] C[G,T],
      ∀ y x, e (y, x) = I y + P x

def four : Prop :=
  ∀ {G : Type*} [Group G] {A : Type*} {B : Type*} {D : Type*} {E : Type*} {T : Type*}
    (I : C[G,A] →+ C[G,T]) (i : A → T)
    (P : C[G,B] →+ C[G,T]) (j : B → T)
    (J : C[G,D] →+ C[G,T]) (k : D → T)
    (V : C[G,E] →+ C[G,T]) (l : E → T),
    (∀ (g : G) x, I (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • I x) →
    (∀ x, I (single x 1) = single (i x) 1) →
    (∀ (g : G) x, P (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • P x) →
    (∀ x, P (single x 1) = single (j x) 1) →
    (∀ (g : G) x, J (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • J x) →
    (∀ x, J (single x 1) = single (k x) 1) →
    (∀ (g : G) x, V (MonoidAlgebra.single g (1 : ℤ) • x) = MonoidAlgebra.single g (1 : ℤ) • V x) →
    (∀ x, V (single x 1) = single (l x) 1) →
    Function.Bijective (Sum.elim (Sum.elim i j) (Sum.elim k l)) →
    ∃ e : ((C[G,A] × C[G,B]) × (C[G,D] × C[G,E])) ≃ₗ[Λ[G]] C[G,T],
      ∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v

def coneBoundary : Prop :=
  ∀ {G : Type*} [Group G] {Y : Type*} {X : Type*} {U : Type*} {B : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (P₀ : C[G,B] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dX : C[G,X] →+ C[G,B])
    (e : (C[G,Y] × C[G,X]) ≃ₗ[Λ[G]] C[G,T])
    (q : (C[G,U] × C[G,B]) ≃ₗ[Λ[G]] C[G,S]),
    (∀ y x, e (y, x) = I y + P x) →
    (∀ y x, q (y, x) = I₀ y + P₀ x) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x) - P₀ (dX x)) →
    ∀ y x, q.symm (δ (e (y, x))) = (dY y + f x, -dX x)

def coneFirst : Prop :=
  ∀ {G : Type*} [Group G] {Y : Type*} {X : Type*} {U : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (e : (C[G,Y] × C[G,X]) ≃ₗ[Λ[G]] C[G,T])
    (q : C[G,U] ≃ₗ[Λ[G]] C[G,S]),
    (∀ y x, e (y, x) = I y + P x) →
    (∀ y, q y = I₀ y) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x)) →
    ∀ y x, q.symm (δ (e (y, x))) = dY y + f x

def doubleBoundary : Prop :=
  ∀ {G : Type*} [Group G] {Y : Type*} {X : Type*} {Z : Type*} {U : Type*} {B : Type*} {W : Type*} {H : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (J : C[G,Z] →+ C[G,T])
    (V : C[G,U] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (P₀ : C[G,B] →+ C[G,S])
    (J₀ : C[G,W] →+ C[G,S])
    (V₀ : C[G,H] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dX : C[G,X] →+ C[G,B])
    (dZ : C[G,Z] →+ C[G,W])
    (g : C[G,U] →+ C[G,W])
    (dU : C[G,U] →+ C[G,H])
    (e : ((C[G,Y] × C[G,X]) × (C[G,Z] × C[G,U])) ≃ₗ[Λ[G]] C[G,T])
    (q : ((C[G,U] × C[G,B]) × (C[G,W] × C[G,H])) ≃ₗ[Λ[G]] C[G,S]),
    (∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v) →
    (∀ y x z v, q ((y, x), (z, v)) = I₀ y + P₀ x + J₀ z + V₀ v) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x) - P₀ (dX x)) →
    (∀ z, δ (J z) = J₀ (dZ z)) →
    (∀ v, δ (V v) = J₀ (g v) - I₀ v - V₀ (dU v)) →
    ∀ y x z v, q.symm (δ (e ((y, x), (z, v)))) = ((dY y + f x - v, -dX x), (dZ z + g v, -dU v))

def doubleFirst : Prop :=
  ∀ {G : Type*} [Group G] {Y : Type*} {X : Type*} {Z : Type*} {U : Type*} {W : Type*} {T : Type*} {S : Type*}
    (I : C[G,Y] →+ C[G,T])
    (P : C[G,X] →+ C[G,T])
    (J : C[G,Z] →+ C[G,T])
    (V : C[G,U] →+ C[G,T])
    (I₀ : C[G,U] →+ C[G,S])
    (J₀ : C[G,W] →+ C[G,S])
    (δ : C[G,T] →+ C[G,S])
    (dY : C[G,Y] →+ C[G,U])
    (f : C[G,X] →+ C[G,U])
    (dZ : C[G,Z] →+ C[G,W])
    (g : C[G,U] →+ C[G,W])
    (e : ((C[G,Y] × C[G,X]) × (C[G,Z] × C[G,U])) ≃ₗ[Λ[G]] C[G,T])
    (q : (C[G,U] × C[G,W]) ≃ₗ[Λ[G]] C[G,S]),
    (∀ y x z v, e ((y, x), (z, v)) = I y + P x + J z + V v) →
    (∀ y z, q (y, z) = I₀ y + J₀ z) →
    (∀ y, δ (I y) = I₀ (dY y)) →
    (∀ x, δ (P x) = I₀ (f x)) →
    (∀ z, δ (J z) = J₀ (dZ z)) →
    (∀ v, δ (V v) = J₀ (g v) - I₀ v) →
    ∀ y x z v, q.symm (δ (e ((y, x), (z, v)))) = (dY y + f x - v, dZ z + g v)

end IndexGeometry.TOP08.DeckSum.Spec
