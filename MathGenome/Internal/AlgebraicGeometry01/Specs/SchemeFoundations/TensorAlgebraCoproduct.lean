import Mathlib.RingTheory.TensorProduct.Maps

/-! Statements of Proposition F01, with scalar extension written on the right. -/

open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace Specs.SchemeFoundations.TensorAlgebraCoproduct

def structureFormulas (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Prop :=
  (∀ a a' : A, ∀ b b' : B,
    (a ⊗ₜ[R] b) * (a' ⊗ₜ[R] b') = (a * a') ⊗ₜ[R] (b * b')) ∧
  (1 : A ⊗[R] B) = (1 : A) ⊗ₜ[R] (1 : B) ∧
  (∀ a : A, (includeLeft : A →ₐ[R] A ⊗[R] B) a = a ⊗ₜ[R] (1 : B)) ∧
  (∀ b : B, (includeRight : B →ₐ[R] A ⊗[R] B) b = (1 : A) ⊗ₜ[R] b)

def coproduct (R A B C : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] : Prop :=
  ∀ (u : A →ₐ[R] C) (v : B →ₐ[R] C), ∃ f : A ⊗[R] B →ₐ[R] C,
    f.comp includeLeft = u ∧ f.comp includeRight = v ∧
    (∀ a b, f (a ⊗ₜ[R] b) = u a * v b) ∧
    (∀ g : A ⊗[R] B →ₐ[R] C, g.comp includeLeft = u → g.comp includeRight = v → g = f)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Scalar extension along the right tensor factor, using its algebra structure. -/
def extendScalars {R A B : Type*} (S : Type*) [CommRing R] [CommRing A] [CommRing B]
    [CommRing S] [Algebra R A] [Algebra R B] [Algebra R S] (f : A →ₐ[R] B) :
    A ⊗[R] S →ₐ[S] B ⊗[R] S where
  __ := (Algebra.TensorProduct.map f (AlgHom.id R S)).toRingHom
  commutes' s := by
    change Algebra.TensorProduct.map f (AlgHom.id R S) ((1 : A) ⊗ₜ[R] s) =
      (1 : B) ⊗ₜ[R] s
    simp

def baseChangedCoproduct (R A B S C : Type*)
    [CommRing R] [CommRing A] [CommRing B] [CommRing S] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R S] [Algebra S C] : Prop :=
  ∀ (u : A ⊗[R] S →ₐ[S] C) (v : B ⊗[R] S →ₐ[S] C),
    ∃! f : (A ⊗[R] B) ⊗[R] S →ₐ[S] C,
      f.comp (extendScalars S (includeLeft : A →ₐ[R] A ⊗[R] B)) = u ∧
      f.comp (extendScalars S (includeRight : B →ₐ[R] A ⊗[R] B)) = v

def baseChangeComparison (R A B S : Type*) [CommRing R] [CommRing A] [CommRing B]
    [CommRing S] [Algebra R A] [Algebra R B] [Algebra R S] : Prop :=
  ∃ e : (A ⊗[R] S) ⊗[S] (B ⊗[R] S) ≃ₐ[S] (A ⊗[R] B) ⊗[R] S,
    e.toAlgHom.comp includeLeft = extendScalars S (includeLeft : A →ₐ[R] A ⊗[R] B) ∧
    e.toAlgHom.comp includeRight = extendScalars S (includeRight : B →ₐ[R] A ⊗[R] B) ∧
    (∀ (a : A) (b : B) (s t : S),
      e ((a ⊗ₜ[R] s) ⊗ₜ[S] (b ⊗ₜ[R] t)) = (a ⊗ₜ[R] b) ⊗ₜ[R] (s * t))

def structureFormulasType : Prop :=
  ∀ (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B],
    structureFormulas R A B

def coproductType : Prop :=
  ∀ (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (C : Type*) [CommRing C] [Algebra R C], coproduct R A B C

def baseChangedCoproductType : Prop :=
  ∀ (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (S : Type*) [CommRing S] [Algebra R S] (C : Type*) [CommRing C] [Algebra S C],
    baseChangedCoproduct R A B S C

def baseChangeComparisonType : Prop :=
  ∀ (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (S : Type*) [CommRing S] [Algebra R S], baseChangeComparison R A B S

end Specs.SchemeFoundations.TensorAlgebraCoproduct
