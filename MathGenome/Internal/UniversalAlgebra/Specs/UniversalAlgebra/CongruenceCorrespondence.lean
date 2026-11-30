import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.HomomorphismKernel
import Mathlib.Order.Interval.Set.Defs

universe s u v

namespace UniversalAlgebra.CongruenceCorrespondenceSpec

set_option linter.checkUnivs false

open HomomorphismKernelSpec KernelSpec QuotientAlgebraSpec QuotientFactorizationSpec

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

def ComapType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    Hom M N → Congruence N → Congruence M

def comapValue : ComapType.{s, u, v} := fun {S A B M N} f ψ =>
  { toSetoid := ψ.toSetoid.comap f
    compatible := fun σ a b hab => by
      change ψ (f.toFun (M.op σ a)) (f.toFun (M.op σ b))
      rw [f.map_op', f.map_op']
      exact ψ.compatible σ (fun i => f (a i)) (fun i => f (b i)) hab }

def ComapOnElements : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) (ψ : Congruence N) (a b : A),
    comapValue f ψ a b ↔ ψ (f a) (f b)

def QuotientToType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M), θ ≤ φ → Hom (quotientAlgebraValue θ) (quotientAlgebraValue φ)

def quotientToValue : QuotientToType.{s, u} := fun θ φ h =>
  quotientLiftValue θ (quotientMapValue φ) (fun _ _ hab => Quotient.sound (h hab))

def QuotientToOnClasses : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M) (h : θ ≤ φ) (a : A),
    quotientToValue θ φ h (quotientMapValue θ a) = quotientMapValue φ a

def QuotientCongruenceType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M), θ ≤ φ → Congruence (quotientAlgebraValue θ)

def quotientCongruenceValue : QuotientCongruenceType.{s, u} := fun θ φ h =>
  kernelValue (quotientToValue θ φ h)

def QuotientCongruenceOnClasses : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M) (h : θ ≤ φ) (a b : A),
    quotientCongruenceValue θ φ h (quotientMapValue θ a) (quotientMapValue θ b) ↔ φ a b

private theorem quotientCongruence_on_classes (θ φ : Congruence M) (h : θ ≤ φ) (a b : A) :
    quotientCongruenceValue θ φ h (quotientMapValue θ a) (quotientMapValue θ b) ↔ φ a b :=
  Quotient.eq

def QuotientOrderIsoType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Congruence (quotientAlgebraValue θ) ≃o Set.Ici θ

def quotientOrderIsoValue : QuotientOrderIsoType.{s, u} := fun θ =>
  { toFun := fun ψ => ⟨comapValue (quotientMapValue θ) ψ, fun a b hab => by
      change ψ (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b)
      rw [Quotient.sound hab]⟩
    invFun := fun φ => quotientCongruenceValue θ φ.val φ.property
    left_inv := fun ψ => Congruence.toSetoid_injective (Setoid.ext fun x y =>
      Quotient.inductionOn₂ x y (fun a b =>
        quotientCongruence_on_classes θ (comapValue (quotientMapValue θ) ψ) _ a b))
    right_inv := fun φ => Subtype.ext (Congruence.toSetoid_injective (Setoid.ext fun a b =>
      quotientCongruence_on_classes θ φ.val φ.property a b))
    map_rel_iff' := by
      intro ψ χ
      constructor
      · intro h x y
        exact Quotient.inductionOn₂ x y (fun a b => @h a b)
      · intro h a b
        exact @h (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b) }

def QuotientQuotientIsoType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M) (h : θ ≤ φ),
    AlgIso (quotientAlgebraValue (quotientCongruenceValue θ φ h)) (quotientAlgebraValue φ)

noncomputable def quotientQuotientIsoValue : QuotientQuotientIsoType.{s, u} := fun θ φ h =>
  quotientKerIsoOfSurjectiveValue (quotientToValue θ φ h) (by
    intro q
    refine Quotient.inductionOn q (fun a => ?_)
    exact ⟨Quotient.mk θ.toSetoid a, rfl⟩)

def QuotientQuotientIsoOnClasses : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (θ φ : Congruence M) (h : θ ≤ φ) (a : A),
    quotientQuotientIsoValue θ φ h
      (quotientMapValue (quotientCongruenceValue θ φ h) (quotientMapValue θ a)) =
        quotientMapValue φ a

end UniversalAlgebra.CongruenceCorrespondenceSpec
