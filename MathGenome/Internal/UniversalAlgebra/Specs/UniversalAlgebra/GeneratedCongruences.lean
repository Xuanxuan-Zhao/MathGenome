import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s u x

namespace UniversalAlgebra.GeneratedCongruencesSpec

variable {S : Signature.{s}} {A : Type u}

def CompatibleIffTermEvalType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (E : Setoid A),
    Compatible M E.r ↔
      ∀ {X : Type x} (t : Term S X) (a b : X → A),
        (∀ i, E.r (a i) (b i)) →
          E.r (TermSyntaxSpec.evalValue M a t) (TermSyntaxSpec.evalValue M b t)

def CompatibleIffFinTermEvalType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (E : Setoid A),
    Compatible M E.r ↔
      ∀ (n : Nat) (t : Term S (Fin n)) (a b : Fin n → A),
        (∀ i, E.r (a i) (b i)) →
          E.r (TermSyntaxSpec.evalValue M a t) (TermSyntaxSpec.evalValue M b t)

def EvalRelType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {X : Type x}
    (θ : Congruence M) (t : Term S X) (a b : X → A),
    (∀ i, θ (a i) (b i)) →
      θ (TermSyntaxSpec.evalValue M a t) (TermSyntaxSpec.evalValue M b t)

def DiagonalType :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A), Congruence M

def diagonalValue (M : Algebra S A) : Congruence M where
  toSetoid := ⊥
  compatible := fun σ _ _ h => congrArg (M.op σ) (funext h)

def TotalType :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A), Congruence M

def totalValue (M : Algebra S A) : Congruence M where
  toSetoid := ⊤
  compatible := fun _ _ _ _ => True.intro

def IntersectionType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Set (Congruence M) → Congruence M

def intersectionValue {M : Algebra S A} (C : Set (Congruence M)) : Congruence M where
  toSetoid :=
    { r := fun a b => ∀ θ ∈ C, θ a b
      iseqv :=
        ⟨fun a θ _ => θ.toSetoid.iseqv.refl a,
          fun hab θ hθ => θ.toSetoid.iseqv.symm (hab θ hθ),
          fun hab hbc θ hθ => θ.toSetoid.iseqv.trans (hab θ hθ) (hbc θ hθ)⟩ }
  compatible := fun σ a b h θ hθ => θ.compatible σ a b (fun i => h i θ hθ)

def GeneratedType :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    (A → A → Prop) → Congruence M

def generatedValue (M : Algebra S A) (R : A → A → Prop) : Congruence M :=
  intersectionValue {θ | ∀ ⦃a b⦄, R a b → θ a b}

def DiagonalRelType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (a b : A),
    diagonalValue M a b ↔ a = b

def TotalRelType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (a b : A),
    totalValue M a b

def IntersectionRelType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M))
    (a b : A), intersectionValue C a b ↔ ∀ θ ∈ C, θ a b

def LeIntersectionIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (C : Set (Congruence M))
    (φ : Congruence M), φ ≤ intersectionValue C ↔ ∀ θ ∈ C, φ ≤ θ

def IntersectionEmptyType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    intersectionValue (M := M) ∅ = totalValue M

def GeneratedRelIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (R : A → A → Prop) (a b : A),
    generatedValue M R a b ↔
      ∀ θ : Congruence M, (∀ ⦃x y⦄, R x y → θ x y) → θ a b

def RelLeGeneratedType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (R : A → A → Prop),
    ∀ ⦃a b⦄, R a b → generatedValue M R a b

def GeneratedLeIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (R : A → A → Prop)
    (θ : Congruence M), generatedValue M R ≤ θ ↔ ∀ ⦃a b⦄, R a b → θ a b

def GeneratedEmptyType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    generatedValue M (fun _ _ => False) = diagonalValue M

end UniversalAlgebra.GeneratedCongruencesSpec
