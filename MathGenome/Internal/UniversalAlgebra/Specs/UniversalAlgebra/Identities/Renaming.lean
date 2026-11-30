import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Substitution
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermEvaluation

universe s x y u

namespace UniversalAlgebra.IdentityRenamingSpec

open IdentitySemanticsSpec TermSyntaxSpec TermEvaluationSpec SubstitutionSpec

variable {S : Signature.{s}} {X : Type x} {Y : Type y}

/-- The variables occurring on either side of the equation. -/
def identitySupportValue (p q : Term S X) : Set X :=
  supportValue p ∪ supportValue q

def IdentitySupportType :=
  ∀ {S : Signature.{s}} {X : Type x}, Term S X → Term S X → Set X

def IdentitySupportFiniteType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (p q : Term S X), (identitySupportValue p q).Finite

def RenameOnType :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y}
    (t : Term S X) (C : Set X), supportValue t ⊆ C → (C → Y) → Term S Y

def renameOnValue (t : Term S X) (C : Set X) (h : supportValue t ⊆ C) (f : C → Y) :
    Term S Y :=
  renameValue f (restrictVariablesValue t C h)

def ExistsAssignmentExtensionType : Prop :=
  ∀ {X : Type x} {Y : Type y} {A : Type u} [Nonempty A]
    (f : X → Y), Function.Injective f → ∀ v : X → A, ∃ w : Y → A, w ∘ f = v

def EvalRenameType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}
    (M : Algebra S A) (f : X → Y) (w : Y → A) (t : Term S X),
    evalValue M w (renameValue f t) = evalValue M (w ∘ f) t

def EvalRenameOnOfAgreeType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}
    (M : Algebra S A) (t : Term S X) (C : Set X) (h : supportValue t ⊆ C)
    (f : C → Y) (v : X → A) (w : Y → A),
    (∀ a (ha : a ∈ supportValue t), w (f ⟨a, h ha⟩) = v a) →
      evalValue M w (renameOnValue t C h f) = evalValue M v t

def SatisfiesIdentityRestrictVariablesIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} [Nonempty A]
    (M : Algebra S A) (p q : Term S X) (C : Set X)
    (hp : supportValue p ⊆ C) (hq : supportValue q ⊆ C),
    satisfiesIdentityValue M (restrictVariablesValue p C hp) (restrictVariablesValue q C hq) ↔
      satisfiesIdentityValue M p q

def SatisfiesIdentityRenameIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u} [Nonempty A]
    (M : Algebra S A) (p q : Term S X) (f : X → Y), Function.Injective f →
    (satisfiesIdentityValue M (renameValue f p) (renameValue f q) ↔
      satisfiesIdentityValue M p q)

def SatisfiesIdentityRenameOnIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u} [Nonempty A]
    (M : Algebra S A) (p q : Term S X) (C : Set X)
    (hp : supportValue p ⊆ C) (hq : supportValue q ⊆ C)
    (f : C → Y), Function.Injective f →
    (satisfiesIdentityValue M (renameOnValue p C hp f) (renameOnValue q C hq f) ↔
      satisfiesIdentityValue M p q)

def SatisfiesIdentitySubstType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}
    (M : Algebra S A) (p q : Term S X) (f : X → Term S Y),
    satisfiesIdentityValue M p q →
      satisfiesIdentityValue M (substValue f p) (substValue f q)

/-- An enumeration of the actual variables supplies a finite context, uniformly in the model. -/
def ExistsContextualIdentityIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (p q : Term S X),
    ∃ (n : Nat) (e : identitySupportValue p q ≃ Fin n),
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        satisfiesContextualIdentityValue M
          ⟨n, (renameOnValue p (identitySupportValue p q) Set.subset_union_left e,
               renameOnValue q (identitySupportValue p q) Set.subset_union_right e)⟩ ↔
          satisfiesIdentityValue M p q

/-- The actual variables can be registered in any infinite variable type. -/
def ExistsInfiniteRenamingIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} [Infinite Y] (p q : Term S X),
    ∃ (f : identitySupportValue p q → Y), Function.Injective f ∧
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        satisfiesIdentityValue M
          (renameOnValue p (identitySupportValue p q) Set.subset_union_left f)
          (renameOnValue q (identitySupportValue p q) Set.subset_union_right f) ↔
            satisfiesIdentityValue M p q

def ExistsNatRenamingIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (p q : Term S X),
    ∃ (f : identitySupportValue p q → Nat), Function.Injective f ∧
      ∀ {A : Type u} [Nonempty A] (M : Algebra S A),
        satisfiesIdentityValue M
          (renameOnValue p (identitySupportValue p q) Set.subset_union_left f)
          (renameOnValue q (identitySupportValue p q) Set.subset_union_right f) ↔
            satisfiesIdentityValue M p q

end UniversalAlgebra.IdentityRenamingSpec
