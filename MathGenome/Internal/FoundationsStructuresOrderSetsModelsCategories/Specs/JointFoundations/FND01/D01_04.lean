import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TreeEvaluation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.ConstructorInitial

namespace JointFoundations.FND01.Terms
open UniversalAlgebra Constructor
universe s x u v w

def H (S : Signature.{s}) (X : Type x) (B : Type u) :=
  X ⊕ (Σ σ : S.Symbol, Fin (S.arity σ) → B)

variable {S : Signature.{s}} {X : Type x} {B : Type u} {C : Type v}

def mapH (p : B → C) : H S X B → H S X C
  | .inl a => .inl a
  | .inr ⟨σ, c⟩ => .inr ⟨σ, p ∘ c⟩

def assemble (a : X → B) (M : UniversalAlgebra.Algebra S B) : H S X B → B
  | .inl t => a t
  | .inr ⟨σ, c⟩ => M.op σ c

def constructors : H S X (Term S X) → Term S X :=
  assemble Term.var ⟨Term.app⟩

def lawsSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u),
    (mapH (S := S) (X := X) (id : B → B) = id) ∧
    ∀ (C : Type v) (D : Type w) (p : B → C) (q : C → D),
      mapH (S := S) (X := X) (q ∘ p) = mapH q ∘ mapH p

def structureSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u) (b : H S X B → B),
    ∃! d : (X → B) × UniversalAlgebra.Algebra S B, assemble d.1 d.2 = b

def extensionSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u)
    (a : X → B) (M : UniversalAlgebra.Algebra S B),
    (∀ f : Term S X → B, Intertwines mapH constructors (assemble a M) f ↔
      Tree.Equations M a f) ∧
    ∃! f : Term S X → B, Tree.Equations M a f

def initialSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u) (b : H S X B → B),
    ∃! f, Intertwines mapH constructors b f

def comparisonSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x)
    (U V : Type u) (a : H S X U → U) (b : H S X V → V),
    (∀ (B : Type u) (c : H S X B → B), ∃! f, Intertwines mapH a c f) →
    (∀ (B : Type u) (c : H S X B → B), ∃! f, Intertwines mapH b c f) →
    ∃! e : U ≃ V, Intertwines mapH a b e ∧ Intertwines mapH b a e.symm

def naturalitySpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x) (B : Type u) (C : Type v)
    (M : UniversalAlgebra.Algebra S B) (N : UniversalAlgebra.Algebra S C)
    (a : X → B) (p : B → C),
    (∀ σ c, p (M.op σ c) = N.op σ (p ∘ c)) →
    p ∘ Term.eval M a = Term.eval N (p ∘ a)

def leavesSpec : Prop :=
  ∀ (S : Signature.{s}) (X : Type x),
    (Nonempty (Term S X) ↔ Nonempty X ∨ ∃ σ, S.arity σ = 0) ∧
    (IsEmpty (Term S X) ↔ IsEmpty X ∧ ∀ σ, S.arity σ ≠ 0)

end JointFoundations.FND01.Terms
