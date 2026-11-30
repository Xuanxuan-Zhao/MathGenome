import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms

universe s x y z u

namespace UniversalAlgebra.SubstitutionSpec

variable {S : Signature.{s}} {X : Type x} {Y : Type y} {Z : Type z} {A : Type u}

def SubstType :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y},
    (X → Term S Y) → Term S X → Term S Y

def substValue (s : X → Term S Y) : Term S X → Term S Y :=
  TermSyntaxSpec.evalValue (AbsoluteTermAlgebraSpec.algebraValue S Y) s

def SubstVarType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} (s : X → Term S Y) (a : X),
    substValue s (Term.var a) = s a

def SubstAppType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} (s : X → Term S Y)
    (σ : S.Symbol) (children : Fin (S.arity σ) → Term S X),
    substValue s (Term.app σ children) =
      Term.app σ (fun i => substValue s (children i))

def SubstHomType :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y},
    (X → Term S Y) →
      Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (AbsoluteTermAlgebraSpec.algebraValue S Y)

def substHomValue (s : X → Term S Y) :
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (AbsoluteTermAlgebraSpec.algebraValue S Y) where
  toFun := substValue s
  map_op' _ _ := rfl

def SubstHomUniqueType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} (s : X → Term S Y)
    (f : Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (AbsoluteTermAlgebraSpec.algebraValue S Y)),
    (∀ a, f (Term.var a) = s a) → f = substHomValue s

def SubstNullaryType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} (s : X → Term S Y)
    (σ : S.Symbol) (children : Fin (S.arity σ) → Term S X)
    (targetChildren : Fin (S.arity σ) → Term S Y),
    S.arity σ = 0 → substValue s (Term.app σ children) = Term.app σ targetChildren

def SubstIdType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x},
    substValue (Term.var (S := S) (X := X)) = id

def SubstCompType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {Z : Type z}
    (s : X → Term S Y) (t : Y → Term S Z),
    substValue t ∘ substValue s = substValue (substValue t ∘ s)

def EvalCompSubstType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}
    (M : Algebra S A) (v : Y → A) (s : X → Term S Y),
    TermSyntaxSpec.evalValue M v ∘ substValue s =
      TermSyntaxSpec.evalValue M (TermSyntaxSpec.evalValue M v ∘ s)

def RenameType :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y}, (X → Y) → Term S X → Term S Y

def renameValue (f : X → Y) : Term S X → Term S Y :=
  substValue (Term.var ∘ f)

end UniversalAlgebra.SubstitutionSpec
