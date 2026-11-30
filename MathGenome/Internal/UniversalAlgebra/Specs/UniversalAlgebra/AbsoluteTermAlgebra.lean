import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x

namespace UniversalAlgebra.AbsoluteTermAlgebraSpec

def AlgebraType := (S : Signature.{s}) → (X : Type x) → Algebra S (Term S X)

def algebraValue : AlgebraType.{s, x} := fun _ _ => { op := Term.app }

def VariableType := ∀ {S : Signature.{s}} {X : Type x}, X → Term S X

def variableValue : VariableType.{s, x} := fun v => Term.var v

def VariableInjectiveType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x},
    Function.Injective (variableValue (S := S) (X := X))

def NonemptyIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x},
    Nonempty (Term S X) ↔ Nonempty X ∨ ∃ σ : S.Symbol, S.arity σ = 0

end UniversalAlgebra.AbsoluteTermAlgebraSpec
