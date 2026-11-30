import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.TermEvaluationSpec

open TermSyntaxSpec

def EvalEqIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}
    (M : Algebra S A) (v : X → A) (f : Term S X → A),
    ((∀ a, f (.var a) = v a) ∧
      (∀ σ (children : Fin (S.arity σ) → Term S X),
        f (.app σ children) = M.op σ (fun i => f (children i)))) ↔
      f = evalValue M v

def SupportFiniteType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (t : Term S X), (supportValue t).Finite

def EvalEqOfEqOnSupportType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}
    (M : Algebra S A) (t : Term S X) {v w : X → A},
    Set.EqOn v w (supportValue t) → evalValue M v t = evalValue M w t

def RestrictVariablesType :=
  ∀ {S : Signature.{s}} {X : Type x} (t : Term S X) (context : Set X),
    supportValue t ⊆ context → Term S context

/-- The same term tree with each variable regarded as an element of the given context. -/
def restrictVariablesValue {S : Signature.{s}} {X : Type x} :
    (t : Term S X) → (context : Set X) → supportValue t ⊆ context → Term S context
  | .var a, _, h => .var ⟨a, h (Set.mem_singleton a)⟩
  | .app σ children, context, h =>
      .app σ fun i => restrictVariablesValue (children i) context
        (fun _ ha => h (Set.mem_iUnion_of_mem i ha))

def EvalRestrictVariablesOfAgreeType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}
    (M : Algebra S A) (t : Term S X) (context : Set X)
    (h : supportValue t ⊆ context) (v : X → A) (w : context → A),
    (∀ a (ha : a ∈ supportValue t), w ⟨a, h ha⟩ = v a) →
      evalValue M w (restrictVariablesValue t context h) = evalValue M v t

def EvalRestrictVariablesType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}
    (M : Algebra S A) (t : Term S X) (context : Set X)
    (h : supportValue t ⊆ context) (v : X → A),
    evalValue M (fun a : context => v a) (restrictVariablesValue t context h) =
      evalValue M v t

end UniversalAlgebra.TermEvaluationSpec
