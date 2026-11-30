import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures

universe s u

namespace UniversalAlgebra

/-- A signature with the given operation symbols and their arities. -/
def Signature.ofArity (symbols : Type s) (arity : symbols → Nat) : Signature.{s} :=
  { Symbol := symbols, arity := arity }

/-- An interpretation of all the operation symbols on a fixed carrier. -/
def Algebra.ofOperations (S : Signature.{s}) (A : Type u)
    (op : (σ : S.Symbol) → (Fin (S.arity σ) → A) → A) : Algebra S A :=
  { op := op }

/-- Bundle the carrier with its interpretation of the signature. -/
def Alg.ofInterpretation (S : Signature.{s}) (A : Type u) (algebra : Algebra S A) :
    Alg.{s, u} S :=
  { Carrier := A, algebra := algebra }

/-- Evaluating a nullary operation on the empty tuple gives its designated element. -/
theorem nullaryInterpretation {A : Type u} :
    Function.Bijective (fun f : (Fin 0 → A) → A => f Fin.elim0) := by
  constructor
  · intro f g h
    have tuple_eq (a : Fin 0 → A) : a = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    funext a
    simpa only [tuple_eq a] using h
  · intro a
    exact ⟨fun _ => a, rfl⟩

end UniversalAlgebra
