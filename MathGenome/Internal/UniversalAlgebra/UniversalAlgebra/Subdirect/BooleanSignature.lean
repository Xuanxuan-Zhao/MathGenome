import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanSignature
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Signatures

universe u

namespace UniversalAlgebra

/-- The finitary signature for bounded lattices with a complement operation. -/
def booleanSignature : Signature.{0} :=
  Signature.ofArity BooleanSymbol BooleanSymbol.arity

/-- Interpret the primitive Boolean operations on the given carrier. -/
def booleanOperations (A : Type u) [BooleanAlgebra A] : Algebra booleanSignature A :=
  Algebra.ofOperations booleanSignature A fun
    | .inf, x => x (0 : Fin 2) ⊓ x (1 : Fin 2)
    | .sup, x => x (0 : Fin 2) ⊔ x (1 : Fin 2)
    | .compl, x => (x (0 : Fin 1))ᶜ
    | .bot, _ => ⊥
    | .top, _ => ⊤

/-- Bundle a Boolean algebra as a nonempty algebra on the same carrier. -/
def booleanNonemptyAlg (A : Type u) [BooleanAlgebra A] : NonemptyAlg.{0, u} booleanSignature :=
  ⟨Alg.ofInterpretation booleanSignature A (booleanOperations A), ⟨(⊥ : A)⟩⟩

/-- The two-element Boolean algebra on `Bool`. -/
def boolAlgebra : Algebra booleanSignature Bool := booleanOperations Bool

/-- The two-element Boolean algebra in a prescribed carrier universe. -/
def liftedBoolAlgebra : Algebra booleanSignature (ULift.{u} Bool) :=
  Algebra.ofOperations booleanSignature (ULift.{u} Bool)
    (fun σ x => ULift.up (boolAlgebra.op σ (fun i => (x i).down)))

/-- Lifting the basic operations agrees with transporting the Boolean algebra structure. -/
theorem liftedBoolAlgebra_eq_booleanOperations :
    liftedBoolAlgebra.{u} =
      @booleanOperations (ULift.{u} Bool) (Equiv.ulift : ULift.{u} Bool ≃ Bool).booleanAlgebra := by
  change Algebra.mk _ = Algebra.mk _
  apply congrArg Algebra.mk
  funext σ x
  cases σ <;> rfl

end UniversalAlgebra
