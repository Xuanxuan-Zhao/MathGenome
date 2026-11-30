import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import Mathlib.Algebra.Ring.Defs

universe s u

namespace UniversalAlgebra

/-- Ring operation symbols, with a nullary unit when `withOne` is true. -/
inductive RingSymbol : Bool → Type
  | add {withOne : Bool} : RingSymbol withOne
  | neg {withOne : Bool} : RingSymbol withOne
  | zero {withOne : Bool} : RingSymbol withOne
  | mul {withOne : Bool} : RingSymbol withOne
  | one : RingSymbol true

def ringSignature (withOne : Bool) : Signature where
  Symbol := RingSymbol withOne
  arity
    | .add => 2
    | .neg => 1
    | .zero => 0
    | .mul => 2
    | .one => 0

/-- The ring operations in the signature with a multiplicative unit. -/
def ringAlgebra (R : Type u) [Ring R] : Algebra (ringSignature true) R where
  op
    | .add, a => a (0 : Fin 2) + a (1 : Fin 2)
    | .neg, a => -(a (0 : Fin 1))
    | .zero, _ => 0
    | .mul, a => a (0 : Fin 2) * a (1 : Fin 2)
    | .one, _ => 1

/-- The ring operations in the signature without a multiplicative unit. -/
def nonUnitalRingAlgebra (R : Type u) [NonUnitalRing R] :
    Algebra (ringSignature false) R where
  op
    | .add, a => a (0 : Fin 2) + a (1 : Fin 2)
    | .neg, a => -(a (0 : Fin 1))
    | .zero, _ => 0
    | .mul, a => a (0 : Fin 2) * a (1 : Fin 2)

namespace GroupRingExamplesSpec

open GroupModuleSignatureSpec TermConditionsSpec TermSyntaxSpec

def GroupMalcevTermType := Term groupSignatureValue.{s} (Fin 3)

def groupMalcevTermValue : GroupMalcevTermType.{s} :=
  .app ⟨.mul⟩ ![.app ⟨.mul⟩ ![.var 0, .app ⟨.inv⟩ ![.var 1]], .var 2]

def RingMalcevTermType := (withOne : Bool) → Term (ringSignature withOne) (Fin 3)

def ringMalcevTermValue : RingMalcevTermType := fun _ =>
  .app .add ![.app .add ![.var 0, .app .neg ![.var 1]], .var 2]

def GroupCongruencesType : Prop :=
  ∀ (G : Type u) [Group G],
    let M := groupAlgebraValue.{u, s} G
    (∀ x y z, evalValue M ![x, y, z] groupMalcevTermValue = x * y⁻¹ * z) ∧
      malcevValue groupMalcevTermValue M ∧ algebraPermutableValue M ∧ algebraModularValue M

def RingCongruencesType : Prop :=
  ∀ (R : Type u) [Ring R],
    let M := ringAlgebra R
    (∀ x y z, evalValue M ![x, y, z] (ringMalcevTermValue true) = x - y + z) ∧
      malcevValue (ringMalcevTermValue true) M ∧ algebraPermutableValue M ∧
        algebraModularValue M

def NonUnitalRingCongruencesType : Prop :=
  ∀ (R : Type u) [NonUnitalRing R],
    let M := nonUnitalRingAlgebra R
    (∀ x y z, evalValue M ![x, y, z] (ringMalcevTermValue false) = x - y + z) ∧
      malcevValue (ringMalcevTermValue false) M ∧ algebraPermutableValue M ∧
        algebraModularValue M

end GroupRingExamplesSpec
end UniversalAlgebra
