import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation

universe s u

namespace UniversalAlgebra.TermConditionsSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

def PermutesType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Congruence M → Prop

def permutesValue : PermutesType.{s, u} :=
  fun α β => Relation.Comp α.r β.r = Relation.Comp β.r α.r

def AlgebraPropertyType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

def algebraPermutableValue : AlgebraPropertyType.{s, u} :=
  fun M => ∀ α β : Congruence M, permutesValue α β

def algebraDistributiveValue : AlgebraPropertyType.{s, u} :=
  fun M => ∀ α β γ : Congruence M, α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ (α ⊓ γ)

def algebraModularValue : AlgebraPropertyType.{s, u} :=
  fun M => ∀ α β γ : Congruence M, γ ≤ α → α ⊓ (β ⊔ γ) = (α ⊓ β) ⊔ γ

def ClassPropertyType :=
  ∀ {S : Signature.{s}}, VarietyOperatorSpec.classValue.{s, u} S → Prop

def classPermutableValue : ClassPropertyType.{s, u} :=
  fun K => ∀ B : NonemptyAlg _, K B → algebraPermutableValue B.val.algebra

def classDistributiveValue : ClassPropertyType.{s, u} :=
  fun K => ∀ B : NonemptyAlg _, K B → algebraDistributiveValue B.val.algebra

def classModularValue : ClassPropertyType.{s, u} :=
  fun K => ∀ B : NonemptyAlg _, K B → algebraModularValue B.val.algebra

def arithmeticalValue : ClassPropertyType.{s, u} :=
  fun K => classPermutableValue K ∧ classDistributiveValue K

def TernaryTermPropertyType :=
  ∀ {S : Signature.{s}} {A : Type u}, Term S (Fin 3) → Algebra S A → Prop

def malcevValue : TernaryTermPropertyType.{s, u} :=
  fun p M =>
    (∀ x y, TermSyntaxSpec.evalValue M ![x, x, y] p = y) ∧
    (∀ x y, TermSyntaxSpec.evalValue M ![x, y, y] p = x)

def majorityValue : TernaryTermPropertyType.{s, u} :=
  fun t M =>
    (∀ x y, TermSyntaxSpec.evalValue M ![x, x, y] t = x) ∧
    (∀ x y, TermSyntaxSpec.evalValue M ![x, y, x] t = x) ∧
    (∀ x y, TermSyntaxSpec.evalValue M ![y, x, x] t = x)

def pixleyValue : TernaryTermPropertyType.{s, u} :=
  fun q M =>
    (∀ x y, TermSyntaxSpec.evalValue M ![x, y, x] q = x) ∧
    (∀ x y, TermSyntaxSpec.evalValue M ![x, y, y] q = x) ∧
    (∀ x y, TermSyntaxSpec.evalValue M ![y, y, x] q = x)

def SequencePropertyType (arity : ℕ) :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A →
    ∀ {n : ℕ}, (Fin (n + 1) → Term S (Fin arity)) → Prop

def JonssonSequenceType := SequencePropertyType.{s, u} 3

def DaySequenceType := SequencePropertyType.{s, u} 4

def jonssonValue : JonssonSequenceType.{s, u} :=
  fun {_S} {_A} M {n} t =>
    (∀ x y z, TermSyntaxSpec.evalValue M ![x, y, z] (t 0) = x) ∧
    (∀ x y z, TermSyntaxSpec.evalValue M ![x, y, z] (t (Fin.last n)) = z) ∧
    (∀ i x y, TermSyntaxSpec.evalValue M ![x, y, x] (t i) = x) ∧
    (∀ (i : Fin n), Even i.val → ∀ x y,
      TermSyntaxSpec.evalValue M ![x, x, y] (t i.castSucc) =
        TermSyntaxSpec.evalValue M ![x, x, y] (t i.succ)) ∧
    (∀ (i : Fin n), Odd i.val → ∀ x y,
      TermSyntaxSpec.evalValue M ![x, y, y] (t i.castSucc) =
        TermSyntaxSpec.evalValue M ![x, y, y] (t i.succ))

def dayValue : DaySequenceType.{s, u} :=
  fun {_S} {_A} M {n} m =>
    (∀ x y z w, TermSyntaxSpec.evalValue M ![x, y, z, w] (m 0) = x) ∧
    (∀ x y z w, TermSyntaxSpec.evalValue M ![x, y, z, w] (m (Fin.last n)) = w) ∧
    (∀ i x y, TermSyntaxSpec.evalValue M ![x, y, y, x] (m i) = x) ∧
    (∀ (i : Fin n), Even i.val → ∀ x y,
      TermSyntaxSpec.evalValue M ![x, x, y, y] (m i.castSucc) =
        TermSyntaxSpec.evalValue M ![x, x, y, y] (m i.succ)) ∧
    (∀ (i : Fin n), Odd i.val → ∀ x y z,
      TermSyntaxSpec.evalValue M ![x, y, y, z] (m i.castSucc) =
        TermSyntaxSpec.evalValue M ![x, y, y, z] (m i.succ))

def hasMalcevValue : ClassPropertyType.{s, u} :=
  fun {S} K => ∃ p : Term S (Fin 3), ∀ B : NonemptyAlg S, K B → malcevValue p B.val.algebra

def hasMajorityValue : ClassPropertyType.{s, u} :=
  fun {S} K => ∃ t : Term S (Fin 3), ∀ B : NonemptyAlg S, K B → majorityValue t B.val.algebra

def hasPixleyValue : ClassPropertyType.{s, u} :=
  fun {S} K => ∃ q : Term S (Fin 3), ∀ B : NonemptyAlg S, K B → pixleyValue q B.val.algebra

def hasJonssonValue : ClassPropertyType.{s, u} :=
  fun {S} K => ∃ (n : ℕ) (t : Fin (n + 1) → Term S (Fin 3)),
    ∀ B : NonemptyAlg S, K B → jonssonValue B.val.algebra t

def hasDayValue : ClassPropertyType.{s, u} :=
  fun {S} K => ∃ (n : ℕ) (m : Fin (n + 1) → Term S (Fin 4)),
    ∀ B : NonemptyAlg S, K B → dayValue B.val.algebra m

end UniversalAlgebra.TermConditionsSpec

namespace UniversalAlgebra.SetTermConditionsSpec

open TermConditionsSpec

universe w v

def ClassPropertyType :=
  ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Prop

def classPermutableValue : ClassPropertyType.{s, w} :=
  fun K => ∀ A, K A → algebraPermutableValue A.algebra

def classDistributiveValue : ClassPropertyType.{s, w} :=
  fun K => ∀ A, K A → algebraDistributiveValue A.algebra

def classModularValue : ClassPropertyType.{s, w} :=
  fun K => ∀ A, K A → algebraModularValue A.algebra

def arithmeticalValue : ClassPropertyType.{s, w} :=
  fun K => classPermutableValue K ∧ classDistributiveValue K

def hasMalcevValue : ClassPropertyType.{s, w} :=
  fun {S} K => ∃ p : Term S (Fin 3), ∀ A, K A → malcevValue p A.algebra

def hasMajorityValue : ClassPropertyType.{s, w} :=
  fun {S} K => ∃ t : Term S (Fin 3), ∀ A, K A → majorityValue t A.algebra

def hasPixleyValue : ClassPropertyType.{s, w} :=
  fun {S} K => ∃ q : Term S (Fin 3), ∀ A, K A → pixleyValue q A.algebra

def hasJonssonValue : ClassPropertyType.{s, w} :=
  fun {S} K => ∃ (n : ℕ) (t : Fin (n + 1) → Term S (Fin 3)),
    ∀ A, K A → jonssonValue A.algebra t

def hasDayValue : ClassPropertyType.{s, w} :=
  fun {S} K => ∃ (n : ℕ) (m : Fin (n + 1) → Term S (Fin 4)),
    ∀ A, K A → dayValue A.algebra m

def AlgebraPermutableIso : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    AlgIso M N → (algebraPermutableValue M ↔ algebraPermutableValue N)

def AlgebraDistributiveIso : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    AlgIso M N → (algebraDistributiveValue M ↔ algebraDistributiveValue N)

def AlgebraModularIso : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    AlgIso M N → (algebraModularValue M ↔ algebraModularValue N)

end UniversalAlgebra.SetTermConditionsSpec
