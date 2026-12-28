import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Transport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TreeEvaluation
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.Module.TransferInstance

open UniversalAlgebra
universe s r x u v

namespace JointFoundations.FND01.Transport

def evalTransportSpec : Prop :=
  ∀ {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (a : V → X) (t : Term S V),
    e (Term.eval A a t) = Term.eval (TransportSpec.operationsValue e A) (e ∘ a) t

def equationTermsSpec : Prop :=
  ∀ {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (t z : Term S V) (a : V → X),
    Term.eval A a t = Term.eval A a z ↔
      Term.eval (TransportSpec.operationsValue e A) (e ∘ a) t = Term.eval (TransportSpec.operationsValue e A) (e ∘ a) z

def equationTermsAllSpec : Prop :=
  ∀ {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) (t z : Term S V),
    (∀ a : V → X, Term.eval A a t = Term.eval A a z) ↔
      ∀ b : V → Y, Term.eval (TransportSpec.operationsValue e A) b t = Term.eval (TransportSpec.operationsValue e A) b z

def relationTermsSpec : Prop :=
  ∀ {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) {R : Signature.{r}}
    (P : Relations R X) (f : R.Symbol) (t : Fin (R.arity f) → Term S V) (a : V → X),
    P f (fun i => Term.eval A a (t i)) ↔
      TransportSpec.relationsValue (R := R) e P f (fun i => Term.eval (TransportSpec.operationsValue e A) (e ∘ a) (t i))

def relationTermsAllSpec : Prop :=
  ∀ {S : Signature.{s}} {V : Type x} {X : Type u} {Y : Type v}
    (e : X ≃ Y) (A : UniversalAlgebra.Algebra S X) {R : Signature.{r}}
    (P : Relations R X) (f : R.Symbol) (t : Fin (R.arity f) → Term S V),
    (∀ a : V → X, P f (fun i => Term.eval A a (t i))) ↔
      ∀ b : V → Y, TransportSpec.relationsValue (R := R) e P f (fun i => Term.eval (TransportSpec.operationsValue e A) b (t i))

inductive GroupSymbol where
  | unit
  | inv
  | mul

def groupSig : Signature where
  Symbol := GroupSymbol
  arity
    | GroupSymbol.unit => 0
    | GroupSymbol.inv => 1
    | GroupSymbol.mul => 2

def groupOps (X : Type u) [Group X] :
    UniversalAlgebra.Algebra (groupSig) X where
  op
    | GroupSymbol.unit, _ => 1
    | GroupSymbol.inv, a => (a ⟨0, by change 0 < 1; decide⟩)⁻¹
    | GroupSymbol.mul, a => a ⟨0, by change 0 < 2; decide⟩ * a ⟨1, by change 1 < 2; decide⟩

def groupTransportSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} [Group X] (e : X ≃ Y),
    letI : Group Y := e.symm.group
    groupOps Y = TransportSpec.operationsValue e (groupOps X) ∧
      ∃ i : X ≃* Y, ∀ a, i a = e a

inductive RingSymbol where
  | zero
  | one
  | neg
  | add
  | mul

def ringSig : Signature where
  Symbol := RingSymbol
  arity
    | RingSymbol.zero => 0
    | RingSymbol.one => 0
    | RingSymbol.neg => 1
    | RingSymbol.add => 2
    | RingSymbol.mul => 2

def ringOps (X : Type u) [Ring X] :
    UniversalAlgebra.Algebra (ringSig) X where
  op
    | RingSymbol.zero, _ => 0
    | RingSymbol.one, _ => 1
    | RingSymbol.neg, a => -a ⟨0, by change 0 < 1; decide⟩
    | RingSymbol.add, a => a ⟨0, by change 0 < 2; decide⟩ + a ⟨1, by change 1 < 2; decide⟩
    | RingSymbol.mul, a => a ⟨0, by change 0 < 2; decide⟩ * a ⟨1, by change 1 < 2; decide⟩

def ringTransportSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} [Ring X] (e : X ≃ Y),
    letI : Ring Y := e.symm.ring
    ringOps Y = TransportSpec.operationsValue e (ringOps X) ∧
      ∃ i : X ≃+* Y, ∀ a, i a = e a

inductive ModuleSymbol (K : Type r) where
  | zero
  | neg
  | add
  | scale (k : K)

def moduleSig (K : Type r) : Signature where
  Symbol := ModuleSymbol K
  arity
    | ModuleSymbol.zero => 0
    | ModuleSymbol.neg => 1
    | ModuleSymbol.add => 2
    | ModuleSymbol.scale _ => 1

def moduleOps (K : Type r) [Ring K] (X : Type u) [AddCommGroup X] [Module K X] :
    UniversalAlgebra.Algebra (moduleSig K) X where
  op
    | ModuleSymbol.zero, _ => 0
    | ModuleSymbol.neg, a => -a ⟨0, by change 0 < 1; decide⟩
    | ModuleSymbol.add, a => a ⟨0, by change 0 < 2; decide⟩ + a ⟨1, by change 1 < 2; decide⟩
    | ModuleSymbol.scale k, a => k • a ⟨0, by change 0 < 1; decide⟩

def moduleTransportSpec : Prop :=
  ∀ {X : Type u} {Y : Type v} (K : Type r) [Ring K] [AddCommGroup X] [Module K X] (e : X ≃ Y),
    letI : AddCommGroup Y := e.symm.addCommGroup
    letI : Module K Y := (e.symm.addEquiv).module K
    moduleOps K Y = TransportSpec.operationsValue e (moduleOps K X) ∧
      ∃ i : X ≃ₗ[K] Y, ∀ a, i a = e a

end JointFoundations.FND01.Transport
