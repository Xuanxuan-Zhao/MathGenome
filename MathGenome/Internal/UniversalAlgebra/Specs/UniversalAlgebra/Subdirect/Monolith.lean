import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import Mathlib.Order.Irreducible

universe s u v

namespace UniversalAlgebra.MonolithSpec

open CongruenceLatticeSpec HomomorphismSpec KernelSpec SubdirectClassificationSpec

attribute [local instance] latticeValue

def SurjectiveIsoIffKernelEqBot : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (f : Hom M N) (_ : Function.Surjective f),
    (∃ e : AlgIso M N, isoHomValue e = f) ↔ kernelValue f = ⊥

def SubdirectIrreducibilityIffBottom : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nontrivial A],
    subdirectlyIrreducibleValue M ↔ completelyMeetIrreducibleValue (⊥ : Congruence M)

def BottomIffExistsMonolith : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    completelyMeetIrreducibleValue (⊥ : Congruence M) ↔
      ∃ θ : Congruence M, monolithValue θ

def FiniteCongruences : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) [Finite A], Finite (Congruence M)

def FiniteBottomIffInfIrred : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Finite A],
    completelyMeetIrreducibleValue (⊥ : Congruence M) ↔ InfIrred (⊥ : Congruence M)

end UniversalAlgebra.MonolithSpec
