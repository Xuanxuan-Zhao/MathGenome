import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u v w

namespace UniversalAlgebra.BinaryProductSpec

open HomomorphismSpec KernelSpec QuotientAlgebraSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

set_option linter.checkUnivs false

def AlgebraType :=
  ∀ {S : Signature.{s}} {B : Type v} {C : Type w},
    Algebra S B → Algebra S C → Algebra S (B × C)

def algebraValue : AlgebraType.{s, v, w} :=
  fun N P => ⟨fun σ a => (N.op σ (fun i => (a i).1), P.op σ (fun i => (a i).2))⟩

def FstType :=
  ∀ {S : Signature.{s}} {B : Type v} {C : Type w} (N : Algebra S B) (P : Algebra S C),
    Hom (algebraValue N P) N

def fstValue : FstType.{s, v, w} := fun _ _ => ⟨Prod.fst, fun _ _ => rfl⟩

def SndType :=
  ∀ {S : Signature.{s}} {B : Type v} {C : Type w} (N : Algebra S B) (P : Algebra S C),
    Hom (algebraValue N P) P

def sndValue : SndType.{s, v, w} := fun _ _ => ⟨Prod.snd, fun _ _ => rfl⟩

def LiftType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C},
    Hom M N → Hom M P → Hom M (algebraValue N P)

def liftValue : LiftType.{s, u, v, w} :=
  fun f g => ⟨fun a => (f a, g a), fun σ a => Prod.ext (f.map_op' σ a) (g.map_op' σ a)⟩

def QuotientMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α β : Congruence M),
    Hom M (algebraValue (quotientAlgebraValue α) (quotientAlgebraValue β))

def quotientMapValue : QuotientMapType.{s, u} :=
  fun α β => liftValue (QuotientAlgebraSpec.quotientMapValue α)
    (QuotientAlgebraSpec.quotientMapValue β)

def DirectProductCriterion : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (α β : Congruence M),
    (∃ e : AlgIso M (algebraValue (quotientAlgebraValue α) (quotientAlgebraValue β)),
      isoHomValue e = quotientMapValue α β) ↔
    α ⊓ β = ⊥ ∧
      Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop)

def ReverseCompositionAndJoin : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α β : Congruence M),
    Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) →
    Relation.Comp (β : A → A → Prop) (α : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) ∧ α ⊔ β = ⊤

def Reconstruction : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w} {M : Algebra S A}
    {N : Algebra S B} {P : Algebra S C} [Nonempty A] (e : AlgIso M (algebraValue N P)),
    let α := kernelValue (compValue (fstValue N P) (isoHomValue e))
    let β := kernelValue (compValue (sndValue N P) (isoHomValue e))
    α ⊓ β = ⊥ ∧
    Relation.Comp (α : A → A → Prop) (β : A → A → Prop) =
        ((⊤ : Congruence M) : A → A → Prop) ∧
    ∃ eB : AlgIso (quotientAlgebraValue α) N, ∃ eC : AlgIso (quotientAlgebraValue β) P,
      (∀ a, eB (QuotientAlgebraSpec.quotientMapValue α a) = (e a).1) ∧
      (∀ a, eC (QuotientAlgebraSpec.quotientMapValue β a) = (e a).2) ∧
      ∃ E : AlgIso (algebraValue (quotientAlgebraValue α) (quotientAlgebraValue β))
          (algebraValue N P),
        (∀ q, E q = (eB q.1, eC q.2)) ∧
        compValue (isoHomValue E) (quotientMapValue α β) = isoHomValue e

end UniversalAlgebra.BinaryProductSpec
