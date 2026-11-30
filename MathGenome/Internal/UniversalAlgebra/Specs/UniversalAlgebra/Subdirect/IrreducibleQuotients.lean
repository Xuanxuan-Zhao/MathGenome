import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.CongruenceCorrespondence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Monolith

universe s u v

namespace UniversalAlgebra.IrreducibleQuotientsSpec

open CongruenceCorrespondenceSpec CongruenceLatticeSpec QuotientAlgebraSpec
  SubdirectClassificationSpec

attribute [local instance] latticeValue

def QuotientNontrivial : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (θ : Congruence M), θ < ⊤ → Nontrivial (Quotient θ.toSetoid)

def QuotientOrderIsoSInf : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M)
    (T : Set (Congruence (quotientAlgebraValue θ))),
    (quotientOrderIsoValue θ (sInf T)).val =
      sInf ((fun ψ => (quotientOrderIsoValue θ ψ).val) '' T)

def QuotientIrreducibilityIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (θ : Congruence M) (_ : θ < ⊤),
    letI : Nonempty (Quotient θ.toSetoid) := (inferInstance : Nonempty A).map (quotientMapValue θ)
    subdirectlyIrreducibleValue (quotientAlgebraValue θ) ↔ completelyMeetIrreducibleValue θ

def QuotientMonolith : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (θ : Congruence M) (_ : θ < ⊤), completelyMeetIrreducibleValue θ →
    ∃ φ : Congruence M, ∃ hφ : θ < φ,
      IsLeast (Set.Ioi θ) φ ∧
      monolithValue (quotientCongruenceValue θ φ hφ.le) ∧
      ∀ a b : A, quotientCongruenceValue θ φ hφ.le (quotientMapValue θ a)
        (quotientMapValue θ b) ↔ φ a b

def IsoIrreducibilityIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} [Nonempty A] [Nonempty B],
    AlgIso M N → (subdirectlyIrreducibleValue M ↔ subdirectlyIrreducibleValue N)

end UniversalAlgebra.IrreducibleQuotientsSpec
