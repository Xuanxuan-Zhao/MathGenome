import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.Traces
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompatibleRelations
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification

/-! Independent specifications for the quotient clauses of TC06. -/

universe s u

namespace TopicsUA.Tame.TraceQuotientSpec

open UniversalAlgebra LocalPolynomialsSpec MinimalImagesSpec TracesSpec

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

def TraceCongruenceType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α : Congruence M) (N : Set A),
    Congruence (inducedAlgebraValue M N)

/-- Restrict the ambient equivalence to the carrier of the induced polynomial algebra. -/
def traceCongruenceValue (α : Congruence M) (N : Set A) :
    Congruence (inducedAlgebraValue M N) where
  toSetoid := α.toSetoid.comap Subtype.val
  compatible := by
    intro σ a b hab
    obtain ⟨p, ⟨m, t, params, heval⟩, hp⟩ := σ.2.property
    change α (σ.2.val a).val (σ.2.val b).val
    rw [hp a, hp b, heval, heval]
    apply α.compatible.eval t
    intro i
    cases i with
    | inl j => exact hab j
    | inr j => exact α.toSetoid.refl' (params j)

def TraceQuotientType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Set A → Type u

def traceQuotientValue (α : Congruence M) (N : Set A) : Type u :=
  Quotient (traceCongruenceValue α N).toSetoid

def TraceQuotientAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (α : Congruence M) (N : Set A),
    Algebra (inducedSignatureValue M N) (traceQuotientValue α N)

def traceQuotientAlgebraValue (α : Congruence M) (N : Set A) :
    Algebra (inducedSignatureValue M N) (traceQuotientValue α N) :=
  (traceCongruenceValue α N).quotientAlgebra

def TraceQuotientPolynomialIffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (α : Congruence M) (N : Set A) {n : Nat}
    (g : (Fin n → traceQuotientValue α N) → traceQuotientValue α N),
    isPolynomialValue (traceQuotientAlgebraValue α N) g ↔
      ∃ f : (Fin n → N) → N, isLocalPolynomialValue M N f ∧
        ∀ x : Fin n → N,
          (traceCongruenceValue α N).quotientMap (f x) =
            g (fun i => (traceCongruenceValue α N).quotientMap (x i))

def TraceQuotientNontrivialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {α β : Congruence M}
    {U N : Set A},
    isTraceValue α β U N → Nontrivial (traceQuotientValue α N)

def TraceQuotientSimpleType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U N : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U → isTraceValue α β U N →
    Nontrivial (traceQuotientValue α N) ∧
      ∀ ψ : Congruence (traceQuotientAlgebraValue α N), ψ = ⊥ ∨ ψ = ⊤

def TraceQuotientUnaryPolynomialBijectiveType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U N : Set A},
    isPrimeIntervalValue α β → isMinimalSetValue α β U → isTraceValue α β U N →
    ∀ g : traceQuotientValue α N → traceQuotientValue α N,
      IsUnaryPolynomial (traceQuotientAlgebraValue α N) g →
      (∃ x y, g x ≠ g y) → Function.Bijective g

end TopicsUA.Tame.TraceQuotientSpec
