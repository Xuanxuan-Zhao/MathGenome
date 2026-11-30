import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Substitution

universe s x y

namespace UniversalAlgebra.ContextualTermQuotientSpec

abbrev Equation := IdentitySemanticsSpec.contextualIdentityValue

def InstancesType :=
  ∀ (S : Signature.{s}), Set (Equation S) → ∀ (X : Type x), Term S X → Term S X → Prop

def instancesValue : InstancesType.{s, x} := fun S E X p q =>
  ∃ e ∈ E, ∃ v : Fin e.1 → Term S X,
    p = SubstitutionSpec.substValue v e.2.1 ∧ q = SubstitutionSpec.substValue v e.2.2

def CongruenceType :=
  ∀ (S : Signature.{s}), Set (Equation S) → ∀ (X : Type x),
    Congruence (AbsoluteTermAlgebraSpec.algebraValue S X)

def congruenceValue : CongruenceType.{s, x} := fun S E X =>
  GeneratedCongruencesSpec.generatedValue
    (AbsoluteTermAlgebraSpec.algebraValue S X) (instancesValue S E X)

def TermsType := ∀ (S : Signature.{s}), Set (Equation S) → Type x → Type (max s x)

def termsValue : TermsType.{s, x} := fun S E X => Quotient (congruenceValue S E X).toSetoid

def LeastCongruenceType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x)
    (θ : Congruence (AbsoluteTermAlgebraSpec.algebraValue S X)),
    congruenceValue S E X ≤ θ ↔
      ∀ e ∈ E, ∀ v : Fin e.1 → Term S X,
        θ (SubstitutionSpec.substValue v e.2.1) (SubstitutionSpec.substValue v e.2.2)

def IncludesInstancesType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x)
    (e : Equation S), e ∈ E → ∀ v : Fin e.1 → Term S X,
      congruenceValue S E X
        (SubstitutionSpec.substValue v e.2.1) (SubstitutionSpec.substValue v e.2.2)

def SubstType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x} {Y : Type y}
    (v : X → Term S Y) {p q : Term S X},
    congruenceValue S E X p q →
      congruenceValue S E Y (SubstitutionSpec.substValue v p) (SubstitutionSpec.substValue v q)

def SubstPointwiseType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {X : Type x} {Y : Type y}
    (p : Term S X) {v w : X → Term S Y},
    (∀ i, congruenceValue S E Y (v i) (w i)) →
      congruenceValue S E Y (SubstitutionSpec.substValue v p) (SubstitutionSpec.substValue w p)

def ContainsEquationsType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (e : Equation S),
    e ∈ E → congruenceValue S E (Fin e.1) e.2.1 e.2.2

def FiniteLeastType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S))
    (R : ∀ n : Nat, Congruence (AbsoluteTermAlgebraSpec.algebraValue S (Fin n))),
    (∀ e ∈ E, R e.1 e.2.1 e.2.2) →
    (∀ {k n : Nat} (v : Fin k → Term S (Fin n)) {p q : Term S (Fin k)},
      R k p q → R n (SubstitutionSpec.substValue v p) (SubstitutionSpec.substValue v q)) →
    ∀ n : Nat, congruenceValue S E (Fin n) ≤ R n

def ClassEqIffType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x) (p q : Term S X),
    Quotient.mk (congruenceValue S E X).toSetoid p =
      Quotient.mk (congruenceValue S E X).toSetoid q ↔ congruenceValue S E X p q

def NonemptyType : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (X : Type x),
    Nonempty (termsValue S E X) ↔ Nonempty X ∨ ∃ σ : S.Symbol, S.arity σ = 0

end UniversalAlgebra.ContextualTermQuotientSpec
