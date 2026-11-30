import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe s u

namespace UniversalAlgebra

/-- A finite family of premise equations and a conclusion in one variable context. -/
structure QuasiIdentity (S : Signature.{s}) where
  contextSize : Nat
  premiseCount : Nat
  premises : Fin premiseCount → Term S (Fin contextSize) × Term S (Fin contextSize)
  conclusion : Term S (Fin contextSize) × Term S (Fin contextSize)

namespace QuasiIdentitySemanticsSpec

variable {S : Signature.{s}} {A : Type u}

def OfEquationsType :=
  ∀ {S : Signature.{s}} (n m : Nat),
    (Fin m → Term S (Fin n) × Term S (Fin n)) →
    (Term S (Fin n) × Term S (Fin n)) → QuasiIdentity S

def ofEquationsValue : OfEquationsType.{s} :=
  fun n m premises conclusion => ⟨n, m, premises, conclusion⟩

def SatisfiesQuasiIdentityType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → QuasiIdentity S → Prop

def satisfiesQuasiIdentityValue (M : Algebra S A) (q : QuasiIdentity S) : Prop :=
  ∀ v : Fin q.contextSize → A,
    (∀ i : Fin q.premiseCount,
      TermSyntaxSpec.evalValue M v (q.premises i).1 =
        TermSyntaxSpec.evalValue M v (q.premises i).2) →
    TermSyntaxSpec.evalValue M v q.conclusion.1 = TermSyntaxSpec.evalValue M v q.conclusion.2

def SatisfiesQuasiIdentitiesType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set (QuasiIdentity S) → Prop

def satisfiesQuasiIdentitiesValue : SatisfiesQuasiIdentitiesType.{s, u} :=
  fun M E => ∀ q ∈ E, satisfiesQuasiIdentityValue M q

def QuasiIdentityModelsType :=
  ∀ {S : Signature.{s}}, Set (QuasiIdentity S) → Set (NonemptyAlg.{s, u} S)

def quasiIdentityModelsValue : QuasiIdentityModelsType.{s, u} :=
  fun E => {M | satisfiesQuasiIdentitiesValue M.val.algebra E}

def IsQuasivarietyType := ∀ {S : Signature.{s}}, Set (NonemptyAlg.{s, u} S) → Prop

def isQuasivarietyValue : IsQuasivarietyType.{s, u} :=
  fun K => ∃ E, K = quasiIdentityModelsValue E

def SatisfiesQuasiIdentityNoPremisesType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) {n : Nat}
    (p q : Term S (Fin n)),
    satisfiesQuasiIdentityValue M ⟨n, 0, Fin.elim0, (p, q)⟩ ↔
      IdentitySemanticsSpec.satisfiesContextualIdentityValue M ⟨n, (p, q)⟩

def SatisfiesQuasiIdentityZeroContextType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) {m : Nat}
    (premises : Fin m → Term S (Fin 0) × Term S (Fin 0)) (p q : Term S (Fin 0)),
    satisfiesQuasiIdentityValue M ⟨0, m, premises, (p, q)⟩ ↔
      ((∀ i : Fin m,
        TermSyntaxSpec.evalValue M Fin.elim0 (premises i).1 =
          TermSyntaxSpec.evalValue M Fin.elim0 (premises i).2) →
        TermSyntaxSpec.evalValue M Fin.elim0 p = TermSyntaxSpec.evalValue M Fin.elim0 q)

def SatisfiesQuasiIdentityOfIsEmptyType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [IsEmpty A] (M : Algebra S A)
    (q : QuasiIdentity S), 0 < q.contextSize → satisfiesQuasiIdentityValue M q

end QuasiIdentitySemanticsSpec

namespace SetQuasiIdentitySemanticsSpec

universe w

def QuasiIdentityModelsType :=
  ∀ {S : Signature.{s}}, Set (QuasiIdentity S) → SetAlgClass.{s, w} S

def quasiIdentityModelsValue : QuasiIdentityModelsType.{s, w} :=
  fun E A => QuasiIdentitySemanticsSpec.satisfiesQuasiIdentitiesValue A.algebra E

def IsQuasivarietyType := ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Prop

def isQuasivarietyValue : IsQuasivarietyType.{s, w} :=
  fun K => ∃ E, K = quasiIdentityModelsValue E

end SetQuasiIdentitySemanticsSpec
end UniversalAlgebra
