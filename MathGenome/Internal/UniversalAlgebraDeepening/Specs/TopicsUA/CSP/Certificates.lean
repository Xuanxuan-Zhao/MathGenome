import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.CertificateSpec

universe u v

open TimeModelSpec

/-- A certificate lists one unary domain index for each variable, in variable order. -/
def encode {L : Signature.{u}} {D : Template.{u, v} L}
    (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)) {n : Nat}
    (a : Fin n → D.Carrier) : Word :=
  (List.ofFn a).flatMap fun b => unary (d b).val

/-- The verifier is total, accepts precisely the encoded satisfying assignments,
and rejects inputs without a proper pair encoding. -/
def Verifier : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L)
    (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)),
    ∃ verify : Word → Bool, polyTime id decisionBit verify ∧
      ∀ p : Word, verify p = true ↔
        ∃ (I : Instance L) (a : Specs.assignment I D),
          p = pairWords (encodeInstance e I) (encode d a) ∧ Specs.satisfies I D a

def MembershipNP : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L),
    inNP (cspLanguage e D)

end TopicsUA.CSP.CertificateSpec
