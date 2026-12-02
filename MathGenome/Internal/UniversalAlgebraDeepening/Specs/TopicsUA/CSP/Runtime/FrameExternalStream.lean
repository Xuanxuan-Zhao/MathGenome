import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.FrameExternalStreamSpec

open TimeModelSpec

universe u

/-- A constraint record includes its symbol, its arity and every scope occurrence. -/
def constraintStream {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat}
    (c : Constraint L n) : Word :=
  unary (e c.1).val ++ unary (L.arity c.1) ++
    (List.ofFn c.2).flatMap (fun i => unary i.val)

/-- The success word keeps the declared variable count and the original constraint
and scope orders. The empty word is reserved for failure. -/
def encodeStream {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L) : Word :=
  [true] ++ unary I.numVars ++ unary I.constraints.length ++
    I.constraints.flatMap (constraintStream e)

def decodeStream {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word) : Word × Word :=
  (w, ((decodeInstance e w).map (encodeStream e)).getD [])

def EncodeStreamType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → Instance L → Word

def DecodeStreamType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → Word → Word × Word

def Agreement : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word),
    (decodeInstance e w = none ↔ decodeStream e w = (w, [])) ∧
    ∀ I : Instance L, decodeInstance e w = some I ↔ decodeStream e w = (w, encodeStream e I)

def SizeBound : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word),
    (decodeStream e w).2.length ≤ (maxArity L + 2) * w.length

def Runtime : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L),
    polyTime id separatePair (decodeStream e)

end TopicsUA.CSP.FrameExternalStreamSpec
