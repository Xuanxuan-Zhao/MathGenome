import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.OfFn

namespace TopicsUA.CSP

universe u v

namespace TimeModelSpec

abbrev Word := List Bool
abbrev Language := Word → Prop
abbrev SymbolEnumeration (L : Signature.{u}) := L.Symbol ≃ Fin (Fintype.card L.Symbol)

def unary (n : Nat) : Word := List.replicate n true ++ [false]

def readUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (readUnary rest).map fun (n, tail) => (n + 1, tail)

def readIndex (n : Nat) (w : Word) : Option (Fin n × Word) := do
  let (i, rest) ← readUnary w
  if h : i < n then pure (⟨i, h⟩, rest) else none

def readTuple {α : Type*} (read : Word → Option (α × Word)) :
    (n : Nat) → Word → Option ((Fin n → α) × Word)
  | 0, w => some (Fin.elim0, w)
  | n + 1, w => do
    let (a, rest) ← read w
    let (as, tail) ← readTuple read n rest
    pure (Fin.cons a as, tail)

def readList {α : Type*} (read : Word → Option (α × Word)) :
    Nat → Word → Option (List α × Word)
  | 0, w => some ([], w)
  | n + 1, w => do
    let (a, rest) ← read w
    let (as, tail) ← readList read n rest
    pure (a :: as, tail)

def encodeConstraint {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat}
    (c : Constraint L n) : Word :=
  unary (e c.1).val ++ (List.ofFn c.2).flatMap (fun i => unary i.val)

def readConstraint {L : Signature.{u}} (e : SymbolEnumeration L) (n : Nat)
    (w : Word) : Option (Constraint L n × Word) :=
  match readIndex (Fintype.card L.Symbol) w with
  | none => none
  | some (i, rest) =>
    let s := e.symm i
    match readTuple (readIndex n) (L.arity s) rest with
    | none => none
    | some (scope, tail) => some (⟨s, scope⟩, tail)

def encodeInstance {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L) : Word :=
  [true] ++ unary I.numVars ++ unary I.constraints.length ++
    I.constraints.flatMap (encodeConstraint e)

def decodeInstance {L : Signature.{u}} (e : SymbolEnumeration L) : Word → Option (Instance L)
  | true :: w =>
    match readUnary w with
    | none => none
    | some (n, rest) =>
      match readUnary rest with
      | none => none
      | some (m, rest) =>
        match readList (readConstraint e n) m rest with
        | some (cs, []) => some ⟨n, cs⟩
        | _ => none
  | _ => none

def cspLanguage {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L) :
    Language :=
  fun w => ∃ I, decodeInstance e w = some I ∧ Specs.satisfiable I D

def scopeEntries {L : Signature.{u}} (I : Instance L) : Nat :=
  (I.constraints.map fun c => L.arity c.1).sum

def maxArity (L : Signature.{u}) : Nat := Finset.univ.sup L.arity

def pairWords (x c : Word) : Word :=
  List.replicate x.length true ++ [false] ++ x ++ c

/-- Split off exactly n bits, with failure if fewer are available. -/
def splitPrefix : Nat → Word → Option (Word × Word)
  | 0, w => some ([], w)
  | _ + 1, [] => none
  | n + 1, b :: w => (splitPrefix n w).map fun (x, c) => (b :: x, c)

def unpairWords (w : Word) : Option (Word × Word) := do
  let (n, rest) ← readUnary w
  splitPrefix n rest

/-- A second bit representation of two separately supplied words. Each bit of the
first word is preceded by true. A false tag begins the second word. -/
def separatePair (p : Word × Word) : Word :=
  p.1.flatMap (fun b => [true, b]) ++ false :: p.2

def optionalPair : Option (Word × Word) → Word
  | none => []
  | some p => true :: separatePair p

def decisionBit (b : Bool) : Word := [b]

/-- The underlying TM2 has finitely many symbols on every stack, and must
reach the specified halting configuration within a polynomial in input bits. -/
def polyTime {α β : Type} (ea : α → Word) (eb : β → Word) (f : α → β) : Prop :=
  ∃ m : Turing.TM2ComputableInPolyTime ea eb f, Nonempty (∀ k, Fintype (m.tm.Γ k))

def inP (A : Language) : Prop :=
  ∃ decide : Word → Bool, polyTime id decisionBit decide ∧
    ∀ w, A w ↔ decide w = true

def inNP (A : Language) : Prop :=
  ∃ (q : Polynomial Nat) (verify : Word → Bool), polyTime id decisionBit verify ∧
    ∀ w, A w ↔ ∃ c : Word, c.length ≤ q.eval w.length ∧ verify (pairWords w c) = true

def manyOneReduction (A B : Language) : Prop :=
  ∃ f : Word → Word, polyTime id id f ∧ ∀ w, A w ↔ B (f w)

def npHard (B : Language) : Prop :=
  ∀ A : Language, inNP A → manyOneReduction A B

def npComplete (B : Language) : Prop := inNP B ∧ npHard B

def SymbolEnumerationType := Signature.{u} → Type u

def EncodeInstanceType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → Instance L → Word

def DecodeInstanceType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → Word → Option (Instance L)

set_option linter.checkUnivs false in
def CspLanguageType :=
  ∀ {L : Signature.{u}}, SymbolEnumeration L → Template.{u, v} L → Language

def ScopeEntriesType := ∀ {L : Signature.{u}}, Instance L → Nat

def MaxArityType := Signature.{u} → Nat

def PairWordsType := Word → Word → Word

def UnpairWordsType := Word → Option (Word × Word)

def SeparatePairType := Word × Word → Word

def OptionalPairType := Option (Word × Word) → Word

def DecisionBitType := Bool → Word

def PolyTimeType := ∀ {α β : Type}, (α → Word) → (β → Word) → (α → β) → Prop

def LanguagePredicateType := Language → Prop

def ReductionType := Language → Language → Prop

def DecodeEncode : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L),
    decodeInstance e (encodeInstance e I) = some I

def DecodeExact : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (w : Word) (I : Instance L),
    decodeInstance e w = some I ↔ encodeInstance e I = w

def EncodeInjective : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L), Function.Injective (encodeInstance e)

def EncodingSize : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L),
    let n := I.numVars
    let m := I.constraints.length
    let a := scopeEntries I
    n + m + a ≤ (encodeInstance e I).length ∧
      (encodeInstance e I).length ≤ 3 + n + (Fintype.card L.Symbol + 1) * m + n * a ∧
      a ≤ maxArity L * m

def EmptyRejected : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L),
    ¬ cspLanguage e D []

def CspLanguageEncode : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (D : Template.{u, v} L) (I : Instance L),
    cspLanguage e D (encodeInstance e I) ↔ Specs.satisfiable I D

def PairRoundTrip : Prop := ∀ x c, unpairWords (pairWords x c) = some (x, c)

def PairExact : Prop := ∀ w x c, unpairWords w = some (x, c) ↔ pairWords x c = w

def PairLength : Prop := ∀ x c, (pairWords x c).length = 2 * x.length + 1 + c.length

def PairedCertificateBound : Prop :=
  ∀ (q : Polynomial Nat) (w c : Word), c.length ≤ q.eval w.length →
    (pairWords w c).length ≤ 2 * w.length + 1 + q.eval w.length

def SeparatePairLength : Prop :=
  ∀ x c, (separatePair (x, c)).length = 2 * x.length + 1 + c.length

def SeparatePairInjective : Prop := Function.Injective separatePair

def OptionalPairInjective : Prop := Function.Injective optionalPair

def PairAssemblyTime : Prop :=
  polyTime separatePair id (fun p => pairWords p.1 p.2)

def PairParsingTime : Prop :=
  polyTime id optionalPair unpairWords

end TimeModelSpec
end TopicsUA.CSP
