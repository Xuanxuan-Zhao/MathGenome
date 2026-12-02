import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Data.List.Dedup

namespace TopicsUA.CSP.EqualityWordSemanticsSpec

open TimeModelSpec (Word SymbolEnumeration unary readUnary)
universe u

abbrev Edge := Nat × Nat
abbrev Scope := Nat × List Nat

structure Prefix where
  edges : List Edge
  numVars : Nat
  rest : Word

/-- A missing separator consumes the word and returns the number of available bits. -/
def takeNumber (w : Word) : Nat × Word :=
  (readUnary w).getD (w.length, [])

/-- Read the specified number of fields, including default reads from an empty remainder. -/
def readMany {α : Type*} (read : Word → α × Word) : Nat → Word → List α × Word
  | 0, w => ([], w)
  | n + 1, w =>
    let (a, rest) := read w
    let (as, tail) := readMany read n rest
    (a :: as, tail)

def readEdge (w : Word) : Edge × Word :=
  let (x, rest) := takeNumber w
  let (y, tail) := takeNumber rest
  ((x, y), tail)

def readPrefix (w : Word) : Prefix :=
  let (k, rest) := takeNumber w
  let (es, tail) := readMany readEdge k rest
  let (n, stream) := takeNumber tail.tail
  ⟨es, n, stream⟩

def arityTable {L : Signature.{u}} (e : SymbolEnumeration L) : List Nat :=
  List.ofFn (fun i => L.arity (e.symm i))

def arity (arities : List Nat) (s : Nat) : Nat :=
  arities[s]?.getD 0

def numberedScope {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat}
    (c : Constraint L n) : Scope :=
  ((e c.1).val, List.ofFn (fun j => (c.2 j).val))

def readScope (arities : List Nat) (w : Word) : Scope × Word :=
  let (s, rest) := takeNumber w
  let (xs, tail) := readMany takeNumber (arity arities s) rest
  ((s, xs), tail)

def readScopes (arities : List Nat) (w : Word) : List Scope × Word :=
  let (m, rest) := takeNumber w
  readMany (readScope arities) m rest

/-- Replace the second endpoint's current label by the first endpoint's label. -/
def relabel (table : List Nat) (p : Edge) : List Nat :=
  let x := table[p.1]?.getD 0
  let y := table[p.2]?.getD 0
  table.map (fun z => if z = y then x else z)

def labels (n : Nat) (es : List Edge) : List Nat :=
  es.foldl relabel (List.range n)

def representatives (table : List Nat) : List Nat :=
  table.dedup

/-- Use zero for an absent label-table entry and the length for an unsuccessful
search in the representative list, as in `List.idxOf`. -/
def remap (table repr : List Nat) (c : Scope) : Scope :=
  (c.1, c.2.map (fun i => repr.idxOf (table[i]?.getD 0)))

def numerals (xs : List Nat) : Word :=
  xs.flatMap unary

def edgeWord (p : Edge) : Word :=
  unary p.1 ++ unary p.2

def scopeWord (c : Scope) : Word :=
  unary c.1 ++ numerals c.2

def scopesWord (cs : List Scope) : Word :=
  unary cs.length ++ cs.flatMap scopeWord

def inputWord (es : List Edge) (n : Nat) (cs : List Scope) : Word :=
  unary es.length ++ es.flatMap edgeWord ++ true :: (unary n ++ scopesWord cs)

def outputWord (table repr : List Nat) (cs : List Scope) : Word :=
  true :: (unary repr.length ++ scopesWord (cs.map (remap table repr)))

def scopeOutput (arities table repr : List Nat) (w : Word) : Word :=
  outputWord table repr (readScopes arities w).1

def transform (arities : List Nat) (w : Word) : Word :=
  let p := readPrefix w
  let table := labels p.numVars p.edges
  scopeOutput arities table (representatives table) p.rest

def TakeNumberType := Word → Nat × Word
def ReadManyType := ∀ {α : Type*}, (Word → α × Word) → Nat → Word → List α × Word
def ReadEdgeType := Word → Edge × Word
def ReadPrefixType := Word → Prefix
def ArityTableType := ∀ {L : Signature.{u}}, SymbolEnumeration L → List Nat
def ArityType := List Nat → Nat → Nat
def NumberedScopeType := ∀ {L : Signature.{u}}, SymbolEnumeration L →
  ∀ {n : Nat}, Constraint L n → Scope
def ReadScopeType := List Nat → Word → Scope × Word
def ReadScopesType := List Nat → Word → List Scope × Word
def RelabelType := List Nat → Edge → List Nat
def LabelsType := Nat → List Edge → List Nat
def RepresentativesType := List Nat → List Nat
def RemapType := List Nat → List Nat → Scope → Scope
def NumeralsType := List Nat → Word
def EdgeWordType := Edge → Word
def ScopeWordType := Scope → Word
def ScopesWordType := List Scope → Word
def InputWordType := List Edge → Nat → List Scope → Word
def OutputWordType := List Nat → List Nat → List Scope → Word
def ScopeOutputType := List Nat → List Nat → List Nat → Word → Word
def TransformType := List Nat → Word → Word

def TakeNumberForm : Prop :=
  ∀ w, w = unary (takeNumber w).1 ++ (takeNumber w).2 ∨
    (w = List.replicate (takeNumber w).1 true ∧ (takeNumber w).2 = [])

def TakeNumberLength : Prop :=
  ∀ w, (takeNumber w).1 + (takeNumber w).2.length ≤ w.length

def TakeNumberEncode : Prop :=
  ∀ n rest, takeNumber (unary n ++ rest) = (n, rest)

def ReadManyLength : Prop :=
  ∀ {α : Type*} (read : Word → α × Word) (n w), (readMany read n w).1.length = n

def ReadManyEncode : Prop :=
  ∀ {α : Type*} (read : Word → α × Word) (write : α → Word) (xs : List α) (w : Word),
    (∀ x ∈ xs, ∀ r, read (write x ++ r) = (x, r)) →
    readMany read xs.length (xs.flatMap write ++ w) = (xs, w)

def ReadEdgeEncode : Prop :=
  ∀ p w, readEdge (edgeWord p ++ w) = (p, w)

def ReadPrefixEncode : Prop :=
  ∀ es n w, readPrefix (unary es.length ++ es.flatMap edgeWord ++ true :: (unary n ++ w)) =
    ⟨es, n, w⟩

def ArityTableLength : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L), (arityTable e).length = Fintype.card L.Symbol

def ArityTableLookup : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (s : L.Symbol),
    arity (arityTable e) (e s).val = L.arity s

def ArityTableBound : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (s : Nat),
    arity (arityTable e) s ≤ TimeModelSpec.maxArity L

def ScopeWordNumbered : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat} (c : Constraint L n),
    scopeWord (numberedScope e c) = TimeModelSpec.encodeConstraint e c

def ReadScopeEncode : Prop :=
  ∀ arities c w, arity arities c.1 = c.2.length →
    readScope arities (scopeWord c ++ w) = (c, w)

def ReadScopesEncode : Prop :=
  ∀ arities cs w, (∀ c ∈ cs, arity arities c.1 = c.2.length) →
    readScopes arities (scopesWord cs ++ w) = (cs, w)

def ReadScopesLength : Prop :=
  ∀ arities w, (readScopes arities w).1.length = (takeNumber w).1

def TransformEncode : Prop :=
  ∀ arities es n cs, (∀ c ∈ cs, arity arities c.1 = c.2.length) →
    let table := labels n es
    transform arities (inputWord es n cs) = outputWord table (representatives table) cs

def TransformEncodeInstance : Prop :=
  ∀ {L : Signature.{u}} (e : SymbolEnumeration L) (I : Instance L) (es : List Edge),
    let table := labels I.numVars es
    transform (arityTable e)
        (unary es.length ++ es.flatMap edgeWord ++ TimeModelSpec.encodeInstance e I) =
      outputWord table (representatives table) (I.constraints.map (numberedScope e))

def ReadPrefixBounds : Prop :=
  ∀ w,
    let p := readPrefix w
    p.edges.length ≤ w.length ∧ p.numVars ≤ w.length ∧ p.rest.length ≤ w.length ∧
      ∀ e ∈ p.edges, e.1 ≤ w.length ∧ e.2 ≤ w.length

def ReadScopesBounds : Prop :=
  ∀ arities w,
    let (cs, rest) := readScopes arities w
    cs.length ≤ w.length ∧ rest.length ≤ w.length ∧
      ∀ c ∈ cs, c.1 ≤ w.length ∧ c.2.length = arity arities c.1 ∧
        ∀ i ∈ c.2, i ≤ w.length

def RelabelLength : Prop :=
  ∀ table e, (relabel table e).length = table.length

def RelabelBound : Prop :=
  ∀ B table e, (∀ x ∈ table, x ≤ B) → ∀ x ∈ relabel table e, x ≤ B

def LabelsLength : Prop :=
  ∀ n es, (labels n es).length = n

def LabelsBound : Prop :=
  ∀ n es x, x ∈ labels n es → x < n

def RepresentativesBounds : Prop :=
  ∀ table, (representatives table).length ≤ table.length ∧
    ∀ x ∈ representatives table, x ∈ table

def RemapBounds : Prop :=
  ∀ table repr c,
    (remap table repr c).1 = c.1 ∧ (remap table repr c).2.length = c.2.length ∧
      ∀ x ∈ (remap table repr c).2, x ≤ repr.length

def NumeralsLength : Prop :=
  ∀ xs, (numerals xs).length = xs.length + xs.sum

def NumeralsLengthBound : Prop :=
  ∀ B xs, (∀ x ∈ xs, x ≤ B) → (numerals xs).length ≤ xs.length * (B + 1)

def EdgesLengthBound : Prop :=
  ∀ B (es : List Edge), (∀ e ∈ es, e.1 ≤ B ∧ e.2 ≤ B) →
    (es.flatMap edgeWord).length ≤ es.length * (2 * (B + 1))

def ScopesLengthBound : Prop :=
  ∀ B A cs, (∀ c ∈ cs, c.1 ≤ B ∧ c.2.length ≤ A ∧ ∀ i ∈ c.2, i ≤ B) →
    (scopesWord cs).length ≤ cs.length + 1 + cs.length * ((A + 1) * (B + 1))

def TransformLengthBound : Prop :=
  ∀ arities A w, (∀ s, arity arities s ≤ A) →
    let B := w.length
    (transform arities w).length ≤ 3 + 2 * B + B * ((A + 1) * (B + 1))

end TopicsUA.CSP.EqualityWordSemanticsSpec
