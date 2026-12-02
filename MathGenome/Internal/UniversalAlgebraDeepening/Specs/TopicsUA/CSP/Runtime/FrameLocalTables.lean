import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FiniteCSPDecisionProcedure

/-! Bounded table computations at the word boundary of the fixed-template algorithm. -/

namespace TopicsUA.CSP.FrameLocalTablesSpec

set_option linter.checkUnivs false

open UniversalAlgebra WalksSpec FiniteDecisionSpec TimeModelSpec
open ExplicitCSPTablesSpec (RelationData)

universe u v

def counted {X : Type*} (write : X → Word) (xs : List X) : Word :=
  unary xs.length ++ xs.flatMap write

def tokens {A : Type u} [Fintype A] (number : A ≃ Fin (Fintype.card A)) (xs : List A) :
    List Nat := xs.map (fun a => (number a).val)

def domainTokens {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (U : Finset A) : List Nat :=
  tokens number (U.sort (· ≤ ·))

def orderedRows {A : Type u} [LinearOrder A] {V : Type v} [LinearOrder V]
    {U : V → Finset A} (T : ExplicitTable (Domains U)) : List (List A) :=
  (ofLex (tableKey T)).2

def rowsWord {A : Type u} [Fintype A] (number : A ≃ Fin (Fintype.card A))
    (rows : List (List A)) : Word :=
  counted (counted unary) (rows.map (tokens number))

def domainWord {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (U : Finset A) : Word :=
  counted unary (domainTokens number U)

/-- A raw occurrence has every position in scope, with rows over the indicated domains. -/
structure RawTable (A : Type u) [DecidableEq A] (r : Nat) where
  domains : Fin r → Finset A
  rows : Finset (ScopeTuple (Domains domains) (Finset.univ : Finset (Fin r)))

def RawTable.table {A : Type u} [DecidableEq A] {r : Nat} (T : RawTable A r) :
    ExplicitTable (Domains T.domains) :=
  ⟨Finset.univ, T.rows⟩

def rawWord {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {r : Nat} (T : RawTable A r) : Word :=
  counted (domainWord number) (List.ofFn T.domains) ++ rowsWord number (orderedRows T.table)

noncomputable def decodeRaw {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (r : Nat) (input : Word) : Option (RawTable A r) :=
  open Classical in
  if h : ∃ T : RawTable A r, rawWord number T = input then some h.choose else none

noncomputable def decodeDomain {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Option (Finset A) :=
  open Classical in
  if h : ∃ U, domainWord number U = input then some h.choose else none

def mask {r : Nat} (s : Finset (Fin r)) : List Bool :=
  List.ofFn fun i => decide (i ∈ s)

def rawSummary {A : Type u} [Fintype A] [LinearOrder A] {r : Nat}
    (k : Nat) (T : RawTable A r) : Word :=
  counted unary (List.ofFn fun i => (T.domains i).card) ++ unary T.rows.card ++
    unary (ExplicitCSPTablesSpec.rank (Fintype.card A) k T.table)

/-- An empty tail signals normalization rejection. A successful tail gives fullness,
the essential-coordinate mask, its rows, and its rank. -/
def normalizeReply {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {r : Nat} (k : Nat) (T : RawTable A r) : Word :=
  if (∀ i, (T.domains i).Nonempty) ∧ T.rows.Nonempty then
    let Q := ExplicitCSPTablesSpec.normalize T.table
    [true, decide (ExplicitCSPTablesSpec.isFull Q)] ++ counted (fun b => [b]) (mask Q.scope) ++
      rowsWord number (orderedRows Q) ++ unary (ExplicitCSPTablesSpec.rank (Fintype.card A) k Q)
  else []

/-- Malformed records and records with a nonclosed domain have no raw result.
Closed empty domains and empty row lists still have a raw result. -/
noncomputable def tableReply {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {m : Nat} (w : (Fin m → A) → A)
    (k : Nat) (input : Word) : Word :=
  match readUnary input with
  | none => []
  | some (r, _) =>
    if r ≤ k then
      match decodeRaw number r input with
      | none => []
      | some T =>
        if ∀ i, Frame.operationClosed (w := w) (T.domains i) then
          true :: (rawSummary k T ++ normalizeReply number k T)
        else []
    else []

noncomputable def domainReply {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {m : Nat} (w : (Fin m → A) → A)
    (input : Word) : Word :=
  match decodeDomain number input with
  | none => []
  | some U => [true, decide (Frame.operationClosed (w := w) U)]

/-- Pattern positions are ordered by the distinct global variable identifiers. -/
abbrev Pattern (L : Signature.{v}) (r : Nat) :=
  {p : Σ s : L.Symbol, Fin (L.arity s) → Fin r // Function.Surjective p.2}

def patternWord {L : Signature.{v}} (symbols : SymbolEnumeration L)
    {r : Nat} (p : Pattern L r) : Word :=
  unary r ++ unary (symbols p.val.1).val ++ counted unary (List.ofFn fun i => (p.val.2 i).val)

noncomputable def decodePattern {L : Signature.{v}} (symbols : SymbolEnumeration L)
    (k : Nat) (r : Nat) (input : Word) : Option (Pattern L r) :=
  open Classical in
  if h : ∃ p : Pattern L r, L.arity p.val.1 ≤ k ∧ patternWord symbols p = input then
    some h.choose
  else none

def diagonalTable {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (rel : RelationData B) {r : Nat} (p : Pattern L r) : RawTable B.Carrier r :=
  ⟨fun _ => Finset.univ, Finset.univ.filter fun row =>
    (fun j => (row ⟨p.val.2 j, Finset.mem_univ _⟩).val) ∈ rel p.val.1⟩

noncomputable def externalReply {L : Signature.{v}} (B : Template.{v,u} L)
    [LinearOrder B.Carrier] (rel : RelationData B)
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (symbols : SymbolEnumeration L) (k : Nat) (input : Word) : Word :=
  match readUnary input with
  | none => []
  | some (r, _) =>
    if r ≤ k then
      match decodePattern symbols k r input with
      | none => []
      | some p => true :: rowsWord number (orderedRows (diagonalTable B rel p).table)
    else []

/-- The word transducer keeps the original input on every branch. -/
def RetainingTime (f : Word → Word) : Prop :=
  polyTime id separatePair (fun input => (input, f input))

def rawBound (d k : Nat) : Nat :=
  k + 1 + k * (d + 1 + d * d) + ((max 1 d) ^ k + 1) + (max 1 d) ^ k * (k + 1 + k * d)

def patternBound (symbols k : Nat) : Nat :=
  (k + 1) + symbols + (k + 1) + k * k

section Statements

variable {A : Type u} [Fintype A] [LinearOrder A]

def LocalRoundTrips : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)),
    (∀ r (T : RawTable A r), decodeRaw number r (rawWord number T) = some T) ∧
    (∀ r input (T : RawTable A r), decodeRaw number r input = some T →
      rawWord number T = input) ∧
    (∀ U, decodeDomain number (domainWord number U) = some U) ∧
    (∀ input U, decodeDomain number input = some U → domainWord number U = input)

def CanonicalRecords : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)),
    (∀ ds : List Nat,
      (decodeDomain number (counted unary ds)).isSome ↔
        ∃ xs : List A, xs.Pairwise (· < ·) ∧ ds = tokens number xs) ∧
    (∀ r (ds rows : List (List Nat)),
      (decodeRaw number r (counted (counted unary) ds ++ counted (counted unary) rows)).isSome ↔
      ∃ (U : Fin r → Finset A)
        (rs : List (ScopeTuple (Domains U) (Finset.univ : Finset (Fin r)))),
        ds = List.ofFn (fun i => domainTokens number (U i)) ∧
        (rs.map rowKey).Pairwise (· < ·) ∧ rows = (rs.map rowKey).map (tokens number))

def LocalReplyCorrect : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)) {m} (w : (Fin m → A) → A) k,
    (∀ r (T : RawTable A r), r ≤ k →
      tableReply number w k (rawWord number T) =
        if ∀ i, Frame.operationClosed (w := w) (T.domains i) then
          true :: (rawSummary k T ++ normalizeReply number k T)
        else []) ∧
    (∀ input, (tableReply number w k input).isEmpty = false ↔
      ∃ (r : Nat) (T : RawTable A r), r ≤ k ∧ rawWord number T = input ∧
        ∀ i, Frame.operationClosed (w := w) (T.domains i)) ∧
    (∀ U, domainReply number w (domainWord number U) =
      [true, decide (Frame.operationClosed (w := w) U)]) ∧
    (∀ input, (domainReply number w input).isEmpty = false ↔
      ∃ U, domainWord number U = input)

def RelabelCorrect.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {V : Type b} [LinearOrder V]
    {r : Nat} {U : V → Finset A}
    (P : RawTable A r) (Q : ExplicitTable (Domains U)) (k : Nat)
    (e : P.table.scope ≃o Q.scope),
    (∀ i, U (e i).val = P.domains i.val) →
    orderedRows P.table = orderedRows Q →
    let P' := ExplicitCSPTablesSpec.normalize P.table
    let Q' := ExplicitCSPTablesSpec.normalize Q
    (∀ i : P.table.scope, i.val ∈ P'.scope ↔ (e i).val ∈ Q'.scope) ∧
      orderedRows P' = orderedRows Q' ∧
      (ExplicitCSPTablesSpec.isFull P' ↔ ExplicitCSPTablesSpec.isFull Q') ∧
      ExplicitCSPTablesSpec.rank (Fintype.card A) k P.table =
        ExplicitCSPTablesSpec.rank (Fintype.card A) k Q ∧
      ExplicitCSPTablesSpec.rank (Fintype.card A) k P' =
        ExplicitCSPTablesSpec.rank (Fintype.card A) k Q'

/-- Each local guard inspects the domains on this occurrence's scope.
The frame scan also inspects the domains of variables outside the scope. -/
def NormalizeReplyCorrect.{a,b} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {V : Type b} [LinearOrder V]
    (number : A ≃ Fin (Fintype.card A)) {r : Nat} {U : V → Finset A}
    (P : RawTable A r) (Q : ExplicitTable (Domains U)) (k : Nat)
    (e : P.table.scope ≃o Q.scope),
    (∀ i, U (e i).val = P.domains i.val) →
    orderedRows P.table = orderedRows Q →
    normalizeReply number k P =
      if (∀ i : Q.scope, (U i.val).Nonempty) ∧ Q.rows.Nonempty then
        let Q' := ExplicitCSPTablesSpec.normalize Q
        [true, decide (ExplicitCSPTablesSpec.isFull Q')] ++
          counted (fun b => [b]) (List.ofFn fun i : Fin r =>
            decide ((e ⟨i, Finset.mem_univ _⟩).val ∈ Q'.scope)) ++
          rowsWord number (orderedRows Q') ++
          unary (ExplicitCSPTablesSpec.rank (Fintype.card A) k Q')
      else []

def LocalWordBounds : Prop :=
  ∀ (number : A ≃ Fin (Fintype.card A)),
    (∀ U, (domainWord number U).length ≤ Fintype.card A + 1 +
      Fintype.card A * Fintype.card A) ∧
    (∀ k r (T : RawTable A r), r ≤ k →
      (rawWord number T).length ≤ rawBound (Fintype.card A) k)

end Statements

def ExternalCorrect.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (rel : RelationData B) (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (symbols : SymbolEnumeration L) k,
    (∀ r (p : Pattern L r), r ≤ k → L.arity p.val.1 ≤ k →
      externalReply B rel number symbols k (patternWord symbols p) =
        true :: rowsWord number (orderedRows (diagonalTable B rel p).table)) ∧
    (∀ input, (externalReply B rel number symbols k input).isEmpty = false ↔
      ∃ (r : Nat) (p : Pattern L r), r ≤ k ∧ L.arity p.val.1 ≤ k ∧ patternWord symbols p = input)

def DiagonalCorrect.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (rel : RelationData B) {n r : Nat} (c : Constraint L n)
    (p : Pattern L r) (e : Fin r ↪o Fin n)
    (hs : p.val.1 = c.1)
    (_h : ∀ j : Fin (L.arity p.val.1), e (p.val.2 j) =
      c.2 (Fin.cast (congrArg L.arity hs) j)),
    let T := ExplicitCSPTablesSpec.occurrence B rel c
    (Finset.univ.map e.toEmbedding = T.scope) ∧
      orderedRows (diagonalTable B rel p).table =
        (T.rows.image (fun row => ((Finset.univ : Finset T.scope).sort (· ≤ ·)).map row)).sort
          (· ≤ ·) ∧
      orderedRows (diagonalTable B rel p).table =
        orderedRows (U := fun _ => Finset.univ)
          (ExplicitCSPTablesSpec.cap T (fun _ => Finset.univ))

/-- At a listed occurrence, the emitted row word is the word for the
corresponding table in the full-domain input frame. -/
def TemplateFrameRows.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (rel : RelationData B) (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (symbols : SymbolEnumeration L) {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (I : Instance L) (j : Fin I.constraints.length) (k : Nat),
    let c := I.constraints[j]
    L.arity c.1 ≤ k →
    ∃ (r : Nat) (p : Pattern L r) (e : Fin r ↪o Fin I.numVars)
      (Q : ExplicitTable (Domains (fun _ : Fin I.numVars => (Finset.univ : Finset B.Carrier)))),
      ∃ hs : p.val.1 = c.1,
        (∀ i : Fin (L.arity p.val.1),
          e (p.val.2 i) = c.2 (Fin.cast (congrArg L.arity hs) i)) ∧
        Finset.univ.map e.toEmbedding = Q.scope ∧
        (templateFrame B rel (w := w) I).tables[j.val]? = some Q ∧
        externalReply B rel number symbols k (patternWord symbols p) =
          true :: rowsWord number (orderedRows Q)

def PatternBounds.{b} : Prop :=
  ∀ {L : Signature.{b}} (symbols : SymbolEnumeration L) k r (p : Pattern L r),
    r ≤ k → L.arity p.val.1 ≤ k →
      (patternWord symbols p).length ≤ patternBound (Fintype.card L.Symbol) k

def LocalTime.{a,b} : Prop :=
  (∀ {A : Type a} [Fintype A] [LinearOrder A] (number : A ≃ Fin (Fintype.card A))
    {m : Nat} (w : (Fin m → A) → A) k,
    RetainingTime (tableReply number w k) ∧ RetainingTime (domainReply number w)) ∧
  (∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (rel : RelationData B) (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (symbols : SymbolEnumeration L) k,
    RetainingTime (externalReply B rel number symbols k))

def FiniteLookupTime : Prop :=
  ∀ (bound : Nat) (f : Word → Word),
    (∀ input, bound < input.length → f input = []) → RetainingTime f

private def interfaceType {X : Sort*} (_ : X) := X

def rawWordType := interfaceType (@rawWord)
def decodeRawType := interfaceType (@decodeRaw)
def decodeDomainType := interfaceType (@decodeDomain)
def normalizeReplyType := interfaceType (@normalizeReply)
def tableReplyType := interfaceType (@tableReply)
def domainReplyType := interfaceType (@domainReply)
def patternWordType := interfaceType (@patternWord)
def diagonalTableType := interfaceType (@diagonalTable)
def externalReplyType := interfaceType (@externalReply)

def LocalRoundTripsStatement.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A], LocalRoundTrips (A := A)
def CanonicalRecordsStatement.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A], CanonicalRecords (A := A)
def LocalReplyCorrectStatement.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A], LocalReplyCorrect (A := A)
def LocalWordBoundsStatement.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A], LocalWordBounds (A := A)

end TopicsUA.CSP.FrameLocalTablesSpec
