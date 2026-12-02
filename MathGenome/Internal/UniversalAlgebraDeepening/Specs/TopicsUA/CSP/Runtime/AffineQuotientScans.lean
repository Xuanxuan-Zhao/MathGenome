import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineHeaderScans
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineArrayScans

/-! Complete quotient records at the affine word interface. -/

namespace TopicsUA.CSP.Runtime.AffineQuotientScansSpec

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader validSpaceHeader)
open AffineArrayScansSpec (readResidue readCountedVectors writeVectorBlocks)

/-- Coordinates are grouped by prime. Owner ordinals and value lists retain wire order. -/
structure QuotientRecord where
  space : SpaceHeader
  owners : List Nat
  values : List (List (List (List Nat)))

/-- The owner count followed by one ordinal for each scalar coordinate. -/
def QuotientRecord.ownerWord (q : QuotientRecord) : Word :=
  unary q.values.length ++ q.owners.flatMap unary

/-- The counted vector list of each owner, in ordinal order. -/
def writeCountedVectors (vectors : List (List (List Nat))) : Word :=
  unary vectors.length ++ vectors.flatMap writeVectorBlocks

def QuotientRecord.valuesWord (q : QuotientRecord) : Word :=
  q.values.flatMap writeCountedVectors

def QuotientRecord.encode (q : QuotientRecord) : Word :=
  writeSpaceHeader q.space ++ q.ownerWord ++ q.valuesWord

/-- Read and check the entire quotient record, including the end of the last value list. -/
def readQuotientWord (m : Nat) (input : Word) : Option QuotientRecord := do
  let (space, rest) ← readSpaceHeader m input
  let (n, rest) ← readUnary rest
  let (owners, rest) ← readList (readResidue n) (space.map Prod.snd).sum rest
  let (values, []) ← readList (readCountedVectors space) n rest | none
  pure ⟨space, owners, values⟩

def ValidVector : SpaceHeader → List (List Nat) → Prop
  | [], [] => True
  | (p, n) :: hs, xs :: blocks =>
    xs.length = n ∧ (∀ x ∈ xs, x < p) ∧ ValidVector hs blocks
  | _, _ => False

def QuotientRecord.Valid (m : Nat) (q : QuotientRecord) : Prop :=
  validSpaceHeader m q.space ∧
    q.owners.length = (q.space.map Prod.snd).sum ∧
    (∀ owner ∈ q.owners, owner < q.values.length) ∧
    ∀ vs ∈ q.values, ∀ v ∈ vs, ValidVector q.space v

def quotientReply (q : Option QuotientRecord) : Word :=
  FrameWordScansSpec.reply (q.map QuotientRecord.encode)

/-- The header, owner field and value field of a completely validated quotient word. -/
abbrev QuotientParts := Word × (Word × Word)

def QuotientRecord.parts (q : QuotientRecord) : QuotientParts :=
  (writeSpaceHeader q.space, q.ownerWord, q.valuesWord)

def partsReply (q : Option QuotientParts) : Word :=
  optionalPair (q.map fun p => (p.1, separatePair p.2))

def readQuotientParts (m : Nat) (input : Word) : Option QuotientParts :=
  (readQuotientWord m input).map QuotientRecord.parts

/-- Even a header-only result requires the complete quotient word to be valid. -/
def quotientHeaderReply (m : Nat) (input : Word) : Word :=
  FrameWordScansSpec.reply ((readQuotientWord m input).map fun q => writeSpaceHeader q.space)

def ReadQuotientWordType : Type := Nat → Word → Option QuotientRecord
def QuotientReplyType : Type := Option QuotientRecord → Word
def ReadQuotientPartsType : Type := Nat → Word → Option QuotientParts
def PartsReplyType : Type := Option QuotientParts → Word
def QuotientHeaderReplyType : Type := Nat → Word → Word

def ReadQuotientWordSound : Prop :=
  ∀ {m input q}, readQuotientWord m input = some q → input = q.encode

def ReadQuotientWordExact : Prop :=
  ∀ m input q, readQuotientWord m input = some q ↔ q.Valid m ∧ input = q.encode

def ReadQuotientWordTime : Prop :=
  ∀ m, polyTime id quotientReply (readQuotientWord m)

def ReadQuotientPartsTime : Prop :=
  ∀ m, polyTime id partsReply (readQuotientParts m)

def QuotientHeaderReplyTime : Prop :=
  ∀ m, polyTime id id (quotientHeaderReply m)

end TopicsUA.CSP.Runtime.AffineQuotientScansSpec
