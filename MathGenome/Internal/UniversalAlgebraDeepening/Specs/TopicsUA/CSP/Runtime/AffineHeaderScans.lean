import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
import Mathlib.Data.Nat.Prime.Defs

namespace TopicsUA.CSP.Runtime.AffineHeaderScansSpec

open TimeModelSpec (Word unary readUnary polyTime optionalPair)

/-- Prime labels and dimensions in the order in which the blocks are stored. -/
abbrev SpaceHeader := List (Nat × Nat)

def writeHeaderEntry (pn : Nat × Nat) : Word :=
  unary pn.1 ++ unary pn.2

def readHeaderEntry (input : Word) : Option ((Nat × Nat) × Word) := do
  let (p, tail) ← readUnary input
  let (n, rest) ← readUnary tail
  pure ((p, n), rest)

def writeSpaceHeader (header : SpaceHeader) : Word :=
  unary header.length ++ header.flatMap writeHeaderEntry

/-- An empty block still has a prime label, but imposes no arity condition. -/
def validSpaceHeader (m : Nat) (header : SpaceHeader) : Prop :=
  (header.map Prod.fst).Pairwise (· < ·) ∧
    ∀ pn ∈ header, pn.1.Prime ∧ (pn.2 ≠ 0 → pn.1 ∣ m - 1)

instance (m : Nat) (header : SpaceHeader) : Decidable (validSpaceHeader m header) :=
  inferInstanceAs (Decidable
    ((header.map Prod.fst).Pairwise (· < ·) ∧
      ∀ pn ∈ header, pn.1.Prime ∧ (pn.2 ≠ 0 → pn.1 ∣ m - 1)))

def readSpaceHeader (m : Nat) (input : Word) : Option (SpaceHeader × Word) := do
  let (header, rest) ← FrameEncodingSpec.readCounted readHeaderEntry input
  if validSpaceHeader m header then pure (header, rest) else none

def blockWidth (header : SpaceHeader) (p : Nat) : Nat :=
  ((header.find? (fun pn => pn.1 == p)).map Prod.snd).getD 0

/-- Read one unary field, returning its exact encoding and the untouched suffix. -/
def readUnaryField (input : Word) : Option (Word × Word) :=
  (readUnary input).map (fun (n, rest) => (unary n, rest))

def readSpaceHeaderPrefix (m : Nat) (input : Word) : Option (Word × Word) :=
  (readSpaceHeader m input).map (fun (header, rest) => (writeSpaceHeader header, rest))

/-- The one-bit success reply requires the entire word to be the header. -/
def completeSpaceHeaderTag (m : Nat) (input : Word) : Word :=
  match readSpaceHeader m input with
  | some (_, []) => [true]
  | _ => []

/-- Read a unary lookup key followed by one complete validated header.
A missing key has width zero. The empty reply signals malformed input. -/
def readBlockWidth (m : Nat) (input : Word) : Word :=
  (do
    let (p, tail) ← readUnary input
    let (header, []) ← readSpaceHeader m tail | none
    pure (unary (blockWidth header p))).getD []

/-- A counted list of framed entry words can be emitted as a unary count
followed by the entries in order. The reply has a success tag. -/
def writeSpaceHeaderReply (input : Word) : Word :=
  FrameEncodingSpec.frameReply
    ((FrameWordScansSpec.readWhole input).map (fun entries => unary entries.length ++ entries.flatten))

def frameHeaderEntries (header : SpaceHeader) : Word :=
  FrameWordScansSpec.writeCounted (header.map writeHeaderEntry)

def SpaceHeaderType : Type 1 := Type
def WriteSpaceHeaderType : Type := SpaceHeader → Word
def ValidSpaceHeaderType : Type := Nat → SpaceHeader → Prop
def ReadSpaceHeaderType : Type := Nat → Word → Option (SpaceHeader × Word)
def BlockWidthType : Type := SpaceHeader → Nat → Nat
def ReadUnaryFieldType : Type := Word → Option (Word × Word)
def ReadSpaceHeaderPrefixType : Type := Nat → Word → Option (Word × Word)
def HeaderWordOperationType : Type := Nat → Word → Word
def HeaderReplyType : Type := Word → Word

def ReadSpaceHeaderExact : Prop :=
  ∀ (m : Nat) (input : Word) (header : SpaceHeader) (suffix : Word),
    readSpaceHeader m input = some (header, suffix) ↔
      validSpaceHeader m header ∧ input = writeSpaceHeader header ++ suffix

def ReadUnaryFieldTime : Prop :=
  polyTime id optionalPair readUnaryField

def ReadSpaceHeaderPrefixTime : Prop :=
  ∀ m, polyTime id optionalPair (readSpaceHeaderPrefix m)

def CompleteSpaceHeaderTagTime : Prop :=
  ∀ m, polyTime id id (completeSpaceHeaderTag m)

def ReadBlockWidthTime : Prop :=
  ∀ m, polyTime id id (readBlockWidth m)

def ReadBlockWidthEncode : Prop :=
  ∀ m (header : SpaceHeader) p, validSpaceHeader m header →
    readBlockWidth m (unary p ++ writeSpaceHeader header) = unary (blockWidth header p)

def WriteSpaceHeaderReplyTime : Prop :=
  polyTime id id writeSpaceHeaderReply

def WriteSpaceHeaderReplyEncode : Prop :=
  ∀ header, writeSpaceHeaderReply (frameHeaderEntries header) = true :: writeSpaceHeader header

end TopicsUA.CSP.Runtime.AffineHeaderScansSpec
