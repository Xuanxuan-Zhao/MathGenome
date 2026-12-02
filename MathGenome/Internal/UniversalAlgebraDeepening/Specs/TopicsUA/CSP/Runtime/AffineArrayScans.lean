import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ScopedFieldWords

/-! The numeric affine-array wire grammar and its finite-alphabet time obligations. -/

namespace TopicsUA.CSP.Runtime.AffineArrayScansSpec

open TimeModelSpec (Word unary readUnary readList pairWords unpairWords separatePair optionalPair
  splitPrefix polyTime)

abbrev SpaceHeader := List (Nat × Nat)

/-- The ordered numeric prime keys and their block dimensions, including zero dimensions. -/
def writeSpaceHeader (header : SpaceHeader) : Word :=
  ScopedFieldWordsSpec.encodeList (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) header

/-- Split two consecutive length-prefixed fields, leaving the remaining payload. -/
def parseAdapterTriple (bits : Word) : Option (Word × Word × Word) := do
  let (quotient, saved) ← unpairWords bits
  let (context, payload) ← unpairWords saved
  pure (quotient, context, payload)

def adapterTripleEncoding (triple : Word × Word × Word) : Word :=
  separatePair (triple.1, separatePair triple.2)

def adapterTripleReply (result : Option (Word × Word × Word)) : Word :=
  (result.map (fun triple => true :: adapterTripleEncoding triple)).getD []

def ParseAdapterTripleTime : Prop :=
  polyTime id adapterTripleReply parseAdapterTriple

def WithAdapterTripleTime : Prop :=
  ∀ {f : Word × Word × Word → Word}, polyTime adapterTripleEncoding id f →
    polyTime id id (fun bits => ((parseAdapterTriple bits).map f).getD [])

def readEliminationSuccess : Word → Word
  | true :: true :: payload => true :: payload
  | _ => []

def ReadEliminationSuccessTime : Prop :=
  polyTime id id readEliminationSuccess

private def successfulPayload : Word → Option Word
  | true :: payload => some payload
  | _ => none

/-- Read a length-framed success and preserve the unread suffix. -/
def readFramedPayload (input : Word) : Option (Word × Word) := do
  let (record, suffix) ← unpairWords input
  let payload ← successfulPayload record
  pure (payload, suffix)

def ReadFramedPayloadTime : Prop :=
  polyTime id optionalPair readFramedPayload

def ReadFramedPayloadBounds : Prop :=
  ∀ {input report tail : Word}, readFramedPayload input = some (report, tail) →
    tail.length ≤ input.length ∧ report.length ≤ input.length

/-- The frame-only pass checks each success bit and concatenates payloads in order. -/
def flattenFramedPayloads (input : Word) : Word :=
  FrameWordScansSpec.reply do
    let records ← FrameWordScansSpec.readWhole input
    let rows ← records.mapM successfulPayload
    pure (unary rows.length ++ rows.flatten)

def FlattenFramedPayloadsTime : Prop :=
  polyTime id id flattenFramedPayloads

/-- Consume the returned free-coordinate mask, preserving each key and the dense tail. -/
def eliminationChartHeader : SpaceHeader → Word → Option (SpaceHeader × Word)
  | [], input => some ([], input)
  | (p, dim) :: blocks, input => do
    let (bits, rest) ← splitPrefix dim input
    let (dims, tail) ← eliminationChartHeader blocks rest
    pure ((p, (bits.filter id).length) :: dims, tail)

namespace FreeMaskScan

def inputWord (p : SpaceHeader × Word) : Word :=
  separatePair (writeSpaceHeader p.1, p.2)

def outputWord (p : Option (SpaceHeader × Word)) : Word :=
  optionalPair (p.map fun q => (writeSpaceHeader q.1, q.2))

def EliminationChartHeaderTime : Prop :=
  polyTime inputWord outputWord (fun p => eliminationChartHeader p.1 p.2)

end FreeMaskScan

def SpaceHeaderType := Type

def writeSpaceHeaderType : Type := SpaceHeader → Word

def parseAdapterTripleType : Type := Word → Option (Word × Word × Word)

def adapterTripleEncodingType : Type := Word × Word × Word → Word

def adapterTripleReplyType : Type := Option (Word × Word × Word) → Word

def readEliminationSuccessType : Type := Word → Word

def readFramedPayloadType : Type := Word → Option (Word × Word)

def flattenFramedPayloadsType : Type := Word → Word

def eliminationChartHeaderType : Type := SpaceHeader → Word → Option (SpaceHeader × Word)

def FreeMaskScan.inputWordType : Type := SpaceHeader × Word → Word

def FreeMaskScan.outputWordType : Type := Option (SpaceHeader × Word) → Word

section Vectors

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)

def readResidue (p : Nat) (input : Word) : Option (Nat × Word) := do
  let (x, rest) ← readUnary input
  if x < p then pure (x, rest) else none

def readResidues (p n : Nat) (input : Word) : Option (List Nat × Word) :=
  readList (readResidue p) n input

def readVectorBlocks : SpaceHeader → Word → Option (List (List Nat) × Word)
  | [], input => some ([], input)
  | (p, n) :: header, input => do
    let (block, rest) ← readResidues p n input
    let (blocks, rest) ← readVectorBlocks header rest
    pure (block :: blocks, rest)

def writeVectorBlocks (blocks : List (List Nat)) : Word :=
  blocks.flatMap (fun block => block.flatMap unary)

def readCountedVectors (header : SpaceHeader) (input : Word) :
    Option (List (List (List Nat)) × Word) :=
  FrameEncodingSpec.readCounted (readVectorBlocks header) input

def readResidueWord (arg : Nat × Word) : Option (Word × Word) :=
  (readResidue arg.1 arg.2).map (fun (x, rest) => (unary x, rest))

def readResiduesWord (arg : (Nat × Nat) × Word) : Option (Word × Word) :=
  (readResidues arg.1.1 arg.1.2 arg.2).map (fun (xs, rest) => (xs.flatMap unary, rest))

def readVectorBlocksWord (arg : SpaceHeader × Word) : Option (Word × Word) :=
  (readVectorBlocks arg.1 arg.2).map (fun (blocks, rest) => (writeVectorBlocks blocks, rest))

def readCountedVectorsWord (arg : SpaceHeader × Word) : Option (Word × Word) :=
  (readCountedVectors arg.1 arg.2).map (fun (vs, rest) =>
    (unary vs.length ++ vs.flatMap writeVectorBlocks, rest))

def ReadResidueTime : Prop :=
  polyTime (fun arg : Nat × Word => separatePair (unary arg.1, arg.2))
    optionalPair readResidueWord

def ReadResiduesTime : Prop :=
  polyTime (fun arg : (Nat × Nat) × Word =>
      separatePair (unary arg.1.1 ++ unary arg.1.2, arg.2))
    optionalPair readResiduesWord

def ReadVectorBlocksTime : Prop :=
  polyTime (fun arg : SpaceHeader × Word => separatePair (writeSpaceHeader arg.1, arg.2))
    optionalPair readVectorBlocksWord

def ReadCountedVectorsTime : Prop :=
  polyTime (fun arg : SpaceHeader × Word => separatePair (writeSpaceHeader arg.1, arg.2))
    optionalPair readCountedVectorsWord

def ReadResidueExact : Prop :=
  ∀ {p x : Nat} {input rest : Word},
    readResidue p input = some (x, rest) ↔ x < p ∧ input = unary x ++ rest

def ReadVectorBlocksSplits : Prop :=
  ∀ {header : SpaceHeader} {blocks : List (List Nat)} {input rest : Word},
    readVectorBlocks header input = some (blocks, rest) →
    input = writeVectorBlocks blocks ++ rest

def ReadCountedVectorsSplits : Prop :=
  ∀ {header : SpaceHeader} {vs : List (List (List Nat))} {input rest : Word},
    readCountedVectors header input = some (vs, rest) →
    input = (unary vs.length ++ vs.flatMap writeVectorBlocks) ++ rest

end Vectors

section VectorBindingTypes

open TimeModelSpec (Word)

abbrev ReadResidueType := Nat → Word → Option (Nat × Word)
abbrev ReadResiduesType := Nat → Nat → Word → Option (List Nat × Word)
abbrev ReadVectorBlocksType := SpaceHeader → Word → Option (List (List Nat) × Word)
abbrev WriteVectorBlocksType := List (List Nat) → Word
abbrev ReadCountedVectorsType := SpaceHeader → Word → Option (List (List (List Nat)) × Word)
abbrev ReadResidueWordType := Nat × Word → Option (Word × Word)
abbrev ReadResiduesWordType := (Nat × Nat) × Word → Option (Word × Word)
abbrev ReadVectorBlocksWordType := SpaceHeader × Word → Option (Word × Word)
abbrev ReadCountedVectorsWordType := SpaceHeader × Word → Option (Word × Word)

end VectorBindingTypes

section DenseArray

open TimeModelSpec (Word unary readList polyTime optionalPair separatePair)

/-- Each entry supplies a prime key, the output height, and the aligned input width. -/
abbrev DenseProfile := List (Nat × Nat × Nat)

def alignDenseProfile (parameter ambient : SpaceHeader) : DenseProfile :=
  ambient.map fun (p, height) =>
    (p, height, ((parameter.find? (fun pn => pn.1 == p)).map Prod.snd).getD 0)

/-- Rows are in output-coordinate order. In each row the offset precedes the coefficients. -/
def readDenseBlocksAligned :
    DenseProfile → Word → Option (List (List (List Nat)) × Word)
  | [], input => some ([], input)
  | (p, height, width) :: profile, input => do
    let (block, rest) ← readList (readList (readResidue p) (width + 1)) height input
    let (blocks, rest) ← readDenseBlocksAligned profile rest
    pure (block :: blocks, rest)

def readDenseBlocks (parameter ambient : SpaceHeader) (input : Word) :
    Option (List (List (List Nat)) × Word) :=
  readDenseBlocksAligned (alignDenseProfile parameter ambient) input

def writeDenseBlocks (blocks : List (List (List Nat))) : Word :=
  blocks.flatMap (fun block => block.flatMap (fun row => row.flatMap unary))

def writeDenseProfile (profile : DenseProfile) : Word :=
  unary profile.length ++ profile.flatMap fun (p, height, width) =>
    unary p ++ unary height ++ unary width

def denseInput (request : DenseProfile × Word) : Word :=
  separatePair (writeDenseProfile request.1, request.2)

def readDenseBlocksWord (request : DenseProfile × Word) : Option (Word × Word) :=
  (readDenseBlocksAligned request.1 request.2).map fun (blocks, rest) =>
    (writeDenseBlocks blocks, rest)

def AlignDenseProfileType := SpaceHeader → SpaceHeader → DenseProfile
def ReadDenseBlocksAlignedType := DenseProfile → Word → Option (List (List (List Nat)) × Word)
def ReadDenseBlocksType := SpaceHeader → SpaceHeader → Word → Option (List (List (List Nat)) × Word)
def WriteDenseBlocksType := List (List (List Nat)) → Word
def WriteDenseProfileType := DenseProfile → Word
def DenseInputType := DenseProfile × Word → Word
def ReadDenseBlocksWordType := DenseProfile × Word → Option (Word × Word)

def ReadDenseBlocksWordTime : Prop :=
  polyTime denseInput optionalPair readDenseBlocksWord

def ReadDenseBlocksWordSplits : Prop :=
  ∀ (profile : DenseProfile) (input record tail : Word),
    readDenseBlocksWord (profile, input) = some (record, tail) → input = record ++ tail

end DenseArray

section EquationWords

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)

def readEquationWord (ambient : SpaceHeader) : Word → Option (Word × Word)
  | false :: b :: rest => some ([false, b], rest)
  | true :: input => do
    let (p, rest) ← readUnary input
    let some (_, n) := ambient.find? (fun pn => pn.1 == p) | none
    let (b, rest) ← readResidue p rest
    let (c, rest) ← readList (readResidue p) n rest
    if c.any (· != 0) then
      pure (true :: (unary p ++ unary b ++ c.flatMap unary), rest)
    else none
  | _ => none

def EquationWordType := SpaceHeader → Word → Option (Word × Word)

def EquationWordTimeType : Prop :=
  polyTime (fun q : SpaceHeader × Word => separatePair (writeSpaceHeader q.1, q.2))
    optionalPair (fun q => readEquationWord q.1 q.2)

def EquationWordSplitsType : Prop :=
  ∀ {ambient : SpaceHeader} {input row rest : Word},
    readEquationWord ambient input = some (row, rest) → input = row ++ rest

def readEquationList (ambient : SpaceHeader) (input : Word) : Option (List Word × Word) := do
  let (n, tail) ← readUnary input
  readList (readEquationWord ambient) n tail

def EquationListType := SpaceHeader → Word → Option (List Word × Word)

/-- Equations are self-delimiting relative to their common ambient profile. -/
def encodeEquationList (rows : List Word) : Word := unary rows.length ++ rows.flatten

def EquationListTimeType : Prop :=
  polyTime (fun q : SpaceHeader × Word => separatePair (writeSpaceHeader q.1, q.2))
    (fun o => optionalPair (o.map fun (rows, tail) => (encodeEquationList rows, tail)))
    (fun q => readEquationList q.1 q.2)

/-- Each successful reply frame must contain exactly one equation. -/
def readLearnedReplies (ambient : SpaceHeader) (input : Word) : Option Word := do
  let records ← FrameWordScansSpec.readWhole input
  let rows ← records.mapM fun record => do
    let true :: bits := record | none
    let (row, []) ← readEquationWord ambient bits | none
    pure row
  pure (encodeEquationList rows)

def LearnedRepliesType := SpaceHeader → Word → Option Word

def LearnedRepliesTimeType : Prop :=
  polyTime (fun q : SpaceHeader × Word => separatePair (writeSpaceHeader q.1, q.2))
    FrameWordScansSpec.reply (fun q => readLearnedReplies q.1 q.2)

end EquationWords

end TopicsUA.CSP.Runtime.AffineArrayScansSpec
