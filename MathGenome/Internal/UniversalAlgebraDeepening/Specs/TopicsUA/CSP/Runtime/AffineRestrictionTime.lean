import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineQuotientScans

/-! The retained-variable restriction adapters on the affine wire format. -/

namespace TopicsUA.CSP.Runtime.AffineRestrictionTimeSpec

open TimeModelSpec (Word unary readUnary readList unpairWords pairWords polyTime)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader)
open AffineArrayScansSpec (readDenseBlocks writeDenseBlocks)
open AffineQuotientScansSpec (QuotientRecord readQuotientWord)

/-- Retained variables are encoded in increasing order of their old ordinals. -/
def encodeRetained (ordinals : List Nat) : Word :=
  ScopedFieldWordsSpec.encodeList unary ordinals

def readRetained (n : Nat) (word : Word) : Option (List Nat) := do
  let (count, tail) ← readUnary word
  let (ordinals, []) ← readList readUnary count tail | none
  if ordinals.Pairwise (· < ·) ∧ ∀ a ∈ ordinals, a < n then pure ordinals else none

def ownerBlocks : SpaceHeader → List Nat → List (List Nat)
  | [], _ => []
  | (_, n) :: header, owners => owners.take n :: ownerBlocks header (owners.drop n)

def keepPositions {α : Type} (keep : List Bool) (values : List α) : List α :=
  (keep.zip values).filterMap fun (retain, value) => if retain then some value else none

/-- Both adapters use the same mask in the original prime and scalar order. -/
def retainedPositions (header : SpaceHeader) (owners ordinals : List Nat) : List (List Bool) :=
  (ownerBlocks header owners).map fun block => block.map fun o => ordinals.contains o

def keptBlocks {α : Type} (keep : List (List Bool)) (data : List (List α)) : List (List α) :=
  (keep.zip data).filterMap fun (bits, xs) =>
    if bits.any id then some (keepPositions bits xs) else none

def restrictRecord (q : QuotientRecord) (ordinals : List Nat) : QuotientRecord :=
  let keep := retainedPositions q.space q.owners ordinals
  let space := (q.space.zip keep).filterMap fun ((p, _), bits) =>
    let count := (bits.filter id).length
    if count = 0 then none else some (p, count)
  let owners := (keptBlocks keep (ownerBlocks q.space q.owners)).flatten.map ordinals.idxOf
  let values := ordinals.filterMap fun i =>
    q.values[i]?.map (fun rows => rows.map (keptBlocks keep))
  { space := space, owners := owners, values := values }

def readChartWord (m : Nat) (ambient : SpaceHeader) (input : Word) :
    Option (SpaceHeader × List (List (List Nat))) := do
  let (header, dense) ← unpairWords input
  let (parameter, []) ← readSpaceHeader m header | none
  let (blocks, []) ← readDenseBlocks parameter ambient dense | none
  pure (parameter, blocks)

/-- Restrict to the selected owners and omit ambient blocks with no selected coordinates. -/
def restrictQuotientWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, retained) ← unpairWords input
    let q ← readQuotientWord m quotient
    let ordinals ← readRetained q.values.length retained
    pure (restrictRecord q ordinals).encode).getD []

/-- Select the retained dense rows while preserving the complete parameter header. -/
def restrictChartWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, rest) ← unpairWords input
    let (chart, retained) ← unpairWords rest
    let q ← readQuotientWord m quotient
    let ordinals ← readRetained q.values.length retained
    let (parameter, matrix) ← readChartWord m q.space chart
    let keep := retainedPositions q.space q.owners ordinals
    pure (pairWords (writeSpaceHeader parameter) (writeDenseBlocks (keptBlocks keep matrix)))).getD []

def RestrictQuotientWordTime : Prop :=
  ∀ m : Nat, 3 ≤ m → polyTime id id (restrictQuotientWord m)

def RestrictChartWordTime : Prop :=
  ∀ m : Nat, 3 ≤ m → polyTime id id (restrictChartWord m)

end TopicsUA.CSP.Runtime.AffineRestrictionTimeSpec
