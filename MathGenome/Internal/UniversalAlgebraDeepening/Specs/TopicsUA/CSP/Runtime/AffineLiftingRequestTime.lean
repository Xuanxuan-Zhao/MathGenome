import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineQuotientScans

namespace TopicsUA.CSP.Runtime.AffineLiftingRequestTimeSpec

open TimeModelSpec (Word unary readUnary splitPrefix unpairWords polyTime)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader blockWidth)
open AffineArrayScansSpec (parseAdapterTriple readVectorBlocks writeVectorBlocks readDenseBlocks)
open AffineQuotientScansSpec (readQuotientWord)

/-- A stored chart pairs a complete parameter header with the dense ambient rows. -/
def readChartWord (m : Nat) (ambient : SpaceHeader) (input : Word) :
    Option (SpaceHeader × List (List (List Nat))) := do
  let (header, dense) ← unpairWords input
  let (parameter, []) ← readSpaceHeader m header | none
  let (blocks, []) ← readDenseBlocks parameter ambient dense | none
  pure (parameter, blocks)

def vectorBlockAt (header : SpaceHeader) (values : List (List Nat)) (p : Nat) : List Nat :=
  (((header.zip values).find? fun b => b.1.1 == p).map Prod.snd).getD []

def readProperVector (header : SpaceHeader) (value : Word) : Option (List (List Nat)) := do
  let (blocks, []) ← readVectorBlocks header value | none
  pure blocks

def readVectorResult (header : SpaceHeader) (value : Word) : Option Word := do
  let true :: payload := value | none
  let _ ← readProperVector header payload
  pure payload

def maskLength (header : SpaceHeader) : Nat :=
  (header.map Prod.snd).sum

def selectedHeader : SpaceHeader → Word → SpaceHeader
  | [], _ => []
  | (p, n) :: header, bits =>
    (p, ((bits.take n).filter id).length) :: selectedHeader header (bits.drop n)

/-- Package the stored chart and its argument in ambient prime order. -/
def prepareEvaluation (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, chart, argument) ← parseAdapterTriple input
    let q ← readQuotientWord m quotient
    let (parameter, _) ← readChartWord m q.space chart
    let (_, dense) ← unpairWords chart
    let x ← readProperVector parameter argument
    let aligned := q.space.map fun (b : Nat × Nat) => vectorBlockAt parameter x b.1
    pure (unary 2 ++ writeSpaceHeader q.space ++
      q.space.flatMap (fun (b : Nat × Nat) => unary (blockWidth parameter b.1)) ++
      dense ++ writeVectorBlocks aligned)).getD []

/-- Package the selection with the actual successful evaluation payload. -/
def prepareSelection (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, selected, result) ← parseAdapterTriple input
    let q ← readQuotientWord m quotient
    if selected.length ≠ maskLength q.space then none else
      let y ← readVectorResult q.space result
      pure (unary 7 ++ writeSpaceHeader q.space ++ selected ++ y)).getD []

/-- Package the quotient, selection bits and checked projected point in wire order. -/
def prepareMasks (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, selected, result) ← parseAdapterTriple input
    let q ← readQuotientWord m quotient
    if selected.length ≠ maskLength q.space then none else
      let x ← readVectorResult (selectedHeader q.space selected) result
      pure (unary 8 ++ quotient ++ selected ++ x)).getD []

def readOwnerMasks : List Nat → Word → Option (List Word × Word)
  | [], w => some ([], w)
  | n :: ns, w => do
    let (k, tail) ← readUnary w
    if k ≠ n then none else
      let (bits, rest) ← splitPrefix n tail
      let (remaining, ending) ← readOwnerMasks ns rest
      pure (bits :: remaining, ending)

/-- Read the returned bits in owner and frame value order. -/
def readMasks (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, result) ← unpairWords input
    let q ← readQuotientWord m quotient
    let true :: payload := result | none
    let (masks, []) ← readOwnerMasks (q.values.map List.length) payload | none
    pure (true :: (unary masks.length ++ masks.flatMap fun (bits : Word) => unary bits.length ++ bits))).getD []

def PrepareEvaluationTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (prepareEvaluation m)

def PrepareSelectionTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (prepareSelection m)

def PrepareMasksTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (prepareMasks m)

def ReadMasksTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (readMasks m)

end TopicsUA.CSP.Runtime.AffineLiftingRequestTimeSpec
