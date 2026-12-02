import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineQuotientScans

namespace TopicsUA.CSP.Runtime.AffineRefinementTimeSpec

open TimeModelSpec (Word unary pairWords unpairWords polyTime)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader blockWidth)
open AffineQuotientScansSpec (readQuotientWord)
open AffineArrayScansSpec
  (readDenseBlocks writeDenseBlocks readEquationWord readLearnedReplies eliminationChartHeader)

def readChartWord (m : Nat) (ambient : SpaceHeader) (input : Word) :
    Option (SpaceHeader × List (List (List Nat))) := do
  let (header, dense) ← unpairWords input
  let (parameter, []) ← readSpaceHeader m header | none
  let (blocks, []) ← readDenseBlocks parameter ambient dense | none
  pure (parameter, blocks)

def readEliminationChart (header : SpaceHeader) (payload : Word) :
    Option (SpaceHeader × Word) := do
  let (params, dense) ← eliminationChartHeader header payload
  let (_, []) ← readDenseBlocks params header dense | none
  pure (params, dense)

/-- A pull uses the restricted chart, the retained quotient space, and a single
embedded component equation. -/
def pullRequestWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, saved) ← unpairWords input
    let (chart, eqWord) ← unpairWords saved
    let q ← readQuotientWord m quotient
    let (parameter, dense) ← readChartWord m q.space chart
    let (row, []) ← readEquationWord q.space eqWord | none
    pure (unary 5 ++ writeSpaceHeader q.space ++
      (q.space.flatMap fun p : Nat × Nat => unary (blockWidth parameter p.1)) ++
      writeDenseBlocks dense ++ row)).getD []

/-- Use the rows delivered by the preceding pulls, in their original order.
A linked row can be supplied in the same successful-row format. -/
def refinementEliminateWord (m : Nat) (input : Word) : Word :=
  (do
    let (header, replies) ← unpairWords input
    let (space, []) ← readSpaceHeader m header | none
    let rows ← readLearnedReplies space replies
    pure (unary 4 ++ writeSpaceHeader space ++ rows)).getD []

/-- Install the blocks of the elimination chart in the quotient prime order.
When a quotient prime is absent from the parameter header, its block has
neither coefficients nor offset entries. -/
def refinementBlocks (quotient parameter : List (Nat × Nat))
    (dense : List (List (List Nat))) : List (List (List Nat)) :=
  let blocks := parameter.zip dense
  quotient.map fun block =>
    ((blocks.find? fun r => r.1.1 == block.1).map Prod.snd).getD []

/-- Read the actual elimination mask and dense chart and pack the composition
request. Inconsistency has no composition request. -/
def composeRequestWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, saved) ← unpairWords input
    let (chart, result) ← unpairWords saved
    let q ← readQuotientWord m quotient
    let (parameter, oldDense) ← readChartWord m q.space chart
    let true :: true :: bits := result | none
    let (newParameter, denseBits) ← readEliminationChart parameter bits
    let (newDense, []) ← readDenseBlocks newParameter parameter denseBits | none
    pure (unary 3 ++ writeSpaceHeader q.space ++
      (q.space.flatMap fun p : Nat × Nat => unary (blockWidth newParameter p.1)) ++
      (q.space.flatMap fun p : Nat × Nat => unary (blockWidth parameter p.1)) ++
      writeDenseBlocks oldDense ++ writeDenseBlocks (refinementBlocks q.space parameter newDense))).getD []

/-- Store the new parameter header from elimination and the matrix from the
actual composition response. -/
def storeCompositionWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, saved) ← unpairWords input
    let (chart, replies) ← unpairWords saved
    let (elimination, composition) ← unpairWords replies
    let q ← readQuotientWord m quotient
    let (parameter, _) ← readChartWord m q.space chart
    let true :: true :: bits := elimination | none
    let (newParameter, _) ← readEliminationChart parameter bits
    let true :: newDense := composition | none
    let (_, []) ← readDenseBlocks newParameter q.space newDense | none
    pure (pairWords (writeSpaceHeader newParameter) newDense)).getD []

def PullRequestWordTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (pullRequestWord m)

def RefinementEliminateWordTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (refinementEliminateWord m)

def ComposeRequestWordTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (composeRequestWord m)

def StoreCompositionWordTime : Prop :=
  ∀ m, 3 ≤ m → polyTime id id (storeCompositionWord m)

end TopicsUA.CSP.Runtime.AffineRefinementTimeSpec
