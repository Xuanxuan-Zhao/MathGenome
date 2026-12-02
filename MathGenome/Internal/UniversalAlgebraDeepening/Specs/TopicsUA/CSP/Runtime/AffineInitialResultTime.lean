import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineQuotientScans

/-! Word operations that consume the actual replies from affine setup and elimination. -/

namespace TopicsUA.CSP.Runtime.AffineInitialResultTimeSpec

open TimeModelSpec (Word unary pairWords unpairWords polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineQuotientScansSpec (readQuotientWord)
open AffineArrayScansSpec (readEquationList eliminationChartHeader readDenseBlocks)

/-- Validate the complete quotient and the counted equation list, then use the
actual returned rows as the payload of the elimination request. -/
def eliminateInitial (m : Nat) (input : Word) : Word := FrameWordScansSpec.reply do
  let (q, true :: rows) ← unpairWords input | none
  let record ← readQuotientWord m q
  let (_, []) ← readEquationList record.space rows | none
  pure (unary 4 ++ writeSpaceHeader record.space ++ rows)

/-- Recover the parameter dimensions from the free-coordinate mask and check
that the remainder is exactly one dense matrix of the resulting shape. -/
def readEliminationChart (header : SpaceHeader) (payload : Word) :
    Option (SpaceHeader × Word) := do
  let (params, dense) ← eliminationChartHeader header payload
  let (_, []) ← readDenseBlocks params header dense | none
  pure (params, dense)

/-- Preserve the inconsistency tag. On success, store all the parameter blocks,
including zero-width blocks, together with the matrix from the reply. -/
def materializeInitialChart (m : Nat) (input : Word) : Word := FrameWordScansSpec.reply do
  let (q, true :: outcome) ← unpairWords input | none
  let record ← readQuotientWord m q
  match outcome with
  | [false] => pure [false]
  | true :: payload =>
    let (params, dense) ← readEliminationChart record.space payload
    pure (true :: pairWords (writeSpaceHeader params) dense)
  | _ => none

def EliminateInitialTime : Prop :=
  ∀ m, polyTime id id (eliminateInitial m)

def MaterializeInitialChartTime : Prop :=
  ∀ m, polyTime id id (materializeInitialChart m)

end TopicsUA.CSP.Runtime.AffineInitialResultTimeSpec
