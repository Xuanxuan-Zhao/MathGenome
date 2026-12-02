import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

/-! Encoded affine charts and the local adapters at the field dispatcher boundary. -/

namespace TopicsUA.CSP.Runtime.AffineChartWordsSpec

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open TimeModelSpec (unary readUnary readList pairWords unpairWords polyTime)

universe u v
set_option linter.checkUnivs false

/-- Dimensions are looked up by prime value. An absent block contributes no input coordinates. -/
def blockDimension (P : PrimeSpace) (p : Nat) : Nat :=
  if h : p ∈ P.primes then P.dimension ⟨p, h⟩ else 0

def alignPoint (P Q : PrimeSpace) (x : P.Point) :
    Vector Q (fun p => blockDimension P p.val) :=
  fun p => if h : p.val ∈ P.primes then
    fun j => x ⟨p.val, h⟩ (Fin.cast (dite_eq_left h) j)
  else fun j => Fin.elim0 (Fin.cast (dite_eq_right h) j)

/-- Store the image of zero and its differences from the images of the unit coordinates. -/
def tabulate (P Q : PrimeSpace) (b : Dimensions Q)
    (f : P.Point → Vector Q b) : Dense Q (fun p => blockDimension P p.val) b :=
  fun p => ⟨f 0 p, fun i =>
    if h : p.val ∈ P.primes then
      fun j => f (unit P ⟨⟨p.val, h⟩, Fin.cast (dite_eq_left h) j⟩) p i - f 0 p i
    else fun j => Fin.elim0 (Fin.cast (dite_eq_right h) j)⟩

def familyMatrix {m : Nat} {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space) :
    Dense P.space.toPrimeSpace
      (fun p => blockDimension F.space.toPrimeSpace p.val) P.space.dimension :=
  tabulate F.space.toPrimeSpace P.space.toPrimeSpace P.space.dimension
    (fun x => P.coordinateIso (F.parametrization x))

/-- Owner ordinals and quotient values are serialized as the prefix of a mask request. -/
def encodeQuotients (P : PrimeSpace) {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) : Word :=
  encodeSpace P ++ unary n ++
    (MembershipQuerySpec.coordinates P).flatMap (fun c => unary (owner c).val) ++
    (List.finRange n).flatMap (fun v => encodeList (fun x => encodeVector x) (values v))

section Frame

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def variableOrder (S : Frame.{u,0} w) : Fin (Fintype.card S.Variable) ≃ S.Variable :=
  (Fintype.orderIsoFinOfCardEq S.Variable rfl).toEquiv

def quotientOwners (S : Frame.{u,0} w)
    {Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)}
    (P : ProductPresentation fun x => (Q x).space) :
    P.space.Coordinate → Fin (Fintype.card S.Variable) :=
  fun c => (variableOrder S).symm (P.coordinates c).1

def quotientValues (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    Fin (Fintype.card S.Variable) → List P.space.Point :=
  fun i => (S.values (variableOrder S i)).map fun a =>
    P.coordinateIso (Function.update (0 : ∀ y, (Q y).space.Point) (variableOrder S i)
      (quotientMap (Q (variableOrder S i)) a))

def quotientWord (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) : Word :=
  encodeQuotients P.space.toPrimeSpace (quotientOwners (Q := Q) S P) (quotientValues S Q P)

end Frame

/-- The parameter header is stored separately, since it can have prime blocks
that disappear from a retained product. -/
def chartWord (P R : PrimeSpace) (M : Dense P (fun p => blockDimension R p.val) P.dimension) : Word :=
  pairWords (encodeSpace R) (encodeDense M)

def familyChartWord {m : Nat} {V : Type v} {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space) : Word :=
  chartWord P.space.toPrimeSpace F.space.toPrimeSpace (familyMatrix F P)

/-- A raw prime header carries the prime key and the number of coordinates in its block. -/
abbrev SpaceHeader := List (Nat × Nat)

def writeSpaceHeader (header : SpaceHeader) : Word :=
  encodeList (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) header

def readSpaceHeader (m : Nat) (input : Word) : Option (SpaceHeader × Word) := do
  let (header, rest) ← FrameEncodingSpec.readCounted (fun input => do
    let (p, rest) ← readUnary input
    let (n, rest) ← readUnary rest
    pure ((p, n), rest)) input
  if (header.map Prod.fst).Pairwise (· < ·) ∧
      ∀ pn ∈ header, pn.1.Prime ∧ (pn.2 ≠ 0 → pn.1 ∣ m - 1) then
    pure (header, rest)
  else none

def blockWidth (header : SpaceHeader) (p : Nat) : Nat :=
  ((header.find? (fun pn => pn.1 == p)).map Prod.snd).getD 0

def readResidue (p : Nat) (input : Word) : Option (Nat × Word) := do
  let (x, rest) ← readUnary input
  if x < p then pure (x, rest) else none

def readVectorBlocks : SpaceHeader → Word → Option (List (List Nat) × Word)
  | [], input => some ([], input)
  | (p, n) :: header, input => do
    let (block, rest) ← readList (readResidue p) n input
    let (blocks, rest) ← readVectorBlocks header rest
    pure (block :: blocks, rest)

def writeVectorBlocks (blocks : List (List Nat)) : Word :=
  blocks.flatMap (fun block => block.flatMap unary)

def readDenseBlocks (parameter : SpaceHeader) :
    SpaceHeader → Word → Option (List (List (List Nat)) × Word)
  | [], input => some ([], input)
  | (p, n) :: ambient, input => do
    let (block, rest) ← readList (readList (readResidue p) (blockWidth parameter p + 1)) n input
    let (blocks, rest) ← readDenseBlocks parameter ambient rest
    pure (block :: blocks, rest)

def writeDenseBlocks (blocks : List (List (List Nat))) : Word :=
  blocks.flatMap writeVectorBlocks

def readChartWord (m : Nat) (ambient : SpaceHeader) (input : Word) :
    Option (SpaceHeader × List (List (List Nat))) := do
  let (header, dense) ← unpairWords input
  let (parameter, []) ← readSpaceHeader m header | none
  let (blocks, []) ← readDenseBlocks parameter ambient dense | none
  pure (parameter, blocks)

structure QuotientRecord where
  space : SpaceHeader
  owners : List Nat
  values : List (List (List (List Nat)))

def QuotientRecord.encode (Q : QuotientRecord) : Word :=
  writeSpaceHeader Q.space ++ unary Q.values.length ++ Q.owners.flatMap unary ++
    Q.values.flatMap (encodeList writeVectorBlocks)

def readQuotientWord (m : Nat) (input : Word) : Option QuotientRecord := do
  let (space, rest) ← readSpaceHeader m input
  let (n, rest) ← readUnary rest
  let (owners, rest) ← readList (readResidue n) (space.map Prod.snd).sum rest
  let (values, []) ← readList (FrameEncodingSpec.readCounted (readVectorBlocks space)) n rest
    | none
  pure ⟨space, owners, values⟩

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

section Setup

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec
open WalksSpec (domainAlgebras)
open TimeModelSpec (unary readUnary readList pairWords unpairWords splitPrefix)
open FrameEncodingSpec (parseFrame)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Use occurrence order, and sort the distinct local quotient rows by the
wire representation of their scalar vector. -/
noncomputable def initialScopeRequest (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) : Request :=
  let rows : List (ScopeRows P.space.toPrimeSpace) :=
    S.tables.map fun (T : ExplicitTable S.D) =>
      @ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
        ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
          (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
  .scopeRows P.space.toPrimeSpace rows

/-- The two products of setup are the grouped quotient data and the exact
first field request. No equation construction happens in this adapter. -/
noncomputable def initialSetup (data : FixedData w) (S : Frame.{u,0} w) : Option Word :=
  if ∀ x, (S.domains x).Nonempty then
    match getQuotients data S with
    | none => none
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      some (pairWords (quotientWord S Q P) (initialScopeRequest S Q P).encode)
  else none

noncomputable def prepareInitial (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  FrameWordScansSpec.reply (match parseFrame number w data.arityBound input with
    | none => none
    | some S => initialSetup data S)

/-- Repackage the actual scopeRows reply. The row parser checks the entire
counted list before the bytes are passed to the elimination dispatcher. -/
def eliminateInitial (m : Nat) (input : Word) : Word := FrameWordScansSpec.reply do
  let (q, true :: rows) ← unpairWords input | none
  let record ← readQuotientWord m q
  let (len, tail) ← readUnary rows
  let (_, []) ← readList (readEquationWord record.space) len tail | none
  pure (unary 4 ++ writeSpaceHeader record.space ++ rows)

/-- A chart reply lists the free-coordinate mask before its dense matrix.
The mask changes the dimensions without deleting any prime blocks. -/
def eliminationChartHeader : List (Nat × Nat) → Word → Option (List (Nat × Nat) × Word)
  | [], input => some ([], input)
  | (p, dim) :: blocks, input => do
    let (bits, rest) ← splitPrefix dim input
    let (dims, tail) ← eliminationChartHeader blocks rest
    pure ((p, (bits.filter id).length) :: dims, tail)

def readEliminationChart (header : List (Nat × Nat)) (payload : Word) :
    Option (List (Nat × Nat) × Word) := do
  let (params, dense) ← eliminationChartHeader header payload
  let (_, []) ← readDenseBlocks params header dense | none
  pure (params, dense)

/-- Elimination distinguishes malformed records, inconsistency, and a chart.
The dense matrix in the last case is the matrix actually returned. -/
def materializeInitialChart (m : Nat) (input : Word) : Word := FrameWordScansSpec.reply do
  let (q, true :: outcome) ← unpairWords input | none
  let record ← readQuotientWord m q
  match outcome with
  | [false] => pure [false]
  | true :: payload =>
    let (params, dense) ← readEliminationChart record.space payload
    pure (true :: pairWords (writeSpaceHeader params) dense)
  | _ => none

def InitialScopeResult : Prop :=
  ∀ (S : Frame.{u,0} w) (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space),
    (initialScopeRequest S Q P).result =
      true :: encodeList encodeEquation (initialRows Q P S.tables)

def InitialScopeValid : Prop :=
  ∀ (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space),
    arityBounded data.arityBound S →
      (initialScopeRequest S Q P).valid m (data.arityBound * Fintype.card A)

def PrepareInitialExact : Prop :=
  ∀ (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) input
    (S : Frame.{u,0} w),
    parseFrame number w data.arityBound input = some S →
      prepareInitial data number input =
        if ∀ x, (S.domains x).Nonempty then
          match getQuotients data S with
          | none => []
          | some Q =>
            let P := groupQuotients (fun x => (Q x).space) data.validArity
            true :: pairWords (quotientWord S Q P) (initialScopeRequest S Q P).encode
        else []

def PrepareInitialFrameExact : Prop :=
  ∀ (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w),
    arityBounded data.arityBound S →
    prepareInitial data number (FrameEncodingSpec.frameWord number S) =
      FrameWordScansSpec.reply (initialSetup data S)

def ActualInitialEliminate : Prop :=
  ∀ (S : Frame.{u,0} w) (_ : ∀ x, (S.domains x).Nonempty)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space)
    (_ : ∀ p ∈ P.space.primes, p ∣ m - 1),
    eliminateInitial m (pairWords (quotientWord S Q P) (initialScopeRequest S Q P).result) =
      true :: (Request.eliminate P.space.toPrimeSpace (initialRows Q P S.tables)).encode

def MaterializeInitialChartExact : Prop :=
  ∀ (S : Frame.{u,0} w) (_ : ∀ x, (S.domains x).Nonempty)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space)
    (_ : ∀ p ∈ P.space.primes, p ∣ m - 1),
    let ambient := P.space.toPrimeSpace
    let rows := initialRows Q P S.tables
    materializeInitialChart m (pairWords (quotientWord S Q P) (Request.eliminate ambient rows).result) =
      match eliminate ambient rows with
      | none => [true, false]
      | some C =>
        let F := chartFamily Q P C
        true :: true :: chartWord ambient F.space.toPrimeSpace (familyMatrix F P)

def PrepareInitialTime : Prop :=
  ∀ (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    TimeModelSpec.polyTime id id (prepareInitial data number)

def EliminateInitialTime : Prop :=
  ∀ m, TimeModelSpec.polyTime id id (eliminateInitial m)

def MaterializeInitialChartTime : Prop :=
  ∀ m, TimeModelSpec.polyTime id id (materializeInitialChart m)

end Setup
section LiftingWords

open TimeModelSpec (pairWords unpairWords readUnary readList splitPrefix)

private def vectorBlockAt
    (header : List (Nat × Nat)) (values : List (List Nat)) (p : Nat) : List Nat :=
  (((header.zip values).find? fun b => b.1.1 == p).map Prod.snd).getD []

private def readProperVector (header : List (Nat × Nat)) (value : Word) :
    Option (List (List Nat)) := do
  let (blocks, []) ← readVectorBlocks header value | none
  pure blocks

private def readVectorResult (header : List (Nat × Nat)) (value : Word) : Option Word := do
  let true :: payload := value | none
  let _ ← readProperVector header payload
  pure payload

private def maskLength (header : List (Nat × Nat)) : Nat :=
  (header.map Prod.snd).sum

private def selectedHeader : List (Nat × Nat) → Word → List (Nat × Nat)
  | [], _ => []
  | (p, n) :: header, bits =>
    (p, ((bits.take n).filter id).length) :: selectedHeader header (bits.drop n)

/-- Use the parameter header to align the argument with the output prime blocks.
An output prime absent from the parameter space has zero input width. -/
def prepareEvaluation (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, rest) ← unpairWords input
    let (chart, argument) ← unpairWords rest
    let q ← readQuotientWord m quotient
    let (parameter, _) ← readChartWord m q.space chart
    let (_, dense) ← unpairWords chart
    let x ← readProperVector parameter argument
    let aligned := q.space.map fun b : Nat × Nat => vectorBlockAt parameter x b.1
    pure <| unary 2 ++ writeSpaceHeader q.space ++
      q.space.flatMap (fun b : Nat × Nat => unary (blockWidth parameter b.1)) ++
      dense ++ writeVectorBlocks aligned).getD []

/-- The input ends in the actual successful result of a dense evaluation. -/
def prepareSelection (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, rest) ← unpairWords input
    let (selected, result) ← unpairWords rest
    let q ← readQuotientWord m quotient
    if selected.length ≠ maskLength q.space then none else
    let y ← readVectorResult q.space result
    pure (unary 7 ++ writeSpaceHeader q.space ++ selected ++ y)).getD []

/-- The projected point is read from a selection result. A scalar ask can
supply its already projected point in the same successful result format. -/
def prepareMasks (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, rest) ← unpairWords input
    let (selected, result) ← unpairWords rest
    let q ← readQuotientWord m quotient
    if selected.length ≠ maskLength q.space then none else
    let x ← readVectorResult (selectedHeader q.space selected) result
    pure (unary 8 ++ quotient ++ selected ++ x)).getD []

private def readOwnerMasks : List Nat → Word → Option (List Word × Word)
  | [], w => some ([], w)
  | n :: ns, w => do
    let (k, tail) ← readUnary w
    if k ≠ n then none else
    let (bits, rest) ← splitPrefix n tail
    let (remaining, ending) ← readOwnerMasks ns rest
    pure (bits :: remaining, ending)

/-- Read the returned masks in frame value order. The counted list in the
reply also represents the successful case with no variable owners. -/
def readMasks (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, result) ← unpairWords input
    let q ← readQuotientWord m quotient
    let true :: payload := result | none
    let (masks, []) ← readOwnerMasks (q.values.map List.length) payload | none
    pure (true :: encodeList (encodeList (fun bit => [bit])) masks)).getD []

def encodeRetained (ordinals : List Nat) : Word :=
  encodeList unary ordinals

private def readRetained (n : Nat) (word : Word) : Option (List Nat) := do
  let (count, tail) ← readUnary word
  let (ordinals, []) ← readList readUnary count tail | none
  if ordinals.Pairwise (· < ·) ∧ ∀ a ∈ ordinals, a < n then pure ordinals else none

private def ownerBlocks : List (Nat × Nat) → List Nat → List (List Nat)
  | [], _ => []
  | (_, n) :: header, owners => owners.take n :: ownerBlocks header (owners.drop n)

private def keepPositions {α : Type} (keep : List Bool) (values : List α) : List α :=
  (keep.zip values).filterMap fun (retain, value) => if retain then some value else none

private def retainedPositions
    (header : List (Nat × Nat)) (owners ordinals : List Nat) : List (List Bool) :=
  (ownerBlocks header owners).map fun block => block.map fun o => ordinals.contains o

private def keptBlocks {α : Type} (keep : List (List Bool)) (data : List (List α)) :
    List (List α) :=
  (keep.zip data).filterMap fun (bits, xs) =>
    if bits.any id then some (keepPositions bits xs) else none

private def restrictRecord (q : QuotientRecord) (ordinals : List Nat) : QuotientRecord :=
  let keep := retainedPositions q.space q.owners ordinals
  let space := (q.space.zip keep).filterMap fun ((p, _), bits) =>
    let count := (bits.filter id).length
    if count = 0 then none else some (p, count)
  let owners := (keptBlocks keep (ownerBlocks q.space q.owners)).flatten.map ordinals.idxOf
  let values := ordinals.filterMap fun i =>
    q.values[i]?.map (fun rows => rows.map (keptBlocks keep))
  { space := space, owners := owners, values := values }

/-- Discard the indexed owners not retained and reindex the remaining owners
in increasing ordinal order. Prime blocks with no retained row disappear. -/
def restrictQuotientWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, retained) ← unpairWords input
    let q ← readQuotientWord m quotient
    let ordinals ← readRetained q.values.length retained
    pure (restrictRecord q ordinals).encode).getD []

/-- Select the same ordered rows from the stored dense matrix. The complete
parameter header is kept, including any zero-dimensional parameter block. -/
def restrictChartWord (m : Nat) (input : Word) : Word :=
  (do
    let (quotient, rest) ← unpairWords input
    let (chart, retained) ← unpairWords rest
    let q ← readQuotientWord m quotient
    let ordinals ← readRetained q.values.length retained
    let (parameter, matrix) ← readChartWord m q.space chart
    let keep := retainedPositions q.space q.owners ordinals
    pure (pairWords (writeSpaceHeader parameter) (writeDenseBlocks (keptBlocks keep matrix)))).getD []

def LiftAdapterExact
    (evaluate select masks readMask : Nat → Word → Word) : Prop :=
  ∀ (m : Nat) (P R : PrimeSpace),
    (∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1) →
    (∀ p : R.primes, R.dimension p ≠ 0 → p.val ∣ m - 1) →
    ∀ (n : Nat) (owner : P.Coordinate → Fin n) (values : Fin n → List P.Point)
      (M : Dense P (fun p => blockDimension R p.val) P.dimension)
      (b : R.Point) (s : Finset P.Coordinate) (x : (projectionSpace P s).Point),
    let q := encodeQuotients P owner values
    let C := chartWord P R M
    let e := Request.eval P _ M (alignPoint R P b)
    let y : P.Point := fun p => (M p).eval (alignPoint R P b p)
    let c := Request.select P s y
    let r := Request.masks P n owner values s x
    let selected := encodeSelected P s
    evaluate m (pairWords q (pairWords C (encodeVector b))) = e.encode ∧
      select m (pairWords q (pairWords selected e.result)) = c.encode ∧
      masks m (pairWords q (pairWords selected (true :: encodeVector x))) = r.encode ∧
      masks m (pairWords q (pairWords selected c.result)) =
        (Request.masks P n owner values s (project s y)).encode ∧
      readMask m (pairWords q r.result) =
        (true :: encodeList (encodeList (fun bit => [bit]))
          ((List.finRange n).map (fun i => FieldArithmeticSpec.masks owner values s x i)))

def LiftFamilyResult : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {A : ∀ i, Algebra (OperationIdentitiesSpec.signature m) (D i)}
    (F : ParameterFamily A) (P : ProductPresentation fun i => (F.quotients i).space)
    (b : F.space.Point) (n : Nat) (order : Fin n ≃ V) (values : ∀ i, List (D (order i))),
    let M := familyMatrix F P
    let y := P.coordinateIso (F.parametrization b)
    let owner := fun c : P.space.Coordinate => order.symm (P.coordinates c).1
    let grouped := fun i : Fin n => (values i).map fun a =>
      P.coordinateIso (Function.update (0 : ∀ j, (F.quotients j).space.Point) (order i)
        (quotientMap (F.quotients (order i)) a))
    (Request.eval P.space.toPrimeSpace _ M (alignPoint F.space.toPrimeSpace P.space.toPrimeSpace b)).result =
        (true :: encodeVector y) ∧
      (Request.masks P.space.toPrimeSpace n owner grouped Finset.univ
        (project Finset.univ y)).result =
        (true :: (List.finRange n).flatMap (fun i =>
          encodeList (fun a => [decide (a ∈ fibers F b (order i))]) (values i)))

def RestrictionExact (restrictQuotients restrictChart : Nat → Word → Word) : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : FiniteDecisionSpec.Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)),
    let P := groupQuotients (fun i => (F.quotients i).space) F.space.validArity.1
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let R := groupQuotients (fun i : s => (F.quotients i.val).space) F.space.validArity.1
    let qs := quotientWord S F.quotients P
    let retained := encodeRetained ((s.sort (· ≤ ·)).map S.vars.idxOf)
    restrictQuotients m (pairWords qs retained) =
      quotientWord (S.retained (fun i : s => i.val) ts) G.quotients R ∧
    restrictChart m (pairWords qs (pairWords (familyChartWord F P) retained)) =
      familyChartWord G R

def LiftAdapterWork (evaluate select masks readMask restrictQuotients restrictChart :
    Nat → Word → Word) : Prop :=
  ∀ m, 3 ≤ m → ∃ bound : Polynomial Nat,
    ∀ run ∈ [evaluate m, select m, masks m, readMask m, restrictQuotients m, restrictChart m],
      TimeModelSpec.polyTime id id run ∧
        ∀ input, (run input).length ≤ bound.eval input.length

end LiftingWords

section Refinement

open UniversalAlgebra
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open TimeModelSpec (unary readList pairWords unpairWords polyTime)
open FieldArithmeticSpec (Request Dense encodeSpace encodeDense encodeEquation encodeList)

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
    let (records, []) ← FrameWordScansSpec.readCounted replies | none
    let rows ← records.mapM fun record => do
      let true :: rowBits := record | none
      let (row, []) ← readEquationWord space rowBits | none
      pure row
    pure (unary 4 ++ writeSpaceHeader space ++ encodeList id rows)).getD []

/-- Install the blocks of the elimination chart in the quotient prime order.
When a quotient prime is absent from the parameter header, its block has
neither coefficients nor offset entries. -/
private def refinementBlocks (quotient parameter : List (Nat × Nat))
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

noncomputable def componentPull {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (s : Finset V)
    (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace) : Request :=
  let R := LearningSpec.componentProduct F s
  let G := LearningSpec.restrictFamily F (fun i : s => i.val)
  .pull R.space.toPrimeSpace _ (familyMatrix G R) (embedLearnedEquation e)

noncomputable def refinementCompose {m : Nat} {V : Type v}
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (C : Chart F.space.toPrimeSpace) : Request :=
  let Q := P.space.toPrimeSpace
  let R := (selectLinear F.space C.free).toPrimeSpace
  let N := tabulate R Q (fun p => blockDimension F.space.toPrimeSpace p.val)
    (fun x => alignPoint F.space.toPrimeSpace Q (C.point x))
  .compose Q _ _ (familyMatrix F P) N

/-- These are the parameter equations in the precise order used by refinement. -/
noncomputable def refinementRows {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) : LearningSpec.RoundResult F → Option (List (Equation F.space.toPrimeSpace))
  | .linked e => some [FiniteDecisionSpec.learnedRow e]
  | .nonlinked s rows =>
    let R := LearningSpec.componentProduct F s
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let f := R.coordinateIso.toHom.comp G.parametrization
    some (rows.map fun e => FiniteDecisionSpec.pullRow f (embedLearnedEquation e))
  | _ => none

def PullRequestExact : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (s : Finset V)
    (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace) (k : Nat),
    let R := LearningSpec.componentProduct F s
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let f := R.coordinateIso.toHom.comp G.parametrization
    ∀ {n : Nat} (owner : R.space.Coordinate → Fin n)
      (values : Fin n → List R.space.Point),
      let request := componentPull F s e
      pullRequestWord m (pairWords (encodeQuotients R.space.toPrimeSpace owner values)
        (pairWords (familyChartWord G R) (encodeEquation (embedLearnedEquation e)))) =
        request.encode ∧
      request.valid m k ∧
      request.result = true :: encodeEquation (FiniteDecisionSpec.pullRow f (embedLearnedEquation e))

def RefinementEliminateExact : Prop :=
  ∀ (m k : Nat) (S : PrimeSpace) (rows : List (Equation S)),
    3 ≤ m → (∀ p ∈ S.primes, p ∣ m - 1) →
    let request := Request.eliminate S rows
    refinementEliminateWord m (pairWords (encodeSpace S)
      (FrameWordScansSpec.writeCounted (rows.map fun e => true :: encodeEquation e))) =
      request.encode ∧ request.valid m k

/-- The elimination response selects the inconsistent branch or the exact
composition request; the composition response is stored as the refined chart. -/
def RefinementComposeExact : Prop :=
  ∀ {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (out : LearningSpec.RoundResult F)
    (rows : List (Equation F.space.toPrimeSpace)) (k : Nat),
    refinementRows F out = some rows →
    let P := groupQuotients (fun x => (F.quotients x).space) F.space.validArity.1
    ∀ {n : Nat} (owner : P.space.Coordinate → Fin n) (values : Fin n → List P.space.Point),
      let q := encodeQuotients P.space.toPrimeSpace owner values
      let chart := familyChartWord F P
      let elimination := (Request.eliminate F.space.toPrimeSpace rows).result
      match eliminate F.space.toPrimeSpace rows with
      | none => composeRequestWord m (pairWords q (pairWords chart elimination)) = [] ∧
          FiniteDecisionSpec.affineRefinement F out = none
      | some C =>
        let request := refinementCompose F P C
        composeRequestWord m (pairWords q (pairWords chart elimination)) = request.encode ∧
          request.valid m k ∧
          FiniteDecisionSpec.affineRefinement F out =
            some ⟨selectLinear F.space C.free, F.quotients,
              F.parametrization.comp (chartHom F.space C)⟩ ∧
          storeCompositionWord m
            (pairWords q (pairWords chart (pairWords elimination request.result))) =
            familyChartWord
              ⟨selectLinear F.space C.free, F.quotients,
                F.parametrization.comp (chartHom F.space C)⟩ P

def RefinementWordTime : Prop :=
  ∀ m : Nat, 3 ≤ m →
    polyTime id id (pullRequestWord m) ∧
    polyTime id id (refinementEliminateWord m) ∧
    polyTime id id (composeRequestWord m) ∧
    polyTime id id (storeCompositionWord m)

def RefinementWordSize : Prop :=
  ∀ m : Nat, 3 ≤ m →
    ∃ size : Polynomial Nat, ∀ input : Word,
      (pullRequestWord m input).length ≤ size.eval input.length ∧
      (refinementEliminateWord m input).length ≤ size.eval input.length ∧
      (composeRequestWord m input).length ≤ size.eval input.length ∧
      (storeCompositionWord m input).length ≤ size.eval input.length

end Refinement

def LiftExact : Prop :=
  LiftAdapterExact prepareEvaluation prepareSelection prepareMasks readMasks

def RetainExact : Prop :=
  RestrictionExact.{u} restrictQuotientWord restrictChartWord

def LiftWork : Prop :=
  LiftAdapterWork prepareEvaluation prepareSelection prepareMasks readMasks
    restrictQuotientWord restrictChartWord

def SetupWordSize {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} : Prop :=
  ∀ (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    ∃ size : Polynomial Nat, ∀ input : Word,
      (prepareInitial data number input).length ≤ size.eval input.length ∧
      (eliminateInitial m input).length ≤ size.eval input.length ∧
      (materializeInitialChart m input).length ≤ size.eval input.length

def blockDimensionType := type_of% (@blockDimension)
def alignPointType := type_of% (@alignPoint)
def tabulateType := type_of% (@tabulate)
def familyMatrixType := type_of% (@familyMatrix)
def encodeQuotientsType := type_of% (@encodeQuotients)
def quotientOwnersType := type_of% (@quotientOwners)
def quotientValuesType := type_of% (@quotientValues)
def quotientWordType := type_of% (@quotientWord)
def chartWordType := type_of% (@chartWord)
def familyChartWordType := type_of% (@familyChartWord)
def initialScopeRequestType := type_of% (@initialScopeRequest)
def prepareInitialType := type_of% (@prepareInitial)
def eliminateInitialType := type_of% (@eliminateInitial)
def materializeInitialChartType := type_of% (@materializeInitialChart)
def prepareEvaluationType := type_of% (@prepareEvaluation)
def prepareSelectionType := type_of% (@prepareSelection)
def prepareMasksType := type_of% (@prepareMasks)
def readMasksType := type_of% (@readMasks)
def encodeRetainedType := type_of% (@encodeRetained)
def restrictQuotientWordType := type_of% (@restrictQuotientWord)
def restrictChartWordType := type_of% (@restrictChartWord)
def pullRequestWordType := type_of% (@pullRequestWord)
def refinementEliminateWordType := type_of% (@refinementEliminateWord)
def composeRequestWordType := type_of% (@composeRequestWord)
def storeCompositionWordType := type_of% (@storeCompositionWord)
def componentPullType := type_of% (@componentPull)
def refinementRowsType := type_of% (@refinementRows)
def refinementComposeType := type_of% (@refinementCompose)

def familyMatrixValue : familyMatrixType := @familyMatrix
def familyChartWordValue : familyChartWordType := @familyChartWord
noncomputable def componentPullValue : componentPullType := @componentPull
noncomputable def refinementRowsValue : refinementRowsType := @refinementRows
noncomputable def refinementComposeValue : refinementComposeType := @refinementCompose

def InitialScopeResultType : Prop :=
  ∀ {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    InitialScopeResult (w := w)

def InitialScopeValidType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    InitialScopeValid (w := w)

def PrepareInitialExactType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    PrepareInitialExact (w := w)

def PrepareInitialFrameExactType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    PrepareInitialFrameExact (w := w)

def ActualInitialEliminateType : Prop :=
  ∀ {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    ActualInitialEliminate (w := w)

def MaterializeInitialChartExactType : Prop :=
  ∀ {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    MaterializeInitialChartExact (w := w)

def PrepareInitialTimeType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    PrepareInitialTime (w := w)

def SetupWordSizeType : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A},
    SetupWordSize (w := w)

end TopicsUA.CSP.Runtime.AffineChartWordsSpec
