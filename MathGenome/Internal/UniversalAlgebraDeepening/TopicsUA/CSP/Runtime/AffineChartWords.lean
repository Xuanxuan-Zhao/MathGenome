import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineInitialPreparationTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineInitialResultTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineLiftingRequestTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRefinementTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRestrictionTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionProcedure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineChartWords

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open AffineChartWordsSpec (SpaceHeader QuotientRecord writeSpaceHeader readSpaceHeader blockWidth
  readResidue readVectorBlocks writeVectorBlocks readDenseBlocks writeDenseBlocks readChartWord
  readQuotientWord readEquationWord)
open TimeModelSpec (unary readUnary readList pairWords unpairWords polyTime)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open scoped BigOperators

universe u v

set_option maxHeartbeats 800000
set_option linter.checkUnivs false

abbrev blockDimension := @AffineChartWordsSpec.blockDimension
abbrev alignPoint := @AffineChartWordsSpec.alignPoint
abbrev tabulate := @AffineChartWordsSpec.tabulate
abbrev familyMatrix := @AffineChartWordsSpec.familyMatrix
abbrev encodeQuotients := @AffineChartWordsSpec.encodeQuotients
abbrev quotientOwners := @AffineChartWordsSpec.quotientOwners
abbrev quotientValues := @AffineChartWordsSpec.quotientValues
abbrev quotientWord := @AffineChartWordsSpec.quotientWord
abbrev chartWord := @AffineChartWordsSpec.chartWord
abbrev familyChartWord := @AffineChartWordsSpec.familyChartWord
noncomputable abbrev initialScopeRequest := @AffineChartWordsSpec.initialScopeRequest
noncomputable abbrev prepareInitial := @AffineChartWordsSpec.prepareInitial
abbrev eliminateInitial := @AffineChartWordsSpec.eliminateInitial
abbrev materializeInitialChart := @AffineChartWordsSpec.materializeInitialChart
abbrev prepareEvaluation := @AffineChartWordsSpec.prepareEvaluation
abbrev prepareSelection := @AffineChartWordsSpec.prepareSelection
abbrev prepareMasks := @AffineChartWordsSpec.prepareMasks
abbrev readMasks := @AffineChartWordsSpec.readMasks
abbrev encodeRetained := @AffineChartWordsSpec.encodeRetained
abbrev restrictQuotientWord := @AffineChartWordsSpec.restrictQuotientWord
abbrev restrictChartWord := @AffineChartWordsSpec.restrictChartWord
abbrev pullRequestWord := @AffineChartWordsSpec.pullRequestWord
abbrev refinementEliminateWord := @AffineChartWordsSpec.refinementEliminateWord
abbrev composeRequestWord := @AffineChartWordsSpec.composeRequestWord
abbrev storeCompositionWord := @AffineChartWordsSpec.storeCompositionWord
noncomputable abbrev componentPull := @AffineChartWordsSpec.componentPull
noncomputable abbrev refinementRows := @AffineChartWordsSpec.refinementRows
noncomputable abbrev refinementCompose := @AffineChartWordsSpec.refinementCompose

def shapeOf (P : PrimeSpace) (a : Dimensions P) : SpaceHeader :=
  (Finset.univ : Finset P.primes).sort.map (fun p => (p.val, a p))

abbrev spaceHeaderOf (P : PrimeSpace) : SpaceHeader := shapeOf P P.dimension

def vectorBlocksOf (P : PrimeSpace) {a : Dimensions P} (x : Vector P a) : List (List Nat) :=
  (Finset.univ : Finset P.primes).sort.map fun p => (List.finRange (a p)).map fun i => (x p i).val

def denseBlocksOf (P : PrimeSpace) {a : Dimensions P} (M : Dense P a P.dimension) :
    List (List (List Nat)) :=
  (Finset.univ : Finset P.primes).sort.map fun p => (List.finRange (P.dimension p)).map fun i =>
    ((M p).offset i).val :: (List.finRange (a p)).map fun j => ((M p).coeff i j).val

def quotientRecordOf (P : PrimeSpace) {n : Nat} (owner : P.Coordinate → Fin n)
    (values : Fin n → List P.Point) : QuotientRecord :=
  ⟨spaceHeaderOf P, (MembershipQuerySpec.coordinates P).map (fun c => (owner c).val),
    (List.finRange n).map (fun i => (values i).map (vectorBlocksOf P))⟩

theorem encodeSpace_eq (P : PrimeSpace) : encodeSpace P = writeSpaceHeader (spaceHeaderOf P) := by
  simp only [encodeSpace, writeSpaceHeader, shapeOf, encodeList, List.length_map, List.flatMap_map]

theorem encodeDense_eq (P : PrimeSpace) {a : Dimensions P} (M : Dense P a P.dimension) :
    encodeDense M = writeDenseBlocks (denseBlocksOf P M) := by
  simp [encodeDense, writeDenseBlocks, writeVectorBlocks, denseBlocksOf, List.flatMap_map]

theorem encodeVector_eq (P : PrimeSpace) {a : Dimensions P} (x : Vector P a) :
    encodeVector x = writeVectorBlocks (vectorBlocksOf P x) := by
  simp [encodeVector, writeVectorBlocks, vectorBlocksOf, List.flatMap_map]

private theorem find_spaceHeaderOf (P : PrimeSpace) (p : P.primes) :
    (spaceHeaderOf P).find? (fun pn => pn.1 == p.val) = some (p.val, P.dimension p) := by
  let test := fun pn : Nat × Nat => pn.1 == p.val
  have hm : (p.val, P.dimension p) ∈ spaceHeaderOf P := List.mem_map.mpr ⟨p, by simp, rfl⟩
  have hs : ((spaceHeaderOf P).find? test).isSome :=
    List.find?_isSome.mpr ⟨_, hm, by simp [test]⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hs
  have hv := beq_iff_eq.mp (List.find?_some (p := test) hr)
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
  have hq : q = p := Subtype.ext hv
  subst q
  exact hr

theorem blockWidth_spaceHeaderOf (P : PrimeSpace) (p : Nat) :
    blockWidth (spaceHeaderOf P) p = blockDimension P p := by
  by_cases hp : p ∈ P.primes
  · simp [blockWidth, find_spaceHeaderOf P ⟨p, hp⟩, AffineChartWordsSpec.blockDimension, hp]
  · have hnone : (spaceHeaderOf P).find? (fun pn => pn.1 == p) = none := by
      apply List.find?_eq_none.mpr
      intro r hr
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
      simpa using (fun h : q.val = p => hp (h ▸ q.property))
    simp [blockWidth, hnone, AffineChartWordsSpec.blockDimension, hp]

private theorem readList_written {X Y : Type} (read : Word → Option (Y × Word))
    (xs : List X) (write : X → Word) (val : X → Y) (tail : Word)
    (h : ∀ x ∈ xs, ∀ rest, read (write x ++ rest) = some (val x, rest)) :
    readList read xs.length (xs.flatMap write ++ tail) = some (xs.map val, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.map_cons, readList,
      h x (by simp), bind, Option.bind_some, ih (fun y hy => h y (by simp [hy]))]
    rfl

theorem readSpaceHeader_encode (m : Nat) (P : PrimeSpace) (h : ∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1)
    (tail : Word) :
    readSpaceHeader m (encodeSpace P ++ tail) = some (spaceHeaderOf P, tail) := by
  rw [encodeSpace_eq]
  have sorted := (Finset.univ : Finset P.primes).sortedLT_sort.pairwise
  have pairs : ((spaceHeaderOf P).map Prod.fst).Pairwise (· < ·) := by
    rw [spaceHeaderOf, shapeOf, List.map_map, List.pairwise_map]
    exact sorted
  have valid : ∀ pn ∈ spaceHeaderOf P, pn.1.Prime ∧ (pn.2 ≠ 0 → pn.1 ∣ m - 1) := by
    intro pn hpn
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hpn
    exact ⟨P.isPrime p.val p.property, h p⟩
  unfold readSpaceHeader FrameEncodingSpec.readCounted writeSpaceHeader encodeList
  simp only [List.append_assoc, bind, readUnary_encode, Option.bind_some]
  rw [readList_written _ _ _ id _]
  · have validPairs : ∀ a b : Nat, (a, b) ∈ spaceHeaderOf P →
        a.Prime ∧ (b ≠ 0 → a ∣ m - 1) := fun a b h => valid (a, b) h
    simpa [pairs] using validPairs
  · rintro ⟨p, n⟩ _ rest
    simp only [List.append_assoc, readUnary_encode, Option.bind_some, id_eq]
    rfl

private theorem readResidue_encode {p x : Nat} (h : x < p) (tail : Word) :
    readResidue p (unary x ++ tail) = some (x, tail) := by
  simp [readResidue, bind, readUnary_encode, h]

private theorem readZModBlock {p n : Nat} [NeZero p] (x : Fin n → ZMod p) (tail : Word) :
    readList (readResidue p) n (((List.finRange n).flatMap fun i => unary (x i).val) ++ tail) =
      some ((List.finRange n).map (fun i => (x i).val), tail) := by
  have h := readList_written (readResidue p) (List.finRange n) (fun i => unary (x i).val)
    (fun i => (x i).val) tail (fun i _ => readResidue_encode (ZMod.val_lt (x i)))
  simpa using h

theorem readVectorBlocks_encode (P : PrimeSpace) (a : Dimensions P) (x : Vector P a) (tail : Word) :
    readVectorBlocks (shapeOf P a) (encodeVector x ++ tail) = some (vectorBlocksOf P x, tail) := by
  unfold shapeOf encodeVector vectorBlocksOf
  induction (Finset.univ : Finset P.primes).sort with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, readVectorBlocks, bind,
      readZModBlock, Option.bind_some, ih]
    rfl

theorem readDenseBlocks_encode (P R : PrimeSpace)
    (M : Dense P (fun p => blockDimension R p.val) P.dimension) (tail : Word) :
    readDenseBlocks (spaceHeaderOf R) (spaceHeaderOf P) (encodeDense M ++ tail) =
      some (denseBlocksOf P M, tail) := by
  simp only [spaceHeaderOf, shapeOf, encodeDense, denseBlocksOf]
  induction (Finset.univ : Finset P.primes).sort with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.append_assoc]
    unfold readDenseBlocks
    rw [show blockWidth ((Finset.univ : Finset R.primes).sort (· ≤ ·) |>.map
      (fun q => (q.val, R.dimension q))) p.val = blockDimension R p.val from
      blockWidth_spaceHeaderOf R p.val]
    have h := readList_written
      (readList (readResidue p.val) (blockDimension R p.val + 1))
      (List.finRange (P.dimension p))
      (fun i => unary ((M p).offset i).val ++
        (List.finRange (blockDimension R p.val)).flatMap (fun j => unary ((M p).coeff i j).val))
      (fun i => ((M p).offset i).val ::
        (List.finRange (blockDimension R p.val)).map (fun j => ((M p).coeff i j).val))
      ((ps.flatMap fun q => (List.finRange (P.dimension q)).flatMap fun i =>
        unary ((M q).offset i).val ++
          (List.finRange (blockDimension R q.val)).flatMap (fun j => unary ((M q).coeff i j).val)) ++ tail)
      (fun i _ rest => by
        simp only [List.append_assoc, readList, bind, readResidue_encode (ZMod.val_lt ((M p).offset i)),
          Option.bind_some, readZModBlock]
        rfl)
    simp only [List.length_finRange] at h
    simp only [bind, h, Option.bind_some, ih]
    rfl

theorem readChartWord_encode (m : Nat) (P R : PrimeSpace) (h : ∀ p : R.primes, R.dimension p ≠ 0 → p.val ∣ m - 1)
    (M : Dense P (fun p => blockDimension R p.val) P.dimension) :
    readChartWord m (spaceHeaderOf P) (chartWord P R M) = some (spaceHeaderOf R, denseBlocksOf P M) := by
  have hR := readSpaceHeader_encode m R h []
  have hM := readDenseBlocks_encode P R M []
  simp only [List.append_nil] at hR hM
  simp [readChartWord, chartWord, AffineChartWordsSpec.chartWord, TopicsUA.CSP.unpairWords_pair, hR, hM]

private theorem readVectorList_written (P : PrimeSpace) (values : List P.Point) (tail : Word) :
    FrameEncodingSpec.readCounted (readVectorBlocks (spaceHeaderOf P))
      (encodeList (fun x => encodeVector x) values ++ tail) =
        some (values.map (vectorBlocksOf P), tail) := by
  simp only [FrameEncodingSpec.readCounted, encodeList, List.append_assoc, bind, readUnary_encode,
    Option.bind_some]
  exact readList_written _ _ _ _ _ (fun x _ => readVectorBlocks_encode P P.dimension x)

theorem readQuotientWord_encode (m : Nat) (P : PrimeSpace) (h : ∀ p : P.primes, P.dimension p ≠ 0 → p.val ∣ m - 1)
    {n : Nat} (owner : P.Coordinate → Fin n) (values : Fin n → List P.Point) :
    readQuotientWord m (encodeQuotients P owner values) = some (quotientRecordOf P owner values) := by
  have sizes : ((spaceHeaderOf P).map Prod.snd).sum =
      (MembershipQuerySpec.coordinates P).length := by
    simp only [spaceHeaderOf, shapeOf, MembershipQuerySpec.coordinates]
    rw [List.map_map, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    simp
  unfold readQuotientWord encodeQuotients AffineChartWordsSpec.encodeQuotients quotientRecordOf
  simp only [List.append_assoc, bind, readSpaceHeader_encode m P h, Option.bind_some,
    readUnary_encode, sizes]
  rw [readList_written (readResidue n) (MembershipQuerySpec.coordinates P) _ _ _
      (fun c _ => readResidue_encode (owner c).isLt)]
  have hv := readList_written (FrameEncodingSpec.readCounted (readVectorBlocks (spaceHeaderOf P)))
    (List.finRange n) (fun i => encodeList (fun x => encodeVector x) (values i))
    (fun i => (values i).map (vectorBlocksOf P)) [] (fun i _ => readVectorList_written P (values i))
  simp only [List.length_finRange, List.append_nil] at hv
  simp [hv]

private theorem equation_has_coefficient {P : PrimeSpace} (p : P.primes)
    (f : P.Block p →ₗ[P.Scalar p] P.Scalar p) (hf : f ≠ 0) :
    ((List.finRange (P.dimension p)).map (fun i => (f (Pi.single i 1)).val)).any (· != 0) =
      true := by
  rw [List.any_eq_true]
  by_contra! h
  apply hf
  apply LinearMap.ext
  intro x
  have hx : (∑ i : Fin (P.dimension p), x i • Pi.single i (1 : P.Scalar p)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain he : ∀ i : Fin (P.dimension p), f (Pi.single i 1) = 0 := by
    intro i
    have hzero := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    simpa [ZMod.val_eq_zero] using hzero
  calc
    f x = f (∑ i : Fin (P.dimension p), x i • Pi.single i (1 : P.Scalar p)) :=
      congrArg (fun y : P.Block p => f y) hx.symm
    _ = 0 := by simp [map_sum, he]
    _ = (0 : P.Block p →ₗ[P.Scalar p] P.Scalar p) x := rfl

theorem readEquationWord_encode (P : PrimeSpace) (e : Equation P) (tail : Word) :
    readEquationWord (spaceHeaderOf P) (encodeEquation e ++ tail) = some (encodeEquation e, tail) := by
  cases e with
  | identity => rfl
  | contradiction => rfl
  | linear p f hf b =>
    simp only [encodeEquation, List.cons_append, readEquationWord, List.append_assoc, bind,
      readUnary_encode, Option.bind_some]
    rw [find_spaceHeaderOf]
    simp only [readResidue_encode (ZMod.val_lt b), Option.bind_some, readZModBlock,
      equation_has_coefficient p f hf, ite_true, List.flatMap_map]
    rfl


theorem encodeDimensions_eq (P R : PrimeSpace) :
    encodeDimensions P (fun p => blockDimension R p.val) =
      (spaceHeaderOf P).flatMap (fun pn => unary (blockWidth (spaceHeaderOf R) pn.1)) := by
  simp only [encodeDimensions]
  change _ = ((Finset.univ : Finset P.primes).sort.map
    (fun p => (p.val, P.dimension p))).flatMap
      (fun pn => unary (blockWidth (spaceHeaderOf R) pn.1))
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro p _
  exact congrArg unary (blockWidth_spaceHeaderOf R p.val).symm

theorem readEquationList_encode (P : PrimeSpace) (rows : List (Equation P)) (tail : Word) :
    readList (readEquationWord (spaceHeaderOf P)) rows.length
      (rows.flatMap encodeEquation ++ tail) = some (rows.map encodeEquation, tail) :=
  readList_written _ _ _ _ _ (fun e _ => readEquationWord_encode P e)

theorem readSavedRows_encode (rows : List Word) (tail : Word) :
    FrameWordScansSpec.readCounted (FrameWordScansSpec.writeCounted rows ++ tail) =
      some (rows, tail) := by
  unfold FrameWordScansSpec.readCounted FrameWordScansSpec.readCountedWith
    FrameWordScansSpec.writeCounted
  simp only [List.append_assoc, bind, readUnary_encode, Option.bind_some]
  simpa using readList_written unpairWords rows (fun w => pairWords w []) id tail
    (fun w _ rest => by
      rw [show pairWords w [] ++ rest = pairWords w rest by
        simp [TimeModelSpec.pairWords, List.append_assoc]]
      exact TopicsUA.CSP.unpairWords_pair _ _)
section InitialSetup

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra
open WalksSpec (domainAlgebras)
open FrameEncodingSpec (frameWord recordOf writeList writeTable)
open FrameLocalTablesSpec (domainWord domainTokens)
open TimeModelSpec (unary polyTime)
open private FrameEncoding.readValueLists_exact FrameEncoding.values_sorted
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameLocalTables.domainWord_inj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables
open scoped BigOperators

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] in
theorem initialScopeResult : InitialScopeResult (w := w) := by
  intro S Q P
  let localRows : List (ScopeRows P.space.toPrimeSpace) :=
      S.tables.map fun (T : ExplicitTable S.D) =>
        @ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
          ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
            (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
  change true :: encodeList encodeEquation (initialEquations localRows) = _
  have h : initialEquations localRows =
      initialEquations (P := P.space.toPrimeSpace) (S.tables.map fun (T : ExplicitTable S.D) =>
        @ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
          (scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList) := by
    simp only [localRows, initialEquations, List.flatMap_map]
    congr 1
    funext T
    congr 2
    ext x
    simp
  rw [h]
  exact congrArg (fun rows => true :: encodeList encodeEquation rows)
    (FieldArithmetic.initialAgreement Q P S.tables)

theorem initialScopeValid : InitialScopeValid (w := w) := by
  intro data S Q P hS
  refine ⟨P.space.validArity, ?_⟩
  intro table ht
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp ht
  apply FieldArithmetic.scopedQuotientCoordinate_card_le Q P T.scope _ _ (hS T hT)
  intro x _
  simpa using Finset.card_le_univ (S.domains x)

theorem prepareInitialExact : PrepareInitialExact (w := w) := by
  intro data number input S hparse
  by_cases h : ∀ x, (S.domains x).Nonempty
  · cases hQ : getQuotients data S <;>
      simp [AffineChartWordsSpec.prepareInitial, hparse, initialSetup, h, hQ, FrameWordScansSpec.reply]
  · simp [AffineChartWordsSpec.prepareInitial, hparse, initialSetup, h, FrameWordScansSpec.reply]

/-- The dictionary is over a fixed carrier, so the bounded local scan can
validate a complete domain block and its quotient-availability flag. -/
noncomputable def quotientDomainTest (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Bool :=
  decide (∃ U : Finset A, U.Nonempty ∧ (lookupQuotient data.quotient U).isSome = true ∧
    domainWord number U = input)

private theorem quotientDomainTest_written (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    quotientDomainTest data number (domainWord number U) =
      decide (U.Nonempty ∧ (lookupQuotient data.quotient U).isSome = true) := by
  unfold quotientDomainTest
  congr 1
  apply propext
  constructor
  · rintro ⟨C, hC, hQ, hW⟩
    have hEq : C = U := FrameLocalTables.domainWord_inj number hW
    subst C
    exact ⟨hC, hQ⟩
  · rintro ⟨hC, hQ⟩
    exact ⟨U, hC, hQ, rfl⟩

/-- Scan the original domain header and leave the serialized table suffix
available to the initial equation routine. A rejection has no field work. -/
noncomputable def quotientHeader (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : Word → Word :=
  FrameEncoding.DomainHeader.reply (quotientDomainTest data number)

theorem quotientHeader_polyTime (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : polyTime id id (quotientHeader data number) := by
  apply FrameEncoding.DomainHeader.time (quotientDomainTest data number)
    (Fintype.card A + 1 + Fintype.card A * Fintype.card A)
  intro word h
  change decide _ = true at h
  obtain ⟨U, _, _, rfl⟩ := of_decide_eq_true h
  exact (FrameLocalTables.localWordBounds number).1 U

theorem quotientHeader_frameWord (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) :
    quotientHeader data number (frameWord number S) =
      if ∀ x, (S.domains x).Nonempty ∧ (lookupQuotient data.quotient (S.domains x)).isSome = true
      then true :: TimeModelSpec.separatePair (FrameEncoding.DomainHeader.encode (recordOf number S).domains,
        writeList writeTable (recordOf number S).tables)
      else [] := by
  unfold quotientHeader FrameEncoding.DomainHeader.reply
  rw [FrameEncoding.DomainHeader.read_eq]
  have hd :
      FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted TimeModelSpec.readUnary)
        (frameWord number S) =
        some ((recordOf number S).domains, writeList writeTable (recordOf number S).tables) :=
    (FrameEncoding.readValueLists_exact _ _ _).mpr rfl
  rw [hd]
  let inputDomains := (recordOf number S).domains
  have acquired : inputDomains.all (fun d => quotientDomainTest data number (writeList unary d)) =
      decide (∀ x, (S.domains x).Nonempty ∧
        (lookupQuotient data.quotient (S.domains x)).isSome = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    change (∀ d ∈ (recordOf number S).domains, _) ↔ _
    simp only [recordOf, List.forall_mem_map]
    have enc (x : S.Variable) :
        writeList unary ((S.values x).map (fun a => (number a.val).val)) =
          domainWord number (S.domains x) := by
      unfold domainWord domainTokens FrameLocalTablesSpec.tokens
      rw [← FrameEncoding.values_sorted S x, List.map_map]
      rfl
    simp only [enc, quotientDomainTest_written, decide_eq_true_eq, Frame.vars, Finset.mem_sort,
      Finset.mem_univ, true_implies]
  simp only [Option.filter, acquired, inputDomains]
  split <;> simp_all

end InitialSetup
section EliminationChart

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec
open TimeModelSpec (splitPrefix)

private theorem splitPrefix_append (xs ys : Word) :
    splitPrefix xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [splitPrefix, ih]

private theorem mask_count (P : PrimeSpace) (s : Finset P.Coordinate) (p : P.primes) :
    (((List.finRange (P.dimension p)).map
      (fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s))).filter id).length =
      (blockCoordinates P s p).card := by
  rw [List.filter_map, List.length_map]
  have h := (List.nodup_finRange (P.dimension p)).card_eq_countP
    (P := fun (i : Fin (P.dimension p)) => (⟨p, i⟩ : P.Coordinate) ∈ s)
  have h_univ : (List.finRange (P.dimension p)).toFinset = Finset.univ := by
    ext i
    simp
  rw [h_univ] at h
  simpa [blockCoordinates, List.countP_eq_length_filter, Function.comp_def] using h.symm

private theorem eliminationChartHeader_blocks (P : PrimeSpace) (s : Finset P.Coordinate)
    (primes : List P.primes) (tail : Word) :
    eliminationChartHeader (primes.map fun p => (p.val, P.dimension p))
      ((primes.flatMap fun p => (List.finRange (P.dimension p)).map
        (fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s))) ++ tail) =
      some (primes.map (fun p => (p.val, (projectionSpace P s).dimension p)), tail) := by
  induction primes with
  | nil => rfl
  | cons p primes ih =>
    let bits := (List.finRange (P.dimension p)).map
      (fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s))
    let rest := (primes.flatMap fun q => (List.finRange (P.dimension q)).map
      (fun i => decide ((⟨q, i⟩ : P.Coordinate) ∈ s))) ++ tail
    have hsplit : splitPrefix (P.dimension p) (bits ++ rest) = some (bits, rest) := by
      simpa [bits] using splitPrefix_append bits rest
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc]
    change (do
      let (xs, w) ← splitPrefix (P.dimension p) (bits ++ rest)
      let (dims, t) ← eliminationChartHeader (primes.map fun p => (p.val, P.dimension p)) w
      pure ((p.val, (xs.filter id).length) :: dims, t)) =
        some ((p.val, (projectionSpace P s).dimension p) ::
          primes.map (fun p => (p.val, (projectionSpace P s).dimension p)), tail)
    rw [hsplit]
    change (do
      let (dims, t) ← eliminationChartHeader (primes.map fun (q : P.primes) => (q.val, P.dimension q)) rest
      pure ((p.val, (bits.filter id).length) :: dims, t)) = _
    rw [show eliminationChartHeader (primes.map fun (q : P.primes) => (q.val, P.dimension q)) rest = _ from ih]
    simpa [bits, projectionSpace] using mask_count P s p

/-- A successful elimination mask determines exactly the free-coordinate header,
in the original prime order and including zero-dimensional blocks. -/
theorem eliminationChartHeader_encode (P : PrimeSpace) (s : Finset P.Coordinate) (tail : Word) :
    eliminationChartHeader (spaceHeaderOf P) (encodeSelected P s ++ tail) =
      some (spaceHeaderOf (projectionSpace P s), tail) := by
  simpa only [spaceHeaderOf, shapeOf, encodeSelected, MembershipQuerySpec.coordinates,
    List.map_flatMap, List.map_map, Function.comp_def] using eliminationChartHeader_blocks P s
      ((Finset.univ : Finset P.primes).sort) tail

end EliminationChart
section InitialChartBytes

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec
open TimeModelSpec (unary)

private theorem map_finRange_cast {a b : Nat} (h : a = b) :
    (List.finRange a).map (Fin.cast h) = List.finRange b := by
  subst b
  simp

/-- The common chart encoding also accommodates blocks absent from the parameter
product. For elimination each ambient prime is present, and transporting the
indices to that encoding preserves every offset and coefficient bit. -/
theorem encodeDense_tabulate_chart (P : PrimeSpace) (C : Chart P) :
    encodeDense (tabulate (projectionSpace P C.free) P P.dimension C.point) =
      encodeDense (chartMatrix C) := by
  let R := projectionSpace P C.free
  change encodeDense (tabulate R P P.dimension C.point) = encodeDense (chartMatrix C)
  unfold encodeDense
  apply congrArg (fun (f : P.primes → Word) => ((Finset.univ : Finset P.primes).sort (· ≤ ·)).flatMap f)
  funext p
  apply congrArg (fun (f : Fin (P.dimension p) → Word) => (List.finRange (P.dimension p)).flatMap f)
  funext i
  have hp : p.val ∈ R.primes := p.property
  have hWidth : blockDimension R p.val = R.dimension p := dite_eq_left hp
  have hoff : (tabulate R P P.dimension C.point p).offset i = (chartMatrix C p).offset i := by
    simp [AffineChartWordsSpec.tabulate, chartMatrix, Matrix.ofLinear, Chart.point]
  rw [hoff]
  congr 1
  have hcoeff (j : Fin (blockDimension R p.val)) :
      (tabulate R P P.dimension C.point p).coeff i j =
        (chartMatrix C p).coeff i (Fin.cast hWidth j) := by
    simp only [AffineChartWordsSpec.tabulate, dite_eq_left hp, chartMatrix, Matrix.ofLinear, Chart.point]
    have hu : unit R ⟨p, Fin.cast hWidth j⟩ p = Pi.single (Fin.cast hWidth j) 1 := by
      simp [unit]
    rw [hu]
    simp [Pi.add_apply]
  rw [← map_finRange_cast hWidth, List.flatMap_map]
  apply congrArg (fun f => (List.finRange (blockDimension R p.val)).flatMap f)
  funext j
  simp [hcoeff]

/-- The stored Gaussian chart is exactly the tabulation of the grouped reference
family, with the same offset and unit differences. -/
theorem encodeDense_chartFamily {m : Nat} {V : Type v} {D : V → Type u}
    {B : ∀ x, UniversalAlgebra.Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (Q : ∀ x, LinearQuotient (B x)) (P : ProductPresentation fun x => (Q x).space)
    (C : Chart P.space.toPrimeSpace) :
    encodeDense (familyMatrix (chartFamily Q P C) P) = encodeDense (chartMatrix C) := by
  have h : (fun x : (projectionSpace P.space.toPrimeSpace C.free).Point =>
      P.coordinateIso ((chartFamily Q P C).parametrization x)) = C.point := by
    funext x p
    exact (FieldArithmetic.chartFamilyMatrix Q P C x p).symm.trans
      (FieldArithmetic.chartEvaluation P.space.toPrimeSpace C x p)
  change encodeDense (tabulate (projectionSpace P.space.toPrimeSpace C.free)
    P.space.toPrimeSpace P.space.dimension (fun x =>
      P.coordinateIso ((chartFamily Q P C).parametrization x))) = _
  rw [h]
  exact encodeDense_tabulate_chart P.space.toPrimeSpace C

end InitialChartBytes
section InitialConsumers

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra
open WalksSpec (domainAlgebras)
open TimeModelSpec (readUnary readList pairWords unary)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] in
private theorem quotientWord_read (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    readQuotientWord m (quotientWord S Q P) =
      some (quotientRecordOf P.space.toPrimeSpace (quotientOwners (Q := Q) S P)
        (quotientValues S Q P)) := by
  exact readQuotientWord_encode m P.space.toPrimeSpace P.space.validArity.2 _ _

omit [Fintype A] in
theorem actualInitialEliminate : ActualInitialEliminate (w := w) := by
  intro S hDom Q P hP
  have hQ := quotientWord_read S Q P
  rw [initialScopeResult (w := w) S Q P]
  simp only [AffineChartWordsSpec.eliminateInitial, unpairWords_pair, bind,
    Option.bind_some, hQ, quotientRecordOf, encodeList, readUnary_encode]
  have hr := readEquationList_encode P.space.toPrimeSpace (initialRows Q P S.tables) []
  simp only [List.append_nil] at hr
  simp only [hr, Option.bind_some, FrameWordScansSpec.reply, Request.encode, encodeSpace_eq,
    encodeList]
  rfl

/-- The elimination result is decoded with the exact shape of the free
scalars, using the dense rows returned by the dispatcher. -/
theorem readEliminationChart_encode (P : PrimeSpace) (C : Chart P) :
    readEliminationChart (spaceHeaderOf P) (encodeChart C) =
      some (spaceHeaderOf (projectionSpace P C.free), encodeDense (chartMatrix C)) := by
  let R := projectionSpace P C.free
  let M := tabulate R P P.dimension C.point
  have he : encodeDense M = encodeDense (chartMatrix C) := encodeDense_tabulate_chart P C
  have hd := readDenseBlocks_encode P R M []
  simp only [List.append_nil, he] at hd
  change readDenseBlocks (spaceHeaderOf (projectionSpace P C.free)) (spaceHeaderOf P)
    (encodeDense (chartMatrix C)) = some _ at hd
  simp only [AffineChartWordsSpec.readEliminationChart, encodeChart, eliminationChartHeader_encode,
    bind, Option.bind_some, hd]
  rfl

omit [Fintype A] in
theorem materializeInitialChartExact : MaterializeInitialChartExact (w := w) := by
  intro S hDom Q P hP
  dsimp only
  have hQ := quotientWord_read S Q P
  cases hC : eliminate P.space.toPrimeSpace (initialRows Q P S.tables) with
  | none =>
    simp only [Request.result, hC, AffineChartWordsSpec.materializeInitialChart, unpairWords_pair,
      bind, Option.bind_some, hQ, FrameWordScansSpec.reply]
    rfl
  | some C =>
    simp only [Request.result, hC, AffineChartWordsSpec.materializeInitialChart, unpairWords_pair,
      bind, Option.bind_some, hQ, quotientRecordOf, readEliminationChart_encode,
      FrameWordScansSpec.reply]
    change (true :: true :: pairWords (writeSpaceHeader (spaceHeaderOf (projectionSpace _ C.free)))
       (encodeDense (chartMatrix C))) = true :: true :: pairWords
        (encodeSpace (projectionSpace P.space.toPrimeSpace C.free))
        (encodeDense (familyMatrix (chartFamily Q P C) P))
    rw [encodeDense_chartFamily, encodeSpace_eq]

end InitialConsumers
section DenseChart

open UniversalAlgebra
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec (Matrix Dense Dimensions Vector Request encodeEquation pulledRow)
open AffineChartWordsSpec (tabulate alignPoint blockDimension familyMatrix)
open private centered additive_single_eq_zero from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.SingleTableLifting
open scoped BigOperators

private theorem block_basis_expansion {K : Type*} [Field K] {n : Nat} (x : Fin n → K) :
    (∑ i, x i • Pi.single i (1 : K)) = x := by
  funext j
  simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply,
    Finset.sum_pi_single, Finset.mem_univ, ite_true]

private theorem tabulate_eval_of_centered (P Q : PrimeSpace) (b : Dimensions Q)
    (φ : P.Point → Vector Q b) (x : P.Point) (p : Q.primes)
    (additive : ∀ i, ∃ H : P.Point →+ Q.Scalar p,
      ∀ y, H y = φ y p i - φ 0 p i) :
    ((tabulate P Q b φ) p).eval (alignPoint P Q x p) = φ x p := by
  classical
  funext i
  obtain ⟨H, hH⟩ := additive i
  have hsplit : H x = ∑ q : P.primes, H (Pi.single q (x q)) := by
    rw [← map_sum]
    congr 1
    funext q
    rw [Finset.sum_apply]
    exact (Fintype.sum_pi_single q x).symm
  by_cases hp : p.val ∈ P.primes
  · let q : P.primes := ⟨p.val, hp⟩
    have hq : H x = H (Pi.single q (x q)) := by
      rw [hsplit]
      exact Finset.sum_eq_single q
        (fun r _ hr => additive_single_eq_zero p H r (fun h => hr (Subtype.ext h)) _)
        (fun hr => (hr (Finset.mem_univ _)).elim)
    let inc : P.Block q →+ P.Point := ⟨⟨Pi.single q, Pi.single_zero _⟩, Pi.single_add _⟩
    let f : P.Block q →ₗ[P.Scalar q] P.Scalar q :=
      (H.comp inc).toZModLinearMap q.val
    have hf : f (x q) = ∑ j : Fin (P.dimension q), H (unit P ⟨q, j⟩) * x q j := by
      conv_lhs => rw [← block_basis_expansion (x q)]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have hd : blockDimension P p.val = P.dimension q := dite_eq_left hp
    have hsum :
        (∑ j : Fin (blockDimension P p.val),
          (φ (unit P ⟨q, Fin.cast hd j⟩) p i - φ 0 p i) * x q (Fin.cast hd j)) =
        ∑ j : Fin (P.dimension q), H (unit P ⟨q, j⟩) * x q j :=
      Fintype.sum_equiv (finCongr hd) _ _ (fun j => by rw [hH]; rfl)
    simp only [Matrix.eval, AffineChartWordsSpec.tabulate, AffineChartWordsSpec.alignPoint, dite_eq_left hp]
    change φ 0 p i + (∑ j : Fin (blockDimension P p.val),
      (φ (unit P ⟨q, Fin.cast hd j⟩) p i - φ 0 p i) * x q (Fin.cast hd j)) =
      φ x p i
    rw [hsum, ← hf]
    change φ 0 p i + H (Pi.single q (x q)) = φ x p i
    rw [← hq, hH]
    exact add_sub_cancel _ _
  · have hz : H x = 0 := by
      rw [hsplit]
      exact Finset.sum_eq_zero fun q _ =>
        additive_single_eq_zero p H q (fun h => hp (h ▸ q.property)) _
    simp only [Matrix.eval, AffineChartWordsSpec.tabulate]
    rw [Finset.sum_eq_zero (fun j _ => Fin.elim0 (Fin.cast (dite_eq_right hp) j)), add_zero]
    exact (sub_eq_zero.mp ((hH x).symm.trans hz)).symm

/-- Tabulation by differences at unit vectors represents the current affine map
even on a grouped retained product with a different set of prime keys. -/
theorem tabulate_eval {m : Nat} (P Q : PrimeLinearSpace m)
    (φ : Hom P.algebraSpec Q.algebraSpec) (x : P.Point) (p : Q.primes) :
    ((tabulate P.toPrimeSpace Q.toPrimeSpace Q.dimension φ) p).eval
      (alignPoint P.toPrimeSpace Q.toPrimeSpace x p) = φ x p := by
  apply tabulate_eval_of_centered
  intro i
  exact ⟨(Pi.evalAddMonoidHom _ i).comp ((Pi.evalAddMonoidHom _ p).comp (centered φ)), fun _ => rfl⟩

private theorem rowFunctional_single {P : PrimeSpace} (p : P.primes) (c : P.Block p)
    (i : Fin (P.dimension p)) : rowFunctional p c (Pi.single i 1) = c i := by
  simp [rowFunctional, Pi.single_apply, mul_ite]

/-- Encoding a normalized equation depends only on its prime, right-hand side,
and coefficient vector. Other prime blocks play no role in the encoding. -/
private theorem encode_makeEquation {P : PrimeSpace} (p : P.primes)
    (c : P.Block p) (b : P.Scalar p) :
    encodeEquation (FiniteDecisionSpec.makeEquation P p (rowFunctional p c) b) =
      if ∀ i, c i = 0 then [false, decide (b ≠ 0)]
      else true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary b.val ++
        (List.finRange (P.dimension p)).flatMap fun i => TimeModelSpec.unary (c i).val) := by
  have pivotNone : findPivot P Finset.univ p (rowFunctional p c) = none ↔ ∀ i, c i = 0 := by
    simp [findPivot, List.find?_eq_none, blockCoordinates, rowFunctional_single]
  unfold FiniteDecisionSpec.makeEquation
  split
  · rename_i hFind
    rw [ite_eq_left (pivotNone.mp hFind)]
    by_cases hz : b = 0 <;> simp [hz, encodeEquation]
  · rename_i i hFind
    rw [ite_eq_right (fun hz => by simp [(pivotNone.mpr hz)] at hFind)]
    simp only [encodeEquation, rowFunctional_single]

private theorem finRange_map_cast {n n' : Nat} (h : n = n') :
    (List.finRange n).map (Fin.cast h) = List.finRange n' := by
  cases h
  simp

/-- Pullback can use a dense record in the retained prime space. The expanded
equation has exactly the same encoded nonzero block in the ambient space. -/
theorem tabulate_pullRow {m : Nat} (P Q : PrimeLinearSpace m)
    (φ : Hom P.algebraSpec Q.algebraSpec) (row : Equation Q.toPrimeSpace) :
    encodeEquation (pulledRow (tabulate P.toPrimeSpace Q.toPrimeSpace Q.dimension φ) row) =
      encodeEquation (FiniteDecisionSpec.pullRow φ row) := by
  classical
  cases row with
  | identity => rfl
  | contradiction => rfl
  | linear p g hg b =>
    let a : FieldArithmeticSpec.Dimensions Q.toPrimeSpace :=
      fun r => blockDimension P.toPrimeSpace r.val
    let S : PrimeSpace := ⟨Q.primes, Q.isPrime, a⟩
    let M := tabulate P.toPrimeSpace Q.toPrimeSpace Q.dimension φ
    change encodeEquation (FiniteDecisionSpec.makeEquation S p
        (rowFunctional (P := S) p (fun j => g (fun i => (M p).coeff i j)))
        (b - g (φ 0 p))) = _
    rw [encode_makeEquation]
    simp only [FiniteDecisionSpec.pullRow]
    by_cases hp : p.val ∈ P.primes
    · simp only [dite_eq_left hp]
      let q : P.primes := ⟨p.val, hp⟩
      let c : P.toPrimeSpace.Block q := fun i =>
        g (φ (unit P.toPrimeSpace ⟨q, i⟩) p) - g (φ 0 p)
      have hd : S.dimension p = P.dimension q := dite_eq_left hp
      have hc (j : Fin (S.dimension p)) :
          g (fun i => (M p).coeff i j) = c (Fin.cast hd j) := by
        have hv : (fun i => (M p).coeff i j) =
            φ (unit P.toPrimeSpace ⟨q, Fin.cast hd j⟩) p - φ 0 p := by
          funext i
          simp [M, AffineChartWordsSpec.tabulate, hp, q]
        rw [hv, map_sub]
      rw [encode_makeEquation]
      simp only [hc]
      have hz : (∀ j : Fin (S.dimension p), c (Fin.cast hd j) = 0) ↔
          ∀ j : Fin (P.dimension q), c j = 0 :=
        ((finCongr hd).surjective.forall (p := fun j => c j = 0)).symm
      have he := congrArg (List.flatMap fun j : Fin (P.dimension q) =>
        TimeModelSpec.unary (c j).val) (finRange_map_cast hd)
      rw [List.flatMap_map] at he
      change _ = if ∀ j, c j = 0 then [false, decide (b - g (φ 0 p) ≠ 0)] else
        true :: (TimeModelSpec.unary p.val ++ TimeModelSpec.unary (b - g (φ 0 p)).val ++
          (List.finRange (P.dimension q)).flatMap fun j => TimeModelSpec.unary (c j).val)
      by_cases h : ∀ j, c j = 0
      · simp only [ite_eq_left (hz.mpr h), ite_eq_left h]
      · simp only [ite_eq_right (mt hz.mp h), ite_eq_right h]
        exact congrArg (fun w => true :: (TimeModelSpec.unary p.val ++
          TimeModelSpec.unary (b - g (φ 0 p)).val ++ w)) he
    · rw [dite_eq_right hp]
      have hd : S.dimension p = 0 := dite_eq_right hp
      rw [ite_eq_left (fun j => Fin.elim0 (Fin.cast hd j))]
      by_cases h : b - g (φ 0 p) = 0 <;> simp [h, encodeEquation]

private theorem eval_alignedChart {m : Nat} (P : PrimeLinearSpace m) (Q : PrimeSpace)
    (C : Chart P.toPrimeSpace) (x : (selectLinear P C.free).Point) (p : Q.primes) :
    ((tabulate (selectLinear P C.free).toPrimeSpace Q (fun p => blockDimension P.toPrimeSpace p.val)
        (fun y => alignPoint P.toPrimeSpace Q (C.point y))) p).eval
      (alignPoint (selectLinear P C.free).toPrimeSpace Q x p) =
      alignPoint P.toPrimeSpace Q (C.point x) p := by
  apply tabulate_eval_of_centered
  intro i
  by_cases hp : p.val ∈ P.primes
  · let q : P.primes := ⟨p.val, hp⟩
    let j : Fin (P.dimension q) := Fin.cast (dite_eq_left hp) i
    let H : (selectLinear P C.free).Point →+ Q.Scalar p :=
      (Pi.evalAddMonoidHom _ j).comp ((C.linear q).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ q))
    refine ⟨H, fun y => ?_⟩
    simp only [AffineChartWordsSpec.alignPoint, dite_eq_left hp]
    change C.linear q (y q) j =
      (C.base q j + C.linear q (y q) j) - (C.base q j + C.linear q (0 : _ ) j)
    simp
  · exact Fin.elim0 (Fin.cast (dite_eq_right hp) i)

private theorem alignPoint_block_surjective (P Q : PrimeSpace) (p : Q.primes) :
    Function.Surjective (fun x : P.Point => alignPoint P Q x p) := by
  classical
  intro z
  by_cases hp : p.val ∈ P.primes
  · let q : P.primes := ⟨p.val, hp⟩
    let h : blockDimension P p.val = P.dimension q := dite_eq_left hp
    refine ⟨Pi.single q (fun j => z (Fin.cast h.symm j)), ?_⟩
    funext j
    simp only [AffineChartWordsSpec.alignPoint, dite_eq_left hp]
    change Pi.single (M := P.Block) q (fun j => z (Fin.cast h.symm j)) q (Fin.cast h j) = z j
    simp
  · refine ⟨0, ?_⟩
    funext i
    exact Fin.elim0 (Fin.cast (dite_eq_right hp) i)

private theorem matrix_ext_eval {K : Type} [Field K] {a b : Nat}
    (M N : Matrix K a b) (h : ∀ x, M.eval x = N.eval x) : M = N := by
  have hOffset : M.offset = N.offset := by
    funext i
    simpa [Matrix.eval] using congrFun (h 0) i
  have hCoeff : M.coeff = N.coeff := by
    funext i j
    have hj := congrFun (h (Pi.single j 1)) i
    simp [Matrix.eval, Pi.single_apply, mul_ite, hOffset] at hj
    exact hj
  cases M
  cases N
  congr

/-- Dense composition stores the exact transported family after refinement. -/
theorem tabulate_after_refinement {m : Nat} (compose : FieldArithmeticSpec.Composition)
    (P Q : PrimeLinearSpace m) (φ : Hom P.algebraSpec Q.algebraSpec)
    (C : Chart P.toPrimeSpace) (p : Q.primes) :
    let R := (selectLinear P C.free).toPrimeSpace
    let M := tabulate P.toPrimeSpace Q.toPrimeSpace Q.dimension φ
    let N := tabulate R Q.toPrimeSpace (fun p => blockDimension P.toPrimeSpace p.val)
      (fun y => alignPoint P.toPrimeSpace Q.toPrimeSpace (C.point y))
    (M p).compose (N p) =
      tabulate R Q.toPrimeSpace Q.dimension (φ.comp (chartHom P C)) p := by
  intro R M N
  apply matrix_ext_eval
  intro z
  obtain ⟨x, rfl⟩ := alignPoint_block_surjective R Q.toPrimeSpace p z
  change ((M p).compose (N p)).eval (alignPoint R Q.toPrimeSpace x p) = _
  rw [compose _ _ _ _ M N (alignPoint R Q.toPrimeSpace x) p]
  rw [show (N p).eval (alignPoint R Q.toPrimeSpace x p) =
    alignPoint P.toPrimeSpace Q.toPrimeSpace (C.point x) p from
      eval_alignedChart P Q.toPrimeSpace C x p]
  rw [show (M p).eval (alignPoint P.toPrimeSpace Q.toPrimeSpace (C.point x) p) =
    φ (C.point x) p from tabulate_eval P Q φ (C.point x) p]
  exact (tabulate_eval (selectLinear P C.free) Q (φ.comp (chartHom P C)) x p).symm

end DenseChart

section RefinementAgreement

open UniversalAlgebra
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec
open FieldArithmeticSpec (Dense Request encodeDense encodeEquation)
open private groupedComponentPrime_mem from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FieldArithmetic

theorem familyMatrix_eval {m : Nat} {V : Type v}
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (x : F.space.Point) (p : P.space.primes) :
    ((familyMatrix F P) p).eval (alignPoint F.space.toPrimeSpace P.space.toPrimeSpace x p) =
      P.coordinateIso (F.parametrization x) p :=
  tabulate_eval F.space P.space (P.coordinateIso.toHom.comp F.parametrization) x p

private theorem alignPoint_eq_parametersAt (P Q : PrimeSpace) (x : P.Point) (p : Q.primes) :
    alignPoint P Q x p = FieldArithmetic.parametersAt P p.val x := by
  by_cases h : p.val ∈ P.primes
  · simp only [AffineChartWordsSpec.alignPoint, FieldArithmetic.parametersAt, dite_eq_left h]
    rfl
  · funext i
    exact Fin.elim0 (Fin.cast (dite_eq_right h) i)

private theorem familyMatrix_eval_parametersAt {m : Nat} {V : Type v}
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (x : F.space.Point) (p : P.space.primes) :
    P.coordinateIso (F.parametrization x) p =
      ((familyMatrix F P) p).eval (FieldArithmetic.parametersAt F.space.toPrimeSpace p.val x) := by
  rw [← alignPoint_eq_parametersAt _ P.space.toPrimeSpace]
  exact (familyMatrix_eval F P x p).symm

/-- Restrict the dense output rows and keep the original parameter space. -/
theorem familyMatrix_restrict {m : Nat} {V : Type v}
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (s : Finset V) (R : ProductPresentation fun x : s => (F.quotients x.val).space)
    (inAmbient : ∀ p : R.space.primes, p.val ∈ P.space.primes) :
    familyMatrix (LearningSpec.restrictFamily F (fun x : s => x.val)) R =
      FieldArithmetic.restrictDense P s R inAmbient
        (FieldArithmetic.parameterWidth F.space.toPrimeSpace) (familyMatrix F P) := by
  funext p
  apply matrix_ext_eval
  intro z
  obtain ⟨x, rfl⟩ :=
    alignPoint_block_surjective F.space.toPrimeSpace R.space.toPrimeSpace p z
  let G := LearningSpec.restrictFamily F (fun i : s => i.val)
  calc
    _ = R.coordinateIso (G.parametrization x) p := familyMatrix_eval G R x p
    _ = _ := by
      dsimp only
      rw [alignPoint_eq_parametersAt]
      exact FieldArithmetic.restrictDense_eval F s P R inAmbient (familyMatrix F P)
        (familyMatrix_eval_parametersAt F P) x p

/-- The component dispatcher request agrees with the row-restriction API. -/
theorem componentPull_eq {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (s : Finset V) (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace) :
    componentPull F s e = FieldArithmetic.componentPullRequest F P (familyMatrix F P) s e := by
  let R := LearningSpec.componentProduct F s
  have h := familyMatrix_restrict F P s R (groupedComponentPrime_mem P s F.space.validArity.1)
  exact congrArg
    (fun M => Request.pull R.space.toPrimeSpace _ M (embedLearnedEquation e)) h

theorem componentPull_result {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (s : Finset V)
    (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace) (k : Nat) :
    let R := LearningSpec.componentProduct F s
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let f := R.coordinateIso.toHom.comp G.parametrization
    (componentPull F s e).valid m k ∧
      (componentPull F s e).result =
        true :: encodeEquation (FiniteDecisionSpec.pullRow f (embedLearnedEquation e)) := by
  let P := groupQuotients (fun x => (F.quotients x).space) F.space.validArity.1
  rw [componentPull_eq F P s e]
  exact FieldArithmetic.nonlinkedPullRequest_exact F P (familyMatrix F P)
    (familyMatrix_eval_parametersAt F P) s e k

theorem refinementRows_agree {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (out : LearningSpec.RoundResult F)
    (rows : List (Equation F.space.toPrimeSpace))
    (hr : refinementRows F out = some rows) :
    FiniteDecisionSpec.affineRefinement F out = FiniteDecisionSpec.refineFamily F rows := by
  cases out <;>
    simp only [AffineChartWordsSpec.refinementRows, Option.some.injEq, reduceCtorEq] at hr
  all_goals exact congrArg (FiniteDecisionSpec.refineFamily F) hr

theorem refinementCompose_result {m : Nat} {V : Type v}
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space)
    (C : Chart F.space.toPrimeSpace) :
    (refinementCompose F P C).result =
      true :: encodeDense (familyMatrix
        ⟨selectLinear F.space C.free, F.quotients,
          F.parametrization.comp (chartHom F.space C)⟩ P) := by
  simp only [AffineChartWordsSpec.refinementCompose, Request.result]
  congr 2
  funext p
  exact tabulate_after_refinement FieldArithmetic.composition F.space P.space
    (P.coordinateIso.toHom.comp F.parametrization) C p

end RefinementAgreement

section CompositionBlocks

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec
open FieldArithmeticSpec (Matrix chartMatrix Dense Dimensions encodeDense)

private def matrixBlock {p a b : Nat} [NeZero p] (M : Matrix (ZMod p) a b) : List (List Nat) :=
  (List.finRange b).map fun i =>
    (M.offset i).val :: (List.finRange a).map (fun j => (M.coeff i j).val)

private theorem encodeDense_matrixBlocks (P : PrimeSpace) {a b : Dimensions P}
    (M : Dense P a b) :
    encodeDense M = writeDenseBlocks ((Finset.univ : Finset P.primes).sort.map fun p => matrixBlock (M p)) := by
  simp [encodeDense, writeDenseBlocks, writeVectorBlocks, matrixBlock, List.flatMap_map]

private theorem alignedChartBlock (S Q : PrimeSpace) (C : Chart S) (p : Q.primes) :
    let R := projectionSpace S C.free
    let N := tabulate R Q (fun q => blockDimension S q.val) (fun x => alignPoint S Q (C.point x))
    matrixBlock (N p) =
      if hp : p.val ∈ S.primes then matrixBlock (chartMatrix C ⟨p.val, hp⟩) else [] := by
  intro R N
  by_cases hp : p.val ∈ S.primes
  · let q : S.primes := ⟨p.val, hp⟩
    have hi : blockDimension S p.val = S.dimension q := dite_eq_left hp
    have hj : blockDimension R p.val = R.dimension q := dite_eq_left hp
    simp only [dite_eq_left hp, matrixBlock]
    conv_rhs => rw [← finRange_map_cast hi, List.map_map]
    apply List.map_congr_left
    intro i _
    change ((N p).offset i).val :: _ = ((chartMatrix C q).offset (Fin.cast hi i)).val :: _
    have ho : (N p).offset i = (chartMatrix C q).offset (Fin.cast hi i) := by
      simp [N, q, AffineChartWordsSpec.tabulate, AffineChartWordsSpec.alignPoint, hp, Chart.point, chartMatrix, Matrix.ofLinear]
    congr 1
    · exact congrArg ZMod.val ho
    · conv_rhs => rw [← finRange_map_cast hj, List.map_map]
      apply List.map_congr_left
      intro j _
      apply congrArg ZMod.val
      change (N p).coeff i j = (chartMatrix C q).coeff (Fin.cast hi i) (Fin.cast hj j)
      simp [N, R, q, AffineChartWordsSpec.tabulate, AffineChartWordsSpec.alignPoint, hp, Chart.point, unit, chartMatrix,
        Matrix.ofLinear, Pi.single_eq_same]
  · have hi : blockDimension S p.val = 0 := dite_eq_right hp
    simp [matrixBlock, hi, hp]

open private refinementBlocks from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords

private theorem findPrime_sorted (P : PrimeSpace) (p : Nat) :
    (Finset.univ : Finset P.primes).sort.find? (fun q : P.primes => q.val == p) =
      if h : p ∈ P.primes then some ⟨p, h⟩ else none := by
  by_cases hp : p ∈ P.primes
  · simp only [dite_eq_left hp]
    cases hfind : (Finset.univ : Finset P.primes).sort.find? (fun q : P.primes => q.val == p) with
    | none =>
      have hnot := List.find?_eq_none.mp hfind (⟨p, hp⟩ : P.primes) (by simp)
      simp at hnot
    | some q =>
      have he := List.find?_some hfind
      exact congrArg some (Subtype.ext (beq_iff_eq.mp he))
  · rw [dite_eq_right hp]
    apply List.find?_eq_none.mpr
    intro q _ hq
    exact hp ((beq_iff_eq.mp hq) ▸ q.property)

private theorem alignedComposeBlocks (S Q : PrimeSpace) (C : Chart S) :
    let R := projectionSpace S C.free
    let N := tabulate R Q (fun q => blockDimension S q.val) (fun x => alignPoint S Q (C.point x))
    refinementBlocks
        ((Finset.univ : Finset Q.primes).sort.map fun p => (p.val, Q.dimension p))
        ((Finset.univ : Finset S.primes).sort.map fun p => (p.val, S.dimension p))
        ((Finset.univ : Finset S.primes).sort.map fun p => matrixBlock (chartMatrix C p)) =
      (Finset.univ : Finset Q.primes).sort.map fun p => matrixBlock (N p) := by
  intro R N
  unfold refinementBlocks
  rw [List.zip_map', List.map_map]
  apply List.map_congr_left
  intro p _
  rw [show matrixBlock (N p) = _ from alignedChartBlock S Q C p]
  simp only [List.find?_map, Function.comp_def]
  rw [findPrime_sorted]
  split <;> rfl

theorem readDenseBlocks_chartMatrix (S : PrimeSpace) (C : Chart S) (tail : Word) :
    readDenseBlocks (spaceHeaderOf (projectionSpace S C.free)) (spaceHeaderOf S)
      (encodeDense (chartMatrix C) ++ tail) = some (denseBlocksOf S (chartMatrix C), tail) := by
  let R := projectionSpace S C.free
  have hw (p : S.primes) : blockDimension R p.val = R.dimension p := dite_eq_left p.property
  let M : FieldArithmeticSpec.Dense S (fun p => blockDimension R p.val) S.dimension :=
    fun p => ⟨(chartMatrix C p).offset, fun i j => (chartMatrix C p).coeff i (Fin.cast (hw p) j)⟩
  have hd : denseBlocksOf S M = denseBlocksOf S (chartMatrix C) := by
    unfold denseBlocksOf
    apply List.map_congr_left
    intro p _
    apply List.map_congr_left
    intro i _
    change ((chartMatrix C p).offset i).val :: _ = ((chartMatrix C p).offset i).val :: _
    congr 1
    conv_rhs => rw [← finRange_map_cast (hw p), List.map_map]
    rfl
  have he : encodeDense M = encodeDense (chartMatrix C) := by
    rw [encodeDense_eq, hd, ← encodeDense_eq]
  rw [← he, readDenseBlocks_encode, hd]

end CompositionBlocks
section LiftEncoding

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec
open AffineChartWordsSpec (SpaceHeader QuotientRecord writeSpaceHeader readSpaceHeader blockWidth
  readVectorBlocks writeVectorBlocks readChartWord readQuotientWord LiftAdapterExact)
open UniversalAlgebra
open TimeModelSpec (pairWords unpairWords readUnary readList splitPrefix unary)
open private selectedHeader maskLength readOwnerMasks readVectorResult readProperVector vectorBlockAt
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords
open private readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem encodeSelected_length (P : PrimeSpace) (s : Finset P.Coordinate) :
    (encodeSelected P s).length = maskLength (shapeOf P P.dimension) := by
  unfold encodeSelected MembershipQuerySpec.coordinates maskLength shapeOf
  simp only [List.length_map, List.map_map]
  generalize (Finset.univ : Finset P.primes).sort = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append,
      List.length_map, List.length_finRange, List.sum_cons, ih]
    rfl

private theorem selectedHeader_encode (P : PrimeSpace) (s : Finset P.Coordinate) :
    selectedHeader (shapeOf P P.dimension) (encodeSelected P s) =
      shapeOf (projectionSpace P s) (projectionSpace P s).dimension := by
  change selectedHeader (shapeOf P P.dimension) (encodeSelected P s) =
    (Finset.univ : Finset P.primes).sort.map fun p => (p.val, (blockCoordinates P s p).card)
  unfold encodeSelected MembershipQuerySpec.coordinates shapeOf
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  generalize (Finset.univ : Finset P.primes).sort = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let bits := (List.finRange (P.dimension p)).map fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s)
    have hb : bits.length = P.dimension p := by simp [bits]
    have hc : (bits.filter id).length = (blockCoordinates P s p).card := by
      unfold bits blockCoordinates
      rw [List.filter_map]
      simp only [List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      simp [List.toFinset_filter]
    simp only [List.map_cons, List.flatMap_cons, selectedHeader]
    change (p.val, ((List.take (P.dimension p) (bits ++ _)).filter id).length) ::
      selectedHeader _ (List.drop (P.dimension p) (bits ++ _)) = _
    have htake (tail : Word) : List.take (P.dimension p) (bits ++ tail) = bits := by
      rw [← hb, List.take_left]
    have hdrop (tail : Word) : List.drop (P.dimension p) (bits ++ tail) = tail := by
      rw [← hb, List.drop_left]
    rw [htake, hdrop, hc, ih]

private theorem readOwnerMasks_encoded (a : List Word) (tail : Word) :
    readOwnerMasks (a.map List.length) (a.flatMap (encodeList (fun bit => [bit])) ++ tail) =
      some (a, tail) := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    simp only [readOwnerMasks, List.map_cons, List.flatMap_cons]
    have ha (ending : Word) : readUnary (unary a.length ++ ending) = some (a.length, ending) :=
      readUnary_exact.mpr rfl
    have hb (ending : Word) : splitPrefix a.length (a ++ ending) = some (a, ending) :=
      splitPrefix_exact.mpr ⟨rfl, rfl⟩
    rw [show encodeList (fun bit : Bool => [bit]) a = unary a.length ++ a by
      simp [encodeList]]
    simp only [List.append_assoc, ha, bind, Option.bind, ne_eq,
      not_true_eq_false, ite_false, hb, ih]
    rfl

private theorem zip_map_same {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    List.zip (xs.map f) (xs.map g) = xs.map (fun x => (f x, g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem findPrime_map {P : PrimeSpace} {α : Type} (f : P.primes → α) (p : Nat) :
    (((Finset.univ : Finset P.primes).sort.map (fun q => (q.val, f q))).find?
        fun a => a.1 == p) =
      if h : p ∈ P.primes then some (p, f ⟨p, h⟩) else none := by
  split
  · rename_i hp
    let l := (Finset.univ : Finset P.primes).sort.map (fun q => (q.val, f q))
    have hm : (p, f ⟨p, hp⟩) ∈ l := by
      exact List.mem_map.mpr ⟨⟨p, hp⟩, by simp, rfl⟩
    change l.find? (fun a => a.1 == p) = _
    cases h : l.find? (fun a => a.1 == p) with
    | none => exact False.elim (List.find?_eq_none.mp h _ hm (by simp))
    | some x =>
      have hkey : x.1 = p := by simpa using List.find?_some h
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
      change q.val = p at hkey
      have heq : q = ⟨p, hp⟩ := Subtype.ext hkey
      exact congrArg (fun q => some (q.val, f q)) heq
  · rename_i hp
    apply List.find?_eq_none.mpr
    intro a ha heq
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact hp ((beq_iff_eq.mp heq) ▸ q.property)

private theorem finRange_cast_map {n n' : Nat} (h : n = n') :
    (List.finRange n).map (Fin.cast h) = List.finRange n' := by
  cases h
  simp

private theorem vectorBlockAt_encode
    (R P : PrimeSpace) (x : R.Point) (p : P.primes) :
    vectorBlockAt (shapeOf R R.dimension) (vectorBlocksOf R x) p.val =
      (List.finRange (blockDimension R p.val)).map fun i => (alignPoint R P x p i).val := by
  let g (q : R.primes) := (List.finRange (R.dimension q)).map fun i => (x q i).val
  unfold vectorBlockAt shapeOf vectorBlocksOf
  rw [zip_map_same]
  change ((((Finset.univ : Finset R.primes).sort.map
    (fun q => ((q.val, R.dimension q), g q))).find? (fun a => a.1.1 == p.val)).map Prod.snd).getD [] = _
  have hfind : ((Finset.univ : Finset R.primes).sort.map
    (fun q => ((q.val, R.dimension q), g q))).find? (fun a => a.1.1 == p.val) =
      if h : p.val ∈ R.primes then some ((p.val, R.dimension ⟨p.val, h⟩), g ⟨p.val, h⟩)
      else none := by
    -- Bundle the dimension with the vector so the prime lookup is generic.
    have := findPrime_map (P := R) (fun q => (R.dimension q, g q)) p.val
    let regroup : Nat × (Nat × List Nat) → (Nat × Nat) × List Nat :=
      fun a => ((a.1, a.2.1), a.2.2)
    have hh := congrArg (Option.map regroup) this
    simp only [Option.map_dite] at hh
    have hregroup : (Finset.univ : Finset R.primes).sort.map (fun q => ((q.val, R.dimension q), g q)) =
        ((Finset.univ : Finset R.primes).sort.map (fun q => (q.val, R.dimension q, g q))).map regroup := by
      rw [List.map_map]
      rfl
    rw [hregroup, List.find?_map]
    exact hh
  rw [hfind]
  by_cases h : p.val ∈ R.primes
  · simp only [dite_eq_left h, Option.map_some, Option.getD_some]
    let he : blockDimension R p.val = R.dimension ⟨p.val, h⟩ := dite_eq_left h
    have hA : alignPoint R P x p = (fun i => x ⟨p.val, h⟩ (Fin.cast he i)) := by
      simp only [AffineChartWordsSpec.alignPoint, dite_eq_left h]
    rw [hA]
    unfold g
    trans ((List.finRange (blockDimension R p.val)).map (Fin.cast he)).map
      (fun i => (x ⟨p.val, h⟩ i).val)
    · exact congrArg (List.map (fun i => (x ⟨p.val, h⟩ i).val)) (finRange_cast_map he).symm
    · rw [List.map_map]
      rfl
  · simp only [dite_eq_right h, Option.map_none, Option.getD_none]
    have hh : blockDimension R p.val = 0 := dite_eq_right h
    symm
    apply List.eq_nil_iff_length_eq_zero.mpr
    simpa using hh

private theorem encodeAligned (P R : PrimeSpace) (x : R.Point) :
    writeVectorBlocks ((shapeOf P P.dimension).map
      (fun (p : Nat × Nat) => vectorBlockAt (shapeOf R R.dimension) (vectorBlocksOf R x) p.1)) =
      encodeVector (alignPoint R P x) := by
  unfold writeVectorBlocks
  rw [List.flatMap_map]
  conv_lhs =>
    congr
    · skip
    · unfold shapeOf
  simp only [List.flatMap_map, vectorBlockAt_encode, encodeVector]

private theorem encodeAlignedDimensions (P R : PrimeSpace) :
    (shapeOf P P.dimension).flatMap
      (fun (p : Nat × Nat) => unary (blockWidth (shapeOf R R.dimension) p.1)) =
      encodeDimensions P (fun p => blockDimension R p.val) := by
  conv_lhs =>
    congr
    · skip
    · unfold shapeOf
  simp only [List.flatMap_map, blockWidth_spaceHeaderOf, encodeDimensions]

private theorem properVector_of (P : PrimeSpace) (x : P.Point)
    (h : readVectorBlocks (shapeOf P P.dimension) (encodeVector x) = some (vectorBlocksOf P x, [])) :
    readProperVector (shapeOf P P.dimension) (encodeVector x) = some (vectorBlocksOf P x) := by
  rw [readProperVector, h]
  rfl

private theorem vectorResult_of (P : PrimeSpace) (x : P.Point)
    (h : readProperVector (shapeOf P P.dimension) (encodeVector x) = some (vectorBlocksOf P x)) :
    readVectorResult (shapeOf P P.dimension) (true :: encodeVector x) = some (encodeVector x) := by
  rw [readVectorResult]
  simp only [h, bind, Option.bind]
  rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 800000 in
theorem liftAdapterExact :
    LiftAdapterExact prepareEvaluation prepareSelection prepareMasks readMasks := by
  intro m P R hP hR n owner values M b s x
  dsimp only
  have hq := readQuotientWord_encode m P hP owner values
  have hc := readChartWord_encode m P R hR M
  have hv (Q : PrimeSpace) (z : Q.Point) :
      readProperVector (shapeOf Q Q.dimension) (encodeVector z) = some (vectorBlocksOf Q z) :=
    properVector_of Q z (by simpa using readVectorBlocks_encode Q Q.dimension z [])
  have hr (Q : PrimeSpace) (z : Q.Point) :
      readVectorResult (shapeOf Q Q.dimension) (true :: encodeVector z) = some (encodeVector z) :=
    vectorResult_of Q z (hv Q z)
  have hl := encodeSelected_length P s
  have hs := selectedHeader_encode P s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [AffineChartWordsSpec.prepareEvaluation, TopicsUA.CSP.unpairWords_pair, hq, bind,
      Option.bind, quotientRecordOf, hc]
    simp only [AffineChartWordsSpec.chartWord, TopicsUA.CSP.unpairWords_pair, hv, pure,
      Option.getD_some, ← encodeSpace_eq, encodeAlignedDimensions, encodeAligned, Request.encode]
  · simp only [AffineChartWordsSpec.prepareSelection, TopicsUA.CSP.unpairWords_pair, hq, bind,
      Option.bind, quotientRecordOf, hl, ne_eq, not_true_eq_false, ite_false, Request.result,
      hr, pure, Option.getD_some, ← encodeSpace_eq, Request.encode]
  · simp only [AffineChartWordsSpec.prepareMasks, TopicsUA.CSP.unpairWords_pair, hq, bind,
      Option.bind, quotientRecordOf, hl, ne_eq, not_true_eq_false, ite_false, hs, hr,
      pure, Option.getD_some, Request.encode]
    simp only [AffineChartWordsSpec.encodeQuotients, List.append_assoc]
  · simp only [Request.result, AffineChartWordsSpec.prepareMasks, TopicsUA.CSP.unpairWords_pair, hq,
      bind, Option.bind, quotientRecordOf, hl, ne_eq, not_true_eq_false, ite_false, hs, hr,
      pure, Option.getD_some, Request.encode]
    simp only [AffineChartWordsSpec.encodeQuotients, List.append_assoc]
  · let ms := (List.finRange n).map fun i => FieldArithmeticSpec.masks owner values s x i
    have hlen : (quotientRecordOf P owner values).values.map List.length = ms.map List.length := by
      simp only [quotientRecordOf, ms, List.map_map, Function.comp_def, FieldArithmeticSpec.masks,
        List.length_map]
    have he := readOwnerMasks_encoded ms []
    simp only [List.append_nil] at he
    simp only [AffineChartWordsSpec.readMasks, TopicsUA.CSP.unpairWords_pair, hq, bind, Option.bind,
      Request.result, hlen]
    change ((do
      let (out, []) ← readOwnerMasks (ms.map List.length)
        ((List.finRange n).flatMap fun i =>
          encodeList (fun b => [b]) (FieldArithmeticSpec.masks owner values s x i)) | none
      pure (true :: encodeList (encodeList (fun bit => [bit])) out)).getD []) = _
    rw [← show ms.flatMap (encodeList (fun bit => [bit])) = (List.finRange n).flatMap
      (fun i => encodeList (fun b => [b]) (FieldArithmeticSpec.masks owner values s x i)) by
        simp only [ms, List.flatMap_map, Function.comp_def], he]
    rfl

end LiftEncoding
section LiftingWords

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec AffineChartWordsSpec
open UniversalAlgebra

theorem liftFamilyResult : LiftFamilyResult.{u,v} := by
  intro m V _ _ D _ _ A F P b n order values
  dsimp only
  constructor
  · change true :: encodeVector
        (fun p => (familyMatrix F P p).eval (alignPoint F.space.toPrimeSpace P.space.toPrimeSpace b p)) =
      true :: encodeVector (P.coordinateIso (F.parametrization b))
    congr 2
    funext p
    exact tabulate_eval F.space P.space (P.coordinateIso.toHom.comp F.parametrization) b p
  · simp only [Request.result]
    congr 1
    apply List.flatMap_congr
    intro i _
    refine (congrArg (encodeList (fun bit : Bool => [bit]))
      (FieldArithmetic.fullMasksAgreement F P b n order values i)).trans ?_
    simp only [encodeList, List.length_map, List.flatMap_map]


/-- A selection fixing only some quotient coordinates returns precisely the
corresponding scalar caps, in each owner's value order. -/
theorem scalarMaskResult {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {A : ∀ i, Algebra (OperationIdentitiesSpec.signature m) (D i)}
    (Q : ∀ i, LinearQuotient (A i))
    (P : ProductPresentation fun i => (Q i).space)
    (s : Finset P.space.Coordinate) (x : (projectionSpace P.space.toPrimeSpace s).Point)
    (n : Nat) (order : Fin n ≃ V) (values : ∀ i, List (D (order i))) :
    let owner := fun c : P.space.Coordinate => order.symm (P.coordinates c).1
    let grouped := fun i : Fin n => (values i).map fun a =>
      P.coordinateIso (Function.update (0 : ∀ j, (Q j).space.Point) (order i)
        (quotientMap (Q (order i)) a))
    (Request.masks P.space.toPrimeSpace n owner grouped s x).result =
      true :: (List.finRange n).flatMap (fun i =>
        encodeList (fun a => [decide (a ∈ scalarCaps Q P s x (order i))]) (values i)) := by
  dsimp only
  simp only [Request.result]
  congr 1
  apply List.flatMap_congr
  intro i _
  refine (congrArg (encodeList (fun bit : Bool => [bit]))
    (FieldArithmetic.masksAgreement Q P s x n order values i)).trans ?_
  simp only [encodeList, List.length_map, List.flatMap_map]

/-- The retained rows in the current parameter coordinates. -/
theorem restrictFamilyMatrix {m : Nat} {V : Type v} {D : V → Type u}
    {B : ∀ i, Algebra (OperationIdentitiesSpec.signature m) (D i)}
    (F : ParameterFamily B) (s : Finset V)
    (P : ProductPresentation fun i => (F.quotients i).space)
    (R : ProductPresentation fun i : s => (F.quotients i.val).space)
    (inAmbient : ∀ p : R.space.primes, p.val ∈ P.space.primes) :
    FieldArithmetic.restrictDense P s R inAmbient
        (blockDimension F.space.toPrimeSpace) (familyMatrix F P) =
      familyMatrix (LearningSpec.restrictFamily F (fun i : s => i.val)) R :=
  (familyMatrix_restrict F P s R inAmbient).symm

end LiftingWords


section RefinementWordAgreement

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec (Request encodeEquation encodeDense encodeSpace encodeList)
open AffineChartWordsSpec
open TimeModelSpec (unary pairWords unpairWords readList)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem pullRequestExact : PullRequestExact.{u,v} := by
  intro m V _ _ D B F s e k R G f n owner values request
  refine ⟨?_, componentPull_result F s e k⟩
  have hq := readQuotientWord_encode m R.space.toPrimeSpace R.space.validArity.2 owner values
  have hc := readChartWord_encode m R.space.toPrimeSpace G.space.toPrimeSpace
    G.space.validArity.2 (familyMatrix G R)
  have he := readEquationWord_encode R.space.toPrimeSpace (embedLearnedEquation e) []
  simp only [List.append_nil] at he
  simp only [AffineChartWordsSpec.pullRequestWord, TopicsUA.CSP.unpairWords_pair, bind, Option.bind_some,
    hq, quotientRecordOf, AffineChartWordsSpec.familyChartWord, hc, he]
  change
    unary 5 ++ writeSpaceHeader (spaceHeaderOf R.space.toPrimeSpace) ++
      ((spaceHeaderOf R.space.toPrimeSpace).flatMap fun pn =>
        unary (blockWidth (spaceHeaderOf G.space.toPrimeSpace) pn.1)) ++
      writeDenseBlocks (denseBlocksOf R.space.toPrimeSpace (familyMatrix G R)) ++
      encodeEquation (embedLearnedEquation e) =
    (Request.pull R.space.toPrimeSpace _ (familyMatrix G R) (embedLearnedEquation e)).encode
  simp only [Request.encode, encodeSpace_eq, encodeDimensions_eq, encodeDense_eq]

private def decodeRefinementReply (space : SpaceHeader) (record : Word) : Option Word := do
  let true :: rowBits := record | none
  let (row, []) ← readEquationWord space rowBits | none
  pure row

private theorem decodeRefinementReplies (S : PrimeSpace) (rows : List (Equation S)) :
    (rows.map (fun e => true :: encodeEquation e)).mapM (decodeRefinementReply (spaceHeaderOf S)) =
      some (rows.map encodeEquation) := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    have hr := readEquationWord_encode S e []
    simp only [List.append_nil] at hr
    simp only [List.map_cons, List.mapM_cons, ih]
    simp [decodeRefinementReply, hr]

theorem refinementEliminateExact : RefinementEliminateExact := by
  intro m k S rows hm hd r
  refine ⟨?_, ⟨hd, trivial⟩⟩
  have hs := readSpaceHeader_encode m S (fun p _ => hd p.val p.property) []
  have hr := readSavedRows_encode (rows.map fun e => true :: encodeEquation e) []
  simp only [List.append_nil] at hs hr
  simp only [AffineChartWordsSpec.refinementEliminateWord, TopicsUA.CSP.unpairWords_pair,
    bind, Option.bind_some, hs, hr]
  change ((List.mapM (decodeRefinementReply (spaceHeaderOf S)) (rows.map fun e => true :: encodeEquation e)).bind
    (fun ws => some (unary 4 ++ writeSpaceHeader (spaceHeaderOf S) ++ encodeList id ws))).getD [] =
    r.encode
  rw [decodeRefinementReplies]
  change unary 4 ++ writeSpaceHeader (spaceHeaderOf S) ++ encodeList id (rows.map encodeEquation) =
    (Request.eliminate S rows).encode
  simp [Request.encode, encodeSpace_eq, encodeList, List.flatMap_map]

end RefinementWordAgreement

section RefinementCompositionAgreement

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec (Request encodeChart encodeDense chartMatrix)
open AffineChartWordsSpec
open TimeModelSpec (pairWords)
open private refinementBlocks from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords

theorem refinementComposeExact : RefinementComposeExact.{u,v} := by
  intro m V _ _ D B F out rows k hr P n owner values q chart elimination
  have hQ := readQuotientWord_encode m P.space.toPrimeSpace P.space.validArity.2 owner values
  have hChart := readChartWord_encode m P.space.toPrimeSpace F.space.toPrimeSpace
    F.space.validArity.2 (familyMatrix F P)
  have href := refinementRows_agree F out rows hr
  cases hEl : eliminate F.space.toPrimeSpace rows with
  | none =>
    have he : elimination = [true, false] := by simp [elimination, Request.result, hEl]
    refine ⟨?_, ?_⟩
    · simp only [AffineChartWordsSpec.composeRequestWord, TopicsUA.CSP.unpairWords_pair, bind,
        Option.bind_some, q, hQ, quotientRecordOf, chart, AffineChartWordsSpec.familyChartWord,
        hChart, he]
      rfl
    · simp [href, FiniteDecisionSpec.refineFamily, hEl]
  | some C =>
    let G : ParameterFamily B := ⟨selectLinear F.space C.free, F.quotients,
      F.parametrization.comp (chartHom F.space C)⟩
    have he : elimination = true :: true :: encodeChart C := by
      simp [elimination, Request.result, hEl]
    have hd := readDenseBlocks_chartMatrix F.space.toPrimeSpace C []
    simp only [List.append_nil] at hd
    refine ⟨?_, ⟨fun p hp => ?_, trivial⟩, ?_, ?_⟩
    · let S := F.space.toPrimeSpace
      let Q := P.space.toPrimeSpace
      let R := G.space.toPrimeSpace
      let N := tabulate R Q (fun p => blockDimension S p.val) (fun x => alignPoint S Q (C.point x))
      have hN : writeDenseBlocks (refinementBlocks (spaceHeaderOf Q) (spaceHeaderOf S)
          (denseBlocksOf S (chartMatrix C))) = encodeDense N :=
        (congrArg writeDenseBlocks (alignedComposeBlocks S Q C)).trans (encodeDense_matrixBlocks Q N).symm
      simp only [AffineChartWordsSpec.composeRequestWord, TopicsUA.CSP.unpairWords_pair, bind,
        Option.bind_some, q, hQ, quotientRecordOf, chart, AffineChartWordsSpec.familyChartWord,
        hChart, he, readEliminationChart_encode, hd]
      change
        unary 3 ++ writeSpaceHeader (spaceHeaderOf Q) ++
          ((spaceHeaderOf Q).flatMap fun pn => unary (blockWidth (spaceHeaderOf R) pn.1)) ++
          ((spaceHeaderOf Q).flatMap fun pn => unary (blockWidth (spaceHeaderOf S) pn.1)) ++
          writeDenseBlocks (denseBlocksOf Q (familyMatrix F P)) ++
          writeDenseBlocks (refinementBlocks (spaceHeaderOf Q) (spaceHeaderOf S)
            (denseBlocksOf S (chartMatrix C))) =
        (Request.compose Q _ _ (familyMatrix F P) N).encode
      simp only [Request.encode, encodeSpace_eq, encodeDimensions_eq,
        encodeDense_eq Q (familyMatrix F P), hN]
      rw [show FieldArithmeticSpec.encodeDimensions Q
          (fun p => AffineChartWordsSpec.blockDimension F.space.toPrimeSpace p.val) =
        (spaceHeaderOf Q).flatMap (fun pn => unary (blockWidth (spaceHeaderOf S) pn.1)) from
        encodeDimensions_eq Q S]
    · change p ∈ P.space.primes at hp
      exact FieldArithmetic.groupedPrime_dvd _ F.space.validArity.1 ⟨p, hp⟩
    · simp [href, FiniteDecisionSpec.refineFamily, hEl]
    · have hComp : (AffineChartWordsSpec.refinementCompose F P C).result =
        true :: encodeDense (familyMatrix G P) :=
        refinementCompose_result F P C
      have hStored := readDenseBlocks_encode P.space.toPrimeSpace G.space.toPrimeSpace
        (familyMatrix G P) []
      simp only [List.append_nil] at hStored
      change readDenseBlocks (spaceHeaderOf (projectionSpace F.space.toPrimeSpace C.free))
        (spaceHeaderOf P.space.toPrimeSpace) (encodeDense (familyMatrix G P)) =
          some (denseBlocksOf P.space.toPrimeSpace (familyMatrix G P), []) at hStored
      simp only [AffineChartWordsSpec.storeCompositionWord, TopicsUA.CSP.unpairWords_pair,
        bind, Option.bind_some, q, hQ, quotientRecordOf, chart, AffineChartWordsSpec.familyChartWord,
        hChart, he, readEliminationChart_encode, hComp, hStored]
      change pairWords (writeSpaceHeader (spaceHeaderOf (projectionSpace F.space.toPrimeSpace C.free)))
        (encodeDense (familyMatrix G P)) =
          pairWords (FieldArithmeticSpec.encodeSpace G.space.toPrimeSpace)
            (encodeDense (familyMatrix G P))
      rw [encodeSpace_eq]

end RefinementCompositionAgreement

section WordSize

open private readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open TimeModelSpec (splitPrefix)
open AffineChartWordsSpec (eliminationChartHeader readEliminationChart)

private theorem readList_splits {X : Type} {read : Word → Option (X × Word)}
    {write : X → Word}
    (sound : ∀ {w x rest}, read w = some (x, rest) → w = write x ++ rest)
    {n : Nat} {w : Word} {xs : List X} {rest : Word}
    (h : readList read n w = some (xs, rest)) :
    w = xs.flatMap write ++ rest ∧ n = xs.length := by
  induction n generalizing w xs rest with
  | zero =>
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    simp only [readList, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, mid⟩, hx, ⟨ys, tail⟩, hys, h⟩ := h
    change some (x :: ys, tail) = some (xs, rest) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨rfl, rfl⟩ := ih hys
    rw [sound hx, List.flatMap_cons, List.append_assoc, List.length_cons]
    exact ⟨rfl, rfl⟩

private theorem readSpaceHeader_splits {m : Nat} {w tail : Word} {space : SpaceHeader}
    (h : readSpaceHeader m w = some (space, tail)) :
    w = writeSpaceHeader space ++ tail := by
  unfold readSpaceHeader at h
  obtain ⟨⟨shape, rest⟩, hb, hs⟩ := Option.bind_eq_some_iff.mp h
  change (if (shape.map Prod.fst).Pairwise (· < ·) ∧
      ∀ pn ∈ shape, pn.1.Prime ∧ (pn.2 ≠ 0 → pn.1 ∣ m - 1)
      then some (shape, rest) else none) = some (space, tail) at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    unfold FrameEncodingSpec.readCounted at hb
    obtain ⟨⟨n, mid⟩, hn, hwords⟩ := Option.bind_eq_some_iff.mp hb
    have entries : ∀ {s : Word} {b : Nat × Nat} {r : Word},
        (do
          let (p, rest) ← readUnary s
          let (d, rest) ← readUnary rest
          pure ((p, d), rest) : Option ((Nat × Nat) × Word)) = some (b, r) →
        s = (unary b.1 ++ unary b.2) ++ r := by
      intro s b r h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, w⟩, hp, ⟨d, t⟩, hd, h⟩ := h
      change some ((p, d), t) = some (b, r) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      change readUnary w = some (d, t) at hd
      rw [readUnary_exact.mp hp, readUnary_exact.mp hd, List.append_assoc]
    obtain ⟨hw, hn'⟩ := readList_splits entries hwords
    rw [readUnary_exact.mp hn, hw, hn', writeSpaceHeader, encodeList, List.append_assoc]
  · contradiction

theorem quotientHeader_length_le {m : Nat} {input : Word} {Q : QuotientRecord}
    (h : readQuotientWord m input = some Q) : (writeSpaceHeader Q.space).length ≤ input.length := by
  unfold readQuotientWord at h
  obtain ⟨⟨space, rest⟩, hspace, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, rest⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨owners, rest⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨values, rest⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases rest with
  | nil =>
    change some ⟨space, owners, values⟩ = some Q at h
    cases Option.some.inj h
    rw [readSpaceHeader_splits hspace, List.length_append]
    exact Nat.le_add_right ..
  | cons => contradiction

private theorem pairWords_length (x y : Word) : (pairWords x y).length = 2 * x.length + 1 + y.length := by
  simp [TimeModelSpec.pairWords]
  omega

theorem eliminateInitial_length (m : Nat) (input : Word) :
    (eliminateInitial m input).length ≤ input.length + 6 := by
  unfold eliminateInitial AffineChartWordsSpec.eliminateInitial FrameWordScansSpec.reply
  cases hp : unpairWords input with
  | none => simp [hp]
  | some p =>
    obtain ⟨q, result⟩ := p
    have hin := (TopicsUA.CSP.unpairWords_exact input q result).mp hp
    cases result with
    | nil => simp [hp]
    | cons b rows =>
      cases b
      · simp [hp]
      · cases hq : readQuotientWord m q with
        | none => simp [hp, hq]
        | some Q =>
          have hsize := quotientHeader_length_le hq
          cases hn : readUnary rows with
          | none => simp [hp, hq, hn]
          | some nt =>
            obtain ⟨n, tail⟩ := nt
            cases hr : readList (readEquationWord Q.space) n tail with
            | none => simp [hp, hq, hn, hr]
            | some rt =>
              obtain ⟨rs, ending⟩ := rt
              cases ending with
              | cons => simp [hp, hq, hn, hr]
              | nil =>
                rw [← hin, pairWords_length]
                simp [hq, hn, hr, unary]
                omega

private theorem eliminationChartHeader_bounds
    {space params : SpaceHeader} {input dense : Word}
    (h : eliminationChartHeader space input = some (params, dense)) :
    (writeSpaceHeader params).length ≤ (writeSpaceHeader space).length ∧
      dense.length ≤ input.length := by
  induction space generalizing input params dense with
  | nil =>
    change some ([], input) = some (params, dense) at h
    cases Option.some.inj h
    exact ⟨le_rfl, le_rfl⟩
  | cons block blocks ih =>
    obtain ⟨p, n⟩ := block
    simp only [eliminationChartHeader, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨bits, tail⟩, hs, ⟨header, rest⟩, hh, h⟩ := h
    change some ((p, (bits.filter id).length) :: header, rest) = some (params, dense) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨hlen, rfl⟩ := splitPrefix_exact.mp hs
    have hcount := List.length_filter_le (p := id) bits
    obtain ⟨hwidth, hlength⟩ := ih hh
    change rest.length ≤ tail.length at hlength
    simp only [writeSpaceHeader, encodeList, List.length_append, unary, List.length_cons,
      List.length_replicate, List.flatMap_cons] at hwidth ⊢
    omega

theorem readEliminationChart_bounds {space params : SpaceHeader} {input dense : Word}
    (h : readEliminationChart space input = some (params, dense)) :
    (writeSpaceHeader params).length ≤ (writeSpaceHeader space).length ∧
      dense.length ≤ input.length := by
  unfold readEliminationChart at h
  obtain ⟨⟨shape, payload⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨matrix, tail⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    change some (shape, payload) = some (params, dense) at h
    cases Option.some.inj h
    exact eliminationChartHeader_bounds hp

theorem materializeInitialChart_length (m : Nat) (input : Word) :
    (materializeInitialChart m input).length ≤ input.length + 2 := by
  unfold materializeInitialChart AffineChartWordsSpec.materializeInitialChart FrameWordScansSpec.reply
  cases hp : unpairWords input with
  | none => simp [hp]
  | some p =>
    obtain ⟨q, result⟩ := p
    have hin := (TopicsUA.CSP.unpairWords_exact input q result).mp hp
    cases result with
    | nil => simp [hp]
    | cons b outcome =>
      cases b
      · simp [hp]
      · cases hq : readQuotientWord m q with
        | none => simp [hp, hq]
        | some Q =>
          have hsize := quotientHeader_length_le hq
          cases outcome with
          | nil => simp [hp, hq]
          | cons b payload =>
            cases b
            · cases payload <;> simp [hp, hq]
            · cases hc : readEliminationChart Q.space payload with
              | none => simp [hp, hq, hc]
              | some c =>
                obtain ⟨params, dense⟩ := c
                obtain ⟨hheader, hdense⟩ := readEliminationChart_bounds hc
                rw [← hin, pairWords_length]
                simp [hq, hc, pairWords_length]
                omega

end WordSize


section ReaderSoundness

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readResidue_splits {p x : Nat} {input rest : Word}
    (h : readResidue p input = some (x, rest)) : input = unary x ++ rest := by
  unfold readResidue at h
  obtain ⟨⟨i, tail⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  change (if i < p then some (i, tail) else none) = some (x, rest) at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact readUnary_exact.mp hr
  · contradiction

theorem readVectorBlocks_splits {space : SpaceHeader} {blocks : List (List Nat)}
    {input rest : Word} (h : readVectorBlocks space input = some (blocks, rest)) :
    input = writeVectorBlocks blocks ++ rest := by
  induction space generalizing blocks input rest with
  | nil =>
    change some ([], input) = some (blocks, rest) at h
    cases Option.some.inj h
    rfl
  | cons block space ih =>
    obtain ⟨p, n⟩ := block
    simp only [readVectorBlocks, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨xs, tail⟩, hx, ⟨ys, ending⟩, hy, h⟩ := h
    change some (xs :: ys, ending) = some (blocks, rest) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    change readVectorBlocks space tail = some (ys, ending) at hy
    rw [(readList_splits (fun h => readResidue_splits h) hx).1, ih hy]
    simp [writeVectorBlocks, List.append_assoc]

theorem readDenseBlocks_splits {parameter ambient : SpaceHeader} {blocks : List (List (List Nat))}
    {input rest : Word} (h : readDenseBlocks parameter ambient input = some (blocks, rest)) :
    input = writeDenseBlocks blocks ++ rest := by
  induction ambient generalizing blocks input rest with
  | nil =>
    change some ([], input) = some (blocks, rest) at h
    cases Option.some.inj h
    rfl
  | cons block ambient ih =>
    obtain ⟨p, n⟩ := block
    simp only [readDenseBlocks, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨xs, tail⟩, hx, ⟨ys, ending⟩, hy, h⟩ := h
    change some (xs :: ys, ending) = some (blocks, rest) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hblock : input = writeVectorBlocks xs ++ tail :=
      (readList_splits (fun h => (readList_splits (fun h => readResidue_splits h) h).1) hx).1
    change readDenseBlocks parameter ambient tail = some (ys, ending) at hy
    rw [hblock, ih hy]
    simp [writeDenseBlocks, List.append_assoc]

theorem readChartWord_splits {m : Nat} {ambient parameter : SpaceHeader}
    {blocks : List (List (List Nat))} {input : Word}
    (h : readChartWord m ambient input = some (parameter, blocks)) :
    input = pairWords (writeSpaceHeader parameter) (writeDenseBlocks blocks) := by
  unfold readChartWord at h
  obtain ⟨⟨header, dense⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨shape, tail⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    obtain ⟨⟨matrix, tail⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases tail with
    | cons => contradiction
    | nil =>
      change some (shape, matrix) = some (parameter, blocks) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← (TopicsUA.CSP.unpairWords_exact input header dense).mp hp,
        readSpaceHeader_splits hs, readDenseBlocks_splits hd, List.append_nil, List.append_nil]

theorem readEquationWord_splits {ambient : SpaceHeader} {input row rest : Word}
    (h : readEquationWord ambient input = some (row, rest)) : input = row ++ rest := by
  cases input with
  | nil => contradiction
  | cons tag input =>
    cases tag
    · cases input with
      | nil => contradiction
      | cons flag input =>
        change some ([false, flag], input) = some (row, rest) at h
        cases Option.some.inj h
        rfl
    · simp only [readEquationWord, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨p, tail⟩, hp, h⟩ := h
      split at h
      · obtain ⟨⟨b, mid⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        change readResidue p tail = some (b, mid) at hb
        obtain ⟨⟨coeff, ending⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
        change readList (readResidue p) _ mid = some (coeff, ending) at hc
        change (if coeff.any (· != 0) then
          some (true :: (unary p ++ unary b ++ coeff.flatMap unary), ending)
          else none) = some (row, rest) at h
        split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rw [readUnary_exact.mp hp, readResidue_splits hb,
            (readList_splits (fun h => readResidue_splits h) hc).1]
          simp [List.append_assoc]
        · contradiction
      · contradiction

end ReaderSoundness




section InitialSetupSize

open AffineChartWordsSpec (initialSetup SetupWordSize)
open FrameEncodingSpec (parseFrame frameWord writeRecord writeList recordOf)
open Polynomial (C X)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem flatMap_length_le {Y : Type*} (xs : List Y) (f : Y → Word) (width : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ width) :
    (xs.flatMap f).length ≤ xs.length * width := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem encodeList_length_le {Y : Type*} (xs : List Y) (f : Y → Word) (width : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ width) :
    (encodeList f xs).length ≤ 1 + xs.length * (width + 1) := by
  have ht := flatMap_length_le xs f width h
  simp only [encodeList, List.length_append, unary, List.length_replicate,
    List.length_singleton, Nat.mul_add, Nat.mul_one]
  omega

private theorem coordinates_length (P : PrimeSpace) :
    (MembershipQuerySpec.coordinates P).length = Fintype.card P.Coordinate := by
  simp only [MembershipQuerySpec.coordinates, List.length_flatMap, List.length_map,
    List.length_finRange, Fintype.card_sigma, Fintype.card_fin]
  change (↑(((Finset.univ : Finset P.primes).sort).map P.dimension) : Multiset Nat).sum =
    (Multiset.map P.dimension (Finset.univ : Finset P.primes).val).sum
  rw [← Multiset.map_coe, Finset.sort_eq]

private theorem dimension_le_coordinates (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ Fintype.card P.Coordinate := by
  simpa [Fintype.card_sigma] using
    (Finset.single_le_sum (f := P.dimension) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))

private theorem headerBound (P : PrimeSpace) (g b d : Nat)
    (hg : P.primes.card ≤ g) (hb : ∀ p : P.primes, p.val ≤ b)
    (hd : ∀ p : P.primes, P.dimension p ≤ d) :
    (encodeSpace P).length ≤ 1 + g * (b + d + 3) := by
  unfold encodeSpace
  have hz := encodeList_length_le ((Finset.univ : Finset P.primes).sort)
    (fun p => unary p.val ++ unary (P.dimension p)) (b + d + 2) (fun p _ => by
      have h₁ := hb p
      have h₂ := hd p
      simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
      omega)
  simp only [Finset.length_sort, Finset.card_univ, Fintype.card_coe] at hz
  refine hz.trans ?_
  gcongr

private theorem vectorBound {P : PrimeSpace} {a : Dimensions P} (x : Vector P a) (g b d : Nat)
    (hg : P.primes.card ≤ g) (hb : ∀ p : P.primes, p.val ≤ b) (hd : ∀ p, a p ≤ d) :
    (encodeVector x).length ≤ g * (d * b) := by
  unfold encodeVector
  have one (p : P.primes) :
      ((List.finRange (a p)).flatMap fun i => unary (x p i).val).length ≤ d * b := by
    have h := flatMap_length_le (List.finRange (a p))
      (fun i => unary (x p i).val) b (fun i _ => by
        have hi := (ZMod.val_lt (x p i)).trans_le (hb p)
        simpa [unary] using hi)
    exact (by simpa using h.trans (Nat.mul_le_mul_right b (by simp [hd p])))
  have h := flatMap_length_le (Finset.univ : Finset P.primes).sort _ _ (fun p _ => one p)
  simp only [Finset.length_sort, Finset.card_univ, Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_right _ hg)

private theorem fixedPrimeCount (P : PrimeSpace) (m : Nat) (h : ∀ p : P.primes, p.val < m) :
    P.primes.card ≤ m := by
  simpa using Fintype.card_le_of_injective (fun p : P.primes => (⟨p.val, h p⟩ : Fin m))
    (fun _ _ eq => Subtype.ext (congrArg Fin.val eq))

private theorem frameWord_count_bound (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) :
    Fintype.card S.Variable ≤ (frameWord number S).length ∧
      S.tables.length ≤ (frameWord number S).length := by
  simp only [frameWord, writeRecord, writeList, recordOf, List.length_append, unary,
    List.length_replicate, List.length_singleton, List.length_map, Frame.vars,
    Finset.length_sort, Finset.card_univ]
  omega

omit [LinearOrder A] in
private theorem scopeRowCount (S : Frame.{u,0} w) (T : ExplicitTable S.D) (k : Nat)
    (h : T.scope.card ≤ k) : T.rows.card ≤ (max 1 (Fintype.card A)) ^ k := by
  let send : ScopeTuple S.D T.scope → (T.scope → A) := fun r i => (r i).val
  have hi : Function.Injective send := by
    intro r q h
    funext i
    exact Subtype.ext (congrFun h i)
  have hcard := Fintype.card_le_of_injective send hi
  simp only [Fintype.card_fun, Fintype.card_coe] at hcard
  calc
    T.rows.card ≤ Fintype.card (ScopeTuple S.D T.scope) := Finset.card_le_univ _
    _ ≤ Fintype.card A ^ T.scope.card := hcard
    _ ≤ (max 1 (Fintype.card A)) ^ T.scope.card := Nat.pow_le_pow_left (le_max_right ..) _
    _ ≤ (max 1 (Fintype.card A)) ^ k :=
      Nat.pow_le_pow_right (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) h

private noncomputable def initialWordBound (m d k : Nat) : Polynomial Nat :=
  let v := C m * (X * C d * C m)
  let header := 1 + C m * (C m + X * C d + C 3)
  let q := header + (X + 1) + X * C d * (X + 1) + X * (1 + C d * (v + 1))
  let tables := 1 + X * (X * C d + 1 + C ((max 1 d) ^ k) * (v + 1) + 1)
  C 2 + C 2 * q + C 7 + header + tables

theorem prepareInitial_length (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (input : Word) :
    (prepareInitial data number input).length ≤
      (initialWordBound m (Fintype.card A) data.arityBound).eval input.length := by
  cases hs : parseFrame number w data.arityBound input with
  | none => simp [AffineChartWordsSpec.prepareInitial, hs, FrameWordScansSpec.reply]
  | some S =>
    change (AffineChartWordsSpec.prepareInitial data number input).length ≤ _
    rw [prepareInitialExact data number input S hs]
    split
    · rename_i hDom
      cases hQ : getQuotients data S with
      | none => simp
      | some Q =>
        let P := groupQuotients (fun x => (Q x).space) data.validArity
        let O := P.space.toPrimeSpace
        let d := Fintype.card A
        let k := data.arityBound
        let n := input.length
        let c := n * d
        let v := m * (c * m)
        let header := 1 + m * (m + c + 3)
        let q := header + (n + 1) + n * d * (n + 1) + n * (1 + d * (v + 1))
        let tables := 1 + n * (c + 1 + (max 1 d) ^ k * (v + 1) + 1)
        have hparse := FrameEncoding.parseExact number data.arityBound input S hs
        obtain ⟨hn, ht⟩ := frameWord_count_bound number S
        rw [hparse.1] at hn ht
        change Fintype.card S.Variable ≤ n at hn
        change S.tables.length ≤ n at ht
        have hdom (i : S.Variable) : Fintype.card (S.D i) ≤ d := by
          simpa [d] using Finset.card_le_univ (S.domains i)
        have hc : Fintype.card O.Coordinate ≤ c := by
          refine (FieldArithmetic.groupedQuotientCoordinate_card_le Q P).trans ?_
          calc
            _ ≤ ∑ _ : S.Variable, d := Finset.sum_le_sum (fun i _ => hdom i)
            _ = Fintype.card S.Variable * d := by simp
            _ ≤ c := Nat.mul_le_mul_right d hn
        have hkey (p : O.primes) : p.val < m := by
          have hp : p.val ∣ m - 1 := FieldArithmetic.groupedPrime_dvd _ data.validArity p
          exact (Nat.le_of_dvd (by have := data.validArity; omega) hp).trans_lt (by
            have := data.validArity
            omega)
        have hg := fixedPrimeCount O m hkey
        have hd (p : O.primes) : O.dimension p ≤ c := (dimension_le_coordinates O p).trans hc
        have hheader : (encodeSpace O).length ≤ header :=
          headerBound O m m c hg (fun p => (hkey p).le) hd
        have hquotient : (quotientWord S Q P).length ≤ q := by
          change (encodeQuotients O (quotientOwners (Q := Q) S P) (quotientValues S Q P)).length ≤ q
          have howners := flatMap_length_le (MembershipQuerySpec.coordinates O)
            (fun i => unary (quotientOwners (Q := Q) S P i).val) (n + 1) (fun i _ => by
              have h := (quotientOwners (Q := Q) S P i).isLt
              simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
              omega)
          rw [coordinates_length] at howners
          have hv (i : Fin (Fintype.card S.Variable)) :
              (encodeList (fun x => encodeVector x) (quotientValues S Q P i)).length ≤
                1 + d * (v + 1) := by
            have h := encodeList_length_le (quotientValues S Q P i)
              (fun x => encodeVector x) v (fun x _ => vectorBound x m m c hg (fun p => (hkey p).le) hd)
            refine h.trans ?_
            apply Nat.add_le_add_left
            apply Nat.mul_le_mul_right
            simpa [AffineChartWordsSpec.quotientValues, Frame.values] using hdom (AffineChartWordsSpec.variableOrder S i)
          have hall := flatMap_length_le (List.finRange (Fintype.card S.Variable)) _
            (1 + d * (v + 1)) (fun i _ => hv i)
          simp only [List.length_finRange] at hall
          have howners' := howners.trans (Nat.mul_le_mul_right (n + 1) hc)
          have hall' := hall.trans (Nat.mul_le_mul_right (1 + d * (v + 1)) hn)
          simp only [AffineChartWordsSpec.encodeQuotients, List.length_append, unary,
            List.length_replicate, List.length_singleton] at howners' hall' ⊢
          dsimp only [q, c] at howners' ⊢
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hheader (by omega)) howners') hall'
        let localRows : List (ScopeRows O) := S.tables.map fun (T : ExplicitTable S.D) =>
          @ScopeRows.mk O (scopeCoordinates P T.scope)
            ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
              (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
        have hrows :
            (encodeList (fun (T : ScopeRows O) => encodeSelected O T.selected ++
              encodeList (fun x => encodeVector x) T.rows) localRows).length ≤ tables := by
          have h := encodeList_length_le localRows (fun (T : ScopeRows O) =>
            encodeSelected O T.selected ++ encodeList (fun x => encodeVector x) T.rows)
            (c + 1 + (max 1 d) ^ k * (v + 1)) (by
              intro T hT
              obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hT
              have hlen :
                  ((scopeQuotientRows Q P R).toList.mergeSort
                    (fun x y => !(List.lex (encodeVector y) (encodeVector x)))).length ≤
                    (max 1 d) ^ k := by
                rw [(List.mergeSort_perm _ _).length_eq, Finset.length_toList]
                exact Finset.card_image_le.trans (scopeRowCount S R k (hparse.2 R hR))
              have hl := encodeList_length_le
                ((scopeQuotientRows Q P R).toList.mergeSort
                  (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
                (fun x => encodeVector x) v (by
                intro x _
                apply vectorBound x m m c hg (fun p => (hkey p).le)
                intro p
                change (blockCoordinates O (scopeCoordinates P R.scope) p).card ≤ c
                exact (Finset.card_le_univ _).trans (by simpa using hd p))
              have hmask : (encodeSelected O (scopeCoordinates P R.scope)).length ≤ c := by
                simpa [encodeSelected, coordinates_length] using hc
              have hh := hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (v + 1) hlen) 1)
              rw [List.length_append]
              exact (Nat.add_le_add hmask hh).trans (by omega))
          simp only [localRows, List.length_map] at h
          exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1)
        change (true :: pairWords (quotientWord S Q P)
          (unary 6 ++ encodeSpace O ++ encodeList (fun (T : ScopeRows O) =>
            encodeSelected O T.selected ++ encodeList (fun x => encodeVector x) T.rows) localRows)).length ≤ _
        rw [List.length_cons, pairWords_length]
        simp only [List.length_append, unary, List.length_replicate, List.length_singleton,
          initialWordBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one]
        change (2 * (quotientWord S Q P).length + 1 + (7 + (encodeSpace O).length +
          (encodeList (fun (T : ScopeRows O) => encodeSelected O T.selected ++
            encodeList (fun x => encodeVector x) T.rows) localRows).length) + 1) ≤
          2 + 2 * q + 7 + header + tables
        have hqpart := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hquotient) 1
        have htablepart := Nat.add_le_add (Nat.add_le_add_left hheader 7) hrows
        have htot := Nat.add_le_add_right (Nat.add_le_add hqpart htablepart) 1
        omega
    · simp

theorem setupWordSize : SetupWordSize (w := w) := by
  intro data number
  refine ⟨initialWordBound m (Fintype.card A) data.arityBound + X + C 6, fun input => ⟨?_, ?_, ?_⟩⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (prepareInitial_length data number input).trans (by omega)
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (eliminateInitial_length m input).trans (by omega)
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact (materializeInitialChart_length m input).trans (by omega)

end InitialSetupSize



section RefinementWordSize

open AffineChartWordsSpec
open FieldArithmeticSpec (encodeList)
open TimeModelSpec (unary pairWords unpairWords)
open private refinementBlocks from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords

private theorem pairPart_lengths {w a b : Word} (h : unpairWords w = some (a, b)) :
    a.length ≤ w.length ∧ b.length ≤ w.length := by
  have hw := (TopicsUA.CSP.unpairWords_exact _ _ _).mp h
  rw [← hw, pairWords_length]
  omega

private theorem chartPart_lengths {m : Nat} {ambient parameter : SpaceHeader} {w : Word}
    {dense : List (List (List Nat))}
    (h : readChartWord m ambient w = some (parameter, dense)) :
    (writeSpaceHeader parameter).length ≤ w.length ∧ (writeDenseBlocks dense).length ≤ w.length := by
  rw [readChartWord_splits h, pairWords_length]
  omega

private theorem flatMapBits_length_le {α : Type} (f : α → Word) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))) |>.trans_eq (Nat.add_comm ..)

private theorem flatMapBits_entry_le {α : Type} (f : α → Word) {xs : List α} {x : α}
    (h : x ∈ xs) : (f x).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp at h
  | cons y xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatMap_cons, List.length_append]
    rcases h with rfl | h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem blockWidth_length_le (s : SpaceHeader) (p : Nat) :
    blockWidth s p ≤ (writeSpaceHeader s).length := by
  cases h : s.find? (fun pn => pn.1 == p) with
  | none => simp [blockWidth, h]
  | some b =>
    have hb := flatMapBits_entry_le
      (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) (List.mem_of_find?_eq_some h)
    simp only [blockWidth, h, Option.map_some, Option.getD_some]
    simp only [writeSpaceHeader, encodeList, List.length_append, unary, List.length_replicate,
      List.length_singleton] at hb ⊢
    omega

private theorem header_count_le (s : SpaceHeader) : s.length ≤ (writeSpaceHeader s).length := by
  simp only [writeSpaceHeader, encodeList, List.length_append, unary, List.length_replicate,
    List.length_singleton]
  omega

private theorem dimensionWords_length_le (ambient parameter : SpaceHeader) (n : Nat)
    (hq : (writeSpaceHeader ambient).length ≤ n)
    (hp : (writeSpaceHeader parameter).length ≤ n) :
    (ambient.flatMap (fun p => unary (blockWidth parameter p.1))).length ≤ n * (n + 1) := by
  refine (flatMapBits_length_le _ ambient (n + 1) ?_).trans
    (Nat.mul_le_mul_right (n + 1) ((header_count_le ambient).trans hq))
  intro p _
  have h := (blockWidth_length_le parameter p.1).trans hp
  simpa [unary] using Nat.add_le_add_right h 1

private theorem alignedDense_length_le (ambient parameter : SpaceHeader)
    (blocks : List (List (List Nat))) (n : Nat)
    (ha : (writeSpaceHeader ambient).length ≤ n) (hb : (writeDenseBlocks blocks).length ≤ n) :
    (writeDenseBlocks (refinementBlocks ambient parameter blocks)).length ≤ n * n := by
  let f := fun pn : Nat × Nat =>
    (( (parameter.zip blocks).find? fun r => r.1.1 == pn.1).map Prod.snd).getD []
  change (writeDenseBlocks (ambient.map f)).length ≤ n * n
  rw [writeDenseBlocks, List.flatMap_map]
  refine (flatMapBits_length_le _ ambient n ?_).trans
    (Nat.mul_le_mul_right n ((header_count_le ambient).trans ha))
  intro p _
  cases h : (parameter.zip blocks).find? (fun r => r.1.1 == p.1) with
  | none => simp [f, h, writeVectorBlocks]
  | some entry =>
    have hm := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
    simpa [f, h] using (flatMapBits_entry_le writeVectorBlocks hm).trans hb

private theorem optionOutput_length_le {output : Option Word} {bound : Nat}
    (h : ∀ w, output = some w → w.length ≤ bound) :
    (output.getD []).length ≤ bound := by
  cases output with
  | none => simp
  | some w => exact h w rfl


private theorem refinement_unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private def refinementSizeBound (n : Nat) : Nat := 10 * (n + 1)^2

private theorem refinementSize_components (n : Nat) :
    n ≤ (n + 1)^2 ∧ 1 ≤ (n + 1)^2 ∧ n * (n + 1) ≤ (n + 1)^2 ∧ n * n ≤ (n + 1)^2 := by
  rw [pow_two]
  have hN : n * (n + 1) ≤ (n + 1) * (n + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ n)
  have hn : n ≤ n * (n + 1) := by
    simpa using Nat.mul_le_mul_left n (Nat.succ_le_succ (Nat.zero_le n))
  have hPositive : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  exact ⟨hn.trans hN, hPositive, hN, (Nat.mul_le_mul_left n (Nat.le_succ n)).trans hN⟩

private theorem pullRequest_length (m : Nat) (input : Word) :
    (pullRequestWord m input).length ≤ refinementSizeBound input.length := by
  unfold pullRequestWord AffineChartWordsSpec.pullRequestWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨chart, eqWord⟩, hp, Q, hq, ⟨parameter, dense⟩, hc,
    ⟨row, tail⟩, he, h⟩ := h
  cases tail with
  | cons => contradiction
  | nil =>
    cases Option.some.inj h
    obtain ⟨hqsize, hsave⟩ := pairPart_lengths hf
    obtain ⟨hcsize, hesize⟩ := pairPart_lengths hp
    obtain ⟨hheader, hdense⟩ := chartPart_lengths hc
    have hqheader := (quotientHeader_length_le hq).trans hqsize
    have hwidth := dimensionWords_length_le Q.space parameter input.length hqheader
      (hheader.trans (hcsize.trans hsave))
    have hdense := hdense.trans (hcsize.trans hsave)
    have hrow := readEquationWord_splits he
    simp only [List.append_nil] at hrow
    have hrowLen : row.length ≤ input.length := hrow ▸ hesize.trans hsave
    simp only [List.length_append, refinement_unary_length, refinementSizeBound]
    obtain ⟨hN, hOne, hProd, hSquare⟩ := refinementSize_components input.length
    omega

private theorem composeRequest_length (m : Nat) (input : Word) :
    (composeRequestWord m input).length ≤ refinementSizeBound input.length := by
  unfold composeRequestWord AffineChartWordsSpec.composeRequestWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨chart, result⟩, hp, Q, hq, ⟨parameter, oldDense⟩, hc, h⟩ := h
  rcases result with _ | ⟨head, tail⟩
  · contradiction
  cases head <;> try contradiction
  rcases tail with _ | ⟨head, bits⟩
  · contradiction
  cases head <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨newParameter, denseBits⟩, hchart, ⟨newDense, tail⟩, hd, h⟩ := h
  cases tail with
  | cons => contradiction
  | nil =>
    cases Option.some.inj h
    obtain ⟨hqsize, hsaved⟩ := pairPart_lengths hf
    obtain ⟨hcsize, hrsize⟩ := pairPart_lengths hp
    obtain ⟨hheader, holdDense⟩ := chartPart_lengths hc
    obtain ⟨hnewHeader, hnewDense⟩ := readEliminationChart_bounds hchart
    have hqheader := (quotientHeader_length_le hq).trans hqsize
    have hold := hheader.trans (hcsize.trans hsaved)
    have hnew := hnewHeader.trans hold
    have hwidth₁ := dimensionWords_length_le Q.space parameter input.length hqheader hold
    have hwidth₂ := dimensionWords_length_le Q.space newParameter input.length hqheader hnew
    have hOldLen := holdDense.trans (hcsize.trans hsaved)
    have hdense := readDenseBlocks_splits hd
    simp only [List.append_nil] at hdense
    have hDenseInput : (writeDenseBlocks newDense).length ≤ input.length := by
      rw [← hdense]
      apply hnewDense.trans
      simp only [List.length_cons] at hrsize
      omega
    have hAligned := alignedDense_length_le Q.space parameter newDense input.length hqheader hDenseInput
    simp only [List.length_append, refinement_unary_length, refinementSizeBound]
    obtain ⟨hN, hOne, hProd, hSquare⟩ := refinementSize_components input.length
    omega

private theorem storeComposition_length (m : Nat) (input : Word) :
    (storeCompositionWord m input).length ≤ refinementSizeBound input.length := by
  unfold storeCompositionWord AffineChartWordsSpec.storeCompositionWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨chart, replies⟩, hp, ⟨elimination, composition⟩, hr,
    Q, hq, ⟨parameter, dense⟩, hc, h⟩ := h
  rcases elimination with _ | ⟨head, tail⟩
  · contradiction
  cases head <;> try contradiction
  rcases tail with _ | ⟨head, bits⟩
  · contradiction
  cases head <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨newParameter, denseBits⟩, hchart, h⟩ := h
  rcases composition with _ | ⟨head, newDense⟩
  · contradiction
  cases head <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨newBlocks, tail⟩, hd, h⟩ := h
  cases tail with
  | cons => contradiction
  | nil =>
    cases Option.some.inj h
    obtain ⟨hqsize, hsaved⟩ := pairPart_lengths hf
    obtain ⟨hcsize, hrsize⟩ := pairPart_lengths hp
    obtain ⟨hElLen, hCompLen⟩ := pairPart_lengths hr
    obtain ⟨hheader, holdDense⟩ := chartPart_lengths hc
    obtain ⟨hnewHeader, hnewDense⟩ := readEliminationChart_bounds hchart
    have hNewLen := hnewHeader.trans (hheader.trans (hcsize.trans hsaved))
    simp only [List.length_cons] at hCompLen
    have hCompLen := hCompLen.trans (hrsize.trans hsaved)
    rw [pairWords_length, refinementSizeBound]
    obtain ⟨hN, hOne, hProd, hSquare⟩ := refinementSize_components input.length
    omega

private theorem decodedReply_length {space : SpaceHeader} {record row : Word}
    (h : decodeRefinementReply space record = some row) : row.length ≤ record.length := by
  unfold decodeRefinementReply at h
  rcases record with _ | ⟨b, bits⟩
  · contradiction
  cases b <;> try contradiction
  obtain ⟨⟨row', tail⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    have he := readEquationWord_splits hr
    simp only [List.append_nil] at he
    change some row' = some row at h
    obtain rfl := Option.some.inj h
    rw [he, List.length_cons]
    exact Nat.le_succ _

private theorem decodedReplies_length {space : SpaceHeader} {records rows : List Word}
    (h : records.mapM (decodeRefinementReply space) = some rows) :
    (encodeList id rows).length ≤ (FrameWordScansSpec.writeCounted records).length := by
  induction records generalizing rows with
  | nil =>
    change some [] = some rows at h
    obtain rfl := Option.some.inj h
    rfl
  | cons record records ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨row, hr, rows', he, h⟩ := h
    change some (row :: rows') = some rows at h
    obtain rfl := Option.some.inj h
    have hrow := decodedReply_length hr
    have hrest := ih he
    simp only [encodeList, FrameWordScansSpec.writeCounted, List.length_append,
      List.length_cons, List.flatMap_cons, id_eq, refinement_unary_length, pairWords_length,
      List.length_nil] at hrest ⊢
    omega

private theorem refinementEliminate_length (m : Nat) (input : Word) :
    (refinementEliminateWord m input).length ≤ refinementSizeBound input.length := by
  unfold refinementEliminateWord AffineChartWordsSpec.refinementEliminateWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨header, replies⟩, hp, ⟨space, ending⟩, hs, h⟩ := h
  cases ending with
  | cons => contradiction
  | nil =>
    obtain ⟨⟨records, tail⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    cases tail with
    | cons => contradiction
    | nil =>
      change ((records.mapM (decodeRefinementReply space)).bind
        (fun rows => some (unary 4 ++ writeSpaceHeader space ++ encodeList id rows))) =
        some output at h
      obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      have hheader := readSpaceHeader_splits hs
      have hreplies := FrameWordScans.codec.2.1 replies records [] hr
      simp only [List.append_nil] at hheader hreplies
      obtain ⟨hheadLen, hrepLen⟩ := pairPart_lengths hp
      have hreadRows := decodedReplies_length hrows
      rw [hheader] at hheadLen
      rw [hreplies] at hrepLen
      simp only [List.length_append, refinement_unary_length, refinementSizeBound]
      obtain ⟨hN, hOne, _, _⟩ := refinementSize_components input.length
      omega

theorem refinementWordSize : RefinementWordSize := by
  intro m hm
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1)^2, fun input => ?_⟩
  simpa [refinementSizeBound] using
    (show _ ∧ _ ∧ _ ∧ _ from
      ⟨pullRequest_length m input, refinementEliminate_length m input,
        composeRequest_length m input, storeComposition_length m input⟩)

end RefinementWordSize


section FrameSetupTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec FiniteDecisionSpec
open WalksSpec (domainAlgebras)
open FrameEncodingSpec (SameFrame)
open private productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
open private mem_productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem setup_admissible_changeOfVariables (data : FixedData w)
    {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
    (hd : ∀ x, T.domains (e x) = S.domains x) :
    (∀ x, (S.domains x).Nonempty ∧ (lookupQuotient data.quotient (S.domains x)).isSome = true) ↔
    (∀ y, (T.domains y).Nonempty ∧ (lookupQuotient data.quotient (T.domains y)).isSome = true) := by
  constructor
  · intro hs y
    obtain ⟨x, rfl⟩ := e.surjective y
    refine ⟨hd x ▸ (hs x).1, ?_⟩
    rw [congrArg (fun U => (lookupQuotient data.quotient U).isSome) (hd x)]
    exact (hs x).2
  · intro ht x
    refine ⟨hd x ▸ (ht (e x)).1, ?_⟩
    rw [← congrArg (fun U => (lookupQuotient data.quotient U).isSome) (hd x)]
    exact (ht (e x)).2

/-- Domain validation and quotient availability are invariant under the increasing
bijection used when decoding a canonical frame. -/
theorem initialSetup_isSome_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (hs : SameFrame S T) : (initialSetup data S).isSome = (initialSetup data T).isSome := by
  have hsetup (R : Frame.{u,0} w) : (initialSetup data R).isSome = true ↔
      ∀ x, (R.domains x).Nonempty ∧ (lookupQuotient data.quotient (R.domains x)).isSome = true := by
    unfold AffineChartWordsSpec.initialSetup getQuotients
    by_cases hDom : ∀ x, (R.domains x).Nonempty
    · rw [ite_eq_left hDom]
      have hr : (∀ x, (R.domains x).Nonempty ∧
          (lookupQuotient data.quotient (R.domains x)).isSome = true) ↔
          (∀ x, (lookupQuotient data.quotient (R.domains x)).isSome = true) :=
        ⟨fun h x => (h x).2, fun h x => ⟨hDom x, h x⟩⟩
      rw [hr]
      by_cases h : ∀ x, (lookupQuotient data.quotient (R.domains x)).isSome = true <;> simp [h]
    · rw [ite_eq_right hDom]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => hDom (fun x => (h x).1)
  obtain ⟨e, hd, _⟩ := hs
  exact Bool.eq_iff_iff.mpr ((hsetup S).trans
    ((setup_admissible_changeOfVariables data e hd).trans (hsetup T).symm))

/-- Taking the product space discards the proof and operation data of each
successful dictionary lookup. -/
private theorem quotientSpace_lookup (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (x : S.Variable) :
    (lookupQuotient data.quotient (S.domains x)).map QuotientData.space = some (Q x).space := by
  unfold getQuotients at hQ
  split at hQ
  · rename_i h
    cases hQ
    exact Option.map_eq_some_iff.mpr ⟨_, (Option.some_get (h x)).symm, rfl⟩
  · cases hQ

private theorem quotientSpaces_sameFrame (data : FixedData w)
    {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
    (hd : ∀ x, T.domains (e x) = S.domains x)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R) :
    ∀ x, (Q x).space = (R (e x)).space := by
  intro x
  apply Option.some.inj
  rw [← quotientSpace_lookup data S Q hQ x, ← quotientSpace_lookup data T R hR (e x), hd]

variable {V : Type v} [Fintype V] [LinearOrder V]

private def primeTrace (G : V → PrimeLinearSpace m) : List Nat :=
  (productCoordinateList G).map fun c => c.2.1.val

private theorem primeTrace_order (G : V → PrimeLinearSpace m) :
    primeTrace G = (Finset.univ : Finset V).sort.flatMap (fun x =>
      (MembershipQuerySpec.coordinates (G x).toPrimeSpace).map (fun c => c.1.val)) := by
  simp [primeTrace, productCoordinateList, List.map_flatMap, List.map_map, Function.comp_def]

private theorem projected_header_of_primeTrace (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) :
    spaceHeaderOf (groupQuotients G hm).space.toPrimeSpace =
      (primeTrace G).toFinset.sort.map (fun p => (p, (primeTrace G).count p)) := by
  let cs := productCoordinateList G
  let ps := (primeTrace G).toFinset
  let f : (Σ x : V, (G x).Coordinate) → Nat := fun c => c.2.1.val
  let key : (Σ x : V, (G x).Coordinate) → ps := fun c =>
    ⟨f c, List.mem_toFinset.mpr (List.mem_map_of_mem (by
      exact mem_productCoordinateList G c))⟩
  change ((Finset.univ : Finset ps).sort (· ≤ ·)).map
    (fun p => (p.val, (cs.filter (fun c => decide (key c = p))).length)) =
      ps.sort.map (fun p => (p, (cs.map f).count p))
  have hsort : ((Finset.univ : Finset ps).sort (· ≤ ·)).map Subtype.val = ps.sort (· ≤ ·) := by
    let emb : ps ↪ Nat := Function.Embedding.subtype _
    have hm : (Finset.univ : Finset ps).map emb = ps := by
      ext a
      simp [emb, Finset.mem_map]
    change ((Finset.univ : Finset ps).sort (· ≤ ·)).map emb = _
    rw [Finset.map_sort emb Finset.univ (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl), hm]
  rw [← hsort, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and, List.count_eq_countP,
    List.countP_eq_length_filter, List.filter_map, List.length_map]
  apply congrArg (fun pred => (cs.filter pred).length)
  funext c
  have hk : key c = p ↔ f c = p.val := Subtype.ext_iff
  by_cases h : f c = p.val
  · simp [h, hk.mpr h]
  · simp [h, mt hk.mp h]

/-- Successful quotient lookup on order-equivalent frames yields the same
ordered prime headers after grouping. -/
theorem initialSpaceHeader_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (hs : SameFrame S T) (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R) :
    spaceHeaderOf (groupQuotients (fun x => (Q x).space) data.validArity).space.toPrimeSpace =
      spaceHeaderOf (groupQuotients (fun y => (R y).space) data.validArity).space.toPrimeSpace := by
  obtain ⟨e, hd, _⟩ := hs
  have hv : S.vars.map e = T.vars := by
    change ((Finset.univ : Finset S.Variable).sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
    rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm), Finset.map_univ_equiv]
    rfl
  have hTrace : primeTrace (fun x => (Q x).space) = primeTrace (fun y => (R y).space) := by
    rw [primeTrace_order, primeTrace_order]
    change (S.vars.flatMap _) = T.vars.flatMap _
    rw [← hv, List.flatMap_map]
    apply congrArg (fun f => S.vars.flatMap f)
    funext x
    exact congrArg (fun P : PrimeLinearSpace m =>
      (MembershipQuerySpec.coordinates P.toPrimeSpace).map (fun c => c.1.val))
      (quotientSpaces_sameFrame data e hd Q R hQ hR x)
  rw [projected_header_of_primeTrace, projected_header_of_primeTrace, hTrace]

end FrameSetupTransport


section OrderedCoordinates

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open private productCoordinateList mem_productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

variable {m : Nat} {V W : Type v} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]

private def coordinateCast {P R : PrimeLinearSpace m} (h : P = R) :
    P.Coordinate ≃ R.Coordinate :=
  Equiv.cast (congrArg (fun G : PrimeLinearSpace m => G.Coordinate) h)

private theorem coordinateCast_prime {P R : PrimeLinearSpace m} (h : P = R) (c : P.Coordinate) :
    (coordinateCast h c).1.val = c.1.val := by
  cases h
  rfl

private theorem coordinateCast_order {P R : PrimeLinearSpace m} (h : P = R) :
    (MembershipQuerySpec.coordinates P.toPrimeSpace).map (coordinateCast h) =
      MembershipQuerySpec.coordinates R.toPrimeSpace := by
  cases h
  simp [coordinateCast]

private def relabelCoordinates {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) :
    (Σ x : V, (G x).Coordinate) ≃ (Σ y : W, (H y).Coordinate) :=
  Equiv.sigmaCongr e.toEquiv (fun x => coordinateCast (h x))

omit [Fintype V] [Fintype W] in
private theorem relabelCoordinates_prime {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) (c : Σ x : V, (G x).Coordinate) :
    (relabelCoordinates e h c).2.1.val = c.2.1.val := by
  exact coordinateCast_prime (h c.1) c.2

/-- The exact coordinate order before prime grouping is preserved by ordered
renaming of variables and their pointwise quotient spaces. -/
private theorem productCoordinateList_relabel {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) :
    (productCoordinateList G).map (relabelCoordinates e h) = productCoordinateList H := by
  have hvars : ((Finset.univ : Finset V).sort (· ≤ ·)).map e =
      (Finset.univ : Finset W).sort (· ≤ ·) := by
    change ((Finset.univ : Finset V).sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
    rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm), Finset.map_univ_equiv]
  unfold productCoordinateList
  rw [← hvars, List.map_flatMap, List.flatMap_map]
  apply congrArg (fun f => ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap f)
  funext x
  rw [← coordinateCast_order (h x), List.map_map, List.map_map]
  rfl

/-- Per-prime filtering preserves that same list order. This is the order
assigned to the global scalar coordinate ordinals by groupQuotients. -/
private theorem groupedCoordinateList_relabel {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) (prime : Nat) :
    (((productCoordinateList G).filter (fun c => c.2.1.val == prime)).map (relabelCoordinates e h)) =
      (productCoordinateList H).filter (fun c => c.2.1.val == prime) := by
  rw [← productCoordinateList_relabel e h, List.filter_map]
  apply congrArg (fun f => ((productCoordinateList G).filter f).map (relabelCoordinates e h))
  funext c
  simp [relabelCoordinates_prime]

/-- The grouped coordinate is the indexed element of the ordered block list. -/
private theorem groupedCoordinates_getElem? (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (p : (groupQuotients G hm).space.primes)
    (i : Fin ((groupQuotients G hm).space.dimension p)) :
    ((productCoordinateList G).filter (fun c => c.2.1.val == p.val))[i.val]? =
      some ((groupQuotients G hm).coordinates ⟨p, i⟩) := by
  let key (c : Σ x : V, (G x).Coordinate) : (groupQuotients G hm).space.primes :=
    ⟨c.2.1.val, List.mem_toFinset.mpr (List.mem_map_of_mem (mem_productCoordinateList G c))⟩
  have hEq : (fun c : Σ x : V, (G x).Coordinate => c.2.1.val == p.val) =
      fun c => decide (key c = p) := by
    funext c
    have hp : key c = p ↔ c.2.1.val = p.val := Subtype.ext_iff
    by_cases h : c.2.1.val = p.val
    · simp [h, hp.mpr h]
    · simp [h, mt hp.mp h]
  have hi : i.val < ((productCoordinateList G).filter (fun c => decide (key c = p))).length :=
    i.isLt
  rw [hEq, List.getElem?_eq_getElem hi]
  rfl

private theorem groupedCoordinates_relabel {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) (hm : 3 ≤ m)
    (p : (groupQuotients G hm).space.primes) (q : (groupQuotients H hm).space.primes)
    (i : Fin ((groupQuotients G hm).space.dimension p))
    (j : Fin ((groupQuotients H hm).space.dimension q))
    (hp : p.val = q.val) (hi : i.val = j.val) :
    relabelCoordinates e h ((groupQuotients G hm).coordinates ⟨p, i⟩) =
      (groupQuotients H hm).coordinates ⟨q, j⟩ := by
  have hb := groupedCoordinateList_relabel e h p.val
  rw [hp] at hb
  have hc := congrArg (fun l : List (Σ y : W, (H y).Coordinate) => l[j.val]?) hb
  rw [← hi, List.getElem?_map, ← hp, groupedCoordinates_getElem? G hm p i] at hc
  rw [hi, hp, groupedCoordinates_getElem? H hm q j] at hc
  exact Option.some.inj hc

end OrderedCoordinates


section CoordinatePayloads

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FiniteDecisionSpec FieldArithmeticSpec
open FrameEncodingSpec (SameFrame)
open WalksSpec (domainAlgebras)
open private FrameEncoding.sort_univ_map FrameEncoding.idxOf_map
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem coordinates_map_shape_congr {X : Type*} (P R : PrimeSpace)
    {ps : List P.primes} {rs : List R.primes}
    (hshape : ps.map (fun p => (p.val, P.dimension p)) =
      rs.map (fun p => (p.val, R.dimension p)))
    (f : P.Coordinate → X) (g : R.Coordinate → X)
    (hfg : ∀ (p : P.primes) (r : R.primes) (i : Fin (P.dimension p)) (j : Fin (R.dimension r)),
      p.val = r.val → i.val = j.val → f ⟨p, i⟩ = g ⟨r, j⟩) :
    ps.flatMap (fun p => (List.finRange (P.dimension p)).map (fun i => f ⟨p, i⟩)) =
      rs.flatMap (fun r => (List.finRange (R.dimension r)).map (fun j => g ⟨r, j⟩)) := by
  induction ps generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs => simp at hshape
  | cons p ps ih =>
    cases rs with
    | nil => simp at hshape
    | cons r rs =>
      obtain ⟨hp, hrest⟩ := List.cons.inj hshape
      have he : p.val = r.val := congrArg Prod.fst hp
      have hd : P.dimension p = R.dimension r := congrArg Prod.snd hp
      have hm : (List.finRange (P.dimension p)).map (Fin.cast hd) =
          List.finRange (R.dimension r) := by
        generalize P.dimension p = a at hd ⊢
        generalize R.dimension r = b at hd ⊢
        subst b
        simp
      simp only [List.flatMap_cons, ih hrest]
      apply congrArg (· ++ rs.flatMap fun r => (List.finRange (R.dimension r)).map
        (fun j => g ⟨r, j⟩))
      rw [← hm, List.map_map]
      apply List.map_congr_left
      intro i _
      exact hfg p r i (Fin.cast hd i) he rfl

private theorem coordinates_payload_congr {X : Type*} (P R : PrimeSpace)
    (hshape : spaceHeaderOf P = spaceHeaderOf R)
    (f : P.Coordinate → X) (g : R.Coordinate → X)
    (hfg : ∀ (p : P.primes) (r : R.primes) (i : Fin (P.dimension p)) (j : Fin (R.dimension r)),
      p.val = r.val → i.val = j.val → f ⟨p, i⟩ = g ⟨r, j⟩) :
    (MembershipQuerySpec.coordinates P).map f = (MembershipQuerySpec.coordinates R).map g := by
  simp only [MembershipQuerySpec.coordinates, List.map_flatMap, List.map_map, Function.comp_def]
  exact coordinates_map_shape_congr P R hshape f g hfg

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem variableOrder_idx (S : Frame.{u,0} w) (x : S.Variable) :
    ((variableOrder S).symm x).val = S.vars.idxOf x := by
  change ((Finset.univ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_univ _⟩).val = _
  exact Finset.orderIsoOfFin_symm_apply _ _ _

/-- The serialized owner ordinal of each grouped coordinate is preserved by
the increasing variable renaming performed by the frame decoder. -/
theorem initialOwners_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (hs : SameFrame S T) (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := Q) S P c).val) =
      (MembershipQuerySpec.coordinates P'.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := R) T P' c).val) := by
  intro P P'
  have hShape := initialSpaceHeader_sameFrame data hs Q R hQ hR
  obtain ⟨e, hd, _⟩ := hs
  apply coordinates_payload_congr _ _ hShape
  intro p q i j hp hi
  have hCoord := groupedCoordinates_relabel e (quotientSpaces_sameFrame data e hd Q R hQ hR)
    data.validArity p q i j hp hi
  have hVar : e (P.coordinates ⟨p, i⟩).1 = (P'.coordinates ⟨q, j⟩).1 :=
    congrArg Sigma.fst hCoord
  have hOrd : S.vars.map e = T.vars := FrameEncoding.sort_univ_map e
  change ((variableOrder S).symm (P.coordinates ⟨p, i⟩).1).val =
    ((variableOrder T).symm (P'.coordinates ⟨q, j⟩).1).val
  rw [variableOrder_idx, variableOrder_idx]
  rw [← hVar, ← hOrd, FrameEncoding.idxOf_map _ e.injective]

/-- Each canonical scope mask is preserved under the same increasing renaming,
including tables with no used quotient coordinates. -/
theorem initialScopeMask_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (ht : List.Forall₂ (fun U V =>
      (U.scope.sort (· ≤ ·)).map e = V.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey U)).2 = (ofLex (tableKey V)).2) S.tables T.tables)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    (s : Finset S.Variable) (t : Finset T.Variable) (hst : ∀ x, e x ∈ t ↔ x ∈ s) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    encodeSelected P.space.toPrimeSpace (scopeCoordinates P s) =
      encodeSelected P'.space.toPrimeSpace (scopeCoordinates P' t) := by
  intro P P'
  have hShape := initialSpaceHeader_sameFrame data ⟨e, hd, ht⟩ Q R hQ hR
  unfold encodeSelected
  apply coordinates_payload_congr _ _ hShape
  intro p q i j hp hi
  have hCoord := groupedCoordinates_relabel e (quotientSpaces_sameFrame data e hd Q R hQ hR)
    data.validArity p q i j hp hi
  have hVar : e (P.coordinates ⟨p, i⟩).1 = (P'.coordinates ⟨q, j⟩).1 :=
    congrArg Sigma.fst hCoord
  apply Bool.decide_congr
  change (⟨p, i⟩ : P.space.Coordinate) ∈ scopeCoordinates P s ↔
    (⟨q, j⟩ : P'.space.Coordinate) ∈ scopeCoordinates P' t
  simp only [scopeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hVar, hst]

end CoordinatePayloads


section LocalScalarTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def localScalar (data : FixedData w) (U : Finset A) (a : A) (p i : Nat) : Option Nat :=
  match lookupQuotient data.quotient U with
  | none => none
  | some entry =>
    if ha : a ∈ U then
      if hp : p ∈ entry.space.primes then
        if hi : i < entry.space.dimension ⟨p, hp⟩ then
          some ((entry.value ⟨a, ha⟩ ⟨p, hp⟩ ⟨i, hi⟩).val)
        else none
      else none
    else none

private theorem localScalar_eq_lookup (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable)
    (a : S.D x) (p : (Q x).space.primes) (i : Fin ((Q x).space.dimension p)) :
    localScalar data (S.domains x) a.val p.val i.val =
      some (((quotientMap (Q x)).toFun a p i).val) := by
  unfold getQuotients at hQ
  split at hQ
  · rename_i h
    cases hQ
    let entry := (lookupQuotient data.quotient (S.domains x)).get (h x)
    have hEntry : lookupQuotient data.quotient (S.domains x) = some entry :=
      (Option.some_get (h x)).symm
    unfold localScalar
    rw [hEntry]
    have hp : p.val ∈ entry.space.primes := p.property
    have hi : i.val < entry.space.dimension ⟨p.val, hp⟩ := i.isLt
    simp only [dite_eq_left a.property, dite_eq_left hp, dite_eq_left hi]
    rfl
  · cases hQ

/-- Equal domain dictionaries and carrier values produce the same residue at
every matched coordinate, with no transport hypothesis on the algebra proofs. -/
private theorem localScalar_relabel (data : FixedData w)
    {S T : Frame.{u,0} w}
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    (x : S.Variable) (y : T.Variable) (hd : S.domains x = T.domains y)
    (a : S.D x) (b : T.D y) (ha : a.val = b.val)
    (p : (Q x).space.primes) (q : (R y).space.primes) (hp : p.val = q.val)
    (i : Fin ((Q x).space.dimension p)) (j : Fin ((R y).space.dimension q))
    (hi : i.val = j.val) :
    ((quotientMap (Q x)).toFun a p i).val = ((quotientMap (R y)).toFun b q j).val := by
  apply Option.some.inj
  rw [← localScalar_eq_lookup data S Q hQ, ← localScalar_eq_lookup data T R hR,
    ha, hp, hi]
  exact congrArg (fun U => localScalar data U b.val q.val j.val) hd

end LocalScalarTransport

section GroupedPointTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec AffineChartWordsSpec
open TimeModelSpec (unary)

variable {m : Nat} {V W : Type v} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]

private theorem coordinateCast_index {P R : PrimeLinearSpace m} (h : P = R) (c : P.Coordinate) :
    (coordinateCast h c).2.val = c.2.val := by
  cases h
  rfl

private theorem encodeVector_as_coordinates {P : PrimeSpace} (x : P.Point) :
    encodeVector x = ((MembershipQuerySpec.coordinates P).map
      (fun c => (x c.1 c.2).val)).flatMap unary := by
  simp [encodeVector, MembershipQuerySpec.coordinates, List.map_flatMap, List.map_map,
    List.flatMap_assoc, List.flatMap_map, Function.comp_def]

/-- A scalarwise equality in the local quotient coordinates induces equality
of the densely serialized global point in grouped order. -/
private theorem encodeGroupedPoint_relabel
    {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) (hm : 3 ≤ m)
    (hshape : spaceHeaderOf (groupQuotients G hm).space.toPrimeSpace =
      spaceHeaderOf (groupQuotients H hm).space.toPrimeSpace)
    (a : ∀ x, (G x).Point) (b : ∀ y, (H y).Point)
    (hLocal : ∀ (x : V) (p : (G x).primes) (q : (H (e x)).primes)
      (i : Fin ((G x).dimension p)) (j : Fin ((H (e x)).dimension q)),
      p.val = q.val → i.val = j.val → (a x p i).val = (b (e x) q j).val) :
    encodeVector ((groupQuotients G hm).coordinateIso a) =
      encodeVector ((groupQuotients H hm).coordinateIso b) := by
  let P := groupQuotients G hm
  let R := groupQuotients H hm
  rw [encodeVector_as_coordinates, encodeVector_as_coordinates]
  apply congrArg (List.flatMap unary)
  apply coordinates_payload_congr _ _ hshape
  intro p q i j hp hi
  let c : P.space.Coordinate := ⟨p, i⟩
  let d : R.space.Coordinate := ⟨q, j⟩
  change (P.coordinateIso a c.1 c.2).val = (R.coordinateIso b d.1 d.2).val
  rw [P.apply_coordinate, R.apply_coordinate, ZMod.ringEquivCongr_val, ZMod.ringEquivCongr_val]
  let x := (P.coordinates c).1
  let t := (P.coordinates c).2
  have hc := groupedCoordinates_relabel e h hm p q i j hp hi
  change ⟨e x, coordinateCast (h x) t⟩ = R.coordinates d at hc
  rw [← hc]
  exact hLocal x t.1 (coordinateCast (h x) t).1 t.2 (coordinateCast (h x) t).2
    (coordinateCast_prime (h x) t).symm (coordinateCast_index (h x) t).symm

end GroupedPointTransport

section QuotientWordTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra
open FrameEncodingSpec (SameFrame)
open private FrameEncoding.sort_univ_map FrameEncoding.valueEquiv
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem variableOrder_getElem? (S : Frame.{u,0} w) (i : Fin (Fintype.card S.Variable)) :
    S.vars[i.val]? = some (variableOrder S i) := by
  have hi : i.val < S.vars.length := by simpa only [Frame.vars, Finset.length_sort, Finset.card_univ] using i.isLt
  rw [List.getElem?_eq_getElem hi]
  congr 1

omit [Fintype A] [LinearOrder A] in
private theorem variableOrder_relabel {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
    (i : Fin (Fintype.card S.Variable)) (j : Fin (Fintype.card T.Variable))
    (h : i.val = j.val) : e (variableOrder S i) = variableOrder T j := by
  have hv : S.vars.map e = T.vars := FrameEncoding.sort_univ_map e
  have hi := congrArg (fun l : List T.Variable => l[j.val]?) hv
  rw [← h, List.getElem?_map, variableOrder_getElem? S i, h, variableOrder_getElem? T j] at hi
  exact Option.some.inj hi

private theorem serializeQuotientValues_relabel (data : FixedData w) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (ht : List.Forall₂ (fun U V =>
      (U.scope.sort (· ≤ ·)).map e = V.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey U)).2 = (ofLex (tableKey V)).2) S.tables T.tables)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    (i : Fin (Fintype.card S.Variable)) (j : Fin (Fintype.card T.Variable)) (hij : i.val = j.val) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    (quotientValues S Q P i).map (fun x => encodeVector x) =
      (quotientValues T R P' j).map (fun y => encodeVector y) := by
  intro P P'
  let f (x : S.Variable) (a : S.D x) : P.space.Point :=
    P.coordinateIso (Function.update 0 x ((quotientMap (Q x)).toFun a))
  let g (y : T.Variable) (a : T.D y) : P'.space.Point :=
    P'.coordinateIso (Function.update 0 y ((quotientMap (R y)).toFun a))
  change ((S.values (variableOrder S i)).map (f _)).map (fun x => encodeVector x) =
    ((T.values (variableOrder T j)).map (g _)).map (fun y => encodeVector y)
  have hValues (x : S.Variable) (y : T.Variable) (hxy : e x = y) :
      ((S.values x).map (f x)).map (fun t => encodeVector t) =
        ((T.values y).map (g y)).map (fun r => encodeVector r) := by
    subst y
    let equiv := FrameEncoding.valueEquiv e hd x
    have hList : (S.values x).map equiv = T.values (e x) := by
      change ((Finset.univ : Finset (S.D x)).sort (· ≤ ·)).map equiv.toEmbedding =
        (Finset.univ : Finset (T.D (e x))).sort (· ≤ ·)
      rw [Finset.map_sort equiv.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·)
        (fun _ _ _ _ => Iff.rfl), Finset.map_univ_equiv]
    rw [← hList, List.map_map, List.map_map, List.map_map]
    apply List.map_congr_left
    intro a _
    change encodeVector (f x a) = encodeVector (g (e x) (equiv a))
    change encodeVector (P.coordinateIso (Function.update 0 x ((quotientMap (Q x)).toFun a))) =
      encodeVector (P'.coordinateIso (Function.update 0 (e x) ((quotientMap (R (e x))).toFun (equiv a))))
    apply encodeGroupedPoint_relabel e (quotientSpaces_sameFrame data e hd Q R hQ hR)
      data.validArity (initialSpaceHeader_sameFrame data ⟨e, hd, ht⟩ Q R hQ hR)
    intro z p q s t hp hs
    by_cases hz : z = x
    · subst z
      rw [Function.update_self, Function.update_self]
      exact localScalar_relabel data Q R hQ hR x (e x) (hd x).symm a (equiv a) rfl p q hp s t hs
    · rw [Function.update_of_ne hz, Function.update_of_ne (fun he => hz (e.injective he))]
      simp
  exact hValues _ _ (variableOrder_relabel e i j hij)

/-- The complete grouped quotient word, including values in the original
variable/domain order, is stable under decoding to ordinal variables. -/
theorem quotientWord_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (hST : SameFrame S T)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    quotientWord S Q P = quotientWord T R P' := by
  intro P P'
  have hShape := initialSpaceHeader_sameFrame data hST Q R hQ hR
  have hOwners := initialOwners_sameFrame data hST Q R hQ hR
  obtain ⟨e, hd, ht⟩ := hST
  have hn : Fintype.card S.Variable = Fintype.card T.Variable := Fintype.card_congr e.toEquiv
  change AffineChartWordsSpec.encodeQuotients P.space.toPrimeSpace (quotientOwners (Q := Q) S P)
    (quotientValues S Q P) =
      AffineChartWordsSpec.encodeQuotients P'.space.toPrimeSpace (quotientOwners (Q := R) T P')
        (quotientValues T R P')
  unfold AffineChartWordsSpec.encodeQuotients
  have hSpace : encodeSpace P.space.toPrimeSpace = encodeSpace P'.space.toPrimeSpace :=
    (encodeSpace_eq _).trans ((congrArg writeSpaceHeader hShape).trans (encodeSpace_eq _).symm)
  have hu := congrArg TimeModelSpec.unary hn
  have hOwnerWords := congrArg (List.flatMap TimeModelSpec.unary) hOwners
  simp only [List.flatMap_map] at hOwnerWords
  apply congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append hSpace hu) hOwnerWords)
  have indices (a b : Nat) (h : a = b) : (List.finRange a).map (Fin.cast h) = List.finRange b := by
    subst b
    simp
  rw [← indices _ _ hn, List.flatMap_map]
  apply congrArg (fun f => (List.finRange (Fintype.card S.Variable)).flatMap f)
  funext i
  have hvalues := serializeQuotientValues_relabel data e hd ht Q R hQ hR i (Fin.cast hn i) rfl
  have henc {B : Type} (f : B → Word) (xs : List B) :
      encodeList f xs = encodeList id (xs.map f) := by
    simp [encodeList, List.flatMap_map]
  exact (henc _ _).trans ((congrArg (encodeList id) hvalues).trans ((henc _ _).symm))

end QuotientWordTransport

section EncodedFrameTransport

open AffineChartWordsSpec FiniteDecisionSpec
open FrameEncodingSpec (SameFrame frameWord)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Rejection of the parsed frame is exactly rejection of the original frame's
domain stage; canonical decoding only renames variables in the ordered list. -/
theorem prepareInitial_reject_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (hS : arityBounded data.arityBound S) :
    prepareInitial data number (frameWord number S) = [] ↔ initialSetup data S = none := by
  obtain ⟨T, hread, _, hST⟩ :=
    FrameEncoding.frameRoundTrip (w := w) number data.arityBound S hS
  simp only [AffineChartWordsSpec.prepareInitial, hread]
  have hak := initialSetup_isSome_sameFrame data hST
  cases hS : initialSetup data S <;> cases hT : initialSetup data T <;>
    simp_all [FrameWordScansSpec.reply]

/-- Once the successful payload is preserved by relabeling as well, the exact
canonical byte-word correspondence follows from the frame codec. -/
theorem prepareInitial_frame_exact_of_relabel
    (hrelabel : ∀ (data : FixedData w) (S T : Frame.{u,0} w), SameFrame S T →
      initialSetup data S = initialSetup data T) : PrepareInitialFrameExact (w := w) := by
  intro data number S hS
  obtain ⟨T, hread, _, hST⟩ :=
    FrameEncoding.frameRoundTrip (w := w) number data.arityBound S hS
  simp only [AffineChartWordsSpec.prepareInitial, hread]
  rw [hrelabel data S T hST]

end EncodedFrameTransport

section ScopeRowsTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open AffineChartWordsSpec FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra
open TimeModelSpec (unary)
open private FrameEncoding.TableMatch FrameEncoding.TableMatch.scope FrameEncoding.rowEquiv
  FrameEncoding.rowEquiv_val FrameEncoding.TableMatch.rows_map FrameEncoding.tableMatch_of_key
  FrameEncoding.forall₂_map_eq
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private ScopedInitialWords.LocalTableDictionary.encodeVector_injective
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedInitialWords

private theorem flatMap_filter_eq {X Y : Type*} (xs : List X) (p : X → Bool) (f : X → List Y) :
    (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih]

private theorem flatMap_eq_of_map_eq {X Y Z : Type*} (xs : List X) (ys : List Y)
    (f : X → List Z) (g : Y → List Z) (h : xs.map f = ys.map g) :
    xs.flatMap f = ys.flatMap g := by
  simpa [List.flatMap_map] using congrArg (List.flatMap id) h

private theorem encodeGroupedProjection_relabel {m : Nat} {V W : Type v}
    [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
    {G : V → PrimeLinearSpace m} {H : W → PrimeLinearSpace m}
    (e : V ≃o W) (h : ∀ x, G x = H (e x)) (hm : 3 ≤ m)
    (hshape : spaceHeaderOf (groupQuotients G hm).space.toPrimeSpace =
      spaceHeaderOf (groupQuotients H hm).space.toPrimeSpace)
    (s : Finset V) (t : Finset W) (hst : ∀ x, e x ∈ t ↔ x ∈ s)
    (a : ∀ x, (G x).Point) (b : ∀ y, (H y).Point)
    (hLocal : ∀ (x : V) (p : (G x).primes) (q : (H (e x)).primes)
      (i : Fin ((G x).dimension p)) (j : Fin ((H (e x)).dimension q)),
      p.val = q.val → i.val = j.val → (a x p i).val = (b (e x) q j).val) :
    let P := groupQuotients G hm
    let R := groupQuotients H hm
    encodeVector (project (scopeCoordinates P s) (P.coordinateIso a)) =
      encodeVector (project (scopeCoordinates R t) (R.coordinateIso b)) := by
  intro P R
  change ScopedFieldWordsSpec.encodeVector (project (scopeCoordinates P s) (P.coordinateIso a)) =
    ScopedFieldWordsSpec.encodeVector (project (scopeCoordinates R t) (R.coordinateIso b))
  rw [ScopedFieldWords.encodeProject_eq_filter, ScopedFieldWords.encodeProject_eq_filter,
    flatMap_filter_eq, flatMap_filter_eq]
  apply flatMap_eq_of_map_eq
  apply coordinates_payload_congr _ _ hshape
  intro p q i j hp hi
  let c : P.space.Coordinate := ⟨p, i⟩
  let d : R.space.Coordinate := ⟨q, j⟩
  change (if decide (c ∈ scopeCoordinates P s) then unary (P.coordinateIso a c.1 c.2).val else []) =
    (if decide (d ∈ scopeCoordinates R t) then unary (R.coordinateIso b d.1 d.2).val else [])
  let x := (P.coordinates c).1
  let u := (P.coordinates c).2
  have hc := groupedCoordinates_relabel e h hm p q i j hp hi
  change ⟨e x, coordinateCast (h x) u⟩ = R.coordinates d at hc
  have hs : c ∈ scopeCoordinates P s ↔ d ∈ scopeCoordinates R t := by
    simp only [scopeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hc]
    exact (hst x).symm
  have hv : (P.coordinateIso a c.1 c.2).val = (R.coordinateIso b d.1 d.2).val := by
    rw [P.apply_coordinate, R.apply_coordinate, ZMod.ringEquivCongr_val, ZMod.ringEquivCongr_val, ← hc]
    exact hLocal x u.1 (coordinateCast (h x) u).1 u.2 (coordinateCast (h x) u).2
      (coordinateCast_prime (h x) u).symm (coordinateCast_index (h x) u).symm
  rw [Bool.decide_congr hs, hv]

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem encodeScopeRow_relabel (data : FixedData w) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (ht : List.Forall₂ (fun U V =>
      (U.scope.sort (· ≤ ·)).map e = V.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey U)).2 = (ofLex (tableKey V)).2) S.tables T.tables)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    {U : ExplicitTable S.D} {V : ExplicitTable T.D}
    (hmatch : FrameEncoding.TableMatch e hd U V) (row : ScopeTuple S.D U.scope) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    let row' := FrameEncoding.rowEquiv e hd (FrameEncoding.TableMatch.scope hmatch) row
    encodeVector (project (scopeCoordinates P U.scope) (P.coordinateIso
      (extendScope U.scope (fun i => (quotientMap (Q i.val)).toFun (row i))))) =
      encodeVector (project (scopeCoordinates P' V.scope) (P'.coordinateIso
        (extendScope V.scope (fun i => (quotientMap (R i.val)).toFun (row' i))))) := by
  intro P P' row'
  apply encodeGroupedProjection_relabel e (quotientSpaces_sameFrame data e hd Q R hQ hR)
    data.validArity (initialSpaceHeader_sameFrame data ⟨e, hd, ht⟩ Q R hQ hR)
    U.scope V.scope (FrameEncoding.TableMatch.scope hmatch)
  intro x p q i j hp hi
  by_cases hx : x ∈ U.scope
  · have hy := ((FrameEncoding.TableMatch.scope hmatch) x).mpr hx
    simp only [extendScope, dite_eq_left hx, dite_eq_left hy]
    exact localScalar_relabel data Q R hQ hR x (e x) (hd x).symm
      (row ⟨x, hx⟩) (row' ⟨e x, hy⟩)
      (FrameEncoding.rowEquiv_val e hd (FrameEncoding.TableMatch.scope hmatch) row ⟨x, hx⟩).symm p q hp i j hi
  · have hy := mt ((FrameEncoding.TableMatch.scope hmatch) x).mp hx
    simp [extendScope, hx, hy]

private def lexWordOrder (x y : Word) : Bool := !(List.lex y x)

private theorem lexWordOrder_eq (x y : Word) : lexWordOrder x y = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  simp [lexWordOrder]

private theorem encoded_sorted_rows {P R : PrimeSpace} (s : Finset P.Point) (t : Finset R.Point)
    (he : s.image (fun x => encodeVector x) = t.image (fun y => encodeVector y)) :
    (s.toList.mergeSort (fun x y => !(List.lex (encodeVector y) (encodeVector x)))).map
      (fun x => encodeVector x) =
    (t.toList.mergeSort (fun x y => !(List.lex (encodeVector y) (encodeVector x)))).map
      (fun y => encodeVector y) := by
  change (s.toList.mergeSort (fun x y => lexWordOrder (encodeVector x) (encodeVector y))).map
      (fun x => encodeVector x) =
    (t.toList.mergeSort (fun x y => lexWordOrder (encodeVector x) (encodeVector y))).map
      (fun y => encodeVector y)
  rw [List.map_mergeSort (s := lexWordOrder) (fun a _ b _ => rfl),
    List.map_mergeSort (s := lexWordOrder) (fun a _ b _ => rfl)]
  have hP : Function.Injective (fun x : P.Point => encodeVector x) :=
    ScopedInitialWords.LocalTableDictionary.encodeVector_injective P
  have hR : Function.Injective (fun y : R.Point => encodeVector y) :=
    ScopedInitialWords.LocalTableDictionary.encodeVector_injective R
  have hs := s.nodup_toList.map (fun x y h => hP h)
  have ht := t.nodup_toList.map (fun x y h => hR h)
  have hperm : (s.toList.map (fun x => encodeVector x)).Perm
      (t.toList.map (fun y => encodeVector y)) := by
    apply (List.perm_ext_iff_of_nodup hs ht).mpr
    intro key
    simpa only [List.mem_map, Finset.mem_toList, Finset.mem_image] using
      (congrArg (fun rows : Finset Word => key ∈ rows) he).to_iff
  have hsrel : lexWordOrder = (fun x y : Word => decide (x ≤ y)) :=
    funext fun x => funext fun y => lexWordOrder_eq x y
  rw [hsrel]
  exact ((List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm)).eq_of_sortedLE
    List.sortedLE_mergeSort List.sortedLE_mergeSort

private noncomputable def scopeRequestWord (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) (U : ExplicitTable S.D) : Word :=
  encodeSelected P.space.toPrimeSpace (scopeCoordinates P U.scope) ++
    encodeList (fun x => encodeVector x)
      ((scopeQuotientRows (D := S.D) (A := WalksSpec.domainAlgebras S.operations) Q P U).toList.mergeSort
        (fun x y => !(List.lex (encodeVector y) (encodeVector x))))

private theorem scopeRequestWord_relabel (data : FixedData w) {S T : Frame.{u,0} w}
    (e : S.Variable ≃o T.Variable) (hd : ∀ x, T.domains (e x) = S.domains x)
    (ht : List.Forall₂ (fun U V =>
      (U.scope.sort (· ≤ ·)).map e = V.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey U)).2 = (ofLex (tableKey V)).2) S.tables T.tables)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    {U : ExplicitTable S.D} {V : ExplicitTable T.D}
    (hmatch : FrameEncoding.TableMatch e hd U V) :
    scopeRequestWord S Q (groupQuotients (fun x => (Q x).space) data.validArity) U =
      scopeRequestWord T R (groupQuotients (fun y => (R y).space) data.validArity) V := by
  let P := groupQuotients (fun x => (Q x).space) data.validArity
  let P' := groupQuotients (fun y => (R y).space) data.validArity
  let rowIso := FrameEncoding.rowEquiv e hd (FrameEncoding.TableMatch.scope hmatch)
  let left (r : ScopeTuple S.D U.scope) := project (scopeCoordinates P U.scope)
    (P.coordinateIso (extendScope U.scope fun i => (quotientMap (Q i.val)).toFun (r i)))
  let right (r : ScopeTuple T.D V.scope) := project (scopeCoordinates P' V.scope)
    (P'.coordinateIso (extendScope V.scope fun i => (quotientMap (R i.val)).toFun (r i)))
  have hSet :
      (scopeQuotientRows Q P U).image (fun x => encodeVector x) =
        (scopeQuotientRows R P' V).image (fun y => encodeVector y) := by
    change (U.rows.image left).image (fun x => encodeVector x) =
      (V.rows.image right).image (fun y => encodeVector y)
    rw [Finset.image_image, Finset.image_image]
    have hr : U.rows.map rowIso.toEmbedding = V.rows := FrameEncoding.TableMatch.rows_map e hd hmatch
    rw [← hr, Finset.map_eq_image, Finset.image_image]
    apply Finset.image_congr
    intro row _
    exact encodeScopeRow_relabel data e hd ht Q R hQ hR hmatch row
  have hmask := initialScopeMask_sameFrame data e hd ht Q R hQ hR U.scope V.scope
    (FrameEncoding.TableMatch.scope hmatch)
  have hrows := encoded_sorted_rows _ _ hSet
  have henc {B : Type} (f : B → Word) (xs : List B) :
      encodeList f xs = encodeList id (xs.map f) := by
    simp [encodeList, List.flatMap_map]
  unfold scopeRequestWord
  apply congrArg₂ List.append hmask
  exact (henc _ _).trans ((congrArg (encodeList id) hrows).trans ((henc _ _).symm))

theorem initialScopeRequest_sameFrame (data : FixedData w) {S T : Frame.{u,0} w}
    (hST : FrameEncodingSpec.SameFrame S T)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (WalksSpec.domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let P' := groupQuotients (fun y => (R y).space) data.validArity
    (initialScopeRequest S Q P).encode = (initialScopeRequest T R P').encode := by
  intro P P'
  have hShape := initialSpaceHeader_sameFrame data hST Q R hQ hR
  have hSpace : encodeSpace P.space.toPrimeSpace = encodeSpace P'.space.toPrimeSpace :=
    (encodeSpace_eq _).trans ((congrArg writeSpaceHeader hShape).trans (encodeSpace_eq _).symm)
  obtain ⟨e, hd, ht⟩ := hST
  have hRec₁ : (initialScopeRequest S Q P).encode =
      unary 6 ++ encodeSpace P.space.toPrimeSpace ++ encodeList (scopeRequestWord S Q P) S.tables := by
    simp only [AffineChartWordsSpec.initialScopeRequest, Request.encode, encodeList,
      List.length_map, List.flatMap_map]
    rfl
  have hRec₂ : (initialScopeRequest T R P').encode =
      unary 6 ++ encodeSpace P'.space.toPrimeSpace ++ encodeList (scopeRequestWord T R P') T.tables := by
    simp only [AffineChartWordsSpec.initialScopeRequest, Request.encode, encodeList,
      List.length_map, List.flatMap_map]
    rfl
  rw [hRec₁, hRec₂, hSpace]
  let pairMatch (U : ExplicitTable S.D) (V : ExplicitTable T.D) : Prop :=
    (U.scope.sort (· ≤ ·)).map e = V.scope.sort (· ≤ ·) ∧
      (ofLex (tableKey U)).2 = (ofLex (tableKey V)).2
  have hMap : S.tables.map (scopeRequestWord S Q P) = T.tables.map (scopeRequestWord T R P') :=
    FrameEncoding.forall₂_map_eq (P := pairMatch)
      (f := scopeRequestWord S Q P) (g := scopeRequestWord T R P')
      (fun U V h => scopeRequestWord_relabel data e hd ht Q R hQ hR
        (FrameEncoding.tableMatch_of_key e hd h.1 h.2)) ht
  have henc {B : Type u} (f : B → Word) (xs : List B) :
      encodeList f xs = encodeList id (xs.map f) := by
    simp [encodeList, List.flatMap_map]
  exact congrArg (fun result => unary 6 ++ encodeSpace P'.space.toPrimeSpace ++ result)
    ((henc _ _).trans ((congrArg (encodeList id) hMap).trans ((henc _ _).symm)))

end ScopeRowsTransport

section SetupRelabeling

open AffineChartWordsSpec FiniteDecisionSpec
open Affine.LiftingQueriesSpec
open FrameEncodingSpec (SameFrame)
open TimeModelSpec (pairWords)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem initialSetup_sameFrame (data : FixedData w) (S T : Frame.{u,0} w)
    (hs : SameFrame S T) : initialSetup data S = initialSetup data T := by
  have hStatus := initialSetup_isSome_sameFrame data hs
  have hDom : (∀ x, (S.domains x).Nonempty) ↔ ∀ y, (T.domains y).Nonempty := by
    obtain ⟨e, hd, _⟩ := hs
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hd]
      exact h x
    · intro h x
      have hx := h (e x)
      rw [hd] at hx
      exact hx
  by_cases hS : ∀ x, (S.domains x).Nonempty
  · have hT := hDom.mp hS
    unfold AffineChartWordsSpec.initialSetup at hStatus ⊢
    rw [ite_eq_left hS, ite_eq_left hT] at hStatus ⊢
    cases hQ : getQuotients data S <;> cases hR : getQuotients data T <;>
      simp only [hQ, hR, Option.isSome_none, Option.isSome_some] at hStatus ⊢
    · contradiction
    · contradiction
    · exact congrArg some (congrArg₂ pairWords (quotientWord_sameFrame data hs _ _ hQ hR)
        (initialScopeRequest_sameFrame data hs _ _ hQ hR))
  · have hT := mt hDom.mpr hS
    simp [AffineChartWordsSpec.initialSetup, hS, hT]

theorem prepareInitialFrameExact : PrepareInitialFrameExact (w := w) :=
  prepareInitial_frame_exact_of_relabel initialSetup_sameFrame

end SetupRelabeling



section RetainedCharts

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec FiniteDecisionSpec
open AffineChartWordsSpec (encodeRetained variableOrder)
open TimeModelSpec (readUnary readList unary pairWords)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readRetained ownerBlocks keepPositions retainedPositions keptBlocks restrictRecord from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords
open UniversalAlgebra
open private productCoordinateList mem_productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries

/-- Sorting variable subtypes and removing their membership proofs is the same
as the corresponding increasing sublist of the frame order. -/
private theorem sort_retained {V : Type v} [Fintype V] [LinearOrder V] (s : Finset V) :
    (Finset.univ : Finset s).sort.map Subtype.val =
      ((Finset.univ : Finset V).sort.filter (fun x => decide (x ∈ s))) := by
  have hmap : (Finset.univ : Finset s).sort.map Subtype.val = s.sort := by
    let e : s ↪ V := Function.Embedding.subtype (· ∈ s)
    have hstrict : StrictMonoOn e (Finset.univ : Finset s) := fun _ _ _ _ h => h
    change (Finset.univ : Finset s).sort.map e = s.sort
    rw [StrictMonoOn.map_finsetSort e _ hstrict, Finset.univ_map_subtype]
    simp
  rw [hmap]
  let xs := (Finset.univ : Finset V).sort.filter fun x => decide (x ∈ s)
  have hvars : xs.toFinset = s := by ext x; simp [xs]
  calc
    s.sort = xs.toFinset.sort := congrArg (fun t : Finset V => t.sort) hvars.symm
    _ = xs := (List.toFinset_sort (r := (· ≤ ·))
      ((Finset.univ : Finset V).sort_nodup _ |>.filter _)).mpr
      ((Finset.univ : Finset V).pairwise_sort _ |>.filter _)

private def promoteCoordinate {V : Type v} {m : Nat} {G : V → PrimeLinearSpace m}
    {s : Finset V} (c : Σ x : s, (G x.val).Coordinate) :
    Σ x : V, (G x).Coordinate := ⟨c.1.val, c.2⟩

private theorem productCoordinates_restrict {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (s : Finset V) :
    (productCoordinateList (fun x : s => G x.val)).map promoteCoordinate =
      (productCoordinateList G).filter (fun c => decide (c.1 ∈ s)) := by
  let block (x : V) : List (Σ x : V, (G x).Coordinate) :=
    (MembershipQuerySpec.coordinates (G x).toPrimeSpace).map (Sigma.mk x)
  simp only [productCoordinateList, List.map_flatMap, List.map_map, List.filter_flatMap]
  change ((Finset.univ : Finset s).sort.flatMap (block ∘ Subtype.val)) =
    (Finset.univ : Finset V).sort.flatMap (fun x => (block x).filter (fun c => decide (c.1 ∈ s)))
  have hprom := congrArg (fun l : List V => l.flatMap block) (sort_retained s)
  simp only [List.flatMap_map] at hprom
  refine hprom.trans ?_
  induction (Finset.univ : Finset V).sort with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ s
    · simp [block, List.filter_map, Function.comp_def, hx, ih]
    · simp [block, List.filter_map, Function.comp_def, hx, ih]

private theorem groupCoordinate_block {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (p : (groupQuotients G hm).space.primes) :
    (List.finRange ((groupQuotients G hm).space.dimension p)).map
      (fun i => (groupQuotients G hm).coordinates ⟨p, i⟩) =
        (productCoordinateList G).filter (fun c => decide (c.2.1.val = p.val)) := by
  let cs := productCoordinateList G
  let primes := (cs.map fun c => c.2.1.val).toFinset
  let key (c : Σ x : V, (G x).Coordinate) : primes :=
    ⟨c.2.1.val, List.mem_toFinset.mpr (List.mem_map_of_mem (mem_productCoordinateList G c))⟩
  let pp : ↥primes := p
  let xs := cs.filter (fun c => decide (key c = pp))
  have h : (List.finRange ((groupQuotients G hm).space.dimension p)).map
      (fun i => (groupQuotients G hm).coordinates ⟨p, i⟩) = xs := by
    change (List.finRange xs.length).map xs.get = xs
    exact List.map_get_finRange xs
  rw [h]
  apply List.filter_congr
  intro c _
  apply Bool.decide_congr
  exact Subtype.ext_iff

private theorem groupedPrime_subset {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (p : (groupQuotients (fun x : s => G x.val) hm).space.primes) :
    p.val ∈ (groupQuotients G hm).space.primes := by
  let key (c : Σ x : V, (G x).Coordinate) := c.2.1.val
  have hs := p.property
  change p.val ∈ ((productCoordinateList (fun x : s => G x.val)).map (key ∘ promoteCoordinate)).toFinset at hs
  change p.val ∈ ((productCoordinateList G).map key).toFinset
  rw [← List.map_map, productCoordinates_restrict] at hs
  obtain ⟨c, hc, heqc⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, List.mem_of_mem_filter hc, heqc⟩)

/-- The new coordinate order within each prime is the stable subsequence
of the old prime block. -/
theorem restrictedGroupCoordinates {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (p : (groupQuotients (fun x : s => G x.val) hm).space.primes) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let q : P.space.primes := ⟨p.val, groupedPrime_subset G hm s p⟩
    (List.finRange (R.space.dimension p)).map (fun i => promoteCoordinate (R.coordinates ⟨p, i⟩)) =
      ((List.finRange (P.space.dimension q)).map (fun i => P.coordinates ⟨q, i⟩)).filter
        (fun c => decide (c.1 ∈ s)) := by
  dsimp only
  let oldKey (c : Σ x : V, (G x).Coordinate) := decide (c.2.1.val = p.val)
  let R := groupQuotients (fun x : s => G x.val) hm
  change (List.finRange (R.space.dimension p)).map
    (promoteCoordinate ∘ fun i => R.coordinates ⟨p, i⟩) = _
  rw [← List.map_map, groupCoordinate_block, groupCoordinate_block]
  calc
    _ = ((productCoordinateList (fun x : s => G x.val)).map promoteCoordinate).filter oldKey :=
      List.filter_map.symm
    _ = _ := by rw [productCoordinates_restrict, List.filter_filter, List.filter_filter]
                apply List.filter_congr
                intro c _
                exact Bool.and_comm _ _

private theorem frameOwnerOrdinal
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (x : S.Variable) :
    ((AffineChartWordsSpec.variableOrder S).symm x).val = S.vars.idxOf x := by
  change ((Finset.univ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_univ _⟩).val = _
  exact Finset.orderIsoOfFin_symm_apply _ _ _

private theorem retainedOrdinalValidity
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (s : Finset S.Variable) :
    let ordinals := s.sort.map S.vars.idxOf
    ordinals.Pairwise (· < ·) ∧ ∀ k ∈ ordinals, k < Fintype.card S.Variable := by
  dsimp only
  constructor
  · rw [List.pairwise_map]
    apply s.sortedLT_sort.pairwise.imp
    intro a b hab
    rw [← frameOwnerOrdinal S a, ← frameOwnerOrdinal S b]
    exact (Fintype.orderIsoFinOfCardEq S.Variable rfl).symm.strictMono hab
  · intro k hk
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hk
    rw [← frameOwnerOrdinal S x]
    exact Fin.isLt _

private theorem readRetained_encode (n : Nat) (ordinals : List Nat)
    (hs : ordinals.Pairwise (· < ·)) (hn : ∀ k ∈ ordinals, k < n) :
    readRetained n (AffineChartWordsSpec.encodeRetained ordinals) = some ordinals := by
  have hread (xs : List Nat) (tail : FieldArithmeticSpec.Word) :
      readList readUnary xs.length (xs.flatMap unary ++ tail) = some (xs, tail) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [readList, List.append_assoc, readUnary_encode, ih]
  simp only [readRetained, AffineChartWordsSpec.encodeRetained, encodeList,
    bind, readUnary_encode, Option.bind_some]
  rw [show readList readUnary ordinals.length (ordinals.flatMap unary) = some (ordinals, []) by
    simpa using hread ordinals []]
  simpa [hs] using hn

private theorem retainedOrdinal_mem
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (s : Finset S.Variable) (x : S.Variable) :
    ((AffineChartWordsSpec.variableOrder S).symm x).val ∈ s.sort.map S.vars.idxOf ↔ x ∈ s := by
  rw [frameOwnerOrdinal]
  simp only [List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← frameOwnerOrdinal S x, ← frameOwnerOrdinal S y] at he
    have : y = x := (AffineChartWordsSpec.variableOrder S).symm.injective (Fin.ext he)
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem ownerBlocks_encode (P : PrimeSpace) {n : Nat} (owner : P.Coordinate → Fin n) :
    ownerBlocks (spaceHeaderOf P) ((MembershipQuerySpec.coordinates P).map (fun c => (owner c).val)) =
      (Finset.univ : Finset P.primes).sort.map fun p =>
        (List.finRange (P.dimension p)).map fun i => (owner ⟨p, i⟩).val := by
  unfold spaceHeaderOf shapeOf MembershipQuerySpec.coordinates
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  generalize (Finset.univ : Finset P.primes).sort = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, ownerBlocks]
    let owners := (List.finRange (P.dimension p)).map fun i => (owner ⟨p, i⟩).val
    have hn : owners.length = P.dimension p := by simp [owners]
    have htake (tail : List Nat) : (owners ++ tail).take (P.dimension p) = owners := by
      rw [← hn, List.take_left]
    have hdrop (tail : List Nat) : (owners ++ tail).drop (P.dimension p) = tail := by
      rw [← hn, List.drop_left]
    change (owners ++ _).take (P.dimension p) :: ownerBlocks _ ((owners ++ _).drop (P.dimension p)) =
      owners :: _
    rw [htake, hdrop, ih]

private theorem keepPositions_map {α β : Type} (xs : List α) (test : α → Bool) (put : α → β) :
    keepPositions (xs.map test) (xs.map put) = (xs.filter test).map put := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keepPositions at ih
    by_cases h : test x <;> simp [keepPositions, h, ih]

private theorem retainedPositions_encode
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (G : S.Variable → PrimeLinearSpace m) (hm : 3 ≤ m)
    (s : Finset S.Variable) :
    let P := groupQuotients G hm
    let owner := fun c : P.space.Coordinate =>
      (AffineChartWordsSpec.variableOrder S).symm (P.coordinates c).1
    let ordinals := s.sort.map S.vars.idxOf
    retainedPositions (spaceHeaderOf P.space.toPrimeSpace)
      ((MembershipQuerySpec.coordinates P.space.toPrimeSpace).map (fun c => (owner c).val)) ordinals =
      (Finset.univ : Finset P.space.primes).sort.map fun p =>
        (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s) := by
  dsimp only
  rw [retainedPositions, ownerBlocks_encode]
  simp only [List.map_map, Function.comp_def, List.contains_eq_mem, retainedOrdinal_mem]

private theorem groupedPrime_iff {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (p : Nat) :
    p ∈ (groupQuotients G hm).space.primes ↔
      ∃ c ∈ productCoordinateList G, c.2.1.val = p := by
  change p ∈ ((productCoordinateList G).map (fun c => c.2.1.val)).toFinset ↔ _
  exact List.mem_toFinset.trans List.mem_map

private theorem retainedPrime_iff {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (p : (groupQuotients G hm).space.primes) :
    p.val ∈ (groupQuotients (fun x : s => G x.val) hm).space.primes ↔
      (((List.finRange ((groupQuotients G hm).space.dimension p)).map
        (fun i => (groupQuotients G hm).coordinates ⟨p, i⟩)).filter
          (fun c => decide (c.1 ∈ s))) ≠ [] := by
  rw [groupedPrime_iff, groupCoordinate_block, List.filter_filter]
  let ys := (productCoordinateList G).filter (fun c => decide (c.1 ∈ s) && decide (c.2.1.val = p.val))
  have hexists : ys ≠ [] ↔ ∃ x, x ∈ ys :=
    ⟨List.exists_mem_of_ne_nil ys, by rintro ⟨x, hx⟩ h; rw [h] at hx; simp at hx⟩
  change (_ ↔ ys ≠ [])
  rw [hexists]
  unfold ys
  constructor
  · rintro ⟨c, hc, hkey⟩
    have hc' : promoteCoordinate c ∈ (productCoordinateList G).filter (fun c => decide (c.1 ∈ s)) := by
      rw [← productCoordinates_restrict]
      exact List.mem_map_of_mem hc
    refine ⟨promoteCoordinate c, ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc' ⊢
    exact ⟨hc'.1, hc'.2, hkey⟩
  · rintro ⟨c, hc⟩
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hmem : c ∈ (productCoordinateList (fun x : s => G x.val)).map promoteCoordinate := by
      rw [productCoordinates_restrict]
      exact List.mem_filter.mpr ⟨hc.1, by simpa using hc.2.1⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    exact ⟨d, hd, hc.2.2⟩

private theorem restrictedGroupPrimes {V : Type v} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    (Finset.univ : Finset R.space.primes).sort.map
      (fun p => (⟨p.val, groupedPrime_subset G hm s p⟩ : P.space.primes)) =
      (Finset.univ : Finset P.space.primes).sort.filter (fun p => decide (p.val ∈ R.space.primes)) := by
  dsimp only
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  let f (p : R.space.primes) : P.space.primes := ⟨p.val, groupedPrime_subset G hm s p⟩
  let inR (p : P.space.primes) : Bool := decide (p.val ∈ R.space.primes)
  change (Finset.univ : Finset R.space.primes).sort.map f =
    (Finset.univ : Finset P.space.primes).sort.filter inR
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun c : P.space.primes => c.val) h)
  have h₁ := ((Finset.univ : Finset R.space.primes).sort_nodup (· ≤ ·)).map hf
  have h₂ := ((Finset.univ : Finset P.space.primes).sort_nodup (· ≤ ·)).filter inR
  have hperm : List.Perm ((Finset.univ : Finset R.space.primes).sort.map f)
      ((Finset.univ : Finset P.space.primes).sort.filter inR) := by
    apply (List.perm_ext_iff_of_nodup h₁ h₂).mpr
    intro p
    simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and, List.mem_filter]
    change (∃ r, f r = p) ↔ inR p = true
    simp only [inR, decide_eq_true_eq]
    constructor
    · rintro ⟨r, he⟩
      exact (congrArg Subtype.val he) ▸ r.property
    · intro hp
      exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
  apply hperm.eq_of_pairwise' (r := (· ≤ ·))
  · rw [List.pairwise_map]
    exact (Finset.pairwise_sort _ _).imp (fun {a b} hab => hab)
  · exact (Finset.pairwise_sort _ _).filter _

private def matrixRow {P : PrimeSpace} {a : Dimensions P} (M : Dense P a P.dimension)
    (c : P.Coordinate) : List Nat :=
  ((M c.1).offset c.2).val :: (List.finRange (a c.1)).map fun j => ((M c.1).coeff c.2 j).val

private theorem matrixRow_restrict {m : Nat} {V : Type v} {G : V → PrimeLinearSpace m}
    (P : ProductPresentation G) (s : Finset V)
    (R : ProductPresentation fun x : s => G x.val)
    (inAmbient : ∀ p : R.space.primes, p.val ∈ P.space.primes)
    (width : Nat → Nat) (M : Dense P.space.toPrimeSpace (fun p => width p.val) P.space.dimension)
    (c : R.space.Coordinate) :
    matrixRow (FieldArithmetic.restrictDense P s R inAmbient width M) c =
      matrixRow M (FieldArithmetic.restrictedIndex P s R c) := by
  obtain ⟨p, i⟩ := c
  let q : P.space.primes := ⟨p.val, inAmbient p⟩
  let d := FieldArithmetic.restrictedIndex P s R ⟨p, i⟩
  have he : d.1 = q := Subtype.ext (FieldArithmetic.restrictedIndex_prime P s R ⟨p, i⟩)
  let a : Fin (P.space.dimension q) := Fin.cast (congrArg P.space.dimension he) d.2
  change matrixRow M ⟨q, a⟩ = matrixRow M d
  apply congrArg (matrixRow M)
  have h : (⟨q, a⟩ : P.space.Coordinate) = ⟨d.1, d.2⟩ := by
    apply Sigma.ext he.symm
    exact (Fin.heq_ext_iff (congrArg P.space.dimension he.symm)).mpr rfl
  exact h

private theorem keptBlocks_map {α β : Type} (xs : List α) (test : α → List Bool)
    (records : α → List β) :
    keptBlocks (xs.map test) (xs.map records) =
      (xs.filter (fun x => (test x).any id)).map (fun x => keepPositions (test x) (records x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold keptBlocks at ih
    by_cases h : (test x).any id <;>
      simp only [keptBlocks, List.map_cons, List.zip_cons_cons, List.filterMap_cons, h,
        ite_true, ite_false, Bool.false_eq_true, List.filter_cons, ih]

private theorem retainedMaskKey
    {V : Type v} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (p : (groupQuotients G hm).space.primes) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    ((List.finRange (P.space.dimension p)).map
      (fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s))).any id =
        decide (p.val ∈ R.space.primes) := by
  dsimp only
  let P := groupQuotients G hm
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, List.any_eq_true, Function.comp_def, id_eq, decide_eq_true_eq]
  rw [retainedPrime_iff]
  change (∃ i ∈ List.finRange (P.space.dimension p), (P.coordinates ⟨p, i⟩).1 ∈ s) ↔
    (((List.finRange (P.space.dimension p)).map (fun i => P.coordinates ⟨p, i⟩)).filter
      (fun c => decide (c.1 ∈ s))) ≠ []
  simp only [ne_eq, List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
  classical
  constructor
  · rintro ⟨i, hi, his⟩ h
    exact h _ ⟨i, hi, rfl⟩ his
  · intro h
    by_contra! hn
    apply h
    rintro _ ⟨i, hi, rfl⟩
    exact hn i hi

private theorem retainedGroupedRows
    {V : Type v} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    {α : Type} (value : (groupQuotients G hm).space.Coordinate → α) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    keptBlocks masks ((Finset.univ : Finset P.space.primes).sort.map fun p =>
        (List.finRange (P.space.dimension p)).map fun i => value ⟨p, i⟩) =
      (Finset.univ : Finset R.space.primes).sort.map fun p =>
        (List.finRange (R.space.dimension p)).map fun i =>
          value (FieldArithmetic.restrictedIndex P s R ⟨p, i⟩) := by
  dsimp only
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  let promotePrime (p : R.space.primes) : P.space.primes := ⟨p.val, groupedPrime_subset G hm s p⟩
  let inComponent (c : P.space.Coordinate) : Bool := decide ((P.coordinates c).1 ∈ s)
  let masks (p : P.space.primes) := (List.finRange (P.space.dimension p)).map
    (fun i => inComponent ⟨p, i⟩)
  let rows (p : P.space.primes) :=
    (List.finRange (P.space.dimension p)).map (fun i => value ⟨p, i⟩)
  change keptBlocks ((Finset.univ : Finset P.space.primes).sort.map masks)
      ((Finset.univ : Finset P.space.primes).sort.map rows) =
    (Finset.univ : Finset R.space.primes).sort.map (fun p =>
      (List.finRange (R.space.dimension p)).map (fun i => value (FieldArithmetic.restrictedIndex P s R ⟨p, i⟩)))
  rw [keptBlocks_map]
  have hkey (p : P.space.primes) : (masks p).any id = decide (p.val ∈ R.space.primes) :=
    retainedMaskKey G hm s p
  simp_rw [hkey]
  have hsort := restrictedGroupPrimes G hm s
  dsimp only at hsort
  rw [← hsort, List.map_map]
  apply List.map_congr_left
  intro p _
  let q := promotePrime p
  let f (c : Σ x : V, (G x).Coordinate) := value (P.coordinates.symm c)
  change keepPositions (masks q) (rows q) =
    (List.finRange (R.space.dimension p)).map (fun i => value (FieldArithmetic.restrictedIndex P s R ⟨p, i⟩))
  rw [show keepPositions (masks q) (rows q) =
      ((List.finRange (P.space.dimension q)).filter (fun i => inComponent ⟨q, i⟩)).map
        (fun i => value ⟨q, i⟩) from keepPositions_map _ _ _]
  have hcoord := congrArg (List.map f) (restrictedGroupCoordinates G hm s p)
  simp only [List.filter_map, List.map_map, Function.comp_def, f] at hcoord
  change (List.finRange (R.space.dimension p)).map
      (fun i => value (P.coordinates.symm (promoteCoordinate (R.coordinates ⟨p, i⟩)))) =
    ((List.finRange (P.space.dimension q)).filter (fun i => inComponent ⟨q, i⟩)).map
      (fun i => value (P.coordinates.symm (P.coordinates ⟨q, i⟩))) at hcoord
  simp only [Equiv.symm_apply_apply] at hcoord
  exact hcoord.symm

private theorem chartDenseBlocks_restrict
    {V : Type v} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (width : Nat → Nat)
    (M : Dense (groupQuotients G hm).space.toPrimeSpace
      (fun p => width p.val) (groupQuotients G hm).space.dimension) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    keptBlocks masks (denseBlocksOf P.space.toPrimeSpace M) =
      denseBlocksOf R.space.toPrimeSpace
        (FieldArithmetic.restrictDense P s R (groupedPrime_subset G hm s) width M) := by
  dsimp only
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  have h := retainedGroupedRows G hm s (matrixRow M)
  dsimp only at h
  change _ = (Finset.univ : Finset R.space.primes).sort.map (fun p =>
    (List.finRange (R.space.dimension p)).map fun i =>
      matrixRow (FieldArithmetic.restrictDense P s R (groupedPrime_subset G hm s) width M) ⟨p, i⟩)
  rw [show keptBlocks _ (denseBlocksOf P.space.toPrimeSpace M) = _ from h]
  apply List.map_congr_left
  intro p _
  apply List.map_congr_left
  intro i _
  exact (matrixRow_restrict P s R (groupedPrime_subset G hm s) width M ⟨p, i⟩).symm

theorem restrictChartWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (s : Finset S.Variable) :
    let P := groupQuotients (fun i => (F.quotients i).space) F.space.validArity.1
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let R := groupQuotients (fun i : s => (F.quotients i.val).space) F.space.validArity.1
    let qs := quotientWord S F.quotients P
    let retained := encodeRetained ((s.sort (· ≤ ·)).map S.vars.idxOf)
    restrictChartWord m (pairWords qs (pairWords (familyChartWord F P) retained)) =
      familyChartWord G R := by
  dsimp only
  let Q := fun i => (F.quotients i).space
  let hm := F.space.validArity.1
  let P := groupQuotients Q hm
  let G := LearningSpec.restrictFamily F (fun i : s => i.val)
  let R := groupQuotients (fun i : s => Q i.val) hm
  let O := (s.sort (· ≤ ·)).map S.vars.idxOf
  let owner := AffineChartWordsSpec.quotientOwners (Q := F.quotients) S P
  let values := AffineChartWordsSpec.quotientValues S F.quotients P
  let q := quotientRecordOf P.space.toPrimeSpace owner values
  have hq : AffineChartWordsSpec.readQuotientWord m (quotientWord S F.quotients P) = some q :=
    readQuotientWord_encode m P.space.toPrimeSpace P.space.validArity.2 owner values
  have hcount : q.values.length = Fintype.card S.Variable := by simp [q, quotientRecordOf]
  obtain ⟨hstrict, hb⟩ := retainedOrdinalValidity S s
  have ho : readRetained q.values.length (encodeRetained O) = some O := by
    rw [hcount]
    exact readRetained_encode _ _ hstrict hb
  have hc : AffineChartWordsSpec.readChartWord m q.space (familyChartWord F P) =
      some (spaceHeaderOf F.space.toPrimeSpace, denseBlocksOf P.space.toPrimeSpace (familyMatrix F P)) :=
    readChartWord_encode m P.space.toPrimeSpace F.space.toPrimeSpace F.space.validArity.2 (familyMatrix F P)
  let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
    (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
  have hr : keptBlocks masks (denseBlocksOf P.space.toPrimeSpace (familyMatrix F P)) =
      denseBlocksOf R.space.toPrimeSpace (familyMatrix G R) :=
    (chartDenseBlocks_restrict Q hm s (blockDimension F.space.toPrimeSpace) (familyMatrix F P)).trans
      (congrArg (denseBlocksOf R.space.toPrimeSpace)
        (restrictFamilyMatrix F s P R (groupedPrime_subset Q hm s)))
  change AffineChartWordsSpec.restrictChartWord m
    (pairWords (quotientWord S F.quotients P)
      (pairWords (familyChartWord F P) (encodeRetained O))) = familyChartWord G R
  rw [AffineChartWordsSpec.restrictChartWord]
  simp only [TopicsUA.CSP.unpairWords_pair, hq, ho, hc, bind, Option.bind]
  have hpos := retainedPositions_encode S Q hm s
  change retainedPositions q.space q.owners O = masks at hpos
  rw [hpos, hr]
  change pairWords (AffineChartWordsSpec.writeSpaceHeader (spaceHeaderOf F.space.toPrimeSpace))
      (AffineChartWordsSpec.writeDenseBlocks (denseBlocksOf R.space.toPrimeSpace (familyMatrix G R))) =
    familyChartWord G R
  rw [← encodeSpace_eq, ← encodeDense_eq]
  rfl

private theorem frameVars_ofFinRange
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) :
    (List.finRange (Fintype.card S.Variable)).map (AffineChartWordsSpec.variableOrder S) = S.vars := by
  exact Finset.listMap_orderEmbOfFin_finRange (Finset.univ : Finset S.Variable) rfl

private theorem retainedOrdinal_layout
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)) :
    let T := S.retained (fun i : s => i.val) ts
    s.sort.map S.vars.idxOf = (List.finRange (Fintype.card T.Variable)).map
      (fun i => S.vars.idxOf ((AffineChartWordsSpec.variableOrder T i : s).val)) := by
  dsimp only
  let T := S.retained (fun i : s => i.val) ts
  let e : Fin (Fintype.card T.Variable) → s := AffineChartWordsSpec.variableOrder T
  let f (x : s) := S.vars.idxOf x.val
  let fs := List.finRange (Fintype.card T.Variable)
  have h : fs.map e = (Finset.univ : Finset s).sort := frameVars_ofFinRange T
  change s.sort.map S.vars.idxOf = fs.map (f ∘ e)
  refine Eq.trans ?_ ((congrArg (List.map f) h).symm.trans List.map_map)
  have hs : (Finset.univ : Finset s).sort.map Subtype.val = s.sort := by
    let e : s ↪ S.Variable := Function.Embedding.subtype (· ∈ s)
    have he : StrictMonoOn e (Finset.univ : Finset s) := fun _ _ _ _ h => h
    change (Finset.univ : Finset s).sort.map e = s.sort
    rw [StrictMonoOn.map_finsetSort e _ he, Finset.univ_map_subtype]
    simp
  simpa only [List.map_map, Function.comp_def, f] using (congrArg (List.map S.vars.idxOf) hs).symm

private theorem retainedOrdinal_index
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)) (x : s) :
    let T := S.retained (fun i : s => i.val) ts
    (s.sort.map S.vars.idxOf).idxOf (S.vars.idxOf x.val) =
      ((AffineChartWordsSpec.variableOrder T).symm x).val := by
  dsimp only
  let T := S.retained (fun i : s => i.val) ts
  let j := (AffineChartWordsSpec.variableOrder T).symm x
  let O := s.sort.map S.vars.idxOf
  have hO := retainedOrdinal_layout S s ts
  dsimp only at hO
  rw [hO]
  let f (i : Fin (Fintype.card T.Variable)) := S.vars.idxOf ((AffineChartWordsSpec.variableOrder T i : s).val)
  change ((List.finRange (Fintype.card T.Variable)).map f).idxOf (S.vars.idxOf x.val) = j.val
  have hlength : j.val < ((List.finRange (Fintype.card T.Variable)).map f).length := by
    simp [j.isLt]
  have hget : ((List.finRange (Fintype.card T.Variable)).map f)[j.val] = S.vars.idxOf x.val := by
    simp only [List.getElem_map, List.getElem_finRange]
    change f j = _
    have he : (AffineChartWordsSpec.variableOrder T j : s) = x :=
      Equiv.apply_symm_apply _ _
    exact congrArg (fun x : s => S.vars.idxOf x.val) he
  have hO0 : O.Nodup := (retainedOrdinalValidity S s).1.nodup
  have hnodup : ((List.finRange (Fintype.card T.Variable)).map f).Nodup :=
    hO ▸ hO0
  rw [← hget]
  exact hnodup.idxOf_getElem j.val hlength

private theorem retainedVectorBlocks {V : Type v} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V)
    (z : ∀ x, (G x).Point) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    keptBlocks masks (vectorBlocksOf P.space.toPrimeSpace (P.coordinateIso z)) =
      vectorBlocksOf R.space.toPrimeSpace (R.coordinateIso (fun x : s => z x.val)) := by
  dsimp only
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  let data (c : P.space.Coordinate) := (P.coordinateIso z c.1 c.2).val
  have h := retainedGroupedRows G hm s data
  dsimp only at h
  rw [show keptBlocks _ (vectorBlocksOf P.space.toPrimeSpace (P.coordinateIso z)) = _ from h]
  apply List.map_congr_left
  intro p _
  apply List.map_congr_left
  intro i _
  exact FieldArithmetic.restrictedIndex_value P s R ⟨p, i⟩ z

private theorem mask_count_zero (bits : List Bool) :
    (bits.filter id).length = 0 ↔ (bits.any id = false) := by
  induction bits with
  | nil => simp
  | cons b bs ih => cases b <;> simp [ih]

private theorem filterMap_keptHeaders {α : Type} (ps : List α)
    (header : α → Nat × Nat) (mask : α → List Bool) :
    ((ps.map header).zip (ps.map mask)).filterMap (fun ((p, _), bits) =>
      let n := (bits.filter id).length
      if n = 0 then none else some (p, n)) =
      ((ps.filter (fun p => (mask p).any id)).map fun p => ((header p).1, ((mask p).filter id).length)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases h : (mask p).any id with _ | _
    · have hzero := (mask_count_zero (mask p)).mpr h
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, h, hzero, ite_true,
        List.filter_cons, Bool.false_eq_true, ite_false, ih]
    · have hnot : ((mask p).filter id).length ≠ 0 := by
        intro hz
        have := (mask_count_zero (mask p)).mp hz
        rw [h] at this
        cases this
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, h, hnot,
        List.filter_cons, ite_false, ite_true, ih]

private theorem retainedHeader
    {V : Type v} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset V) :
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let keep := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    ((spaceHeaderOf P.space.toPrimeSpace).zip keep).filterMap (fun ((p, _), bits) =>
      let n := (bits.filter id).length
      if n = 0 then none else some (p, n)) =
      spaceHeaderOf R.space.toPrimeSpace := by
  dsimp only
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  let keep (p : P.space.primes) := (List.finRange (P.space.dimension p)).map fun i =>
    decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
  change ((spaceHeaderOf P.space.toPrimeSpace).zip
      ((Finset.univ : Finset P.space.primes).sort.map keep)).filterMap _ = spaceHeaderOf R.space.toPrimeSpace
  rw [show spaceHeaderOf P.space.toPrimeSpace = (Finset.univ : Finset P.space.primes).sort.map
    (fun p => (p.val, P.space.dimension p)) by rfl, filterMap_keptHeaders]
  have hkey (p : P.space.primes) : (keep p).any id = decide (p.val ∈ R.space.primes) :=
    retainedMaskKey G hm s p
  simp_rw [hkey]
  have hs := restrictedGroupPrimes G hm s
  dsimp only at hs
  rw [← hs, List.map_map]
  change List.map _ _ = List.map _ _
  apply List.map_congr_left
  intro p _
  let q : P.space.primes := ⟨p.val, groupedPrime_subset G hm s p⟩
  change (p.val, ((keep q).filter id).length) = (p.val, R.space.dimension p)
  congr 1
  have hl := congrArg List.length (restrictedGroupCoordinates G hm s p)
  simp only [List.filter_map, List.length_map, List.length_finRange] at hl
  unfold keep
  rw [List.filter_map, List.length_map]
  exact hl.symm

private theorem retainedOwners
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (Q : S.Variable → PrimeLinearSpace m) (hm : 3 ≤ m) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)) :
    let T := S.retained (fun i : s => i.val) ts
    let P := groupQuotients Q hm
    let R := groupQuotients (fun x : s => Q x.val) hm
    let O := s.sort.map S.vars.idxOf
    let old (c : P.space.Coordinate) := ((AffineChartWordsSpec.variableOrder S).symm (P.coordinates c).1).val
    let new (c : R.space.Coordinate) := ((AffineChartWordsSpec.variableOrder T).symm (R.coordinates c).1).val
    let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    ((keptBlocks masks ((Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => old ⟨p, i⟩)).flatten.map O.idxOf) =
      (MembershipQuerySpec.coordinates R.space.toPrimeSpace).map new := by
  dsimp only
  let T := S.retained (fun i : s => i.val) ts
  let P := groupQuotients Q hm
  let R := groupQuotients (fun x : s => Q x.val) hm
  let O := s.sort.map S.vars.idxOf
  let old (c : P.space.Coordinate) := ((AffineChartWordsSpec.variableOrder S).symm (P.coordinates c).1).val
  let new (c : R.space.Coordinate) := ((AffineChartWordsSpec.variableOrder T).symm (R.coordinates c).1).val
  have h := retainedGroupedRows Q hm s old
  dsimp only at h
  rw [h]
  have hpoint (c : R.space.Coordinate) :
      O.idxOf (old (FieldArithmetic.restrictedIndex P s R c)) = new c := by
    unfold old new FieldArithmetic.restrictedIndex
    simp only [Equiv.apply_symm_apply, frameOwnerOrdinal]
    exact (retainedOrdinal_index S s ts (R.coordinates c).1).trans
      (frameOwnerOrdinal T (R.coordinates c).1)
  unfold MembershipQuerySpec.coordinates
  simp only [List.map_flatten, List.map_map, List.flatMap, Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p _
  apply List.map_congr_left
  intro i _
  exact hpoint ⟨p, i⟩

private theorem quotientRecord_encode (P : PrimeSpace) {n : Nat}
    (owner : P.Coordinate → Fin n) (values : Fin n → List P.Point) :
    (quotientRecordOf P owner values).encode = encodeQuotients P owner values := by
  simp only [quotientRecordOf, AffineChartWordsSpec.QuotientRecord.encode,
    AffineChartWordsSpec.encodeQuotients, List.length_map, List.length_finRange, ← encodeSpace_eq,
    List.flatMap_map, encodeList, ← encodeVector_eq]

private theorem finRange_map_get? {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    ((List.finRange n).map f)[i.val]? = some (f i) := by
  have h : i.val < ((List.finRange n).map f).length := by simp [i.isLt]
  rw [List.getElem?_eq_getElem h]
  simp

private theorem restrict_update {V : Type v} [DecidableEq V] {s : Finset V}
    {D : V → Type u} (z : ∀ x, D x) (a : s) (value : D a.val) :
    (fun x : s => Function.update z a.val value x.val) =
      Function.update (fun x : s => z x.val) a value := by
  funext x
  by_cases h : x = a
  · subst x
    simp
  · have hn : x.val ≠ a.val := by
      intro he
      exact h (Subtype.ext he)
    simp [Function.update_of_ne, h, hn]

set_option maxHeartbeats 1000000 in
private theorem retainedValues
    {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hm : 3 ≤ m) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)) :
    let G := fun i => (Q i).space
    let T := S.retained (fun i : s => i.val) ts
    let P := groupQuotients G hm
    let R := groupQuotients (fun x : s => G x.val) hm
    let O := s.sort.map S.vars.idxOf
    let vals := (List.finRange (Fintype.card S.Variable)).map fun i =>
      (AffineChartWordsSpec.quotientValues S Q P i).map (vectorBlocksOf P.space.toPrimeSpace)
    let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
      (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
    O.filterMap (fun i => vals[i]?.map (fun rows => rows.map (keptBlocks masks))) =
      (List.finRange (Fintype.card T.Variable)).map fun i =>
        (AffineChartWordsSpec.quotientValues T (fun x : s => Q x.val) R i).map
          (vectorBlocksOf R.space.toPrimeSpace) := by
  dsimp only
  let G := fun i => (Q i).space
  let T := S.retained (fun i : s => i.val) ts
  let P := groupQuotients G hm
  let R := groupQuotients (fun x : s => G x.val) hm
  let f (i : Fin (Fintype.card S.Variable)) :=
    (AffineChartWordsSpec.quotientValues S Q P i).map (vectorBlocksOf P.space.toPrimeSpace)
  let vals := (List.finRange (Fintype.card S.Variable)).map f
  let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
    (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
  let g (i : Fin (Fintype.card T.Variable)) :=
    (AffineChartWordsSpec.quotientValues T (fun x : s => Q x.val) R i).map
      (vectorBlocksOf R.space.toPrimeSpace)
  let ordinal (i : Fin (Fintype.card T.Variable)) :=
    S.vars.idxOf ((AffineChartWordsSpec.variableOrder T i : s).val)
  have ho : s.sort.map S.vars.idxOf = (List.finRange (Fintype.card T.Variable)).map ordinal :=
    retainedOrdinal_layout S s ts
  change (s.sort.map S.vars.idxOf).filterMap (fun i =>
    vals[i]?.map (fun rows => rows.map (keptBlocks masks))) = _ 
  rw [ho, List.filterMap_map]
  refine Eq.trans ?_ (congrFun (List.filterMap_eq_map' (f := g)) _ )
  apply List.filterMap_congr
  intro i _
  let x : s := AffineChartWordsSpec.variableOrder T i
  let j := (AffineChartWordsSpec.variableOrder S).symm x.val
  have hj : ordinal i = j.val := (frameOwnerOrdinal S x.val).symm
  change vals[ordinal i]?.map (fun rows => rows.map (keptBlocks masks)) = some (g i)
  rw [hj, show vals[j.val]? = some (f j) from finRange_map_get? f j]
  simp only [Option.map_some, Option.some.injEq]
  have hold : (AffineChartWordsSpec.variableOrder S) j = x.val :=
    Equiv.apply_symm_apply _ _
  have hf : f j = (S.values x.val).map (fun a =>
      vectorBlocksOf P.space.toPrimeSpace (P.coordinateIso
        (Function.update (0 : ∀ y, (G y).Point) x.val ((quotientMap (Q x.val)).toFun a)))) := by
    unfold f AffineChartWordsSpec.quotientValues
    rw [hold]
    simp only [List.map_map, Function.comp_def]
    rfl
  rw [hf]
  unfold g AffineChartWordsSpec.quotientValues
  simp only [List.map_map, Function.comp_def]
  change (S.values x.val).map _ = (S.values x.val).map _
  apply List.map_congr_left
  intro a _
  let z := Function.update (0 : ∀ y, (G y).Point) x.val ((quotientMap (Q x.val)).toFun a)
  have hv := retainedVectorBlocks G hm s z
  dsimp only at hv
  change keptBlocks masks (vectorBlocksOf P.space.toPrimeSpace (P.coordinateIso z)) = _
  rw [hv]
  have hz := restrict_update (s := s) (0 : ∀ y, (G y).Point) x ((quotientMap (Q x.val)).toFun a)
  change (fun y : s => z y.val) =
    Function.update (0 : ∀ y : s, (G y.val).Point) x ((quotientMap (Q x.val)).toFun a) at hz
  rw [hz]
  let ambientEq : DecidableEq s := inferInstance
  let frameEq : DecidableEq s :=
    @LinearOrder.toDecidableEq T.Variable T.order
  let pt := ((quotientMap (Q x.val)).toFun a)
  change vectorBlocksOf R.space.toPrimeSpace (R.coordinateIso
      (@Function.update s (fun y => (G y.val).Point) ambientEq 0 x pt)) =
    vectorBlocksOf R.space.toPrimeSpace (R.coordinateIso
      (@Function.update s (fun y => (G y.val).Point) frameEq 0 x pt))
  rw [show ambientEq = frameEq from Subsingleton.elim _ _]

theorem restrictQuotientWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun i : s => S.D i.val)) :
    let P := groupQuotients (fun i => (F.quotients i).space) F.space.validArity.1
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    let R := groupQuotients (fun i : s => (F.quotients i.val).space) F.space.validArity.1
    let qs := quotientWord S F.quotients P
    let retained := encodeRetained ((s.sort (· ≤ ·)).map S.vars.idxOf)
    restrictQuotientWord m (pairWords qs retained) =
      quotientWord (S.retained (fun i : s => i.val) ts) G.quotients R := by
  dsimp only
  let Q := fun i => (F.quotients i).space
  let hm := F.space.validArity.1
  let P := groupQuotients Q hm
  let T := S.retained (fun i : s => i.val) ts
  let G := LearningSpec.restrictFamily F (fun i : s => i.val)
  let R := groupQuotients (fun i : s => Q i.val) hm
  let O := (s.sort (· ≤ ·)).map S.vars.idxOf
  let owner := AffineChartWordsSpec.quotientOwners (Q := F.quotients) S P
  let values := AffineChartWordsSpec.quotientValues S F.quotients P
  let q := quotientRecordOf P.space.toPrimeSpace owner values
  let ownerR := AffineChartWordsSpec.quotientOwners (Q := G.quotients) T R
  let valuesR := AffineChartWordsSpec.quotientValues T G.quotients R
  let qR := quotientRecordOf R.space.toPrimeSpace ownerR valuesR
  have hq : AffineChartWordsSpec.readQuotientWord m (quotientWord S F.quotients P) = some q :=
    readQuotientWord_encode m P.space.toPrimeSpace P.space.validArity.2 owner values
  have hcount : q.values.length = Fintype.card S.Variable := by simp [q, quotientRecordOf]
  obtain ⟨hstrict, hb⟩ := retainedOrdinalValidity S s
  have ho : readRetained q.values.length (encodeRetained O) = some O := by
    rw [hcount]
    exact readRetained_encode _ _ hstrict hb
  change AffineChartWordsSpec.restrictQuotientWord m
    (pairWords (quotientWord S F.quotients P) (encodeRetained O)) =
    quotientWord T G.quotients R
  rw [AffineChartWordsSpec.restrictQuotientWord]
  simp only [TopicsUA.CSP.unpairWords_pair, hq, ho, bind, Option.bind]
  change (restrictRecord q O).encode = encodeQuotients R.space.toPrimeSpace ownerR valuesR
  rw [← quotientRecord_encode]
  change (restrictRecord q O).encode = qR.encode
  apply congrArg AffineChartWordsSpec.QuotientRecord.encode
  let masks := (Finset.univ : Finset P.space.primes).sort.map fun p =>
    (List.finRange (P.space.dimension p)).map fun i => decide ((P.coordinates ⟨p, i⟩).1 ∈ s)
  have hpos := retainedPositions_encode S Q hm s
  change retainedPositions q.space q.owners O = masks at hpos
  rw [restrictRecord]
  dsimp only
  rw [hpos]
  change AffineChartWordsSpec.QuotientRecord.mk _ _ _ =
    AffineChartWordsSpec.QuotientRecord.mk qR.space qR.owners qR.values
  congr 1
  · exact retainedHeader Q hm s
  · have hoB := ownerBlocks_encode P.space.toPrimeSpace owner
    change ownerBlocks q.space q.owners = _ at hoB
    rw [hoB]
    exact retainedOwners S Q hm s ts
  · exact retainedValues S F.quotients hm s ts

theorem restrictionExact : AffineChartWordsSpec.RetainExact.{u} := by
  intro A _ _ m w S F s ts
  exact ⟨restrictQuotientWord_exact S F s ts, restrictChartWord_exact S F s⟩

end RetainedCharts









section LiftingDispatcher

/-- The dispatcher results can be fed to the next adapters in sequence.
The final payload lists one returned mask per owner. -/
theorem liftingDispatcher_results (m k : Nat) (P R : PrimeSpace)
    (hP : BasicSpec.validArity P m)
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) (hr : ∀ p ∈ R.primes, p ∣ m - 1)
    {n : Nat} (owner : P.Coordinate → Fin n) (values : Fin n → List P.Point)
    (M : Dense P (fun p => blockDimension R p.val) P.dimension)
    (x : R.Point) (s : Finset P.Coordinate)
    (run : Word → Word) (hrun : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let q := encodeQuotients P owner values
    let chart := chartWord P R M
    let mask := encodeSelected P s
    let e := prepareEvaluation m (pairWords q (pairWords chart (encodeVector x)))
    let b := prepareSelection m (pairWords q (pairWords mask (run e)))
    let c := prepareMasks m (pairWords q (pairWords mask (run b)))
    let y : P.Point := fun p => (M p).eval (alignPoint R P x p)
    readMasks m (pairWords q (run c)) =
      true :: encodeList (encodeList (fun bit => [bit]))
        ((List.finRange n).map (fun i => FieldArithmeticSpec.masks owner values s (project s y) i)) := by
  intro q chart mask e b c y
  let evalRequest := Request.eval P _ M (alignPoint R P x)
  let selectRequest := Request.select P s y
  let maskRequest := Request.masks P n owner values s (project s y)
  have hEval : evalRequest.valid m k := ⟨hp, trivial⟩
  have hSelect : selectRequest.valid m k := ⟨hP, trivial⟩
  have hMask : maskRequest.valid m k := ⟨hP, trivial⟩
  obtain ⟨ee, se, _, me, re⟩ :=
    liftAdapterExact m P R hP.2 (fun p _ => hr p.val p.property) n owner values M x s (project s y)
  have he : e = evalRequest.encode := ee
  have hb : b = selectRequest.encode := by
    change prepareSelection m (pairWords q (pairWords mask (run e))) = selectRequest.encode
    rw [he, hrun evalRequest hEval]
    exact se
  have hc : c = maskRequest.encode := by
    change prepareMasks m (pairWords q (pairWords mask (run b))) = maskRequest.encode
    rw [hb, hrun selectRequest hSelect]
    exact me
  rw [hc, hrun maskRequest hMask]
  exact re

end LiftingDispatcher



section DispatcherRefinement

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec UniversalAlgebra
open AffineChartWordsSpec
open FieldArithmeticSpec (Request encodeEquation)
open TimeModelSpec (pairWords)

theorem componentPull_dispatch {m k : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (s : Finset V)
    (e : ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace)
    (run : Word → Word) (good : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let R := LearningSpec.componentProduct F s
    let G := LearningSpec.restrictFamily F (fun i : s => i.val)
    ∀ {n : Nat} (owner : R.space.Coordinate → Fin n) (values : Fin n → List R.space.Point),
      run (pullRequestWord m (pairWords (encodeQuotients R.space.toPrimeSpace owner values)
        (pairWords (familyChartWord G R) (encodeEquation (embedLearnedEquation e))))) =
      true :: encodeEquation
        (FiniteDecisionSpec.pullRow (R.coordinateIso.toHom.comp G.parametrization) (embedLearnedEquation e)) := by
  intro R G n owner values
  have h := pullRequestExact F s e k owner values
  change run (AffineChartWordsSpec.pullRequestWord m _) = _
  rw [h.1]
  exact (good _ h.2.1).trans h.2.2

/-- The composed chart uses the two actual dispatcher results. Inconsistency
emits no composition request. The row list can be collected from the preceding
applications of `componentPull_dispatch`. -/
theorem refinement_dispatch {m k : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    {D : V → Type u} {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (out : LearningSpec.RoundResult F)
    (rows : List (Equation F.space.toPrimeSpace)) (hr : refinementRows F out = some rows)
    (hPrime : ∀ p ∈ F.space.primes, p ∣ m - 1)
    (run : Word → Word) (good : ∀ r : Request, r.valid m k → run r.encode = r.result) :
    let P := groupQuotients (fun x => (F.quotients x).space) F.space.validArity.1
    ∀ {n : Nat} (owner : P.space.Coordinate → Fin n) (values : Fin n → List P.space.Point),
      let q := encodeQuotients P.space.toPrimeSpace owner values
      let chart := familyChartWord F P
      let replies := FrameWordScansSpec.writeCounted (rows.map fun e => true :: encodeEquation e)
      let elimination := run (refinementEliminateWord m
        (pairWords (FieldArithmeticSpec.encodeSpace F.space.toPrimeSpace) replies))
      let compose := composeRequestWord m (pairWords q (pairWords chart elimination))
      match eliminate F.space.toPrimeSpace rows with
      | none => compose = [] ∧ FiniteDecisionSpec.affineRefinement F out = none
      | some C =>
        compose = (refinementCompose F P C).encode ∧
        FiniteDecisionSpec.affineRefinement F out =
          some ⟨selectLinear F.space C.free, F.quotients,
            F.parametrization.comp (chartHom F.space C)⟩ ∧
        storeCompositionWord m (pairWords q (pairWords chart (pairWords elimination (run compose)))) =
          familyChartWord
            ⟨selectLinear F.space C.free, F.quotients, F.parametrization.comp (chartHom F.space C)⟩ P := by
  intro P n owner values q chart replies elimination compose
  have hEl := refinementEliminateExact m k F.space.toPrimeSpace rows F.space.validArity.1 hPrime
  have hE : elimination = (Request.eliminate F.space.toPrimeSpace rows).result :=
    (congrArg run hEl.1).trans (good _ hEl.2)
  have hC := refinementComposeExact F out rows k hr owner values
  cases h : eliminate F.space.toPrimeSpace rows with
  | none =>
    simp only [h] at hC
    refine ⟨?_, hC.2⟩
    unfold compose
    rw [hE]
    exact hC.1
  | some C =>
    simp only [h] at hC
    have hc : compose = (refinementCompose F P C).encode := by
      unfold compose
      rw [hE]
      exact hC.1
    refine ⟨hc, hC.2.2.1, ?_⟩
    rw [hE, hc, good _ hC.2.1]
    exact hC.2.2.2

end DispatcherRefinement



section LocalQuotientTransport

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FieldArithmeticSpec FiniteDecisionSpec UniversalAlgebra
open WalksSpec (domainAlgebras)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def localQuotientSummary (data : FixedData w) (U : Finset A) :
    Option (PrimeLinearSpace m × List Word) :=
  (lookupQuotient data.quotient U).map fun entry =>
    (entry.space, (Finset.univ : Finset ↥U).sort.map (fun a =>
      encodeVector (P := entry.space.toPrimeSpace) (entry.value a)))

/-- The entire value vector for one variable is determined only by the fixed
dictionary entry on that domain, in that domain's canonical value order. -/
private theorem localQuotientSummary_of_lookup (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (x : S.Variable) :
    localQuotientSummary data (S.domains x) =
      some ((Q x).space, (S.values x).map (fun a =>
        encodeVector (P := (Q x).space.toPrimeSpace) ((quotientMap (Q x)).toFun a))) := by
  unfold getQuotients at hQ
  split at hQ
  · rename_i h
    cases hQ
    apply Option.map_eq_some_iff.mpr
    refine ⟨_, (Option.some_get (h x)).symm, ?_⟩
    rfl
  · cases hQ

/-- Canonical reindexing preserves each local quotient's encoded list of values. -/
theorem localQuotientValues_relabel (data : FixedData w)
    {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
    (hd : ∀ x, T.domains (e x) = S.domains x)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (R : ∀ y, LinearQuotient (domainAlgebras T.operations y))
    (hQ : getQuotients data S = some Q) (hR : getQuotients data T = some R)
    (x : S.Variable) :
    (S.values x).map (fun a => encodeVector (P := (Q x).space.toPrimeSpace) ((quotientMap (Q x)).toFun a)) =
      (T.values (e x)).map (fun a =>
        encodeVector (P := (R (e x)).space.toPrimeSpace) ((quotientMap (R (e x))).toFun a)) := by
  have he := congrArg (localQuotientSummary data) (hd x)
  rw [localQuotientSummary_of_lookup data T R hR, localQuotientSummary_of_lookup data S Q hQ] at he
  exact congrArg Prod.snd (Option.some.inj he).symm

end LocalQuotientTransport

section FixedQuotientLookup

open FrameLocalTablesSpec (domainWord)
open private FrameLocalTables.domainWord_inj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def encodeLocalQuotient (entry : PrimeLinearSpace m × List Word) : Word :=
  true :: (encodeSpace entry.1.toPrimeSpace ++ encodeList id entry.2)

/-- The finite-control lookup returns one domain's quotient header and the
coordinate vectors of its values in carrier order. -/
noncomputable def localQuotientWord (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    Word → Word :=
  FieldArithmetic.lookupWord <| (Finset.univ : Finset (Finset A)).toList.map fun U =>
    (domainWord number U, ((localQuotientSummary data U).map encodeLocalQuotient).getD [])

theorem localQuotientWord_polyTime (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    polyTime id id (localQuotientWord data number) :=
  FieldArithmetic.lookupWord_polyTime _

private theorem localQuotientWord_domain (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (U : Finset A) :
    localQuotientWord data number (domainWord number U) =
      ((localQuotientSummary data U).map encodeLocalQuotient).getD [] := by
  let entry := fun V : Finset A =>
    (domainWord number V, ((localQuotientSummary data V).map encodeLocalQuotient).getD [])
  let table := (Finset.univ : Finset (Finset A)).toList.map entry
  let key := fun r : Word × Word => r.1 == domainWord number U
  have hm : entry U ∈ table := List.mem_map.mpr ⟨U, by simp, rfl⟩
  obtain ⟨found, h⟩ := Option.isSome_iff_exists.mp
    (show (table.find? key).isSome from List.find?_isSome.mpr ⟨entry U, hm, by simp [entry, key]⟩)
  have hw := List.find?_some (p := key) h
  obtain ⟨V, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hVU : V = U := FrameLocalTables.domainWord_inj number (beq_iff_eq.mp hw)
  change (table.find? key).elim [] Prod.snd = _
  subst V
  rw [h]
  rfl

theorem localQuotientWord_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) :
    localQuotientWord data number (domainWord number (S.domains x)) =
      true :: (encodeSpace (Q x).space.toPrimeSpace ++ encodeList
        (fun a => encodeVector (P := (Q x).space.toPrimeSpace) ((quotientMap (Q x)).toFun a))
        (S.values x)) := by
  rw [localQuotientWord_domain, localQuotientSummary_of_lookup data S Q hQ x]
  simp [encodeLocalQuotient, encodeList, List.flatMap_map]

end FixedQuotientLookup

section FixedQuotientPrefix

open FrameLocalTablesSpec (domainWord)
open FrameEncodingSpec (readCounted)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private noncomputable def domainQuotientPrefix (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Option Word :=
  match localQuotientWord data number input with
  | true :: payload => some (pairWords payload [])
  | _ => none

/-- Read a bounded domain word, emit its quotient record, and leave the
rest of the input after the self-delimiting reply. -/
noncomputable def readLocalQuotient (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : Word → Word :=
  FrameEncoding.BoundedPrefix.reply (FrameEncoding.BoundedPrefix.domainWidth (Fintype.card A))
    (domainQuotientPrefix data number)

private theorem domainQuotientPrefix_key {data : FixedData w}
    {number : A ≃ Fin (Fintype.card A)} {input output : Word}
    (h : domainQuotientPrefix data number input = some output) :
    ∃ U : Finset A, domainWord number U = input := by
  unfold domainQuotientPrefix localQuotientWord FieldArithmetic.lookupWord at h
  split at h
  · rename_i payload hmatch
    cases hfind : ((Finset.univ : Finset (Finset A)).toList.map fun U =>
      (domainWord number U, ((localQuotientSummary data U).map encodeLocalQuotient).getD [])).find?
        (fun r => r.1 == input) with
    | none => rw [hfind] at hmatch; contradiction
    | some row =>
      have he := beq_iff_eq.mp (List.find?_some (p := fun r : Word × Word => r.1 == input) hfind)
      obtain ⟨U, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
      exact ⟨U, he⟩
  · contradiction

theorem readLocalQuotient_polyTime (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    polyTime id id (readLocalQuotient data number) := by
  let words := (Finset.univ : Finset (Finset A)).toList.map fun U =>
    (domainQuotientPrefix data number (domainWord number U)).getD []
  unfold readLocalQuotient
  apply FrameEncoding.BoundedPrefix.time _ (words.map List.length).sum
  intro input output _ h
  obtain ⟨U, rfl⟩ := domainQuotientPrefix_key h
  have hm : output ∈ words := List.mem_map.mpr ⟨U, by simp, by simp [h]⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hm)

private theorem domainWord_read (number : A ≃ Fin (Fintype.card A)) (U : Finset A) (tail : Word) :
    readCounted readUnary (domainWord number U ++ tail) =
      some (FrameLocalTablesSpec.domainTokens number U, tail) := by
  unfold domainWord FrameLocalTablesSpec.counted readCounted
  simp only [List.append_assoc, bind, readUnary_encode, Option.bind_some]
  simpa using readList_written readUnary (FrameLocalTablesSpec.domainTokens number U)
    unary id tail (fun _ _ _ => readUnary_encode _ _)

/-- A successful domain lookup at the start of a frame returns the exact
fixed local quotient record and preserves the following domain or table. -/
theorem readLocalQuotient_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) (tail : Word) :
    readLocalQuotient data number (domainWord number (S.domains x) ++ tail) =
      true :: pairWords (encodeSpace (Q x).space.toPrimeSpace ++ encodeList
        (fun a => encodeVector (P := (Q x).space.toPrimeSpace) ((quotientMap (Q x)).toFun a)) (S.values x)) tail := by
  let output := encodeSpace (Q x).space.toPrimeSpace ++ encodeList
    (fun a => encodeVector (P := (Q x).space.toPrimeSpace) ((quotientMap (Q x)).toFun a)) (S.values x)
  have exactHit : domainQuotientPrefix data number (domainWord number (S.domains x)) =
      some (pairWords output []) := by
    unfold domainQuotientPrefix
    rw [localQuotientWord_frame data number S Q hQ x]
  have first : ∀ p : Word, p <+: domainWord number (S.domains x) →
      p ≠ domainWord number (S.domains x) → domainQuotientPrefix data number p = none := by
    intro p hprefix hne
    cases hp : domainQuotientPrefix data number p with
    | none => rfl
    | some out =>
      obtain ⟨U, rfl⟩ := domainQuotientPrefix_key hp
      obtain ⟨rest, he⟩ := hprefix
      have hl := domainWord_read number U rest
      rw [he] at hl
      have hr := domainWord_read number (S.domains x) []
      simp only [List.append_nil] at hr
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans hr))
      exact False.elim (hne (by simpa using he))
  have hsize : (domainWord number (S.domains x)).length ≤
      FrameEncoding.BoundedPrefix.domainWidth (Fintype.card A) :=
    (FrameLocalTables.localWordBounds number).1 _
  unfold readLocalQuotient FrameEncoding.BoundedPrefix.reply
  rw [FrameEncoding.BoundedPrefix.read_complete hsize exactHit first]
  change true :: (pairWords output [] ++ tail) = true :: pairWords output tail
  simp [TimeModelSpec.pairWords, List.append_assoc]

end FixedQuotientPrefix




section LiftingAdapterSize

open AffineChartWordsSpec
open TimeModelSpec (unary readUnary readList splitPrefix pairWords unpairWords)
open FieldArithmeticSpec (encodeList)
open private readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private vectorBlockAt readProperVector readVectorResult maskLength selectedHeader
  readOwnerMasks readRetained ownerBlocks keepPositions keptBlocks retainedPositions restrictRecord
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords

private theorem properVector_length {header : SpaceHeader} {w : Word}
    {blocks : List (List Nat)} (h : readProperVector header w = some blocks) :
    (writeVectorBlocks blocks).length ≤ w.length := by
  unfold readProperVector at h
  obtain ⟨⟨xs, tail⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    obtain rfl := Option.some.inj h
    rw [readVectorBlocks_splits hread, List.append_nil]

private theorem vectorResult_length {header : SpaceHeader} {w payload : Word}
    (h : readVectorResult header w = some payload) : payload.length ≤ w.length := by
  rcases w with _ | ⟨tag, bits⟩
  · contradiction
  cases tag <;> try contradiction
  unfold readVectorResult at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := Option.some.inj h
  exact Nat.le_succ _

private theorem alignedVector_length (ambient parameter : SpaceHeader)
    (blocks : List (List Nat)) (n : Nat)
    (ha : (writeSpaceHeader ambient).length ≤ n) (hb : (writeVectorBlocks blocks).length ≤ n) :
    (writeVectorBlocks (ambient.map fun b => vectorBlockAt parameter blocks b.1)).length ≤ n * n := by
  rw [writeVectorBlocks, List.flatMap_map]
  refine (flatMapBits_length_le _ ambient n ?_).trans
    (Nat.mul_le_mul_right n ((header_count_le ambient).trans ha))
  intro p _
  cases h : (parameter.zip blocks).find? (fun b => b.1.1 == p.1) with
  | none => simp [vectorBlockAt, h]
  | some entry =>
    have hm := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
    simpa [vectorBlockAt, h] using (flatMapBits_entry_le (fun b => b.flatMap unary) hm).trans hb

private theorem keepPositions_length {α : Type} (write : α → Word) (keep : List Bool)
    (data : List α) : ((keepPositions keep data).flatMap write).length ≤ (data.flatMap write).length := by
  induction keep generalizing data with
  | nil => simp [keepPositions]
  | cons b bs ih =>
    cases data with
    | nil => simp [keepPositions]
    | cons x xs =>
      cases b
      · simp only [keepPositions, List.zip_cons_cons, List.filterMap_cons, Bool.false_eq_true,
          ite_false, List.flatMap_cons, List.length_append]
        exact (ih xs).trans (Nat.le_add_left ..)
      · simp only [keepPositions, List.zip_cons_cons, List.filterMap_cons, ite_true, List.flatMap_cons,
          List.length_append]
        exact Nat.add_le_add_left (ih xs) _

private theorem keptBlocks_length {α : Type} (write : α → Word) (keep : List (List Bool))
    (data : List (List α)) :
    ((keptBlocks keep data).flatMap (fun xs => xs.flatMap write)).length ≤
      (data.flatMap (fun xs => xs.flatMap write)).length := by
  induction keep generalizing data with
  | nil => simp [keptBlocks]
  | cons marks rest ih =>
    cases data with
    | nil => simp [keptBlocks]
    | cons xs xss =>
      have hcons : keptBlocks (marks :: rest) (xs :: xss) =
          if marks.any id then keepPositions marks xs :: keptBlocks rest xss else keptBlocks rest xss := by
        unfold keptBlocks
        rw [List.zip_cons_cons, List.filterMap_cons]
        cases h : marks.any id <;> simp only [h, Bool.false_eq_true, ite_false, ite_true]
      rw [hcons]
      split
      · simp only [List.flatMap_cons, List.length_append]
        exact Nat.add_le_add (keepPositions_length write marks xs) (ih xss)
      · simp only [List.flatMap_cons, List.length_append]
        exact (ih xss).trans (Nat.le_add_left ..)

private theorem ownerMasks_splits {counts : List Nat} {w rest : Word} {masks : List Word}
    (h : readOwnerMasks counts w = some (masks, rest)) :
    w = masks.flatMap (encodeList (fun bit => [bit])) ++ rest ∧ masks.length = counts.length := by
  induction counts generalizing w rest masks with
  | nil =>
    change some ([], w) = some (masks, rest) at h
    cases Option.some.inj h
    simp
  | cons n ns ih =>
    simp only [readOwnerMasks, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, tail⟩, hu, h⟩ := h
    change (if k ≠ n then none else _) = some (masks, rest) at h
    split at h
    · contradiction
    · rename_i hkn
      have hkn : k = n := by simpa using hkn
      subst k
      obtain ⟨⟨bits, more⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ms, ending⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
      change readOwnerMasks ns more = some (ms, ending) at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨hlen, ht⟩ := splitPrefix_exact.mp hs
      change tail = bits ++ more at ht
      obtain ⟨hmore, hcount⟩ := ih hm
      have hBits : (bits.flatMap (fun bit => [bit])) = bits := by
        induction bits <;> simp_all
      rw [readUnary_exact.mp hu, ht, hmore]
      simp [encodeList, hlen, hBits, List.append_assoc, hcount]

private def liftingSizeBound (n : Nat) : Nat := 20 * (n + 1)^3

private theorem liftingSize_components (n : Nat) :
    n ≤ (n + 1)^3 ∧ 1 ≤ (n + 1)^3 ∧ n * (n + 1) ≤ (n + 1)^3 ∧ n * n ≤ (n + 1)^3 := by
  obtain ⟨hN, hOne, hWidth, hSquare⟩ := refinementSize_components n
  have hGrow : (n + 1)^2 ≤ (n + 1)^3 := by
    calc
      _ = (n + 1)^2 * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1)^2 * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le n))
      _ = _ := (pow_succ _ 2).symm
  exact ⟨hN.trans hGrow, hOne.trans hGrow, hWidth.trans hGrow, hSquare.trans hGrow⟩

private theorem prepareEvaluation_length (m : Nat) (input : Word) :
    (prepareEvaluation m input).length ≤ liftingSizeBound input.length := by
  unfold prepareEvaluation AffineChartWordsSpec.prepareEvaluation
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨chart, arg⟩, hp, Q, hq, ⟨parameter, matrix⟩, hc,
    ⟨header, dense⟩, hchart, x, hx, h⟩ := h
  obtain rfl := Option.some.inj h
  obtain ⟨hqsize, hsave⟩ := pairPart_lengths hf
  obtain ⟨hcsize, hargSize⟩ := pairPart_lengths hp
  obtain ⟨hheader, _⟩ := chartPart_lengths hc
  have hqheader := (quotientHeader_length_le hq).trans hqsize
  have hdense := (pairPart_lengths hchart).2.trans (hcsize.trans hsave)
  have hwidth := dimensionWords_length_le Q.space parameter input.length hqheader
    (hheader.trans (hcsize.trans hsave))
  have hvec := alignedVector_length Q.space parameter x input.length hqheader
    ((properVector_length hx).trans (hargSize.trans hsave))
  obtain ⟨hN, hOne, hProd, hSquare⟩ := liftingSize_components input.length
  simp only [List.length_append, refinement_unary_length, liftingSizeBound]
  omega

private theorem prepareSelection_length (m : Nat) (input : Word) :
    (prepareSelection m input).length ≤ liftingSizeBound input.length := by
  unfold prepareSelection AffineChartWordsSpec.prepareSelection
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨selected, result⟩, hp, Q, hq, h⟩ := h
  split at h
  · contradiction
  · obtain ⟨value, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hqsize, hsave⟩ := pairPart_lengths hf
    obtain ⟨hselected, hresult⟩ := pairPart_lengths hp
    have hqheader := (quotientHeader_length_le hq).trans hqsize
    have hs := hselected.trans hsave
    have hvalue := (vectorResult_length hv).trans (hresult.trans hsave)
    obtain ⟨hN, hOne, _, _⟩ := liftingSize_components input.length
    simp only [List.length_append, refinement_unary_length, liftingSizeBound]
    omega

private theorem prepareMasks_length (m : Nat) (input : Word) :
    (prepareMasks m input).length ≤ liftingSizeBound input.length := by
  unfold prepareMasks AffineChartWordsSpec.prepareMasks
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨selected, result⟩, hp, Q, hq, h⟩ := h
  split at h
  · contradiction
  · obtain ⟨value, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    obtain ⟨hqsize, hsave⟩ := pairPart_lengths hf
    obtain ⟨hselected, hresult⟩ := pairPart_lengths hp
    have hs := hselected.trans hsave
    have hvalue := (vectorResult_length hv).trans (hresult.trans hsave)
    obtain ⟨hN, hOne, _, _⟩ := liftingSize_components input.length
    simp only [List.length_append, refinement_unary_length, liftingSizeBound]
    omega

private theorem encodedOwnerCount_le (masks : List Word) :
    masks.length ≤ (masks.flatMap (encodeList (fun bit => [bit]))).length := by
  induction masks with
  | nil => simp
  | cons bits masks ih =>
    have hb : 1 ≤ (encodeList (fun bit => [bit]) bits).length := by
      simp only [encodeList, List.length_append, refinement_unary_length]
      omega
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

private theorem readMasks_length (m : Nat) (input : Word) :
    (readMasks m input).length ≤ liftingSizeBound input.length := by
  unfold readMasks AffineChartWordsSpec.readMasks
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, result⟩, hf, Q, hq, h⟩ := h
  rcases result with _ | ⟨tag, payload⟩
  · contradiction
  cases tag <;> try contradiction
  obtain ⟨⟨masks, tail⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    obtain rfl := Option.some.inj h
    have hp := (ownerMasks_splits hm).1
    simp only [List.append_nil] at hp
    have hfLen : (true :: payload).length ≤ input.length := (pairPart_lengths hf).2
    rw [List.length_cons, hp] at hfLen
    have hcount := encodedOwnerCount_le masks
    obtain ⟨hN, hOne, _, _⟩ := liftingSize_components input.length
    change ((unary masks.length ++ masks.flatMap (encodeList (fun bit => [bit]))).length + 1) ≤
      liftingSizeBound input.length
    simp only [List.length_append, refinement_unary_length, liftingSizeBound]
    omega

private theorem restrictChart_length (m : Nat) (input : Word) :
    (restrictChartWord m input).length ≤ liftingSizeBound input.length := by
  unfold restrictChartWord AffineChartWordsSpec.restrictChartWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, saved⟩, hf, ⟨chart, retained⟩, hp, Q, hq, ordinals, ho,
    ⟨parameter, matrix⟩, hc, h⟩ := h
  obtain rfl := Option.some.inj h
  obtain ⟨_, hsave⟩ := pairPart_lengths hf
  obtain ⟨hcsize, _⟩ := pairPart_lengths hp
  obtain ⟨hheader, hdense⟩ := chartPart_lengths hc
  have hheadLen := hheader.trans (hcsize.trans hsave)
  have hmatLen := hdense.trans (hcsize.trans hsave)
  have hd := keptBlocks_length (fun r => r.flatMap unary) (retainedPositions Q.space Q.owners ordinals) matrix
  change (writeDenseBlocks (keptBlocks (retainedPositions Q.space Q.owners ordinals) matrix)).length ≤
    (writeDenseBlocks matrix).length at hd
  obtain ⟨hN, hOne, _, _⟩ := liftingSize_components input.length
  simp only [pairWords_length, liftingSizeBound]
  omega


private theorem countedWord_splits {α : Type} {read : Word → Option (α × Word)}
    {write : α → Word} {input rest : Word} {xs : List α}
    (sound : ∀ {w x tail}, read w = some (x, tail) → w = write x ++ tail)
    (h : FrameEncodingSpec.readCounted read input = some (xs, rest)) :
    input = encodeList write xs ++ rest := by
  unfold FrameEncodingSpec.readCounted at h
  obtain ⟨⟨n, tail⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ht, hcount⟩ := readList_splits sound h
  rw [readUnary_exact.mp hn, ht, hcount, encodeList, List.append_assoc]

private theorem quotientRecord_splits {m : Nat} {word : Word} {Q : QuotientRecord}
    (h : readQuotientWord m word = some Q) : word = Q.encode := by
  unfold readQuotientWord at h
  obtain ⟨⟨space, rest⟩, hspace, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, more⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨owners, afterOwners⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨values, tail⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    obtain rfl := Option.some.inj h
    obtain ⟨howners, _⟩ := readList_splits (fun h => readResidue_splits h) ho
    obtain ⟨hvalues, hcount⟩ := readList_splits
      (fun h => countedWord_splits (fun h => readVectorBlocks_splits h) h) hv
    change more = _ at howners
    change afterOwners = _ at hvalues
    rw [readSpaceHeader_splits hspace, readUnary_exact.mp hn, howners, hvalues, hcount]
    simp [QuotientRecord.encode, List.append_assoc]

private theorem retainedWord_count {n : Nat} {input : Word} {ordinals : List Nat}
    (h : readRetained n input = some ordinals) : ordinals.length ≤ input.length := by
  unfold readRetained at h
  obtain ⟨⟨count, tail⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ords, rest⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  cases rest with
  | cons => contradiction
  | nil =>
    change (if ords.Pairwise (· < ·) ∧ ∀ a ∈ ords, a < n then some ords else none) = some ordinals at h
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨_, hcount⟩ := readList_splits (fun h => readUnary_exact.mp h) ho
      rw [readUnary_exact.mp hc, hcount, List.length_append, refinement_unary_length]
      omega
    · contradiction

private theorem unaryFields_length_ge (xs : List Nat) :
    xs.length ≤ (xs.flatMap unary).length := by
  induction xs with
  | nil => simp
  | cons a b ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append, refinement_unary_length]
    omega

private theorem ownerBlocks_length (space : SpaceHeader) (owners : List Nat) :
    (ownerBlocks space owners).flatten.length ≤ owners.length := by
  induction space generalizing owners with
  | nil => simp [ownerBlocks]
  | cons pn rest ih =>
    rcases pn with ⟨p, n⟩
    have ht := ih (owners.drop n)
    simp only [ownerBlocks, List.flatten_cons, List.length_append,
      List.length_take, List.length_drop] at ht ⊢
    omega

private theorem flatMapMarkers_length {α : Type} (xs : List α) :
    (xs.flatMap (fun _ => [true])).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem flatMapBlockMarkers_length {α : Type} (xs : List (List α)) :
    (xs.flatMap (fun block => block.flatMap (fun _ => [true]))).length = xs.flatten.length := by
  induction xs with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.flatMap_cons, List.flatten_cons, List.length_append, ih]
    rw [flatMapMarkers_length]

private theorem retainedOwners_count (space : SpaceHeader) (owners ordinals : List Nat) :
    (keptBlocks (retainedPositions space owners ordinals) (ownerBlocks space owners)).flatten.length ≤
      owners.length := by
  have h := keptBlocks_length (fun (_ : Nat) => [true]) (retainedPositions space owners ordinals)
    (ownerBlocks space owners)
  simp only [flatMapBlockMarkers_length] at h
  exact h.trans (ownerBlocks_length space owners)

private theorem retainedPositions_count (space : SpaceHeader) (owners ordinals : List Nat)
    {bits : List Bool} (h : bits ∈ retainedPositions space owners ordinals) :
    bits.length ≤ owners.length := by
  obtain ⟨block, hb, rfl⟩ := List.mem_map.mp h
  rw [List.length_map]
  apply Nat.le_trans _ (ownerBlocks_length space owners)
  simpa only [flatMapBlockMarkers_length, flatMapMarkers_length] using
    (flatMapBits_entry_le (fun xs : List Nat => xs.flatMap fun _ => [true]) hb)

private theorem restrictSpace_length (q : QuotientRecord) (ordinals : List Nat) (n : Nat)
    (hspace : (writeSpaceHeader q.space).length ≤ n)
    (hOwners : q.owners.length ≤ n) :
    (writeSpaceHeader (restrictRecord q ordinals).space).length ≤ n + 1 + 2 * (n * (n + 1)) := by
  let keep := retainedPositions q.space q.owners ordinals
  let kept := (q.space.zip keep).filterMap fun ((p, _), bits) =>
    if (bits.filter id).length = 0 then none else some (p, (bits.filter id).length)
  have heq : (restrictRecord q ordinals).space = kept := rfl
  have hcount : kept.length ≤ n :=
    (List.length_filterMap_le ..).trans ((by simp [List.length_zip] :
      (q.space.zip keep).length ≤ q.space.length).trans ((header_count_le q.space).trans hspace))
  have hBlocks : (kept.flatMap fun pn : Nat × Nat => unary pn.1 ++ unary pn.2).length ≤
      2 * (n * (n + 1)) := by
    have h := flatMapBits_length_le (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) kept
      (2 * (n + 1)) (by
      intro pn hpn
      obtain ⟨⟨⟨p, width⟩, bits⟩, hb, he⟩ := List.mem_filterMap.mp hpn
      have hParts := List.of_mem_zip hb
      have hp := (flatMapBits_entry_le (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) hParts.1).trans
        (show _ ≤ n from (show _ ≤ (writeSpaceHeader q.space).length from by
          simp only [writeSpaceHeader, encodeList, List.length_append]; omega).trans hspace)
      have hbLen := (retainedPositions_count q.space q.owners ordinals hParts.2).trans hOwners
      have hFilter := List.length_filter_le (p := id) bits
      change (if (bits.filter id).length = 0 then none else some (p, (bits.filter id).length)) =
        some pn at he
      split at he
      · contradiction
      · obtain rfl := Option.some.inj he
        simp only [List.length_append, refinement_unary_length] at hp ⊢
        omega)
    calc
      _ ≤ kept.length * (2 * (n + 1)) := h
      _ ≤ n * (2 * (n + 1)) := Nat.mul_le_mul_right _ hcount
      _ = _ := by ac_rfl
  rw [heq]
  simp only [writeSpaceHeader, encodeList, List.length_append, refinement_unary_length]
  omega

private theorem restrictOwnerWords_length (q : QuotientRecord) (ordinals : List Nat) (n : Nat)
    (hOwners : q.owners.length ≤ n) (hOrdinals : ordinals.length ≤ n) :
    ((restrictRecord q ordinals).owners.flatMap unary).length ≤ n * (n + 1) := by
  let owners := (restrictRecord q ordinals).owners
  have hCount : owners.length ≤ n := by
    change (((keptBlocks (retainedPositions q.space q.owners ordinals)
      (ownerBlocks q.space q.owners)).flatten).map ordinals.idxOf).length ≤ n
    rw [List.length_map]
    exact (retainedOwners_count q.space q.owners ordinals).trans hOwners
  apply (flatMapBits_length_le unary owners (n + 1) ?_).trans (Nat.mul_le_mul_right _ hCount)
  intro index hindex
  obtain ⟨owner, _, rfl⟩ := List.mem_map.mp hindex
  simp only [refinement_unary_length]
  exact Nat.add_le_add_right ((List.idxOf_le_length).trans hOrdinals) 1

private theorem keptQuotientGroup_length (keep : List (List Bool)) (rows : List (List (List Nat))) :
    (encodeList writeVectorBlocks (rows.map (keptBlocks keep))).length ≤
      (encodeList writeVectorBlocks rows).length := by
  simp only [encodeList, List.length_append, List.length_map]
  apply Nat.add_le_add_left
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (keptBlocks_length unary keep row) ih

private theorem restrictedValues_length (q : QuotientRecord) (ordinals : List Nat) (n : Nat)
    (hQ : q.encode.length ≤ n) (hOrd : ordinals.length ≤ n) :
    (encodeList (encodeList writeVectorBlocks) (restrictRecord q ordinals).values).length ≤
      n + 1 + n * n := by
  let keep := retainedPositions q.space q.owners ordinals
  let owners := ordinals.filterMap fun i => q.values[i]?.map (fun rows => rows.map (keptBlocks keep))
  have hcount : owners.length ≤ n := (List.length_filterMap_le ..).trans hOrd
  have hPayload : (owners.flatMap (encodeList writeVectorBlocks)).length ≤ n * n := by
    apply (flatMapBits_length_le (encodeList writeVectorBlocks) owners n ?_).trans
      (Nat.mul_le_mul_right _ hcount)
    intro rows hr
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hr
    obtain ⟨oldRows, hold, he⟩ := Option.map_eq_some_iff.mp hi
    subst rows
    have hgroupLen := flatMapBits_entry_le (encodeList writeVectorBlocks) (List.mem_of_getElem? hold)
    have hsourcePayload : (q.values.flatMap (encodeList writeVectorBlocks)).length ≤ q.encode.length := by
      simp only [QuotientRecord.encode, List.length_append]
      omega
    exact (keptQuotientGroup_length keep oldRows).trans (hgroupLen.trans (hsourcePayload.trans hQ))
  change (encodeList (encodeList writeVectorBlocks) owners).length ≤ _
  simp only [encodeList, List.length_append, refinement_unary_length]
  change _ + (owners.flatMap (encodeList writeVectorBlocks)).length ≤ _
  omega

private theorem restrictQuotient_length (m : Nat) (input : Word) :
    (restrictQuotientWord m input).length ≤ liftingSizeBound input.length := by
  unfold restrictQuotientWord AffineChartWordsSpec.restrictQuotientWord
  apply optionOutput_length_le
  intro output h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨quotient, retained⟩, hf, q, hq, ordinals, ho, h⟩ := h
  obtain rfl := Option.some.inj h
  obtain ⟨hqsize, hrsup⟩ := pairPart_lengths hf
  have hQ : q.encode.length ≤ input.length :=
    quotientRecord_splits hq ▸ hqsize
  have hHeader := (quotientHeader_length_le hq).trans hqsize
  have hOrd := (retainedWord_count ho).trans hrsup
  have hOwner : q.owners.length ≤ input.length := by
    have hPayload := unaryFields_length_ge q.owners
    simp only [QuotientRecord.encode, List.length_append] at hQ
    omega
  have hspaceOut := restrictSpace_length q ordinals input.length hHeader hOwner
  have hownerOut := restrictOwnerWords_length q ordinals input.length hOwner hOrd
  have hvaluesOut := restrictedValues_length q ordinals input.length hQ hOrd
  obtain ⟨hN, hOne, hProd, hSquare⟩ := liftingSize_components input.length
  simp only [encodeList, List.length_append] at hvaluesOut
  simp only [QuotientRecord.encode, List.length_append, liftingSizeBound]
  omega

theorem liftWordSize :
    ∀ m : Nat, ∃ bound : Polynomial Nat,
    ∀ run ∈ [prepareEvaluation m, prepareSelection m, prepareMasks m, readMasks m,
      restrictQuotientWord m, restrictChartWord m],
      ∀ input : Word, (run input).length ≤ bound.eval input.length := by
  intro m
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1)^3, ?_⟩
  intro run hrun input
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrun
  rcases hrun with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [liftingSizeBound] using prepareEvaluation_length m input
  · simpa [liftingSizeBound] using prepareSelection_length m input
  · simpa [liftingSizeBound] using prepareMasks_length m input
  · simpa [liftingSizeBound] using readMasks_length m input
  · simpa [liftingSizeBound] using restrictQuotient_length m input
  · simpa [liftingSizeBound] using restrictChart_length m input

end LiftingAdapterSize


section LocalScopeLookup

open FrameEncodingSpec (frameWord recordBound)
open FiniteDecisionSpec

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def localScopeBound (data : FixedData w) : Nat :=
  recordBound (Fintype.card A) data.arityBound data.arityBound 1

private noncomputable def localScopeKeys (B : Nat) : List Word :=
  letI : Finite {bits : Word // bits.length ≤ B} := (List.finite_length_le Bool B).to_subtype
  letI := Fintype.ofFinite {bits : Word // bits.length ≤ B}
  (Finset.univ : Finset {bits : Word // bits.length ≤ B}).toList.map Subtype.val

/-- Once a scope is placed in local variable order, one occurrence is a
bounded word. Its data can be tabulated as part of the fixed template. -/
noncomputable def localScopeSetup (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : Word → Word :=
  FieldArithmetic.lookupWord ((localScopeKeys (localScopeBound data)).map fun input =>
    (input, prepareInitial data number input))

theorem localScopeSetup_polyTime (data : FixedData w) (number : A ≃ Fin (Fintype.card A)) :
    polyTime id id (localScopeSetup data number) :=
  FieldArithmetic.lookupWord_polyTime _

theorem localScopeSetup_exact (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (input : Word) (h : input.length ≤ localScopeBound data) :
    localScopeSetup data number input = prepareInitial data number input := by
  let keys := localScopeKeys (localScopeBound data)
  let table := keys.map fun bits => (bits, prepareInitial data number bits)
  let key := fun p : Word × Word => p.1 == input
  have hk : input ∈ keys := by
    unfold keys localScopeKeys
    exact List.mem_map.mpr ⟨⟨input, h⟩, by simp, rfl⟩
  have hm : (input, prepareInitial data number input) ∈ table :=
    List.mem_map.mpr ⟨input, hk, rfl⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
    (show (table.find? key).isSome from List.find?_isSome.mpr ⟨_, hm, by simp [key]⟩)
  have hw := List.find?_some (p := key) hr
  obtain ⟨bits, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hr)
  have he : bits = input := beq_iff_eq.mp hw
  change (table.find? key).elim [] Prod.snd = _
  subst bits
  rw [hr]
  rfl

end LocalScopeLookup

section AdapterPairParsing

/-- Split the common quotient, chart or selection, and payload fields. -/
abbrev parseAdapterTriple := AffineArrayScans.parseAdapterTriple

abbrev adapterTripleEncoding := AffineArrayScans.adapterTripleEncoding

abbrev adapterTripleReply := AffineArrayScans.adapterTripleReply

theorem parseAdapterTriple_time :
    polyTime id adapterTripleReply parseAdapterTriple :=
  AffineArrayScans.parseAdapterTriple_time

theorem withAdapterTriple_time {f : Word × Word × Word → Word}
    (hf : polyTime adapterTripleEncoding id f) :
    polyTime id id (fun bits => ((parseAdapterTriple bits).map f).getD []) :=
  AffineArrayScans.withAdapterTriple_time hf

end AdapterPairParsing

/-- Keep the actual chart payload when both success and consistency are tagged. -/
abbrev readEliminationSuccess := AffineArrayScans.readEliminationSuccess

theorem readEliminationSuccess_time : polyTime id id readEliminationSuccess :=
  AffineArrayScans.readEliminationSuccess_time

namespace AffineTimingBridge

open TimeModelSpec (Word readUnary readList)

theorem readSpaceHeader_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.readSpaceHeader m input =
      AffineHeaderScansSpec.readSpaceHeader m input := rfl

theorem writeSpaceHeader_agrees (header : AffineChartWordsSpec.SpaceHeader) :
    AffineChartWordsSpec.writeSpaceHeader header =
      AffineHeaderScansSpec.writeSpaceHeader header := rfl

theorem blockWidth_agrees (header : AffineChartWordsSpec.SpaceHeader) (p : Nat) :
    AffineChartWordsSpec.blockWidth header p =
      AffineHeaderScansSpec.blockWidth header p := rfl

theorem readVectorBlocks_agrees (header : AffineChartWordsSpec.SpaceHeader) (input : Word) :
    AffineChartWordsSpec.readVectorBlocks header input =
      AffineArrayScansSpec.readVectorBlocks header input := by
  induction header generalizing input with
  | nil => rfl
  | cons entry header ih =>
    rcases entry with ⟨p, n⟩
    have h : AffineChartWordsSpec.readResidue p = AffineArrayScansSpec.readResidue p := rfl
    simp [AffineChartWordsSpec.readVectorBlocks, AffineArrayScansSpec.readVectorBlocks,
      AffineArrayScansSpec.readResidues, h, ih]

theorem writeVectorBlocks_agrees (blocks : List (List Nat)) :
    AffineChartWordsSpec.writeVectorBlocks blocks =
      AffineArrayScansSpec.writeVectorBlocks blocks := rfl

theorem readDenseBlocks_agrees (parameter ambient : AffineChartWordsSpec.SpaceHeader)
    (input : Word) :
    AffineChartWordsSpec.readDenseBlocks parameter ambient input =
      AffineArrayScansSpec.readDenseBlocks parameter ambient input := by
  induction ambient generalizing input with
  | nil => rfl
  | cons entry ambient ih =>
    rcases entry with ⟨p, n⟩
    have h : AffineChartWordsSpec.readResidue p = AffineArrayScansSpec.readResidue p := rfl
    change AffineChartWordsSpec.readDenseBlocks parameter ((p, n) :: ambient) input =
      AffineArrayScansSpec.readDenseBlocksAligned
        ((p, n, AffineChartWordsSpec.blockWidth parameter p) ::
          AffineArrayScansSpec.alignDenseProfile parameter ambient) input
    simp only [AffineChartWordsSpec.readDenseBlocks, AffineArrayScansSpec.readDenseBlocksAligned,
      h, ih]
    rfl

theorem writeDenseBlocks_agrees (blocks : List (List (List Nat))) :
    AffineChartWordsSpec.writeDenseBlocks blocks =
      AffineArrayScansSpec.writeDenseBlocks blocks := rfl

theorem readEquationWord_agrees (ambient : AffineChartWordsSpec.SpaceHeader) (input : Word) :
    AffineChartWordsSpec.readEquationWord ambient input =
      AffineArrayScansSpec.readEquationWord ambient input := rfl

theorem eliminationChartHeader_agrees (header : AffineChartWordsSpec.SpaceHeader) (input : Word) :
    AffineChartWordsSpec.eliminationChartHeader header input =
      AffineArrayScansSpec.eliminationChartHeader header input := by
  induction header generalizing input with
  | nil => rfl
  | cons entry header ih =>
    rcases entry with ⟨p, n⟩
    simp [AffineChartWordsSpec.eliminationChartHeader, AffineArrayScansSpec.eliminationChartHeader,
      ih]

theorem readChartWord_agrees (m : Nat) (ambient : AffineChartWordsSpec.SpaceHeader)
    (input : Word) :
    AffineChartWordsSpec.readChartWord m ambient input =
      AffineRefinementTimeSpec.readChartWord m ambient input := by
  simp only [AffineChartWordsSpec.readChartWord, AffineRefinementTimeSpec.readChartWord,
    readSpaceHeader_agrees, readDenseBlocks_agrees]
  rfl

def toParentRecord (q : AffineQuotientScansSpec.QuotientRecord) :
    AffineChartWordsSpec.QuotientRecord :=
  ⟨q.space, q.owners, q.values⟩

theorem readQuotientWord_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.readQuotientWord m input =
      (AffineQuotientScansSpec.readQuotientWord m input).map toParentRecord := by
  have hv (space : AffineChartWordsSpec.SpaceHeader) :
      FrameEncodingSpec.readCounted (AffineChartWordsSpec.readVectorBlocks space) =
        AffineArrayScansSpec.readCountedVectors space := by
    rw [show AffineChartWordsSpec.readVectorBlocks space =
        AffineArrayScansSpec.readVectorBlocks space from funext (readVectorBlocks_agrees space)]
    rfl
  simp only [AffineChartWordsSpec.readQuotientWord, AffineQuotientScansSpec.readQuotientWord,
    readSpaceHeader_agrees, hv,
    show AffineChartWordsSpec.readResidue = AffineArrayScansSpec.readResidue from rfl]
  cases hspace : AffineHeaderScansSpec.readSpaceHeader m input with
  | none => rfl
  | some header =>
    obtain ⟨space, t⟩ := header
    cases hn : readUnary t with
    | none => simp [hn]
    | some count =>
      obtain ⟨n, t⟩ := count
      cases ho : readList (AffineArrayScansSpec.readResidue n) (space.map Prod.snd).sum t with
      | none => simp [hn, ho]
      | some ownerArray =>
        obtain ⟨owners, t⟩ := ownerArray
        cases hvals : readList (AffineArrayScansSpec.readCountedVectors space) n t with
        | none => simp [hn, ho, hvals]
        | some ownerValues =>
          obtain ⟨values, tail⟩ := ownerValues
          cases tail <;>
            simp [hn, ho, hvals, toParentRecord]

end AffineTimingBridge

/-- The initial producer's checked machine computes the same word on every input. -/
theorem prepareInitialTime : AffineChartWordsSpec.PrepareInitialTimeType.{u} :=
  AffineInitialPreparationTime.prepareInitialTime

section InitialResultTime

open AffineTimingBridge

private theorem eliminateInitial_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.eliminateInitial m input =
      AffineInitialResultTimeSpec.eliminateInitial m input := by
  simp only [AffineChartWordsSpec.eliminateInitial, AffineInitialResultTimeSpec.eliminateInitial,
    readQuotientWord_agrees, writeSpaceHeader_agrees, toParentRecord,
    AffineArrayScansSpec.readEquationList, bind, Option.bind_map, Function.comp_def,
    Option.bind_assoc]
  rfl

private theorem readEliminationChart_agrees (ambient : SpaceHeader) (payload : Word) :
    AffineChartWordsSpec.readEliminationChart ambient payload =
      AffineInitialResultTimeSpec.readEliminationChart ambient payload := by
  simp only [AffineChartWordsSpec.readEliminationChart, AffineInitialResultTimeSpec.readEliminationChart,
    eliminationChartHeader_agrees, readDenseBlocks_agrees]
  rfl

private theorem materializeInitialChart_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.materializeInitialChart m input =
      AffineInitialResultTimeSpec.materializeInitialChart m input := by
  simp only [AffineChartWordsSpec.materializeInitialChart,
    AffineInitialResultTimeSpec.materializeInitialChart, readQuotientWord_agrees,
    writeSpaceHeader_agrees, toParentRecord, readEliminationChart_agrees, bind,
    Option.bind_map, Function.comp_def]
  rfl

/-- Time for assembling the initial elimination request from the returned rows. -/
theorem eliminateInitialTime : AffineChartWordsSpec.EliminateInitialTime := by
  intro m
  rw [funext (eliminateInitial_agrees m)]
  exact AffineInitialResultTime.eliminateInitialTime m

/-- Time for storing the chart or inconsistency reported by elimination. -/
theorem materializeInitialChartTime : AffineChartWordsSpec.MaterializeInitialChartTime := by
  intro m
  rw [funext (materializeInitialChart_agrees m)]
  exact AffineInitialResultTime.materializeInitialChartTime m

end InitialResultTime

section LiftTiming

open TimeModelSpec (Word polyTime)
open AffineTimingBridge

open private AffineChartWordsSpec.vectorBlockAt AffineChartWordsSpec.readProperVector
  AffineChartWordsSpec.readVectorResult AffineChartWordsSpec.maskLength
  AffineChartWordsSpec.selectedHeader AffineChartWordsSpec.readOwnerMasks
  AffineChartWordsSpec.readRetained AffineChartWordsSpec.ownerBlocks
  AffineChartWordsSpec.keepPositions AffineChartWordsSpec.retainedPositions
  AffineChartWordsSpec.keptBlocks AffineChartWordsSpec.restrictRecord
  from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineChartWords

private theorem readProperVector_agrees (header : AffineChartWordsSpec.SpaceHeader) (input : Word) :
    AffineChartWordsSpec.readProperVector header input =
      AffineLiftingRequestTimeSpec.readProperVector header input := by
  simp only [AffineChartWordsSpec.readProperVector, AffineLiftingRequestTimeSpec.readProperVector,
    readVectorBlocks_agrees]
  rfl

private theorem readVectorResult_agrees (header : AffineChartWordsSpec.SpaceHeader) (input : Word) :
    AffineChartWordsSpec.readVectorResult header input =
      AffineLiftingRequestTimeSpec.readVectorResult header input := by
  simp only [AffineChartWordsSpec.readVectorResult, AffineLiftingRequestTimeSpec.readVectorResult,
    readProperVector_agrees]
  rfl

private theorem liftChartReader_agrees (m : Nat) (header : AffineChartWordsSpec.SpaceHeader)
    (input : Word) :
    AffineChartWordsSpec.readChartWord m header input =
      AffineLiftingRequestTimeSpec.readChartWord m header input :=
  readChartWord_agrees m header input

private theorem restrictChartReader_agrees (m : Nat) (header : AffineChartWordsSpec.SpaceHeader)
    (input : Word) :
    AffineChartWordsSpec.readChartWord m header input =
      AffineRestrictionTimeSpec.readChartWord m header input :=
  readChartWord_agrees m header input

private theorem prepareEvaluation_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.prepareEvaluation m input =
      AffineLiftingRequestTimeSpec.prepareEvaluation m input := by
  cases hi : TimeModelSpec.unpairWords input with
  | none => simp [AffineChartWordsSpec.prepareEvaluation,
      AffineLiftingRequestTimeSpec.prepareEvaluation, AffineArrayScansSpec.parseAdapterTriple, hi]
  | some fields =>
    obtain ⟨q, rest⟩ := fields
    cases hr : TimeModelSpec.unpairWords rest with
    | none => simp [AffineChartWordsSpec.prepareEvaluation,
        AffineLiftingRequestTimeSpec.prepareEvaluation, AffineArrayScansSpec.parseAdapterTriple, hi, hr]
    | some fields =>
      obtain ⟨chart, argument⟩ := fields
      simp only [AffineChartWordsSpec.prepareEvaluation,
        AffineLiftingRequestTimeSpec.prepareEvaluation, AffineArrayScansSpec.parseAdapterTriple, hi, hr,
        bind, Option.bind_some, readQuotientWord_agrees, Option.bind_map, Function.comp_def,
        toParentRecord, liftChartReader_agrees, readProperVector_agrees,
        writeSpaceHeader_agrees, blockWidth_agrees, writeVectorBlocks_agrees]
      rfl

private theorem prepareSelection_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.prepareSelection m input =
      AffineLiftingRequestTimeSpec.prepareSelection m input := by
  cases hi : TimeModelSpec.unpairWords input with
  | none => simp [AffineChartWordsSpec.prepareSelection,
      AffineLiftingRequestTimeSpec.prepareSelection, AffineArrayScansSpec.parseAdapterTriple, hi]
  | some fields =>
    obtain ⟨q, rest⟩ := fields
    cases hr : TimeModelSpec.unpairWords rest with
    | none => simp [AffineChartWordsSpec.prepareSelection,
        AffineLiftingRequestTimeSpec.prepareSelection, AffineArrayScansSpec.parseAdapterTriple, hi, hr]
    | some fields =>
      obtain ⟨selected, result⟩ := fields
      simp only [AffineChartWordsSpec.prepareSelection,
        AffineLiftingRequestTimeSpec.prepareSelection, AffineArrayScansSpec.parseAdapterTriple, hi, hr,
        bind, Option.bind_some, readQuotientWord_agrees, Option.bind_map, Function.comp_def,
        toParentRecord, readVectorResult_agrees, writeSpaceHeader_agrees]
      rfl

private theorem selectedHeader_agrees (header : AffineChartWordsSpec.SpaceHeader)
    (bits : Word) :
    AffineChartWordsSpec.selectedHeader header bits =
      AffineLiftingRequestTimeSpec.selectedHeader header bits := by
  induction header generalizing bits with
  | nil => rfl
  | cons entry header ih =>
    rcases entry with ⟨p, n⟩
    simp [AffineChartWordsSpec.selectedHeader, AffineLiftingRequestTimeSpec.selectedHeader, ih]

private theorem prepareMasks_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.prepareMasks m input =
      AffineLiftingRequestTimeSpec.prepareMasks m input := by
  cases hi : TimeModelSpec.unpairWords input with
  | none => simp [AffineChartWordsSpec.prepareMasks,
      AffineLiftingRequestTimeSpec.prepareMasks, AffineArrayScansSpec.parseAdapterTriple, hi]
  | some fields =>
    obtain ⟨q, rest⟩ := fields
    cases hr : TimeModelSpec.unpairWords rest with
    | none => simp [AffineChartWordsSpec.prepareMasks,
        AffineLiftingRequestTimeSpec.prepareMasks, AffineArrayScansSpec.parseAdapterTriple, hi, hr]
    | some fields =>
      obtain ⟨selected, result⟩ := fields
      simp only [AffineChartWordsSpec.prepareMasks, AffineLiftingRequestTimeSpec.prepareMasks,
        AffineArrayScansSpec.parseAdapterTriple, hi, hr, bind, Option.bind_some,
        readQuotientWord_agrees, Option.bind_map, Function.comp_def, toParentRecord,
        readVectorResult_agrees, selectedHeader_agrees]
      rfl

private theorem encodeOwnerMasks_agrees (masks : List Word) :
    FieldArithmeticSpec.encodeList (FieldArithmeticSpec.encodeList (fun bit => [bit])) masks =
      TimeModelSpec.unary masks.length ++
        masks.flatMap (fun bits => TimeModelSpec.unary bits.length ++ bits) := by
  have h (bits : Word) : bits.flatMap (fun bit => [bit]) = bits := by
    induction bits with
    | nil => rfl
    | cons b bits ih => simp [ih]
  have hencode : FieldArithmeticSpec.encodeList (fun bit : Bool => [bit]) =
      (fun bits : Word => TimeModelSpec.unary bits.length ++ bits) := by
    funext bits
    simp [FieldArithmeticSpec.encodeList, h]
  simp only [hencode, FieldArithmeticSpec.encodeList]

private theorem readOwnerMasks_agrees (sizes : List Nat) (input : Word) :
    AffineChartWordsSpec.readOwnerMasks sizes input =
      AffineLiftingRequestTimeSpec.readOwnerMasks sizes input := by
  induction sizes generalizing input with
  | nil => rfl
  | cons n sizes ih =>
    simp only [AffineChartWordsSpec.readOwnerMasks, AffineLiftingRequestTimeSpec.readOwnerMasks, ih]

private theorem readMasks_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.readMasks m input = AffineLiftingRequestTimeSpec.readMasks m input := by
  simp only [AffineChartWordsSpec.readMasks, AffineLiftingRequestTimeSpec.readMasks, bind,
    readQuotientWord_agrees, Option.bind_map, Function.comp_def, toParentRecord,
    encodeOwnerMasks_agrees, readOwnerMasks_agrees]
  rfl

private theorem ownerBlocks_agrees (space : AffineChartWordsSpec.SpaceHeader) (owners : List Nat) :
    AffineChartWordsSpec.ownerBlocks space owners =
      AffineRestrictionTimeSpec.ownerBlocks space owners := by
  induction space generalizing owners with
  | nil => rfl
  | cons entry space ih =>
    rcases entry with ⟨p, n⟩
    simp [AffineChartWordsSpec.ownerBlocks, AffineRestrictionTimeSpec.ownerBlocks, ih]

private theorem retainedPositions_agrees (space : AffineChartWordsSpec.SpaceHeader)
    (owners ordinals : List Nat) :
    AffineChartWordsSpec.retainedPositions space owners ordinals =
      AffineRestrictionTimeSpec.retainedPositions space owners ordinals := by
  simp only [AffineChartWordsSpec.retainedPositions, AffineRestrictionTimeSpec.retainedPositions,
    ownerBlocks_agrees]

private theorem restrictRecord_agrees (q : AffineQuotientScansSpec.QuotientRecord)
    (ordinals : List Nat) :
    AffineChartWordsSpec.restrictRecord (toParentRecord q) ordinals =
      toParentRecord (AffineRestrictionTimeSpec.restrictRecord q ordinals) := by
  simp only [AffineChartWordsSpec.restrictRecord, AffineRestrictionTimeSpec.restrictRecord,
    toParentRecord, ownerBlocks_agrees, retainedPositions_agrees]
  rfl

private theorem quotientEncode_agrees (q : AffineQuotientScansSpec.QuotientRecord) :
    AffineChartWordsSpec.QuotientRecord.encode (toParentRecord q) = q.encode := by
  simp only [AffineChartWordsSpec.QuotientRecord.encode, AffineQuotientScansSpec.QuotientRecord.encode,
    AffineQuotientScansSpec.QuotientRecord.ownerWord, AffineQuotientScansSpec.QuotientRecord.valuesWord,
    toParentRecord, writeSpaceHeader_agrees, List.append_assoc]
  rfl

private theorem restrictQuotientWord_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.restrictQuotientWord m input =
      AffineRestrictionTimeSpec.restrictQuotientWord m input := by
  simp only [AffineChartWordsSpec.restrictQuotientWord,
    AffineRestrictionTimeSpec.restrictQuotientWord, bind,
    readQuotientWord_agrees, Option.bind_map, Function.comp_def,
    restrictRecord_agrees, quotientEncode_agrees]
  rfl

private theorem restrictChartWord_agrees (m : Nat) (input : Word) :
    AffineChartWordsSpec.restrictChartWord m input =
      AffineRestrictionTimeSpec.restrictChartWord m input := by
  simp only [AffineChartWordsSpec.restrictChartWord, AffineRestrictionTimeSpec.restrictChartWord,
    bind, readQuotientWord_agrees, Option.bind_map, Function.comp_def, toParentRecord,
    restrictChartReader_agrees, writeSpaceHeader_agrees, writeDenseBlocks_agrees,
    retainedPositions_agrees]
  rfl

theorem liftAdapterWork : AffineChartWordsSpec.LiftWork := by
  intro m hm
  obtain ⟨p, hp⟩ := liftWordSize m
  refine ⟨p, fun run hrun => ⟨?_, hp run hrun⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrun
  rcases hrun with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [funext (prepareEvaluation_agrees m)]
    exact AffineLiftingRequestTime.prepareEvaluation_time m hm
  · rw [funext (prepareSelection_agrees m)]
    exact AffineLiftingRequestTime.prepareSelection_time m hm
  · rw [funext (prepareMasks_agrees m)]
    exact AffineLiftingRequestTime.prepareMasks_time m hm
  · rw [funext (readMasks_agrees m)]
    exact AffineLiftingRequestTime.readMasks_time m hm
  · rw [funext (restrictQuotientWord_agrees m)]
    exact AffineRestrictionTime.restrictQuotientWord_time m hm
  · rw [funext (restrictChartWord_agrees m)]
    exact AffineRestrictionTime.restrictChartWord_time m hm

end LiftTiming

section RefinementWork

open AffineTimingBridge

private theorem sharedRefinementReadEliminationChart
    (header : AffineChartWordsSpec.SpaceHeader) (payload : TimeModelSpec.Word) :
    AffineChartWordsSpec.readEliminationChart header payload =
      AffineRefinementTimeSpec.readEliminationChart header payload := by
  simp only [AffineChartWordsSpec.readEliminationChart, AffineRefinementTimeSpec.readEliminationChart,
    eliminationChartHeader_agrees, readDenseBlocks_agrees]
  rfl

private theorem pullRequestWord_shared (m : Nat) (input : TimeModelSpec.Word) :
    AffineChartWordsSpec.pullRequestWord m input = AffineRefinementTimeSpec.pullRequestWord m input := by
  simp only [AffineChartWordsSpec.pullRequestWord, AffineRefinementTimeSpec.pullRequestWord,
    readQuotientWord_agrees, readChartWord_agrees, writeSpaceHeader_agrees, readEquationWord_agrees,
    bind, Option.bind_map, Function.comp_def, toParentRecord]
  rfl

private theorem refinementEliminateWord_shared (m : Nat) (input : TimeModelSpec.Word) :
    AffineChartWordsSpec.refinementEliminateWord m input =
      AffineRefinementTimeSpec.refinementEliminateWord m input := by
  simp only [AffineChartWordsSpec.refinementEliminateWord,
    AffineRefinementTimeSpec.refinementEliminateWord, readSpaceHeader_agrees,
    readEquationWord_agrees, writeSpaceHeader_agrees, AffineArrayScansSpec.readLearnedReplies,
    FrameWordScansSpec.readWhole, bind, Option.bind_assoc]
  congr 1
  apply congrArg (Option.bind (TimeModelSpec.unpairWords input))
  funext ⟨header, replies⟩
  apply congrArg (Option.bind (AffineHeaderScansSpec.readSpaceHeader m header))
  funext ⟨space, suffix⟩
  cases suffix with
  | cons => rfl
  | nil =>
    simp only [pure, Option.bind_some]
    congr 1
    funext ⟨records, tail⟩
    cases tail with
    | cons => rfl
    | nil =>
      simp only [Option.bind_some, FieldArithmeticSpec.encodeList,
        AffineArrayScansSpec.encodeEquationList, List.flatMap_id]
      rfl

private theorem composeRequestWord_shared (m : Nat) (input : TimeModelSpec.Word) :
    AffineChartWordsSpec.composeRequestWord m input =
      AffineRefinementTimeSpec.composeRequestWord m input := by
  simp only [AffineChartWordsSpec.composeRequestWord, AffineRefinementTimeSpec.composeRequestWord,
    readQuotientWord_agrees, readChartWord_agrees, sharedRefinementReadEliminationChart,
    readDenseBlocks_agrees, writeSpaceHeader_agrees, bind, Option.bind_map, Function.comp_def,
    toParentRecord]
  rfl

private theorem storeCompositionWord_shared (m : Nat) (input : TimeModelSpec.Word) :
    AffineChartWordsSpec.storeCompositionWord m input =
      AffineRefinementTimeSpec.storeCompositionWord m input := by
  simp only [AffineChartWordsSpec.storeCompositionWord, AffineRefinementTimeSpec.storeCompositionWord,
    readQuotientWord_agrees, readChartWord_agrees, sharedRefinementReadEliminationChart,
    readDenseBlocks_agrees, writeSpaceHeader_agrees, bind, Option.bind_map, Function.comp_def,
    toParentRecord]
  rfl

/-- The four refinement adapters inherit their checked word-machine runs. -/
theorem refinementWordTime : AffineChartWordsSpec.RefinementWordTime := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [funext (pullRequestWord_shared m)]
    exact AffineRefinementTime.pullRequestWord_time m hm
  · rw [funext (refinementEliminateWord_shared m)]
    exact AffineRefinementTime.refinementEliminateWord_time m hm
  · rw [funext (composeRequestWord_shared m)]
    exact AffineRefinementTime.composeRequestWord_time m hm
  · rw [funext (storeCompositionWord_shared m)]
    exact AffineRefinementTime.storeCompositionWord_time m hm

end RefinementWork

end TopicsUA.CSP.Runtime.AffineChartWords
