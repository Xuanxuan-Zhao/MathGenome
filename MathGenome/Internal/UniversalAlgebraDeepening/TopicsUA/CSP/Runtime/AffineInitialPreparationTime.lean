import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineInitialPreparationTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.Runtime.AffineInitialPreparationTime

universe u v

set_option maxHeartbeats 800000
set_option linter.checkUnivs false

section Quotients
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open TimeModelSpec (Word unary readUnary readList pairWords unpairWords polyTime)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open scoped BigOperators


set_option maxHeartbeats 800000
set_option linter.checkUnivs false

section InitialQuotientHeader

open FrameEncodingSpec (frameWord recordOf writeList writeTable)
open FrameLocalTablesSpec (domainWord domainTokens)
open private FrameEncoding.readValueLists_exact FrameEncoding.values_sorted
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameLocalTables.domainWord_inj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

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

end InitialQuotientHeader

section InitialDomainCollection

open private FrameEncoding.values_sorted from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

open TimeModelSpec (Word unary readUnary readList pairWords unpairWords polyTime
  optionalPair separatePair)
open FrameEncodingSpec (frameWord recordOf writeList writeTable)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream)
open FiniteDecisionSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec
open WalksSpec (domainAlgebras)

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The domain test records the fixed dictionary eligibility of each input
domain. Its encoding includes the unchanged table stream. -/
noncomputable def initialDomains (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (bits : Word) : Option (Word × Word) :=
  DomainHeader.paired (quotientDomainTest data number) bits

theorem initialDomains_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime id optionalPair (initialDomains data number) := by
  have h := quotientHeader_polyTime data number
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro bits
  unfold initialDomains DomainHeader.paired quotientHeader DomainHeader.reply
  simp only [id_eq]
  cases DomainHeader.read (quotientDomainTest data number) bits with
  | none => rfl
  | some a => cases a; rfl

end InitialDomainCollection

section ScopedLookupCollection

open TimeModelSpec (Word unary readUnary readList pairWords unpairWords polyTime
  optionalPair separatePair)
open FrameEncodingSpec (frameWord recordOf frameReply TableRecord readTable writeList writeTable)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream)
open FiniteDecisionSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec
open WalksSpec (domainAlgebras)
open private FrameEncoding.RecordNormalization.lookupArgumentTime
  FrameEncoding.RecordNormalization.stagedTable_ordered from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameEncoding.IndexedDomains.stagedTable from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameEncoding.readTable_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The static local lookup sees the gathered domains and rows. The global
scope ordinals remain available to the response encoder. -/
def scopedLocalInput (k : Nat) (p : Word × TableRecord) : List Nat × Word :=
  (p.2.scope, FrameEncoding.IndexedDomains.stagedTable
    (IndexedDomains.gatherOrdered k (p.2.scope, p.1), writeList (writeList unary) p.2.rows))

theorem scopedLocalInput_time (k : Nat) :
    polyTime RecordNormalization.inspectArgument TableReplyParts.lookupInput (scopedLocalInput k) :=
  FrameEncoding.RecordNormalization.lookupArgumentTime k

/-- Apply a bounded local lookup to one table occurrence, retaining the
global scope and unread occurrence suffix. -/
def readScopedQuotientReport (k : Nat) (f : List Nat × Word → Option Word)
    (store input : Word) : Option (Word × Word) := do
  let (T, tail) ← readTable input
  let row ← f (scopedLocalInput k (DomainHeader.dropCounts store, T))
  pure (row, tail)

theorem readScopedQuotientReport_time (k : Nat) (f : List Nat × Word → Option Word)
    (hf : polyTime TableReplyParts.lookupInput frameReply f) :
    polyTime separatePair optionalPair
      (fun p : Word × Word => readScopedQuotientReport k f p.1 p.2) := by
  let fields (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let rawOptional (p : Option (TableRecord × Word)) := frameReply (p.map fields)
  let inputFields (p : Word × TableRecord × Word) := separatePair (p.1, fields p.2)
  let stagedOptional (p : Option (Word × TableRecord × Word)) := frameReply (p.map inputFields)
  have splitTime : polyTime id rawOptional readTable := by
    refine RetainedPair.reencode (id : Word → Word) (eb := optionalPair)
      (f := TablePrefix.split) (fun _ => rfl) ?_ TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [TablePrefix.split, h, rawOptional, frameReply, TimeModelSpec.optionalPair]
    | some p =>
      rcases p with ⟨T, tail⟩
      simp [TablePrefix.split, h, rawOptional, fields, frameReply, TimeModelSpec.optionalPair]
  have hsplit : polyTime separatePair
      (fun p : Word × Option (TableRecord × Word) => separatePair (p.1, rawOptional p.2))
      (fun p : Word × Word => (p.1, readTable p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) splitTime)
  have hpromote : polyTime
      (fun p : Word × Option (TableRecord × Word) => separatePair (p.1, rawOptional p.2))
      stagedOptional (fun p => p.2.map fun data => (p.1, data)) := by
    apply RetainedPair.reencode (fun p : Word × Option (TableRecord × Word) =>
      (p.1, p.2.map fun (T, tail) => (writeTable T, tail))) ?_ ?_ RetainedPair.promoteOptionalTime
    · rintro ⟨store, _ | ⟨table, tail⟩⟩ <;> rfl
    · rintro ⟨store, _ | ⟨table, tail⟩⟩ <;> rfl
  have hstore : polyTime inputFields id (Prod.fst : Word × TableRecord × Word → Word) :=
    ScopeMask.pairFirst id fields
  have hpair : polyTime inputFields fields (Prod.snd : Word × TableRecord × Word → TableRecord × Word) :=
    ScopeMask.pairSecond id fields
  have htable : polyTime inputFields writeTable (fun p : Word × TableRecord × Word => p.2.1) :=
    FrameWordScans.polyTime_comp hpair (ScopeMask.pairFirst writeTable id)
  have htail : polyTime inputFields id (fun p : Word × TableRecord × Word => p.2.2) :=
    FrameWordScans.polyTime_comp hpair (ScopeMask.pairSecond writeTable id)
  have harg : polyTime inputFields RecordNormalization.inspectArgument
      (fun p : Word × TableRecord × Word => (DomainHeader.dropCounts p.1, p.2.1)) :=
    RetainedPair.reencode (id : Word × TableRecord × Word → Word × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (FrameWordScans.polyTime_comp hstore DomainHeader.dropCountsTime) htable)
  have hreport := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp harg (scopedLocalInput_time k)) hf
  have hboth : polyTime inputFields
      (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      (fun p : Word × TableRecord × Word =>
        (p.2.2, f (scopedLocalInput k (DomainHeader.dropCounts p.1, p.2.1)))) :=
    RetainedPair.reencode (id : Word × TableRecord × Word → Word × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout htail hreport)
  have hswap : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (p.2, p.1)) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have hpromoteEncoded : polyTime (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      optionalPair (fun p => p.2.map fun b => (p.1, b)) := by
    simpa only [Option.map_id, id_eq] using RetainedPair.promoteEncodedTime (id : Word → Word)
  have hOne := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hboth hpromoteEncoded) hswap
  have hRun : polyTime stagedOptional optionalPair
      (fun p : Option (Word × TableRecord × Word) => p.bind fun (store, table, tail) =>
        (f (scopedLocalInput k (DomainHeader.dropCounts store, table))).map fun report => (report, tail)) := by
    apply RetainedPair.reencode (id : Option (Word × TableRecord × Word) →
      Option (Word × TableRecord × Word)) (eb := (id : Word → Word))
      (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hOne)
    rintro (_ | ⟨store, table, tail⟩)
    · rfl
    · cases h : f (scopedLocalInput k (DomainHeader.dropCounts store, table)) <;>
        simp [Function.comp_def, h]
  have hAll := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hsplit hpromote) hRun
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
    (fun _ => rfl) ?_ hAll
  rintro ⟨store, input⟩
  cases h : readTable input with
  | none => simp [readScopedQuotientReport, h, Function.comp_def, Bind.bind]
  | some p =>
    rcases p with ⟨table, tail⟩
    cases hrep : f (scopedLocalInput k (DomainHeader.dropCounts store, table)) <;>
      simp [readScopedQuotientReport, h, hrep, Function.comp_def, Bind.bind]

theorem scopedLocalInput_exact (k : Nat) (domains : List (List Nat)) (T : TableRecord) :
    (scopedLocalInput k (writeCounted (domains.map (writeList unary)), T)).2 =
      if T.scope.length ≤ k ∧ T.scope.Pairwise (· < ·) then
        ((T.scope.mapM (fun i => domains[i]?)).map (fun ds =>
          writeList (writeList unary) ds ++ writeList (writeList unary) T.rows)).getD []
      else [] := by
  unfold scopedLocalInput
  rw [FrameEncoding.RecordNormalization.stagedTable_ordered, IndexedDomains.tableInput_exact]

/-- Charged traversal of every table with one caller-supplied local
transducer. The callback length bound is required on arbitrary words. -/
theorem collectInitialTables_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (f : List Nat × Word → Option Word)
    (hf : polyTime TableReplyParts.lookupInput frameReply f) (c : Nat)
    (hbound : ∀ scope arg report, f (scope, arg) = some report →
      report.length ≤ c * ((writeList unary scope).length + 1)) :
    polyTime id optionalPair (fun input => TableScan.collect (readScopedQuotientReport data.arityBound f)
      (initialDomains data number input)) := by
  have hone := readScopedQuotientReport_time data.arityBound f hf
  refine FrameWordScans.polyTime_comp (initialDomains_time data number) <|
    TableScan.collectTypedTime _ c ?_ (TableScan.stepStateTime _ hone)
  intro store input report tail hr
  unfold readScopedQuotientReport at hr
  obtain ⟨⟨T, rest⟩, hs, h⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨out, ho, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he, ht⟩ := Prod.mk.inj (Option.some.inj hp)
  subst out rest
  rw [FrameEncoding.readTable_exact.mp hs]
  have hlen : (writeList unary T.scope).length ≤ (writeTable T ++ tail).length := by
    simp [writeTable]
  change f (T.scope, (scopedLocalInput data.arityBound (DomainHeader.dropCounts store, T)).2) = some report at ho
  refine ⟨by simp, (hbound _ _ _ ho).trans ?_⟩
  exact Nat.mul_le_mul_left _ (by omega)

end ScopedLookupCollection


section FrameValidation

open FrameEncoding
open private FrameEncoding.RestartDispatch.validTag FrameEncoding.RestartDispatch.validTagTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open TimeModelSpec (optionalPair)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Gate a word computation by the canonical frame parser, including its arity check. -/
theorem guardFrameTime (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (payload : Word → Word) (ht : polyTime id id payload) :
    polyTime id id (fun input =>
      match parseFrame number w k input with
      | none => []
      | some _ => payload input) := by
  let width := ControlSummary.width (Fintype.card A) k
  have htag : polyTime id id (FrameEncoding.RestartDispatch.validTag width ∘ ControlSummary.inspectWord number w k) :=
    FrameWordScans.polyTime_comp (ControlSummary.inspectWordTime number w k) (FrameEncoding.RestartDispatch.validTagTime width)
  have hpair := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) ht htag
  apply RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ (FrameWordScans.polyTime_comp hpair RetainedPair.selectPayloadTime)
  intro input
  simp only [id_eq, Function.comp_def, RetainedPair.selectPayload, ControlSummary.inspectWord_eq]
  have hb : (ControlSummary.frame number w k input).length ≤ width :=
    ControlSummary.frame_length number w k input
  simp only [FrameEncoding.RestartDispatch.validTag, hb, true_and]
  cases hp : parseFrame number w k input <;> simp [ControlSummary.frame, hp]

/-- The header pass enforces exactly nonemptiness and dictionary availability
on a canonical frame. Its retained data includes the original table suffix. -/
theorem initialDomains_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    initialDomains data number (frameWord number S) =
      if ∀ x, (S.domains x).Nonempty ∧ (lookupQuotient data.quotient (S.domains x)).isSome = true
      then some (DomainHeader.encode (FrameEncodingSpec.recordOf number S).domains,
        FrameEncodingSpec.writeList FrameEncodingSpec.writeTable (FrameEncodingSpec.recordOf number S).tables)
      else none := by
  have hwire : optionalPair (initialDomains data number (frameWord number S)) =
      quotientHeader data number (frameWord number S) := by
    unfold initialDomains DomainHeader.paired quotientHeader DomainHeader.reply
    cases DomainHeader.read (quotientDomainTest data number) (frameWord number S) with
    | none => rfl
    | some a => cases a; rfl
  rw [quotientHeader_frameWord] at hwire
  by_cases eligible : ∀ x, (S.domains x).Nonempty ∧
      (lookupQuotient data.quotient (S.domains x)).isSome = true
  · rw [ite_eq_left eligible] at hwire ⊢
    cases ht : initialDomains data number (frameWord number S) with
    | none => rw [ht] at hwire; contradiction
    | some p =>
      rw [ht] at hwire
      exact congrArg some (TopicsUA.CSP.separatePair_injective (List.cons.inj hwire).2)
  · rw [ite_eq_right eligible] at hwire ⊢
    cases ht : initialDomains data number (frameWord number S) with
    | none => rfl
    | some p => rw [ht] at hwire; contradiction

end FrameValidation
end Quotients

section Grouping
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open AffineInitialPreparationTimeSpec
open private productCoordinateList mem_productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
open TimeModelSpec (Word unary)

set_option maxHeartbeats 800000
set_option linter.checkUnivs false

section GroupedOwnerEncoding

def numericSpaceHeader (P : PrimeSpace) : List (Nat × Nat) :=
  (Finset.univ : Finset P.primes).sort.map (fun p => (p.val, P.dimension p))

theorem encodeSpace_numeric (P : PrimeSpace) :
    encodeSpace P = encodeList (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) (numericSpaceHeader P) := by
  simp only [encodeSpace, numericSpaceHeader, encodeList, List.length_map, List.flatMap_map]

variable {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]

private def primeTrace (G : V → PrimeLinearSpace m) : List Nat :=
  (productCoordinateList G).map fun c => c.2.1.val

private theorem primeTrace_order (G : V → PrimeLinearSpace m) :
    primeTrace G = (Finset.univ : Finset V).sort.flatMap (fun x =>
      (MembershipQuerySpec.coordinates (G x).toPrimeSpace).map (fun c => c.1.val)) := by
  simp [primeTrace, productCoordinateList, List.map_flatMap, List.map_map, Function.comp_def]

private theorem projected_header_of_primeTrace (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) :
    numericSpaceHeader (groupQuotients G hm).space.toPrimeSpace =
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

theorem groupCoordinate_block {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (p : (groupQuotients G hm).space.primes) :
    List.ofFn (fun i : Fin ((groupQuotients G hm).space.dimension p) =>
      (groupQuotients G hm).coordinates ⟨p, i⟩) =
      (productCoordinateList G).filter (fun c => c.2.1.val == p.val) := by
  let key (c : Σ x : V, (G x).Coordinate) : (groupQuotients G hm).space.primes :=
    ⟨c.2.1.val, List.mem_toFinset.mpr (List.mem_map_of_mem (mem_productCoordinateList G c))⟩
  have hEq : (fun c : Σ x : V, (G x).Coordinate => c.2.1.val == p.val) =
      fun c => decide (key c = p) := by
    funext c
    have hk : key c = p ↔ c.2.1.val = p.val := Subtype.ext_iff
    by_cases h : c.2.1.val = p.val
    · simp [h, hk.mpr h]
    · simp [h, mt hk.mp h]
  have hlen : ((productCoordinateList G).filter (fun c => c.2.1.val == p.val)).length =
      (groupQuotients G hm).space.dimension p := by
    rw [hEq]
    rfl
  apply List.ext_getElem?
  intro i
  by_cases hi : i < (groupQuotients G hm).space.dimension p
  · have h := groupedCoordinates_getElem? G hm p ⟨i, hi⟩
    simpa [List.getElem?_ofFn, hi] using h.symm
  · simp [hi, hlen]

theorem localCoordinates_byPrime (P : PrimeSpace) (p : Nat) :
    ((MembershipQuerySpec.coordinates P).filter (fun c => c.1.val == p)).length =
      blockDimension P p := by
  let primes := (Finset.univ : Finset P.primes).sort (· ≤ ·)
  let atPrime (q : P.primes) : List P.Coordinate :=
    ((List.finRange (P.dimension q)).map (fun i => ⟨q, i⟩)).filter (fun c => c.1.val == p)
  have he (q : P.primes) :
      atPrime q = if q.val = p then (List.finRange (P.dimension q)).map (fun i => ⟨q, i⟩) else [] := by
    unfold atPrime
    by_cases h : q.val = p <;>
      simp [List.filter_map, Function.comp_def, h]
  unfold MembershipQuerySpec.coordinates
  rw [List.filter_flatMap]
  change (primes.flatMap atPrime).length = blockDimension P p
  by_cases hp : p ∈ P.primes
  · let q : P.primes := ⟨p, hp⟩
    have hm : q ∈ primes := by simp [primes]
    have hnd : primes.Nodup := Finset.sort_nodup _ _
    have hmain : ∀ qs : List P.primes, qs.Nodup → q ∈ qs →
        (qs.flatMap atPrime).length = P.dimension q := by
      intro qs
      induction qs with
      | nil => simp
      | cons s ss ih =>
        intro hnd hq
        rw [List.flatMap_cons, he, List.length_append]
        by_cases hs : s = q
        · subst s
          have hn := (List.nodup_cons.mp hnd).1
          have heq : ss.flatMap atPrime = [] := by
            apply List.flatMap_eq_nil_iff.mpr
            intro t ht
            rw [he, ite_eq_right]
            intro hp
            have htq : t = q := Subtype.ext hp
            exact hn (htq ▸ ht)
          simp [q, heq]
        · have hn : s.val ≠ p := fun hp' => hs (Subtype.ext hp')
          have hq' : q ∈ ss := (List.mem_cons.mp hq).resolve_left (Ne.symm hs)
          simp [hn, ih (List.nodup_cons.mp hnd).2 hq']
    simpa [AffineInitialPreparationTimeSpec.blockDimension, hp] using hmain primes hnd hm
  · have hall : primes.flatMap atPrime = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro q _
      rw [he, ite_eq_right]
      intro he
      exact hp (he ▸ q.property)
    simp [AffineInitialPreparationTimeSpec.blockDimension, hp, hall]

/-- Group one prime block by traversing the original variables in order.
Each variable contributes its ordinal exactly once per local coordinate. -/
theorem primeOwners_grouped {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]
    (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (ordinal : V → Nat)
    (p : (groupQuotients G hm).space.primes) :
    (List.finRange ((groupQuotients G hm).space.dimension p)).map
        (fun i => ordinal ((groupQuotients G hm).coordinates ⟨p, i⟩).1) =
      ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun x =>
        List.replicate (blockDimension (G x).toPrimeSpace p.val) (ordinal x) := by
  rw [← List.ofFn_eq_map]
  let f (c : Σ x : V, (G x).Coordinate) := ordinal c.1
  have hs := congrArg (List.map f) (groupCoordinate_block G hm p)
  rw [List.map_ofFn] at hs
  change List.ofFn (f ∘ _) = _
  rw [hs]
  unfold productCoordinateList
  rw [List.filter_flatMap, List.map_flatMap]
  apply List.flatMap_congr
  intro x _
  simp only [List.filter_map, List.map_map, Function.comp_def]
  simp only [f]
  rw [List.map_const', localCoordinates_byPrime]

end GroupedOwnerEncoding

section OwnerOrdinal

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem variableOrder_idx (S : Frame.{u,0} w) (x : S.Variable) :
    ((variableOrder S).symm x).val = S.vars.idxOf x := by
  change ((Finset.univ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_univ _⟩).val = _
  exact Finset.orderIsoOfFin_symm_apply _ _ _

omit [Fintype A] [LinearOrder A] in
/-- The numeric owner array can produce the exact scope mask by ordinal
membership, independently of the representation of instance variables. -/
theorem scopeMask_byOwners (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation (fun x => (Q x).space)) (s : Finset S.Variable) :
    encodeSelected P.space.toPrimeSpace (scopeCoordinates P s) =
      ((MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := Q) S P c).val)).map
        (fun ordinal => decide (ordinal ∈ (s.sort (· ≤ ·)).map S.vars.idxOf)) := by
  unfold encodeSelected
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  change decide (c ∈ scopeCoordinates P s) =
    decide (((variableOrder S).symm (P.coordinates c).1).val ∈ (s.sort (· ≤ ·)).map S.vars.idxOf)
  apply Bool.decide_congr
  simp only [scopeCoordinates, Finset.mem_filter, Finset.mem_univ, true_and, variableOrder_idx,
    List.mem_map, Finset.mem_sort]
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨x, hx, he⟩
    have h' : x = (P.coordinates c).1 := by
      apply (variableOrder S).symm.injective
      apply Fin.ext
      simpa only [variableOrder_idx] using he
    exact h' ▸ hx

end OwnerOrdinal

section NumericGrouping

variable {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]

/-- The combined width for one prime, obtained in variable order. -/
def groupedPrimeWidth (G : V → PrimeLinearSpace m) (p : Nat) : Nat :=
  (((Finset.univ : Finset V).sort).map (fun x => blockDimension (G x).toPrimeSpace p)).sum

/-- Only positive-width prime blocks are in the global header. -/
def numericGroupedHeader (G : V → PrimeLinearSpace m) (bound : Nat := m) : List (Nat × Nat) :=
  ((List.range bound).filter (fun p => groupedPrimeWidth G p != 0)).map
    (fun p => (p, groupedPrimeWidth G p))

private theorem primeTrace_count (G : V → PrimeLinearSpace m) (p : Nat) :
    (primeTrace G).count p = groupedPrimeWidth G p := by
  rw [primeTrace_order, List.count_flatMap]
  unfold groupedPrimeWidth
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply, List.count_eq_countP, List.countP_eq_length_filter,
    List.filter_map, List.length_map]
  exact localCoordinates_byPrime (G x).toPrimeSpace p

private theorem primeTrace_lt (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) {p : Nat}
    (hp : p ∈ primeTrace G) : p < m := by
  obtain ⟨⟨x, q, i⟩, _, rfl⟩ := List.mem_map.mp hp
  have h := (G x).validArity.2 q (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hle := Nat.le_of_dvd (show 0 < m - 1 by omega) h
  change q.val < m
  omega

private theorem primeTrace_keys (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (bound : Nat) (hb : m ≤ bound) :
    (primeTrace G).toFinset.sort = (List.range bound).filter (fun p => groupedPrimeWidth G p != 0) := by
  let ps := (List.range bound).filter (fun p => groupedPrimeWidth G p != 0)
  have hs : ps.toFinset = (primeTrace G).toFinset := by
    ext p
    simp only [ps, List.mem_toFinset, List.mem_filter, List.mem_range, bne_iff_ne,
      ← primeTrace_count]
    constructor
    · intro h
      exact List.count_pos_iff.mp (Nat.pos_of_ne_zero h.2)
    · intro hp
      exact ⟨(primeTrace_lt G hm hp).trans_le hb, Nat.ne_of_gt (List.count_pos_iff.mpr hp)⟩
  have hn : ps.Nodup := (List.nodup_range (n := bound)).filter _
  have hpair : ps.Pairwise (· ≤ ·) := ((List.pairwise_lt_range (n := bound)).filter _).imp
    (fun h => Nat.le_of_lt h)
  change (primeTrace G).toFinset.sort = ps
  rw [← hs]
  exact (List.toFinset_sort (· ≤ ·) hn).mpr hpair

theorem numericSpaceHeader_grouped (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (bound : Nat := m) (hb : m ≤ bound := by omega) :
    numericSpaceHeader (groupQuotients G hm).space.toPrimeSpace = numericGroupedHeader G bound := by
  rw [projected_header_of_primeTrace, primeTrace_keys G hm bound hb]
  simp only [numericGroupedHeader, primeTrace_count]

theorem encodeSpace_grouped (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (bound : Nat := m) (hb : m ≤ bound := by omega) :
    encodeSpace (groupQuotients G hm).space.toPrimeSpace =
      encodeList (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) (numericGroupedHeader G bound) := by
  rw [encodeSpace_numeric, numericSpaceHeader_grouped G hm bound hb]

/-- The owner array for one prime repeats each variable's ordinal once for
each of its quotient coordinates at that prime. -/
def primeOwnerOrdinals (G : V → PrimeLinearSpace m) (ordinal : V → Nat) (p : Nat) : List Nat :=
  ((Finset.univ : Finset V).sort).flatMap fun x =>
    List.replicate (blockDimension (G x).toPrimeSpace p) (ordinal x)

theorem primeOwnerOrdinals_length (G : V → PrimeLinearSpace m) (ordinal : V → Nat) (p : Nat) :
    (primeOwnerOrdinals G ordinal p).length = groupedPrimeWidth G p := by
  rw [primeOwnerOrdinals, groupedPrimeWidth, List.length_flatMap]
  simp only [List.length_replicate]

theorem groupedPrimes_range (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (bound : Nat) (hb : m ≤ bound) :
    ((Finset.univ : Finset (groupQuotients G hm).space.primes).sort).map Subtype.val =
      (List.range bound).filter (fun p => groupedPrimeWidth G p != 0) := by
  have hs := congrArg (List.map (Prod.fst : Nat × Nat → Nat)) (projected_header_of_primeTrace G hm)
  have he : ((Finset.univ : Finset (groupQuotients G hm).space.primes).sort).map Subtype.val =
      (primeTrace G).toFinset.sort := by
    simpa [numericSpaceHeader, List.map_map, Function.comp_def] using hs
  exact he.trans (primeTrace_keys G hm bound hb)

theorem ownerOrdinals_grouped (G : V → PrimeLinearSpace m) (hm : 3 ≤ m) (ordinal : V → Nat)
    (bound : Nat := m) (hb : m ≤ bound := by omega) :
    (MembershipQuerySpec.coordinates (groupQuotients G hm).space.toPrimeSpace).map
      (fun c => ordinal ((groupQuotients G hm).coordinates c).1) =
      (List.range bound).flatMap (primeOwnerOrdinals G ordinal) := by
  have hfilter : ∀ ps : List Nat,
      (ps.filter (fun p => groupedPrimeWidth G p != 0)).flatMap (primeOwnerOrdinals G ordinal) =
        ps.flatMap (primeOwnerOrdinals G ordinal) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases h : groupedPrimeWidth G p = 0
      · have hz : primeOwnerOrdinals G ordinal p = [] :=
          List.length_eq_zero_iff.mp ((primeOwnerOrdinals_length G ordinal p).trans h)
        simp [h, hz, ih]
      · simp [h, ih]
  rw [← hfilter, ← groupedPrimes_range G hm bound hb, List.flatMap_map]
  simp only [MembershipQuerySpec.coordinates, List.map_flatMap, List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro p _
  exact primeOwners_grouped G hm ordinal p

end NumericGrouping

section FrameOrdinal

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
/-- The ordinal in the input frame is the ordinal in the grouped public word. -/
theorem quotientOwners_grouped (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hm : 3 ≤ m)
    (bound : Nat := m) (hb : m ≤ bound := by omega) :
    let P := groupQuotients (fun x => (Q x).space) hm
    (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := Q) S P c).val) =
      (List.range bound).flatMap fun p => S.vars.flatMap fun x =>
        List.replicate (blockDimension (Q x).space.toPrimeSpace p) (S.vars.idxOf x) := by
  dsimp only
  simp only [quotientOwners, variableOrder_idx]
  exact ownerOrdinals_grouped (fun x => (Q x).space) hm S.vars.idxOf bound hb

end FrameOrdinal
end Grouping

section VariableOrder
open FiniteDecisionSpec AffineInitialPreparationTimeSpec


variable {A : Type u} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [LinearOrder A] in
theorem frameVars_length (S : Frame.{u,0} w) : S.vars.length = Fintype.card S.Variable := by
  simp [Frame.vars]

omit [LinearOrder A] in
theorem frameVars_ofFinRange (S : Frame.{u,0} w) :
    (List.finRange (Fintype.card S.Variable)).map (variableOrder S) = S.vars := by
  exact Finset.listMap_orderEmbOfFin_finRange (Finset.univ : Finset S.Variable) rfl

omit [LinearOrder A] in
theorem frameVars_ordinals (S : Frame.{u,0} w) :
    S.vars.map S.vars.idxOf = List.range S.vars.length := by
  have hx (x : S.Variable) : S.vars.idxOf x = ((variableOrder S).symm x).val := by
    change _ = (((Finset.univ : Finset S.Variable).orderIsoOfFin rfl).symm ⟨x, Finset.mem_univ _⟩).val
    exact (Finset.orderIsoOfFin_symm_apply (Finset.univ : Finset S.Variable) rfl ⟨x, Finset.mem_univ _⟩).symm
  calc
    _ = ((List.finRange (Fintype.card S.Variable)).map (variableOrder S)).map S.vars.idxOf :=
      congrArg (List.map S.vars.idxOf) (frameVars_ofFinRange S).symm
    _ = List.range S.vars.length := by
      rw [frameVars_length]
      simp only [List.map_map, Function.comp_def, hx, Equiv.symm_apply_apply]
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp
end VariableOrder

section Validation
open FiniteDecisionSpec
open TimeModelSpec (Word polyTime)
open FrameEncodingSpec (parseFrame frameWord)


variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- A charged producer that is exact on frame encodings gives time for the
reference producer on every raw word once the canonical syntax gate is added. -/
theorem prepareInitialTime_of_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (payload : Word → Word)
    (ht : polyTime id id payload)
    (hex : ∀ S : Frame.{u,0} w, arityBounded data.arityBound S →
      payload (frameWord number S) = FrameWordScansSpec.reply
        (AffineInitialPreparationTimeSpec.initialSetup data S)) :
    polyTime id id (AffineInitialPreparationTimeSpec.prepareInitial data number) := by
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ (guardFrameTime (w := w) number data.arityBound payload ht)
  intro input
  change AffineInitialPreparationTimeSpec.prepareInitial data number input =
    (match parseFrame number w data.arityBound input with
      | none => []
      | some _ => payload input)
  unfold AffineInitialPreparationTimeSpec.prepareInitial
  cases hs : parseFrame number w data.arityBound input with
  | none => rfl
  | some S =>
    refine (hex S (FrameEncoding.parseExact number data.arityBound input S hs).2).symm.trans ?_
    exact congrArg payload (FrameEncoding.parseExact number data.arityBound input S hs).1
end Validation


section ValueEncoding
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec UniversalAlgebra WalksSpec
open AffineInitialPreparationTimeSpec
open private productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
open TimeModelSpec (unary)


section GroupedValues

variable {m : Nat} {V : Type v} [Fintype V] [LinearOrder V]

/-- The scalar payload contributed by one local quotient at a prime. -/
def localPrimeWord (P : PrimeSpace) (a : P.Point) (p : Nat) : TimeModelSpec.Word :=
  if hp : p ∈ P.primes then
    (List.finRange (P.dimension ⟨p, hp⟩)).flatMap fun j => unary (a ⟨p, hp⟩ j).val
  else []

private theorem localPrimeWord_filter (P : PrimeSpace) (a : P.Point) (p : Nat) :
    ((MembershipQuerySpec.coordinates P).filter (fun c => decide (c.1.val = p))).flatMap
      (fun c => unary (a c.1 c.2).val) = localPrimeWord P a p := by
  classical
  let key (c : P.Coordinate) := decide (c.1.val = p)
  let primes := (Finset.univ : Finset P.primes).sort (· ≤ ·)
  let one (q : P.primes) := (List.finRange (P.dimension q)).flatMap fun j => unary (a q j).val
  have hblock (q : P.primes) :
      (((List.finRange (P.dimension q)).map (fun i => (⟨q, i⟩ : P.Coordinate))).filter key).flatMap
        (fun c => unary (a c.1 c.2).val) = if q.val = p then one q else [] := by
    by_cases h : q.val = p <;> simp [List.filter_map, Function.comp_def, key, h, one, List.flatMap_map]
  change ((primes.flatMap fun q => (List.finRange (P.dimension q)).map
    (fun i => (⟨q,i⟩ : P.Coordinate))).filter key).flatMap _ = _
  rw [List.filter_flatMap, List.flatMap_assoc]
  simp only [hblock]
  unfold localPrimeWord
  split
  · rename_i hp
    let q : P.primes := ⟨p, hp⟩
    have go : ∀ (qs : List P.primes), qs.Nodup → q ∈ qs →
        (qs.flatMap fun k => if k.val = p then one k else []) = one q := by
      intro qs
      induction qs with
      | nil => simp
      | cons k ks ih =>
        intro hnd hq
        by_cases hk : k.val = p
        · have he : k = q := Subtype.ext hk
          have hn : q ∉ ks := he ▸ (List.nodup_cons.mp hnd).1
          have ht : (ks.flatMap fun k => if k.val = p then one k else []) = [] := by
            apply List.flatMap_eq_nil_iff.mpr
            intro r hr
            exact ite_eq_right (fun he => hn ((show r = q from Subtype.ext he) ▸ hr))
          simp [he, ht, q]
        · have hn : q ≠ k := fun he => hk (show k.val = p from he ▸ rfl)
          simp [hk, ih (List.nodup_cons.mp hnd).2 ((List.mem_cons.mp hq).resolve_left hn)]
    exact go primes (Finset.sort_nodup _ _) (by simp [primes])
  · rename_i hp
    apply List.flatMap_eq_nil_iff.mpr
    intro q _
    rw [ite_eq_right (show q.val ≠ p from fun he => hp (he ▸ q.property))]

private theorem localPrimeWord_zero (P : PrimeSpace) (p : Nat) :
    localPrimeWord P 0 p = List.replicate (blockDimension P p) false := by
  unfold localPrimeWord blockDimension
  split
  · have h (xs : List (Fin (P.dimension ⟨p, ‹p ∈ P.primes›⟩))) :
        xs.flatMap (fun _ => [false]) = List.replicate xs.length false := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih, List.replicate_succ]
    simpa [TimeModelSpec.unary] using h (List.finRange (P.dimension ⟨p, ‹p ∈ P.primes›⟩))
  · simp

theorem encodeVector_grouped (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (a : ∀ x, (G x).Point) (bound : Nat) (hb : m ≤ bound) :
    encodeVector ((groupQuotients G hm).coordinateIso a) =
      (List.range bound).flatMap fun p =>
        (Finset.univ : Finset V).sort.flatMap fun x => localPrimeWord (G x).toPrimeSpace (a x) p := by
  classical
  let P := groupQuotients G hm
  let contribution (p : Nat) := (Finset.univ : Finset V).sort.flatMap fun x =>
    localPrimeWord (G x).toPrimeSpace (a x) p
  let value (c : Σ x : V, (G x).Coordinate) : TimeModelSpec.Word := unary (a c.1 c.2.1 c.2.2).val
  have hblock (p : P.space.primes) :
      (List.finRange (P.space.dimension p)).flatMap
        (fun i => unary (P.coordinateIso a p i).val) = contribution p.val := by
    have hc (i : Fin (P.space.dimension p)) :
        unary (P.coordinateIso a p i).val = value (P.coordinates ⟨p,i⟩) := by
      change unary (P.coordinateIso a (⟨p,i⟩ : P.space.Coordinate).1
        (⟨p,i⟩ : P.space.Coordinate).2).val = _
      rw [P.apply_coordinate, ZMod.ringEquivCongr_val]
    simp only [hc]
    rw [← List.flatMap_map, ← List.ofFn_eq_map]
    change (List.ofFn (fun i => (groupQuotients G hm).coordinates ⟨p,i⟩)).flatMap value = _
    rw [groupCoordinate_block]
    unfold productCoordinateList contribution
    simp only [List.filter_flatMap, List.flatMap_assoc, List.filter_map, List.flatMap_map,
      Function.comp_def, value, Bool.beq_eq_decide_eq, localPrimeWord_filter]
  unfold encodeVector
  change ((Finset.univ : Finset P.space.primes).sort.flatMap (fun p =>
    (List.finRange (P.space.dimension p)).flatMap (fun i => unary (P.coordinateIso a p i).val))) = _
  simp only [hblock]
  rw [← List.flatMap_map, groupedPrimes_range G hm bound hb]
  have hnone (p : Nat) (hp : groupedPrimeWidth G p = 0) : contribution p = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro x hx
    have hz : blockDimension (G x).toPrimeSpace p = 0 := by
      have hle := List.single_le_sum (fun (k : Nat) _ => Nat.zero_le k) _
        (List.mem_map_of_mem (f := fun x => blockDimension (G x).toPrimeSpace p) hx)
      change _ ≤ groupedPrimeWidth G p at hle
      omega
    unfold localPrimeWord at *
    split
    · rename_i h
      simp [blockDimension, h] at hz
      simp [hz]
    · rfl
  change ((List.range bound).filter (fun p => groupedPrimeWidth G p != 0)).flatMap contribution =
    (List.range bound).flatMap contribution
  induction List.range bound with
  | nil => rfl
  | cons p ps ih =>
    by_cases hp : groupedPrimeWidth G p = 0
    · simp [hp, hnone _ hp, ih]
    · simp [hp, ih]

theorem encodeVector_grouped_update {A : Type u} [Fintype A] [LinearOrder A]
    {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hm : 3 ≤ m)
    (x : S.Variable) (a : S.D x) (bound : Nat) (hb : m ≤ bound) :
    encodeVector ((groupQuotients (fun y => (Q y).space) hm).coordinateIso
      (Function.update (0 : ∀ y, (Q y).space.Point) x ((quotientMap (Q x)).toFun a))) =
      (List.range bound).flatMap fun p => S.vars.flatMap fun y =>
        if y = x then localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun a) p
        else List.replicate (blockDimension (Q y).space.toPrimeSpace p) false := by
  rw [encodeVector_grouped _ hm _ bound hb]
  apply List.flatMap_congr
  intro p _
  apply List.flatMap_congr
  intro y _
  by_cases h : y = x
  · subst y
    simp
  · simp [h, Function.update_of_ne, localPrimeWord_zero]

end GroupedValues


end ValueEncoding

section QuotientWordLayout

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec
open TimeModelSpec (Word unary)
open WalksSpec (domainAlgebras)

universe a
variable {A : Type a} [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- With owner ordinals already expressed in frame order, the quotient word's
value lists are the canonical carrier order within each frame variable. -/
theorem quotientWord_layout (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    quotientWord S Q P =
      encodeSpace P.space.toPrimeSpace ++ unary S.vars.length ++
        (MembershipQuerySpec.coordinates P.space.toPrimeSpace).flatMap
          (fun c => unary (quotientOwners (Q := Q) S P c).val) ++
        S.vars.flatMap (fun x => encodeList
          (fun a => encodeVector (P.coordinateIso
            (Function.update (0 : ∀ y, (Q y).space.Point) x ((quotientMap (Q x)).toFun a)))) (S.values x)) := by
  let payload (x : S.Variable) :=
    encodeList (fun a => encodeVector (P.coordinateIso
      (Function.update (0 : ∀ y, (Q y).space.Point) x ((quotientMap (Q x)).toFun a)))) (S.values x)
  have hvars (S : Frame.{a,0} w) :
      (List.finRange (Fintype.card S.Variable)).map (variableOrder S) = S.vars :=
    Finset.listMap_orderEmbOfFin_finRange (Finset.univ : Finset S.Variable) rfl
  have hvalue : (List.finRange (Fintype.card S.Variable)).flatMap
      (fun i => encodeList (fun x => encodeVector x) (quotientValues S Q P i)) =
      S.vars.flatMap payload := by
    rw [← hvars S, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simp [quotientValues, payload, encodeList, List.flatMap_map]
    rfl
  unfold quotientWord encodeQuotients
  rw [hvalue]
  have hlen : S.vars.length = Fintype.card S.Variable := by simp [Frame.vars]
  rw [hlen]

end QuotientWordLayout

section InitialLocalRows

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open TimeModelSpec (Word unary readUnary)
open WalksSpec (domainAlgebras)
open FrameLocalTablesSpec (RawTable rawWord rawBound decodeRaw)
open FrameEncodingSpec (recordOf TableRecord writeList)
open FrameEncoding
open private productCoordinateList mem_productCoordinateList from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AffineLiftingQueries
open private FrameEncoding.RecordNormalization.localTable FrameEncoding.RecordNormalization.scopeOrdinals
  FrameEncoding.RecordNormalization.scopeOrdinals_sorted FrameEncoding.RecordNormalization.sorted_scope
  FrameEncoding.RecordNormalization.atScope FrameEncoding.RecordNormalization.atScope_recordOf
  FrameEncoding.RecordNormalization.rawInput FrameEncoding.RecordNormalization.rawInput_recordOf
  FrameEncoding.tableRecord FrameEncoding.RecordNormalization.tableRecord_scope_sorted
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_rawWord from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables
open private ScopedInitialWords.LocalTableDictionary.encodeVector_injective
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedInitialWords

set_option backward.isDefEq.respectTransparency false

universe a b

private theorem groupedBlockList {V : Type b} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (p : (groupQuotients G hm).space.primes) :
    (List.finRange ((groupQuotients G hm).space.dimension p)).map
      (fun i => (groupQuotients G hm).coordinates ⟨p, i⟩) =
        (productCoordinateList G).filter (fun c => decide (c.2.1.val = p.val)) := by
  rw [← List.ofFn_eq_map, groupCoordinate_block]
  simp only [Bool.beq_eq_decide_eq]

private theorem flatMap_filter_nil {α β : Type*} (xs : List α) (p : α → Bool)
    (f : α → List β) (h : ∀ x ∈ xs, p x = false → f x = []) :
    (xs.filter p).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have htail : ∀ y ∈ xs, p y = false → f y = [] := fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hx : p x
    · simp [hx, h x (by simp) hx, ih htail]
    · simp [hx, ih htail]

private theorem scopeFilter_flatMap {α β γ : Type*} (xs : List α)
    (f : α → List β) (p : α → Bool) (g : β → List γ) :
    (xs.flatMap fun x => if p x then (f x).flatMap g else []) =
      (xs.filter p).flatMap (fun x => (f x).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : p x <;> simp [hx, ih]

private def encodedLocalBlock {m : Nat} (G : PrimeLinearSpace m) (p : Nat) (z : G.Point) :
    Word :=
  ((MembershipQuerySpec.coordinates G.toPrimeSpace).filter fun c => decide (c.1.val = p)).flatMap
    (fun c => unary (z c.1 c.2).val)

private theorem projectedWordByPrime {V : Type b} [Fintype V] [LinearOrder V]
    {m : Nat} (G : V → PrimeLinearSpace m) (hm : 3 ≤ m)
    (s : Finset V) (z : ∀ x, (G x).Point) :
    let P := groupQuotients G hm
    encodeVector (project (scopeCoordinates P s) (P.coordinateIso z)) =
      (List.range m).flatMap fun p =>
        ((Finset.univ : Finset s).sort (· ≤ ·)).flatMap fun x =>
          encodedLocalBlock (G x.val) p (z x.val) := by
  intro P
  let primes := (Finset.univ : Finset P.space.primes).sort (· ≤ ·)
  let body (p : Nat) : Word :=
    ((Finset.univ : Finset s).sort (· ≤ ·)).flatMap fun x =>
      encodedLocalBlock (G x.val) p (z x.val)
  have hs : (Finset.univ : Finset s).sort.map Subtype.val =
      ((Finset.univ : Finset V).sort.filter fun x => decide (x ∈ s)) := by
    let e : s ↪ V := Function.Embedding.subtype (· ∈ s)
    have he : (Finset.univ : Finset s).sort.map Subtype.val = s.sort := by
      have hs : StrictMonoOn e (Finset.univ : Finset s) := fun _ _ _ _ h => h
      change (Finset.univ : Finset s).sort.map e = s.sort
      rw [StrictMonoOn.map_finsetSort e _ hs, Finset.univ_map_subtype]
      simp
    rw [he]
    let xs := ((Finset.univ : Finset V).sort.filter fun x => decide (x ∈ s))
    have hx : xs.toFinset = s := by ext x; simp [xs]
    calc
      s.sort = xs.toFinset.sort := congrArg (fun t : Finset V => t.sort) hx.symm
      _ = xs := (List.toFinset_sort (r := (· ≤ ·))
        ((Finset.univ : Finset V).sort_nodup _ |>.filter _)).mpr
        ((Finset.univ : Finset V).pairwise_sort _ |>.filter _)
  have hblock (p : P.space.primes) :
      (((List.finRange (P.space.dimension p)).map (fun i : Fin (P.space.dimension p) =>
        (⟨p, i⟩ : P.space.Coordinate))).filter fun c => decide (c ∈ scopeCoordinates P s)).flatMap
          (fun c => unary (P.coordinateIso z c.1 c.2).val) = body p.val := by
    let cs := (List.finRange (P.space.dimension p)).map
      (fun i : Fin (P.space.dimension p) => (⟨p, i⟩ : P.space.Coordinate))
    let keep (c : Σ x : V, (G x).Coordinate) := decide (c.1 ∈ s)
    let val (c : Σ x : V, (G x).Coordinate) := unary (z c.1 c.2.1 c.2.2).val
    have heq :
        (cs.filter (fun c => decide (c ∈ scopeCoordinates P s))).flatMap
          (fun c => unary (P.coordinateIso z c.1 c.2).val) =
        ((cs.map P.coordinates).filter keep).flatMap val := by
      rw [List.filter_map (f := (P.coordinates : P.space.Coordinate → _))]
      rw [List.flatMap_map (P.coordinates : P.space.Coordinate → _) val]
      have hf (c : P.space.Coordinate) : unary (P.coordinateIso z c.1 c.2).val =
          val (P.coordinates c) := by
        simp [val, P.apply_coordinate, ZMod.ringEquivCongr_val]
      have hk : (fun c => decide (c ∈ scopeCoordinates P s)) =
          keep ∘ (P.coordinates : P.space.Coordinate → _) := by
        funext c
        simp [keep, scopeCoordinates]
      rw [← hk]
      exact List.flatMap_congr (fun c _ => hf c)
    change _ = body p.val
    rw [heq]
    have hc : cs.map P.coordinates = (productCoordinateList G).filter
        (fun c => decide (c.2.1.val = p.val)) := by
      simpa only [cs, List.map_map, Function.comp_def] using groupedBlockList G hm p
    rw [hc, List.filter_filter]
    simp only [productCoordinateList, List.filter_flatMap, List.flatMap_assoc, List.filter_map,
      List.flatMap_map, Function.comp_def]
    have hbodyMap : body p.val =
        ((Finset.univ : Finset s).sort.map Subtype.val).flatMap
          (fun x => encodedLocalBlock (G x) p.val (z x)) := by
      rw [List.flatMap_map]
    rw [hbodyMap, hs]
    have hscope : ((Finset.univ : Finset V).sort.flatMap fun x =>
        if decide (x ∈ s) then encodedLocalBlock (G x) p.val (z x) else []) =
        (((Finset.univ : Finset V).sort.filter fun x => decide (x ∈ s)).flatMap
          fun x => encodedLocalBlock (G x) p.val (z x)) := by
      simpa only [List.flatMap_map, val, encodedLocalBlock] using scopeFilter_flatMap ((Finset.univ : Finset V).sort)
        (fun x => ((MembershipQuerySpec.coordinates (G x).toPrimeSpace).filter
          fun c => decide (c.1.val = p.val)).map (Sigma.mk x))
        (fun x => decide (x ∈ s)) val
    rw [← hscope]
    apply List.flatMap_congr
    intro x _
    by_cases hx : x ∈ s <;> simp [keep, hx, encodedLocalBlock, val]
  have hbody (p : Nat) (hp : p ∉ P.space.primes) : body p = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro x _
    unfold encodedLocalBlock
    have hno : ((MembershipQuerySpec.coordinates (G x.val).toPrimeSpace).filter
        (fun c => decide (c.1.val = p))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c _ hc
      apply hp
      change p ∈ ((productCoordinateList G).map (fun c => c.2.1.val)).toFinset
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨x.val, c⟩, mem_productCoordinateList G _, of_decide_eq_true hc⟩)
    simp [hno]
  have hkeys : primes.map Subtype.val = (List.range m).filter (fun p => decide (p ∈ P.space.primes)) := by
    apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
    · rw [List.pairwise_map]
      exact ((Finset.univ : Finset P.space.primes).sortedLT_sort.pairwise)
    · exact List.pairwise_lt_range.filter _
    · intro p
      simp only [List.mem_map, Finset.mem_sort, Finset.mem_univ, true_and, List.mem_filter,
        List.mem_range, decide_eq_true_eq, primes]
      constructor
      · rintro ⟨q, rfl⟩
        have hdiv : q.val ∣ m - 1 := by
          have hq := q.property
          change q.val ∈ ((productCoordinateList G).map (fun c => c.2.1.val)).toFinset at hq
          obtain ⟨c, _, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
          rw [← he]
          exact (G c.1).validArity.2 c.2.1 (by have := c.2.2.isLt; omega)
        exact ⟨by have := Nat.le_of_dvd (by omega : 0 < m - 1) hdiv; omega, q.property⟩
      · exact fun h => ⟨⟨p, h.2⟩, rfl⟩
  calc
    _ = primes.flatMap (fun p => body p.val) := by
      change ScopedFieldWordsSpec.encodeVector _ = _
      rw [ScopedFieldWords.encodeProject_eq_filter]
      simp only [MembershipQuerySpec.coordinates, List.filter_flatMap, List.flatMap_assoc]
      exact List.flatMap_congr fun p _ => hblock p
    _ = (primes.map Subtype.val).flatMap body := by rw [List.flatMap_map]
    _ = (List.range m).flatMap body := by
      rw [hkeys]
      apply flatMap_filter_nil
      simpa only [decide_eq_false_iff_not] using fun p (_ : p ∈ List.range m) => hbody p
    _ = _ := rfl

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def entryAt {r : Nat} (data : FixedData w) (T : RawTable A r)
    (h : ∀ i, (lookupQuotient data.quotient (T.domains i)).isSome = true) (i : Fin r) :
    QuotientData m ↥(T.domains i) :=
  (lookupQuotient data.quotient (T.domains i)).get (h i)

private def encodeRawScopeRow {r : Nat} (data : FixedData w) (T : RawTable A r)
    (h : ∀ i, (lookupQuotient data.quotient (T.domains i)).isSome = true)
    (row : ScopeTuple (Domains T.domains) T.table.scope) : Word :=
  (List.range m).flatMap fun p => (List.finRange r).flatMap fun i =>
    let entry := entryAt data T h i
    encodedLocalBlock entry.space p (entry.value (row ⟨i, Finset.mem_univ _⟩))

private noncomputable def rawQuotientRows {r : Nat} (data : FixedData w) (T : RawTable A r) :
    Option Word :=
  if h : ∀ i, (lookupQuotient data.quotient (T.domains i)).isSome = true then
    some (encodeList id ((T.rows.image (encodeRawScopeRow data T h)).toList.mergeSort
      (fun x y => !(List.lex y x))))
  else none

private noncomputable def scopeRowPayload (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) (U : ExplicitTable S.D) : Word :=
  encodeList (fun x => encodeVector x)
    ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P U).toList.mergeSort
      (fun x y => !(List.lex (encodeVector y) (encodeVector x))))

private theorem rawQuotientRows_exact (data : FixedData w) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (U : ExplicitTable S.D) :
    rawQuotientRows data (FrameEncoding.RecordNormalization.localTable S U) =
      some (scopeRowPayload S Q (groupQuotients (fun x => (Q x).space) data.validArity) U) := by
  let T := FrameEncoding.RecordNormalization.localTable S U
  let e := FrameEncoding.RecordNormalization.scopeOrdinals S U
  let P := groupQuotients (fun x => (Q x).space) data.validArity
  let liftRow (row : ScopeTuple S.D U.scope) : ScopeTuple (Domains T.domains) T.table.scope :=
    fun i => row (e i.val)
  let target (row : ScopeTuple S.D U.scope) :=
    project (scopeCoordinates P U.scope) (P.coordinateIso
      (extendScope U.scope fun i => BasicSpec.quotientMap (Q i.val) (row i)))
  obtain ⟨hExists, hDefs⟩ :
      ∃ hExists : ∀ x, (lookupQuotient data.quotient (S.domains x)).isSome = true,
        Q = fun x => ((lookupQuotient data.quotient (S.domains x)).get (hExists x)).toLinearQuotient
          (S.operations x) (data.quotientValid (S.domains x) (S.closed x) _
            (Option.some_get (hExists x)).symm) := by
    unfold getQuotients at hQ
    split at hQ
    · rename_i h
      exact ⟨h, (Option.some.inj hQ).symm⟩
    · contradiction
  let present : ∀ i, (lookupQuotient data.quotient (T.domains i)).isSome = true :=
    fun i => hExists (e i).val
  have he (row : ScopeTuple S.D U.scope) :
      encodeVector (target row) = encodeRawScopeRow data T present (liftRow row) := by
    unfold target
    rw [projectedWordByPrime]
    unfold encodeRawScopeRow
    apply List.flatMap_congr
    intro p _
    rw [← FrameEncoding.RecordNormalization.scopeOrdinals_sorted S U, List.ofFn_eq_map, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    dsimp only [Function.comp_def]
    let i' := FrameEncoding.RecordNormalization.scopeOrdinals S U i
    have hi' : i'.val ∈ U.scope := i'.property
    have hext : extendScope (G := fun x => (Q x).space) U.scope (fun j => BasicSpec.quotientMap (Q j.val) (row j))
      i'.val = BasicSpec.quotientMap (Q i'.val) (row i') := by
        simp only [extendScope, dite_eq_left hi']
    rw [hext]
    rw [hDefs]
    rfl
  let fin := scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P U
  let image := T.rows.image (encodeRawScopeRow data T present)
  have hImage : fin.image (fun x => encodeVector x) = image := by
    change (U.rows.image target).image (fun x => encodeVector x) =
      (U.rows.image liftRow).image (encodeRawScopeRow data T present)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr (fun row _ => he row)
  have hperm : (fin.toList.map (fun x => encodeVector x)).Perm image.toList := by
    have hi : Function.Injective (fun x : (projectionSpace P.space.toPrimeSpace
        (scopeCoordinates P U.scope)).Point => encodeVector x) :=
      ScopedInitialWords.LocalTableDictionary.encodeVector_injective _
    apply (List.perm_ext_iff_of_nodup (fin.nodup_toList.map hi) image.nodup_toList).mpr
    intro word
    have h := congrArg (fun I : Finset Word => word ∈ I) hImage
    simpa only [List.mem_map, Finset.mem_toList, Finset.mem_image] using h.to_iff
  let lexOrder (x y : Word) : Bool := !(List.lex y x)
  have hrel : lexOrder = (fun x y : Word => decide (x ≤ y)) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [lexOrder]
  have hsort :
      (fin.toList.mergeSort (fun x y => !(List.lex (encodeVector y) (encodeVector x)))).map
        (fun x => encodeVector x) = image.toList.mergeSort (fun x y => !(List.lex y x)) := by
    change (fin.toList.mergeSort (fun x y => lexOrder (encodeVector x) (encodeVector y))).map
      (fun x => encodeVector x) = image.toList.mergeSort lexOrder
    rw [List.map_mergeSort (s := lexOrder) (fun a _ b _ => rfl)]
    rw [hrel]
    exact ((List.mergeSort_perm _ _).trans (hperm.trans (List.mergeSort_perm _ _).symm)).eq_of_sortedLE
      List.sortedLE_mergeSort List.sortedLE_mergeSort
  unfold rawQuotientRows
  rw [dite_eq_left present]
  unfold scopeRowPayload
  change some (encodeList id (image.toList.mergeSort _)) = some (encodeList _ (fin.toList.mergeSort _))
  rw [← hsort]
  simp only [encodeList, List.length_map, List.flatMap_map, id_eq]
  rfl

end InitialLocalRows

section InitialScopeReports

open TimeModelSpec (Word unary readUnary readList polyTime optionalPair separatePair pairWords)
open FrameEncodingSpec (frameReply writeList writeTable readCounted recordOf)
open FrameEncoding
open FrameWordScans (recordStream)
open FiniteDecisionSpec Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open WalksSpec (domainAlgebras)
open FrameLocalTablesSpec (rawBound decodeRaw rawWord)
open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameEncoding.TableReplyParts.prependTime FrameEncoding.readTable_exact
  FrameEncoding.TableScan.readList_report
  FrameEncoding.RecordNormalization.localTable FrameEncoding.RecordNormalization.atScope
  FrameEncoding.RecordNormalization.atScope_recordOf FrameEncoding.RecordNormalization.rawInput
  FrameEncoding.RecordNormalization.rawInput_recordOf FrameEncoding.tableRecord
  FrameEncoding.RecordNormalization.tableRecord_scope_sorted from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_rawWord from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

set_option backward.isDefEq.respectTransparency false

/-- Read one identifier and preserve its unary word. -/
private def readScopeIdentifier (_store input : Word) : Option (Word × Word) :=
  (readUnary input).map fun (i, rest) => (unary i, rest)

private theorem readScopeIdentifier_exact {store input field tail : Word} :
    readScopeIdentifier store input = some (field, tail) ↔
      ∃ i, field = unary i ∧ input = field ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨i, rest⟩, hread, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨i, rfl, readUnary_exact.mp hread⟩
  · rintro ⟨i, rfl, rfl⟩
    simp [readScopeIdentifier, readUnary_exact.mpr (rfl : unary i ++ tail = _)]

private theorem readScopeIdentifier_time :
    polyTime id optionalPair (readScopeIdentifier []) := by
  let trim (bits : Word) := DomainHeader.dropCounts (false :: bits)
  have htrim : polyTime id id trim :=
    FrameWordScans.polyTime_comp (FrameEncoding.TableReplyParts.prependTime [false]) DomainHeader.dropCountsTime
  have hnext := FrameWordScans.polyTime_comp (FrameEncoding.TableReplyParts.prependTime (unary 1))
    TablePrefix.splitScopeTime
  have hm : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (trim p.1, p.2))) := by
    exact RetainedPair.reencode id
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime (RetainedPair.mapLeft htrim))
  apply RetainedPair.reencode id (fun _ => rfl) ?_ (FrameWordScans.polyTime_comp hnext hm)
  intro input
  have hcount : readUnary (unary 1 ++ input) = some (1, input) :=
    readUnary_exact.mpr rfl
  unfold TablePrefix.splitScope readScopeIdentifier
  simp only [Function.comp_apply, id_eq, readCounted, hcount, Option.bind_eq_bind, Option.bind_some,
    readList]
  cases h : readUnary input with
  | none => rfl
  | some answer =>
    obtain ⟨i, tail⟩ := answer
    have htrim' : trim (writeList unary [i]) = unary i := by
      have hr : readUnary (writeList unary [i]) = some (1, unary i) :=
        readUnary_exact.mpr (by simp [writeList])
      simp [trim, DomainHeader.dropCounts, readUnary, hr]
    simp [htrim', Option.pure_def]

private theorem scopeRecordStream_time :
    polyTime (writeList unary) id (fun scope : List Nat => recordStream (scope.map unary)) := by
  let submit (scope : List Nat) : Option (Word × Word) := some ([], writeList unary scope)
  have hsubmit : polyTime (writeList unary) optionalPair submit :=
    RetainedPair.reencode (writeList unary) (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true, false])
  have hreader : polyTime separatePair optionalPair
      (fun p : Word × Word => readScopeIdentifier p.1 p.2) :=
    FrameWordScans.polyTime_comp (f := Prod.snd) (g := readScopeIdentifier [])
      RetainedPair.secondTime readScopeIdentifier_time
  have hcollect := TableScan.collectTypedTime readScopeIdentifier 1 (by
    intro store input field tail h
    obtain ⟨_, _, rfl⟩ := readScopeIdentifier_exact.mp h
    simp only [List.length_append, Nat.one_mul]
    omega) (TableScan.stepStateTime readScopeIdentifier hreader)
  have hfinish : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.runOptional (eb := id) (f := Prod.snd) RetainedPair.secondTime)
  apply RetainedPair.reencode id (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hsubmit hcollect) hfinish)
  intro scope
  have hr : readList (readScopeIdentifier []) scope.length (scope.flatMap unary) =
      some (scope.map unary, []) := by
    have main : ∀ xs : List Nat, ∀ tail,
        readList (readScopeIdentifier []) xs.length (xs.flatMap unary ++ tail) =
          some (xs.map unary, tail) := by
      intro xs
      induction xs with
      | nil => intro tail; rfl
      | cons i xs ih =>
        intro tail
        simp only [List.flatMap_cons, List.append_assoc, List.length_cons, readList,
          List.map_cons]
        rw [readScopeIdentifier_exact.mpr ⟨i, rfl, rfl⟩]
        simp only [bind, Option.bind_some, ih, Option.pure_def]
    simpa using main scope []
  have hcount : readUnary (writeList unary scope) = some (scope.length, scope.flatMap unary) :=
    readUnary_exact.mpr rfl
  simp [Function.comp_apply, submit, TableScan.collect, hcount, hr]

private theorem scopeRecordStream_length (scope : List Nat) :
    (recordStream (scope.map unary)).length ≤ 3 * (writeList unary scope).length := by
  have hlen : (recordStream (scope.map unary)).length =
      2 * (scope.flatMap unary).length + scope.length := by
    induction scope with
    | nil => rfl
    | cons i scope ih =>
      simp only [recordStream, List.map_cons, List.flatMap_cons, List.length_append,
        TopicsUA.CSP.pairWords_length, List.length_nil, Nat.add_zero, List.length_cons]
      change _ + (recordStream (scope.map unary)).length = _
      rw [ih]
      omega
  simp only [hlen, writeList, List.length_append, unary, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The finite lookup for a bounded occurrence returns the sorted distinct
quotient row word, using the chosen quotient of each gathered domain. -/
noncomputable def gatheredQuotientScope (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (raw : Word) : Word :=
  if raw.length ≤ rawBound (Fintype.card A) data.arityBound then
    frameReply (do
      let (r, _) ← readUnary raw
      if r ≤ data.arityBound then
        match decodeRaw number r raw with
        | none => none
        | some T => rawQuotientRows data T
      else none)
  else []

theorem gatheredQuotientScope_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime id id (gatheredQuotientScope data number) := by
  let bound := rawBound (Fintype.card A) data.arityBound
  have h : FrameLocalTablesSpec.RetainingTime (gatheredQuotientScope data number) := by
    refine FrameLocalTables.finiteLookupTime bound (gatheredQuotientScope data number) ?_
    intro bits hb
    unfold gatheredQuotientScope
    exact ite_eq_right (Nat.not_le_of_lt hb)
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

private theorem gatheredQuotientScope_bounded (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    ∃ budget, ∀ arg, (gatheredQuotientScope data number arg).length ≤ budget := by
  obtain ⟨p, hp⟩ := FrameWordScans.encodedOutputSize (gatheredQuotientScope_time data number)
  let limit := rawBound (Fintype.card A) data.arityBound
  refine ⟨p.eval limit, ?_⟩
  intro arg
  by_cases h : arg.length ≤ limit
  · exact (hp arg).trans (FrameWordScans.polynomial_eval_mono p h)
  · unfold gatheredQuotientScope
    rw [ite_eq_right h, List.length_nil]
    exact Nat.zero_le _

/-- Retain each occurrence's global scope as a stream of unary identifiers. -/
noncomputable def scopedQuotientReport (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : List Nat × Word) : Option Word :=
  (IndexedDomains.readReply (gatheredQuotientScope data number p.2)).map
    (fun b => pairWords (recordStream (p.1.map unary)) b)

theorem scopedQuotientReport_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime TableReplyParts.lookupInput frameReply (scopedQuotientReport data number) := by
  let raw (p : List Nat × Word) :=
    (recordStream (p.1.map unary), IndexedDomains.readReply (gatheredQuotientScope data number p.2))
  have eq (p : List Nat × Word) :
      frameReply (raw p).2 = gatheredQuotientScope data number p.2 := by
    have ht (q : Option Word) :
        frameReply (IndexedDomains.readReply (frameReply q)) = frameReply q := by
      cases q <;> rfl
    unfold raw gatheredQuotientScope
    split
    · apply ht
    · rfl
  have hscope := FrameWordScans.polyTime_comp (ScopeMask.pairFirst (writeList unary) (id : Word → Word))
    scopeRecordStream_time
  have hright := FrameWordScans.polyTime_comp (ScopeMask.pairSecond (writeList unary) (id : Word → Word))
    (gatheredQuotientScope_time data number)
  have hraw : polyTime TableReplyParts.lookupInput
      (fun p : Word × Option Word => separatePair (p.1, frameReply p.2)) raw := by
    apply RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) ?_
      (RetainedPair.fanout hscope hright)
    intro p
    exact congrArg (fun b => separatePair ((raw p).1, b)) (eq p)
  have hpromote : polyTime (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      optionalPair (fun p => p.2.map fun b => (p.1, b)) := by
    simpa only [Option.map_id, id_eq] using RetainedPair.promoteEncodedTime (id : Word → Word)
  have hpair : polyTime optionalPair frameReply (Option.map fun p : Word × Word => pairWords p.1 p.2) := by
    have htag := FrameWordScans.polyTime_comp TopicsUA.CSP.pairWords_polyTime
      (FrameEncoding.TableReplyParts.prependTime [true])
    apply RetainedPair.reencode id (eb := id) (fun p => by cases p <;> rfl)
      (fun p => by cases p <;> rfl) (RetainedPair.runOptional htag)
  apply RetainedPair.reencode id (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hraw hpromote) hpair)
  intro p
  change frameReply ((raw p).2.map (fun b => pairWords (raw p).1 b)) = _
  simp only [Function.comp_apply, id_eq]
  cases (raw p).2 <;> rfl

/-- Traverse the original occurrences and retain each local reindexed
quotient row list beside its increasing global scope. -/
noncomputable def collectInitialScopeRecords (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (bits : Word) : Option (Word × Word) :=
  TableScan.collect (readScopedQuotientReport data.arityBound (scopedQuotientReport data number))
    (initialDomains data number bits)

theorem collectInitialScopeRecords_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime id optionalPair (collectInitialScopeRecords data number) := by
  obtain ⟨budget, hb⟩ := gatheredQuotientScope_bounded data number
  apply collectInitialTables_time data number _ (scopedQuotientReport_time data number) (budget + 7)
  intro scope arg report h
  obtain ⟨bits, harg, he⟩ := Option.map_eq_some_iff.mp h
  subst report
  change (pairWords (recordStream (scope.map unary)) bits).length ≤ _
  have hbits : bits.length ≤ budget := by
    have hx := hb arg
    cases hscope : gatheredQuotientScope data number arg with
    | nil => simp [hscope, IndexedDomains.readReply] at harg
    | cons a suffix =>
      cases a <;> simp [hscope, IndexedDomains.readReply] at harg
      simp only [hscope, List.length_cons] at hx
      simpa [← harg] using (Nat.le_of_succ_le hx)
  rw [TopicsUA.CSP.pairWords_length]
  have hmul := Nat.mul_le_mul_right ((writeList unary scope).length)
    (show 6 ≤ budget + 7 by omega)
  have hscope := scopeRecordStream_length scope
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem scopedQuotientReport_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (T : ExplicitTable S.D) (hT : T.scope.card ≤ data.arityBound) :
    scopedQuotientReport data number (scopedLocalInput data.arityBound
      (FrameWordScansSpec.writeCounted ((recordOf number S).domains.map (writeList unary)),
        FrameEncoding.tableRecord number S T)) =
      some (pairWords (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
        (scopeRowPayload S Q (groupQuotients (fun x => (Q x).space) data.validArity) T)) := by
  let R := FrameEncoding.RecordNormalization.localTable S T
  have hlen : (FrameEncoding.tableRecord number S T).scope.length ≤ data.arityBound := by
    simpa [FrameEncoding.tableRecord] using hT
  have harg : (scopedLocalInput data.arityBound
      (FrameWordScansSpec.writeCounted ((recordOf number S).domains.map (writeList unary)),
        FrameEncoding.tableRecord number S T)).2 = rawWord number R := by
    rw [scopedLocalInput_exact, ite_eq_left ⟨hlen, FrameEncoding.RecordNormalization.tableRecord_scope_sorted number S T⟩]
    change ((FrameEncoding.RecordNormalization.atScope (recordOf number S).domains
      (FrameEncoding.tableRecord number S T)).map (fun ds =>
        FrameEncoding.RecordNormalization.rawInput ds (FrameEncoding.tableRecord number S T))).getD [] = _
    rw [FrameEncoding.RecordNormalization.atScope_recordOf]
    exact FrameEncoding.RecordNormalization.rawInput_recordOf number S T
  have hbound := (FrameLocalTables.localWordBounds number).2 data.arityBound _ R hT
  have hdecode := (FrameLocalTables.localRoundTrips number).1 _ R
  unfold scopedQuotientReport gatheredQuotientScope
  rw [harg, ite_eq_left hbound, readUnary_rawWord]
  simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_left hT, hdecode]
  rw [rawQuotientRows_exact data S Q hQ T]
  rfl

theorem collectInitialScopeRecords_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (hS : arityBounded data.arityBound S)
    (hD : ∀ x, (S.domains x).Nonempty)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) :
    collectInitialScopeRecords data number (FrameEncodingSpec.frameWord number S) =
      some (DomainHeader.encode (recordOf number S).domains,
        recordStream (S.tables.map fun T =>
          pairWords (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
            (scopeRowPayload S Q (groupQuotients (fun x => (Q x).space) data.validArity) T))) := by
  have avail : ∀ x, (lookupQuotient data.quotient (S.domains x)).isSome = true := by
    unfold getQuotients at hQ
    split at hQ
    · assumption
    · contradiction
  have hheader := initialDomains_frame data number S
  rw [ite_eq_left (fun x => ⟨hD x, avail x⟩)] at hheader
  let ds := (recordOf number S).domains
  let report (T : FrameEncodingSpec.TableRecord) := scopedQuotientReport data number
    (scopedLocalInput data.arityBound (FrameWordScansSpec.writeCounted (ds.map (writeList unary)), T))
  let out (T : ExplicitTable S.D) := pairWords
    (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
    (scopeRowPayload S Q (groupQuotients (fun x => (Q x).space) data.validArity) T)
  have hread (input : Word) :
      readScopedQuotientReport data.arityBound (scopedQuotientReport data number)
        (DomainHeader.encode ds) input =
      (FrameEncodingSpec.readTable input).bind
        (fun (T, tail) => (report T).map (fun word => (word, tail))) := by
    unfold readScopedQuotientReport report
    rw [DomainHeader.dropCounts_encode]
    cases FrameEncodingSpec.readTable input with
    | none => rfl
    | some p =>
      obtain ⟨T, tail⟩ := p
      cases h : scopedQuotientReport data number (scopedLocalInput data.arityBound
        (FrameWordScansSpec.writeCounted (ds.map (writeList unary)), T)) <;> simp [h, bind]
  rw [collectInitialScopeRecords, hheader]
  change (do
      let (n, unread) ← readUnary (writeList writeTable (recordOf number S).tables)
      let (reports, []) ← readList
        (readScopedQuotientReport data.arityBound (scopedQuotientReport data number)
          (DomainHeader.encode ds)) n unread | none
      some (DomainHeader.encode ds, recordStream reports)) =
    some (DomainHeader.encode ds, recordStream (S.tables.map out))
  rw [show readUnary (writeList writeTable (recordOf number S).tables) =
      some ((recordOf number S).tables.length, (recordOf number S).tables.flatMap writeTable) from
    readUnary_exact.mpr rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [FrameEncoding.TableScan.readList_report _ report hread]
  rw [(readList_exact FrameEncoding.readTable_exact (recordOf number S).tables
    ((recordOf number S).tables.flatMap writeTable) []).mpr (by simp)]
  have hm : (recordOf number S).tables.mapM report = some (S.tables.map out) := by
    change (S.tables.map (FrameEncoding.tableRecord number S)).mapM report = _
    rw [List.mapM_map]
    have hall (T : ExplicitTable S.D) (hT : T ∈ S.tables) :
        (report ∘ FrameEncoding.tableRecord number S) T = some (out T) :=
      scopedQuotientReport_frame data number S Q hQ T (hS T hT)
    have aux (ts : List (ExplicitTable S.D))
        (h : ∀ T ∈ ts, (report ∘ FrameEncoding.tableRecord number S) T = some (out T)) :
        ts.mapM (report ∘ FrameEncoding.tableRecord number S) = some (ts.map out) := by
      induction ts with
      | nil => rfl
      | cons T ts ih =>
        simp only [List.mapM_cons, List.map_cons, h T (by simp), Option.bind_eq_bind,
          Option.bind_some, ih (fun U hU => h U (by simp [hU])), Option.pure_def]
    exact aux S.tables hall
  simp only [Option.bind_some, hm, Option.map_some]

end InitialScopeReports

section InitialScopeEncoding

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open TimeModelSpec (Word unary)
open WalksSpec (domainAlgebras)

universe a
variable {A : Type a} {m : Nat} {w : (Fin m → A) → A}

/-- The request encoding attaches the ambient mask to each local row payload. -/
theorem initialScopeRequest_layout (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    (AffineInitialPreparationTimeSpec.initialScopeRequest S Q P).encode =
      unary 6 ++ encodeSpace P.space.toPrimeSpace ++
        encodeList id (S.tables.map fun T =>
          encodeSelected P.space.toPrimeSpace (scopeCoordinates P T.scope) ++
            scopeRowPayload S Q P T) := by
  simp only [AffineInitialPreparationTimeSpec.initialScopeRequest, Request.encode, encodeList,
    List.length_map, List.flatMap_map, id_eq]
  rfl

end InitialScopeEncoding

section ScopeMasks



open TimeModelSpec (Word unary readUnary readList pairWords unpairWords separatePair optionalPair polyTime)
open FrameEncoding
open FrameWordScans (recordStream)
open FrameWordScansSpec (writeCounted)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private FrameWordScansSpec.readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameWordScans.recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem emitStream (records : List Word) :
    FrameWordScansSpec.emit (recordStream records) = true :: writeCounted records := by
  have hread : ∀ (xs : List Word) (fuel : Nat), xs.length ≤ fuel →
      FrameWordScansSpec.readStream fuel (recordStream xs) = some xs := by
    intro xs
    induction xs with
    | nil => intro fuel hf; cases fuel <;> rfl
    | cons x xs ih =>
      intro fuel hf
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        have hw : recordStream (x :: xs) = pairWords x (recordStream xs) := by
          simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
        rw [hw]
        have hh := TopicsUA.CSP.unpairWords_pair x (recordStream xs)
        cases he : pairWords x (recordStream xs) with
        | nil => simp [he, TimeModelSpec.unpairWords, readUnary] at hh
        | cons b bs =>
          rw [he] at hh
          simp [FrameWordScansSpec.readStream, hh, ih fuel (by simpa using hf)]
  simp [FrameWordScansSpec.emit, hread _ _ (FrameWordScans.recordStream_length_ge records),
    FrameWordScansSpec.reply]

private def countStream (raw : Word) : Word :=
  QueryDispatch.strip (FrameWordScansSpec.emit raw)

private theorem countStream_time : polyTime id id countStream :=
  FrameWordScans.polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime

private theorem countStream_exact (records : List Word) :
    countStream (recordStream records) = writeCounted records := by
  simp [countStream, emitStream, QueryDispatch.strip, RetainedPair.nextArgument]

private def dedupStream (raw : Word) : Word := FrameWordScansSpec.dedup (countStream raw)

private theorem dedupStream_time : polyTime id id dedupStream :=
  FrameWordScans.polyTime_comp countStream_time (RetainedPair.forget FrameWordScans.dedupTime)

private theorem dedupStream_exact (records : List Word) :
    dedupStream (recordStream records) = true :: writeCounted records.dedup := by
  have h := FrameWordScans.codec.1 records []
  simp only [List.append_nil] at h
  simp [dedupStream, countStream_exact, FrameWordScansSpec.dedup, FrameWordScansSpec.readWhole,
    h, FrameWordScansSpec.reply]

/-- Compare the last-occurrence lists before and after inserting the candidate
at the front. Insertion leaves the list unchanged precisely for a member. -/
private def testScopeMember (p : Word × Word) : Word :=
  [decide (FrameWordScansSpec.compareWords
    (pairWords (dedupStream (pairWords p.1 p.2)) (dedupStream p.2)) = [true, false, true])]

private theorem testScopeMember_time : polyTime separatePair id testScopeMember := by
  have h := RetainedPair.fanout
    (FrameWordScans.polyTime_comp TopicsUA.CSP.pairWords_polyTime dedupStream_time)
    (FrameWordScans.polyTime_comp RetainedPair.secondTime dedupStream_time)
  have hc := FrameWordScans.polyTime_comp TopicsUA.CSP.pairWords_polyTime
    (RetainedPair.forget FrameWordScans.compareWordsTime)
  have hb := RankSummary.finiteBitPolyTime 3 (fun b => decide (b = [true, false, true])) false
    (fun b h => by
      have hb : b ≠ [true, false, true] := fun he => by simp [he] at h
      simp [hb])
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp h hc) hb

private theorem testScopeMember_exact (candidate : Word) (scope : List Word) :
    testScopeMember (candidate, recordStream scope) = [decide (candidate ∈ scope)] := by
  have hx : pairWords candidate (recordStream scope) = recordStream (candidate :: scope) := by
    simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
  have hinj : Function.Injective writeCounted := by
    intro xs ys h
    have h₁ := FrameWordScans.codec.1 xs []
    have h₂ := FrameWordScans.codec.1 ys []
    rw [← h, h₁] at h₂
    exact congrArg Prod.fst (Option.some.inj h₂)
  have hcmp (x y : Word) :
      FrameWordScansSpec.compareWords (pairWords x y) = [true, false, true] ↔ x = y := by
    unfold FrameWordScansSpec.compareWords
    rw [show TimeModelSpec.unpairWords (pairWords x y) = some (x,y) from
      TopicsUA.CSP.unpairWords_pair x y]
    change true :: FrameWordScansSpec.orderCode (compare x y) = _ ↔ _
    rw [show (x = y) ↔ compare x y = .eq from Std.compare_eq_iff_eq.symm]
    cases compare x y <;> decide
  unfold testScopeMember
  rw [hx, dedupStream_exact, dedupStream_exact]
  congr 1
  apply Bool.decide_congr
  rw [hcmp]
  simp only [List.cons.injEq, true_and, hinj.eq_iff, true_and, eq_self]
  by_cases h : candidate ∈ scope
  · simp [h, List.dedup_cons_of_mem h]
  · simp only [h, iff_false, List.dedup_cons_of_notMem h]
    intro he
    have hlen := congrArg List.length he
    simp at hlen

/-- Map one record using an unchanged context word and preserve the suffix. -/
private def mapReport (f : Word × Word → Word) (context input : Word) :
    Option (Word × Word) :=
  (unpairWords input).map fun (report, tail) => (f (context, report), tail)

private theorem mapReport_time (f : Word × Word → Word) (hf : polyTime separatePair id f) :
    polyTime separatePair optionalPair (fun p : Word × Word => mapReport f p.1 p.2) := by
  let nested (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hp : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) TopicsUA.CSP.unpairWords_polyTime)
  have ho : polyTime RetainedPair.spliceEncoding
      (fun z : Option (Word × Word × Word) => (z.map fun x => true :: nested x).getD [])
      (fun p => p.2.map fun x => (p.1, x)) :=
    RetainedPair.reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word))
      (fun _ => rfl) (fun p => by rcases p with ⟨a, _ | b⟩ <;> rfl)
      RetainedPair.promoteOptionalTime
  have hctx : polyTime nested id (Prod.fst : Word × Word × Word → Word) :=
    ScopeMask.pairFirst id separatePair
  have hpairs : polyTime nested separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have hreport := FrameWordScans.polyTime_comp hpairs (ScopeMask.pairFirst id id)
  have htail := FrameWordScans.polyTime_comp hpairs RetainedPair.secondTime
  have hmap := FrameWordScans.polyTime_comp (RetainedPair.fanout hctx hreport) hf
  have hrun := RetainedPair.mapOptionalTime (RetainedPair.fanout hmap htail)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hp ho) hrun
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨context, input⟩
  cases hp : unpairWords input with
  | none => simp [mapReport, hp, Function.comp_def]; rfl
  | some p => rcases p with ⟨report, tail⟩; simp [mapReport, hp, Function.comp_def]; rfl

private theorem mapReport_bound (f : Word × Word → Word) (c : Nat)
    (hf : ∀ a b, (f (a,b)).length ≤ c * (a.length + b.length + 1)) :
    ∀ context input report tail, mapReport f context input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (context.length + input.length + 1) := by
  intro context input report tail h
  obtain ⟨⟨raw, rest⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rw [← (TopicsUA.CSP.unpairWords_exact _ _ _).mp hr]
  have hw := TopicsUA.CSP.pairWords_length raw rest
  refine ⟨by omega, (hf _ _).trans (Nat.mul_le_mul_left _ ?_)⟩
  omega

private theorem mapReportsTime (f : Word × Word → Word) (c : Nat)
    (hf : polyTime separatePair id f)
    (hbound : ∀ a b, (f (a,b)).length ≤ c * (a.length + b.length + 1)) :
    polyTime optionalPair optionalPair (TableScan.collect (mapReport f)) :=
  TableScan.collectTypedTime _ c (mapReport_bound f c hbound)
    (TableScan.stepStateTime _ (mapReport_time f hf))

private theorem mapReports_agrees (f : Word × Word → Word) (ctx raw : Word) :
    TableScan.collect (mapReport f) (some (ctx, raw)) =
      (FrameWordScansSpec.readWhole raw).map (fun xs =>
        (ctx, recordStream (xs.map fun x => f (ctx, x)))) := by
  have h (n : Nat) (input : Word) :
      readList (mapReport f ctx) n input =
        (readList unpairWords n input).map (fun (xs, tail) =>
          (xs.map fun x => f (ctx, x), tail)) := by
    induction n generalizing input with
    | zero => rfl
    | succ n ih =>
      cases hu : unpairWords input with
      | none => simp [readList, mapReport, hu, bind]
      | some p =>
        rcases p with ⟨x, tail⟩
        simp only [readList, mapReport, hu, Option.map_some, bind, Option.bind_some, ih]
        cases hs : readList unpairWords n tail with
        | none => rfl
        | some out => cases out; rfl
  unfold TableScan.collect FrameWordScansSpec.readWhole
    FrameWordScansSpec.readCounted FrameWordScansSpec.readCountedWith
  change _ = Option.map _ ((TimeModelSpec.readUnary raw >>= _) >>= _)
  have hraw (store : Word) : store = raw → TimeModelSpec.readUnary store = readUnary raw :=
    fun e => e ▸ rfl
  cases hn : readUnary raw with
  | none => simp [hn, bind]
  | some p =>
    rcases p with ⟨n, input⟩
    simp only [bind, Option.bind_some, hn, h]
    cases hs : readList unpairWords n input with
    | none => rfl
    | some p =>
      obtain ⟨xs, tail⟩ := p
      cases tail <;> rfl

private theorem readWhole_counted (xs : List Word) :
    FrameWordScansSpec.readWhole (writeCounted xs) = some xs := by
  have h := FrameWordScans.codec.1 xs []
  simp only [List.append_nil] at h
  simp [FrameWordScansSpec.readWhole, h]

private theorem mapReports_exact (f : Word × Word → Word) (ctx : Word) (xs : List Word) :
    TableScan.collect (mapReport f) (some (ctx, writeCounted xs)) =
      some (ctx, recordStream (xs.map fun x => f (ctx, x))) := by
  simp [mapReports_agrees, readWhole_counted]

private def scanMask (p : Word × Word) : Option (Word × Word) :=
  TableScan.collect (mapReport (fun q => testScopeMember (q.2,q.1))) (some (p.2, p.1))

private theorem scanMask_time : polyTime separatePair optionalPair scanMask := by
  have ht : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have hw := FrameWordScans.polyTime_comp RetainedPair.swapTime ht
  have htest := FrameWordScans.polyTime_comp RetainedPair.swapTime testScopeMember_time
  exact FrameWordScans.polyTime_comp hw (mapReportsTime _ 1 htest (fun a b => by
    simp [testScopeMember]))

private def flattenReportStream (stream : Word) : Word :=
  DomainHeader.dropCounts
    ([false] ++ QueryDispatch.strip (CountedRecords.flatten (countStream stream)))

private theorem flattenReportStream_time : polyTime id id flattenReportStream :=
  FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp
      (FrameWordScans.polyTime_comp
        (FrameWordScans.polyTime_comp countStream_time CountedRecords.flattenTime)
        QueryDispatch.stripTime)
      (FrameEncoding.TableReplyParts.prependTime [false]))
    DomainHeader.dropCountsTime

private def scopeMask (owners scope : Word) : Word :=
  ((scanMask (owners, scope)).map (flattenReportStream ∘ Prod.snd)).getD []

private theorem scopeMask_time : polyTime separatePair id (fun p : Word × Word => scopeMask p.1 p.2) := by
  have h := RetainedPair.runOptional (FrameWordScans.polyTime_comp RetainedPair.secondTime flattenReportStream_time)
  exact FrameWordScans.polyTime_comp scanMask_time
    (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) h)

private theorem flattenReportStream_exact (records : List Word) :
    flattenReportStream (recordStream records) = records.flatten := by
  unfold flattenReportStream
  rw [countStream_exact, CountedRecords.flatten_writeCounted]
  change DomainHeader.dropCounts (unary 0 ++ unary records.length ++ records.flatten) =
    records.flatten
  simp [DomainHeader.dropCounts, List.append_assoc, readUnary_encode]

private theorem finishMask_exact (bits : Word) :
    flattenReportStream (recordStream (bits.map (fun b => [b]))) = bits := by
  rw [flattenReportStream_exact]
  induction bits with
  | nil => rfl
  | cons b bs ih => simp [ih]

theorem scopeMask_exact (owners : List Word) (scope : List Word) :
    scopeMask (writeCounted owners) (recordStream scope) = owners.map (fun o => decide (o ∈ scope)) := by
  unfold scopeMask scanMask
  rw [mapReports_exact]
  simp only [Option.map_some, Option.getD_some, Function.comp_apply]
  have he : owners.map (fun x => testScopeMember (x, recordStream scope)) =
      (owners.map (fun o => decide (o ∈ scope))).map (fun b => [b]) := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left (fun x _ => testScopeMember_exact x scope)
  rw [he, finishMask_exact]

private theorem scopeMask_bound (owners scope : Word) :
    (scopeMask owners scope).length ≤ owners.length := by
  unfold scopeMask scanMask
  rw [mapReports_agrees]
  cases hs : FrameWordScansSpec.readWhole owners with
  | none => simp
  | some xs =>
    have hw : FrameWordScansSpec.readCounted owners = some (xs, []) := by
      unfold FrameWordScansSpec.readWhole at hs
      cases hp : FrameWordScansSpec.readCounted owners with
      | none => simp [hp, bind] at hs
      | some p =>
        rcases p with ⟨out, tail⟩
        cases tail <;> simp_all [bind]
    rw [FrameWordScans.codec.2.1 _ _ _ hw, List.append_nil]
    simp only [Option.map_some, Option.getD_some, Function.comp_apply]
    let flags := xs.map (fun x => (testScopeMember (x, scope)).headD false)
    have he : (xs.map (fun x => testScopeMember (x, scope))) =
        flags.map (fun b => [b]) := by
      simp only [flags, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro x _
      rfl
    rw [he, finishMask_exact, List.length_map]
    simp only [writeCounted, TimeModelSpec.unary, List.length_append, List.length_replicate,
      List.length_singleton]
    omega



private def addScopeMask (p : Word × Word) : Word :=
  ((unpairWords p.2).map fun (scope, rows) => scopeMask p.1 scope ++ rows).getD []

private theorem addScopeMask_time : polyTime separatePair id addScopeMask := by
  let fields (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hp : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) TopicsUA.CSP.unpairWords_polyTime)
  have ho : polyTime RetainedPair.spliceEncoding
      (fun z : Option (Word × Word × Word) => (z.map fun x => true :: fields x).getD [])
      (fun p => p.2.map fun x => (p.1, x)) :=
    RetainedPair.reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word))
      (fun _ => rfl) (fun p => by rcases p with ⟨a, _ | b⟩ <;> rfl)
      RetainedPair.promoteOptionalTime
  have ho' : polyTime fields id (fun p => scopeMask p.1 p.2.1 ++ p.2.2) := by
    have h₁ : polyTime fields id (Prod.fst : Word × Word × Word → Word) :=
      ScopeMask.pairFirst id separatePair
    have h₂ : polyTime fields separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
      ScopeMask.pairSecond id separatePair
    have hscope := FrameWordScans.polyTime_comp h₂ (ScopeMask.pairFirst id id)
    have hrows := FrameWordScans.polyTime_comp h₂ RetainedPair.secondTime
    have hmask := FrameWordScans.polyTime_comp (RetainedPair.fanout h₁ hscope) scopeMask_time
    exact FrameWordScans.polyTime_comp (RetainedPair.fanout hmask hrows) RetainedPair.concatTime
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hp ho)
    (RetainedPair.runOptional ho')
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨owners, raw⟩
  cases hp : unpairWords raw with
  | none => simp [addScopeMask, hp, Function.comp_def]
  | some out => rcases out with ⟨scope, rows⟩; simp [addScopeMask, hp, Function.comp_def]

private theorem addScopeMask_bound (owners report : Word) :
    (addScopeMask (owners, report)).length ≤ 1 * (owners.length + report.length + 1) := by
  unfold addScopeMask
  cases h : unpairWords report with
  | none => simp
  | some p =>
    rcases p with ⟨scope, rows⟩
    have hp := (TopicsUA.CSP.unpairWords_exact _ _ _).mp h
    have hl := TopicsUA.CSP.pairWords_length scope rows
    rw [← hp, hl]
    have hm := scopeMask_bound owners scope
    simp only [Option.map_some, Option.getD_some, List.length_append, Nat.one_mul]
    omega

private theorem addScopeMask_exact (owners : List Word) (scope : List Word) (rows : Word) :
    addScopeMask (writeCounted owners, pairWords (recordStream scope) rows) =
      owners.map (fun o => decide (o ∈ scope)) ++ rows := by
  simp [addScopeMask, TopicsUA.CSP.unpairWords_pair, scopeMask_exact]

private def scopeRequestRows (p : Word × Word) : Word :=
  ((TableScan.collect (mapReport addScopeMask) (some (p.1, countStream p.2))).map
    (fun result => QueryDispatch.strip (CountedRecords.flatten (countStream result.2)))).getD []

private theorem scopeRequestRows_time : polyTime separatePair id scopeRequestRows := by
  have ht : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have hprep := FrameWordScans.polyTime_comp (RetainedPair.mapRight false countStream_time) ht
  have hscan := mapReportsTime addScopeMask 1 addScopeMask_time addScopeMask_bound
  have hflat := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp RetainedPair.secondTime countStream_time) CountedRecords.flattenTime)
    QueryDispatch.stripTime
  have hfinish : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map (fun result => QueryDispatch.strip
        (CountedRecords.flatten (countStream result.2)))).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hflat)
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprep hscan) hfinish

theorem scopeRequestRows_exact (owners : List Word) (records : List (List Word × Word)) :
    scopeRequestRows (writeCounted owners,
      recordStream (records.map fun (scope, rows) => pairWords (recordStream scope) rows)) =
      FrameEncodingSpec.writeList id
        (records.map fun (scope, rows) => owners.map (fun o => decide (o ∈ scope)) ++ rows) := by
  unfold scopeRequestRows
  rw [countStream_exact, mapReports_exact]
  simp only [Option.map_some, Option.getD_some, countStream_exact, CountedRecords.flatten_writeCounted,
    List.map_map, Function.comp_def, addScopeMask_exact]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, FrameEncodingSpec.writeList, List.flatMap_id]


end ScopeMasks


section Prepare
open TimeModelSpec (Word unary pairWords separatePair optionalPair polyTime)
open FrameEncoding
open FrameWordScans (recordStream)
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

abbrev preparationTriple := Word × Word × Word

def preparationTripleWire (p : preparationTriple) : Word :=
  separatePair (p.1, separatePair p.2)

def optionalPreparationTriple (p : Option preparationTriple) : Word :=
  FrameWordScansSpec.reply (p.map preparationTripleWire)

private def finishPreparation (p : Word × preparationTriple) : Word :=
  let (header, owners, quotient) := p.2
  true :: pairWords quotient (unary 6 ++ header ++ scopeRequestRows (owners, p.1))

private theorem finishPreparation_time :
    polyTime (fun p : Word × preparationTriple => separatePair (p.1, preparationTripleWire p.2))
      id finishPreparation := by
  let enc (p : Word × preparationTriple) := separatePair (p.1, preparationTripleWire p.2)
  have hreports : polyTime enc id (Prod.fst : Word × preparationTriple → Word) :=
    ScopeMask.pairFirst id preparationTripleWire
  have htriple : polyTime enc preparationTripleWire (Prod.snd : Word × preparationTriple → preparationTriple) :=
    ScopeMask.pairSecond id preparationTripleWire
  have hheader := FrameWordScans.polyTime_comp htriple (ScopeMask.pairFirst id separatePair)
  have hpair := FrameWordScans.polyTime_comp htriple (ScopeMask.pairSecond id separatePair)
  have howners := FrameWordScans.polyTime_comp hpair (ScopeMask.pairFirst id id)
  have hquotient := FrameWordScans.polyTime_comp hpair RetainedPair.secondTime
  have hrows := FrameWordScans.polyTime_comp (RetainedPair.fanout howners hreports) scopeRequestRows_time
  have hjoint := FrameWordScans.polyTime_comp (RetainedPair.fanout hheader hrows) RetainedPair.concatTime
  have hrequest := FrameWordScans.polyTime_comp hjoint
    (FrameEncoding.TableReplyParts.prependTime (unary 6))
  have hbody := FrameWordScans.polyTime_comp (RetainedPair.fanout hquotient hrequest)
    TopicsUA.CSP.pairWords_polyTime
  have ht := FrameWordScans.polyTime_comp hbody (FrameEncoding.TableReplyParts.prependTime [true])
  exact RetainedPair.reencode (id : Word × preparationTriple → Word × preparationTriple)
    (fun _ => rfl) (fun p => by rcases p with ⟨r, a, b, c⟩; simp [finishPreparation, Function.comp_def, List.append_assoc]) ht

private def prepareFromCollectors {D : Type}
    (assemble : D → preparationTriple) (domains : Word → Option D)
    (tables : Word → Option (Word × Word)) (input : Word) : Word :=
  let triple := (domains input).map assemble
  let reports := ((tables input).map Prod.snd).getD []
  ((triple.map fun t => finishPreparation (reports, t))).getD []

private theorem prepareFromCollectors_time {D : Type} (encode : D → Word) (assemble : D → preparationTriple)
    (domains : Word → Option D) (tables : Word → Option (Word × Word))
    (ha : polyTime encode preparationTripleWire assemble)
    (hq : polyTime id (fun o : Option D => FrameWordScansSpec.reply (o.map encode)) domains)
    (ht : polyTime id optionalPair tables) :
    polyTime id id (prepareFromCollectors assemble domains tables) := by
  have htables : polyTime id id (fun input => ((tables input).map Prod.snd).getD []) :=
    FrameWordScans.polyTime_comp ht (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime))
  have hdomains : polyTime id optionalPreparationTriple
      (fun input => (domains input).map assemble) := by
    have h : polyTime (fun o : Option D => FrameWordScansSpec.reply (o.map encode))
        optionalPreparationTriple (Option.map assemble) :=
      RetainedPair.reencode (id : Option D → Option D)
        (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
        (RetainedPair.mapOptionalTime ha)
    exact FrameWordScans.polyTime_comp hq h
  let encInput (p : Word × Option preparationTriple) :=
    separatePair (p.1, optionalPreparationTriple p.2)
  have hv : polyTime id encInput
      (fun input => (((tables input).map Prod.snd).getD [], (domains input).map assemble)) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout htables hdomains)
  let encReady (p : Word × preparationTriple) := separatePair (p.1, preparationTripleWire p.2)
  let encResult (p : Option (Word × preparationTriple)) := FrameWordScansSpec.reply (p.map encReady)
  have hj : polyTime encInput encResult
      (fun p => p.2.map fun q => (p.1, q)) := by
    apply RetainedPair.reencode (id : Word × Option preparationTriple → Word × Option preparationTriple)
      (fun p => by rcases p with ⟨a, _ | b⟩ <;> rfl) ?_
      (RetainedPair.promoteEncodedTime preparationTripleWire)
    rintro ⟨a, _ | b⟩ <;> rfl
  have hfinish : polyTime encResult id
      (fun p => (p.map finishPreparation).getD []) := by
    exact RetainedPair.reencode (id : Option (Word × preparationTriple) → Option (Word × preparationTriple))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional finishPreparation_time)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hv hj) hfinish)
  intro input
  unfold prepareFromCollectors
  simp only [id_eq, Function.comp_def]
  cases ((domains input).map assemble) <;> rfl

end Prepare


section SelectedScopeRows

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec (quotientOwners)
open TimeModelSpec (Word unary pairWords)
open FrameWordScans (recordStream)
open FrameWordScansSpec (writeCounted)
open FrameEncodingSpec (writeList)
open WalksSpec (domainAlgebras)

universe a
variable {A : Type a} {m : Nat} {w : (Fin m → A) → A}

private theorem unaryOwnerMembership (owners scope : List Nat) :
    (owners.map unary).map (fun word => decide (word ∈ scope.map unary)) =
      owners.map (fun ordinal => decide (ordinal ∈ scope)) := by
  have hinj : Function.Injective unary := by
    intro i j h
    have hlen := congrArg List.length h
    simpa [unary] using hlen
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  change decide (unary x ∈ List.map unary scope) = decide (x ∈ scope)
  apply Bool.decide_congr
  exact List.mem_map_of_injective hinj

/-- Attach masks computed by unary owner membership to the exact local rows. -/
theorem scopeRows_fromReports (rows : Word × Word → Word)
    (hrows : ∀ (owners : List Word) (records : List (List Word × Word)),
      rows (writeCounted owners,
        recordStream (records.map fun (scope, result) => pairWords (recordStream scope) result)) =
        writeList id (records.map fun (scope, result) => owners.map (fun o => decide (o ∈ scope)) ++ result))
    (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    rows (writeCounted ((MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
      (fun c => unary (quotientOwners (Q := Q) S P c).val)),
      recordStream (S.tables.map fun T =>
        pairWords (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
          (scopeRowPayload S Q P T))) =
      encodeList id (S.tables.map fun T =>
        encodeSelected P.space.toPrimeSpace (scopeCoordinates P T.scope) ++ scopeRowPayload S Q P T) := by
  let owners := (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map (fun c =>
    (quotientOwners (Q := Q) S P c).val)
  let records := S.tables.map fun T =>
    (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary, scopeRowPayload S Q P T)
  have h := hrows (owners.map unary) records
  have hinput : owners.map unary = (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
      (fun c => unary (quotientOwners (Q := Q) S P c).val) := by
    simp [owners, List.map_map, Function.comp_def]
  rw [← hinput]
  have hreports : (records.map fun (scope, result) => pairWords (recordStream scope) result) =
      (S.tables.map fun T =>
        pairWords (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
          (scopeRowPayload S Q P T)) := by
    simp only [records, List.map_map, Function.comp_def]
  rw [← hreports]
  rw [h]
  change writeList id _ = writeList id _
  rw [show records = S.tables.map _ from rfl, List.map_map]
  congr 1
  apply List.map_congr_left
  intro T _
  change ((owners.map unary).map (fun o =>
      decide (o ∈ (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))) ++ scopeRowPayload S Q P T) =
      encodeSelected P.space.toPrimeSpace (scopeCoordinates P T.scope) ++ scopeRowPayload S Q P T
  rw [unaryOwnerMembership, scopeMask_byOwners]

end SelectedScopeRows


section DomainRecords

open FiniteDecisionSpec Affine
open TimeModelSpec (Word unary separatePair optionalPair polyTime)
open FrameEncodingSpec (recordOf writeList)
open FrameWordScansSpec (writeCounted)
open FrameEncoding
open FrameLocalTablesSpec (domainWord)
open private FrameLocalTables.domainWord_inj from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables
open private FrameEncoding.values_sorted FrameEncoding.readValueLists_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Keep exactly the canonical domain words extracted by the charged prefix scan. -/
noncomputable def initialDomainRecords (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Option (List Word) :=
  (DomainHeader.read (quotientDomainTest data number) input).map fun p =>
    p.1.map (writeList unary)

def domainRecordsWire (p : Option (List Word)) : Word :=
  FrameWordScansSpec.reply (p.map writeCounted)

theorem initialDomainRecords_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime id domainRecordsWire (initialDomainRecords data number) := by
  have hcompute := FrameWordScans.polyTime_comp
    (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)) DomainHeader.dropCountsTime
  have hpost : polyTime optionalPair (fun p : Option Word => FrameWordScansSpec.reply p)
      (Option.map (fun p : Word × Word => DomainHeader.dropCounts p.1)) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) ?_ (RetainedPair.mapOptionalTime hcompute)
    intro p
    cases p <;> rfl
  have ht := FrameWordScans.polyTime_comp (initialDomains_time data number) hpost
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro input
  unfold initialDomainRecords initialDomains DomainHeader.paired
  simp only [Function.comp_apply, id_eq]
  cases hparse : DomainHeader.read (quotientDomainTest data number) input with
  | none => rfl
  | some p =>
    obtain ⟨ds, tail⟩ := p
    simp [domainRecordsWire, DomainHeader.dropCounts_encode]

theorem initialDomainRecords_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    initialDomainRecords data number (FrameEncodingSpec.frameWord number S) =
      if ∀ x, (S.domains x).Nonempty ∧
          (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true
      then some (S.vars.map fun x => domainWord number (S.domains x))
      else none := by
  unfold initialDomainRecords
  rw [DomainHeader.read_eq]
  have hread :
      FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted TimeModelSpec.readUnary)
        (FrameEncodingSpec.frameWord number S) =
        some ((recordOf number S).domains, writeList FrameEncodingSpec.writeTable (recordOf number S).tables) :=
    (FrameEncoding.readValueLists_exact _ _ _).mpr rfl
  rw [hread]
  have he (x : S.Variable) :
      writeList unary ((S.values x).map (fun a => (number a.val).val)) =
        domainWord number (S.domains x) := by
    unfold domainWord FrameLocalTablesSpec.domainTokens FrameLocalTablesSpec.tokens
    rw [← FrameEncoding.values_sorted S x, List.map_map]
    rfl
  have htest :
      (recordOf number S).domains.all (fun d => quotientDomainTest data number (writeList unary d)) =
        decide (∀ x, (S.domains x).Nonempty ∧
          (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    simp only [recordOf, List.forall_mem_map, he, quotientDomainTest_written, decide_eq_true_eq,
      Frame.vars, Finset.mem_sort, Finset.mem_univ, true_implies]
  simp only [Option.filter, htest]
  by_cases hok : ∀ x, (S.domains x).Nonempty ∧
      (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true
  · have hb := decide_eq_true hok
    rw [hb, ite_eq_left rfl, ite_eq_left hok]
    simp only [Option.map_some, recordOf, List.map_map, Function.comp_def, he]
  · have hb := decide_eq_false hok
    rw [hb, ite_eq_right hok]
    rfl

/-- The tagged query key distinguishes an absent indexed field from any domain. -/
noncomputable def domainLookup (number : A ≃ Fin (Fintype.card A)) (f : Finset A → Word) :
    List (Word × Word) :=
  (Finset.univ : Finset (Finset A)).toList.map fun U => (true :: domainWord number U, f U)

theorem domainLookup_exact (number : A ≃ Fin (Fintype.card A)) (f : Finset A → Word)
    (U : Finset A) :
    FieldArithmetic.lookupWord (domainLookup number f) (true :: domainWord number U) = f U := by
  let entry := fun V : Finset A => (true :: domainWord number V, f V)
  let table := domainLookup number f
  let key := fun r : Word × Word => r.1 == (true :: domainWord number U)
  have hm : entry U ∈ table := List.mem_map.mpr ⟨U, by simp, rfl⟩
  obtain ⟨found, h⟩ := Option.isSome_iff_exists.mp
    (show (table.find? key).isSome from List.find?_isSome.mpr ⟨entry U, hm, by simp [entry, key]⟩)
  have hw := List.find?_some (p := key) h
  obtain ⟨V, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  have hVU : V = U := FrameLocalTables.domainWord_inj number (List.cons.inj (beq_iff_eq.mp hw)).2
  change (table.find? key).elim [] Prod.snd = _
  subst V
  rw [h]
  rfl

end DomainRecords



section LocalDictionaryTransfer

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open UniversalAlgebra

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- A local quotient record uses the space and value function of its actual
fixed dictionary entry. This form also transports individual prime blocks. -/
theorem lookupQuotient_map_frame {E : Type*} (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q)
    (F : ∀ (U : Finset A) (P : PrimeLinearSpace m), (↥U → P.Point) → E)
    (x : S.Variable) :
    (lookupQuotient data.quotient (S.domains x)).map (fun d => F _ d.space d.value) =
      some (F (S.domains x) (Q x).space (quotientMap (Q x)).toFun) := by
  unfold getQuotients at hQ
  split at hQ
  · rename_i h
    cases hQ
    rw [← Option.some_get (h x)]
    rfl
  · contradiction

end LocalDictionaryTransfer



section LocalValueKeys

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open TimeModelSpec (Word unary)
open UniversalAlgebra

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- One actual carrier value's scalar block, read in canonical domain order. -/
private noncomputable def localOwnValue (data : FixedData w) (p v : Nat) (U : Finset A) : Word :=
  ((lookupQuotient data.quotient U).map (fun entry =>
    (((Finset.univ : Finset ↥U).sort (· ≤ ·))[v]?).elim []
      (fun a => localPrimeWord entry.space.toPrimeSpace (entry.value a) p))).getD []

private theorem localOwnValue_frame (data : FixedData w) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) (p v : Nat) :
    localOwnValue data p v (S.domains x) =
      (S.values x)[v]?.elim []
        (fun a => localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun a) p) := by
  unfold localOwnValue
  have h := lookupQuotient_map_frame data S Q hQ
    (fun U P eval => (((Finset.univ : Finset ↥U).sort (· ≤ ·))[v]?).elim []
      (fun a => localPrimeWord P.toPrimeSpace (eval a) p)) x
  rw [h]
  rfl

omit [Fintype A] in
private theorem domainValueCount (S : Frame.{u,0} w) (x : S.Variable) :
    (S.domains x).card = (S.values x).length := by
  simp [Frame.values]

private theorem domainValueCount_le (S : Frame.{u,0} w) (x : S.Variable) :
    (S.values x).length ≤ Fintype.card A :=
  (domainValueCount S x).symm ▸ (Finset.card_le_univ (S.domains x))

end LocalValueKeys


section ExactPreparation

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open FiniteDecisionSpec FieldArithmeticSpec
open AffineInitialPreparationTimeSpec (quotientOwners quotientWord)
open TimeModelSpec (unary pairWords polyTime)
open FrameEncodingSpec (frameWord)
open FrameWordScans (recordStream)
open FrameWordScansSpec (writeCounted)

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] in
private theorem finishPreparation_exact (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space) :
    let owners := (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
      (fun c => (quotientOwners (Q := Q) S P c).val)
    finishPreparation
      (recordStream (S.tables.map fun T =>
        pairWords (recordStream (((T.scope.sort (· ≤ ·)).map S.vars.idxOf).map unary))
          (scopeRowPayload S Q P T)),
      encodeSpace P.space.toPrimeSpace, writeCounted (owners.map unary), quotientWord S Q P) =
      true :: pairWords (quotientWord S Q P) (AffineInitialPreparationTimeSpec.initialScopeRequest S Q P).encode := by
  dsimp only
  rw [initialScopeRequest_layout]
  have he := scopeRows_fromReports scopeRequestRows scopeRequestRows_exact S Q P
  have he' := congrArg (fun rows => true :: pairWords (quotientWord S Q P)
    (unary 6 ++ encodeSpace P.space.toPrimeSpace ++ rows)) he
  simpa only [finishPreparation, Prod.fst, Prod.snd, List.map_map, Function.comp_def] using he'

private theorem prepareFromCollectors_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A))
    (assemble : List TimeModelSpec.Word → preparationTriple)
    (hassemble : ∀ (S : Frame.{u,0} w)
      (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x)),
      getQuotients data S = some Q →
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      let owners := (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := Q) S P c).val)
      assemble (S.vars.map fun x => FrameLocalTablesSpec.domainWord number (S.domains x)) =
        (encodeSpace P.space.toPrimeSpace, writeCounted (owners.map unary), quotientWord S Q P))
    (S : Frame.{u,0} w) (hS : arityBounded data.arityBound S) :
    prepareFromCollectors assemble (initialDomainRecords data number)
      (collectInitialScopeRecords data number) (frameWord number S) =
      FrameWordScansSpec.reply (AffineInitialPreparationTimeSpec.initialSetup data S) := by
  classical
  rw [prepareFromCollectors, initialDomainRecords_frame]
  by_cases hD : ∀ x, (S.domains x).Nonempty
  · cases hQ : getQuotients data S with
    | none =>
      have hn : ¬ ∀ x, (S.domains x).Nonempty ∧
          (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true := by
        intro h
        have ha := fun x => (h x).2
        rw [getQuotients, dite_eq_left ha] at hQ
        contradiction
      rw [ite_eq_right hn, AffineInitialPreparationTimeSpec.initialSetup, ite_eq_left hD, hQ]
      rfl
    | some Q =>
      have ha : ∀ x, (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true := by
        unfold getQuotients at hQ
        split at hQ
        · assumption
        · contradiction
      rw [ite_eq_left (fun x => ⟨hD x, ha x⟩), collectInitialScopeRecords_frame data number S hS hD Q hQ]
      simp only [Option.map_some, Option.getD_some]
      rw [hassemble S Q hQ, AffineInitialPreparationTimeSpec.initialSetup, ite_eq_left hD, hQ]
      exact finishPreparation_exact S Q _
  · have hn : ¬ ∀ x, (S.domains x).Nonempty ∧
        (LiftingQueriesSpec.lookupQuotient data.quotient (S.domains x)).isSome = true :=
      fun h => hD (fun x => (h x).1)
    rw [ite_eq_right hn, AffineInitialPreparationTimeSpec.initialSetup, ite_eq_right hD]
    rfl

noncomputable abbrev prepareInitial := @AffineInitialPreparationTimeSpec.prepareInitial

end ExactPreparation



section AssemblyGlue

open TimeModelSpec (Word unary separatePair polyTime)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Join the header, grouped owner ordinals and value vectors in the public
quotient grammar, retaining the counted owner stream for the scope masks. -/
private def assembleFromParts (header : List Word → Word) (owners : List Word → List Word)
    (values : List Word → Word) (domains : List Word) : preparationTriple :=
  (header domains, writeCounted (owners domains),
    header domains ++ unary domains.length ++ (owners domains).flatten ++ values domains)

private theorem assembleFromParts_time (header : List Word → Word) (owners : List Word → List Word)
    (values : List Word → Word)
    (hh : polyTime writeCounted id header) (ho : polyTime writeCounted writeCounted owners)
    (hv : polyTime writeCounted id values) :
    polyTime writeCounted preparationTripleWire (assembleFromParts header owners values) := by
  have hn : polyTime writeCounted unary (List.length : List Word → Nat) := by
    apply RetainedPair.reencode writeCounted (fun _ => rfl) ?_ DomainHeader.unaryPrefixTime
    intro xs
    simp [DomainHeader.unaryPrefix, writeCounted, readUnary_encode]
  have hflatten : polyTime writeCounted id (List.flatten : List Word → Word) := by
    have hdrop := polyTime_comp (FrameEncoding.TableReplyParts.prependTime [false])
      DomainHeader.dropCountsTime
    have h := polyTime_comp (polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime) hdrop
    apply RetainedPair.reencode writeCounted (fun _ => rfl) ?_ h
    intro xs
    simp only [id_eq, Function.comp_def, CountedRecords.flatten_writeCounted]
    change xs.flatten = DomainHeader.dropCounts (unary 0 ++ unary xs.length ++ xs.flatten)
    simp [DomainHeader.dropCounts, List.append_assoc, readUnary_encode]
  have hnumber : polyTime writeCounted id (fun xs : List Word => unary xs.length) :=
    RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) (fun _ => rfl) hn
  have hom := polyTime_comp ho hflatten
  have hprefix := polyTime_comp (RetainedPair.fanout hh hnumber) RetainedPair.concatTime
  have hmiddle := polyTime_comp (RetainedPair.fanout hprefix hom) RetainedPair.concatTime
  have hquotient := polyTime_comp (RetainedPair.fanout hmiddle hv) RetainedPair.concatTime
  have hout := RetainedPair.fanout hh (RetainedPair.fanout ho hquotient)
  apply RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) ?_ hout
  intro xs
  simp [assembleFromParts, preparationTripleWire, List.append_assoc]

end AssemblyGlue



section PartsCorrectness

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec (quotientWord quotientOwners PrepareInitialTime)
open TimeModelSpec (unary polyTime)
open FrameWordScansSpec (writeCounted)

set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem assembleFromParts_exact (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (bound : Nat) (hb : m ≤ bound)
    (header values : List TimeModelSpec.Word → TimeModelSpec.Word)
    (owners : List TimeModelSpec.Word → List TimeModelSpec.Word)
    :
    let domains := S.vars.map fun x => FrameLocalTablesSpec.domainWord number (S.domains x)
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    let ordinals := (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
      fun c => (quotientOwners (Q := Q) S P c).val
    header domains = encodeSpace P.space.toPrimeSpace →
    owners domains = ordinals.map unary →
    values domains = S.vars.flatMap (fun x => encodeList (fun a =>
        (List.range bound).flatMap fun p => S.vars.flatMap fun y =>
          if y = x then localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun a) p
          else List.replicate (AffineInitialPreparationTimeSpec.blockDimension (Q y).space.toPrimeSpace p) false)
      (S.values x)) →
    assembleFromParts header owners values domains =
      (encodeSpace P.space.toPrimeSpace, writeCounted (ordinals.map unary), quotientWord S Q P) := by
  intro domains P ordinals hh ho hv
  unfold assembleFromParts
  rw [hh, ho, hv]
  have hflat : (ordinals.map unary).flatten =
      (MembershipQuerySpec.coordinates P.space.toPrimeSpace).flatMap
        (fun c => unary (quotientOwners (Q := Q) S P c).val) := by
    simp only [ordinals, List.map_map]
    rfl
  rw [hflat, quotientWord_layout S Q P]
  have hlen : domains.length = S.vars.length := by simp [domains]
  rw [hlen]
  apply congrArg (fun payload =>
    (encodeSpace P.space.toPrimeSpace, writeCounted (ordinals.map unary),
      encodeSpace P.space.toPrimeSpace ++ unary S.vars.length ++
        (MembershipQuerySpec.coordinates P.space.toPrimeSpace).flatMap
          (fun c => unary (quotientOwners (Q := Q) S P c).val) ++ payload))
  apply List.flatMap_congr
  intro x _
  unfold encodeList
  congr 1
  apply List.flatMap_congr
  intro a _
  exact (encodeVector_grouped_update S Q data.validArity x a bound hb).symm

end PartsCorrectness


section Assembly



set_option backward.isDefEq.respectTransparency false

open TimeModelSpec (Word polyTime unary pairWords separatePair unpairWords optionalPair readList readUnary)
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted)
open Polynomial (C X)
open private FrameEncoding.TableReplyParts.constantTime FrameEncoding.TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem wordIdTime : polyTime (id : Word → Word) id id :=
  polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime

private def ordinalStateWord (p : Nat × Word) : Word :=
  separatePair (unary p.1, p.2)

private def ordinalStep (p : Nat × Word) : Nat × Word :=
  (p.1 + 1, p.2 ++ pairWords (unary p.1) [])

private theorem ordinalStep_time : polyTime ordinalStateWord ordinalStateWord ordinalStep := by
  have hFirst : polyTime ordinalStateWord unary (Prod.fst : Nat × Word → Nat) :=
    ScopeMask.pairFirst unary id
  have hSecond : polyTime ordinalStateWord id (Prod.snd : Nat × Word → Word) :=
    ScopeMask.pairSecond unary id
  have hs : polyTime unary unary (fun i : Nat => i + 1) := by
    apply RetainedPair.reencode unary (fun _ => rfl) ?_ (FrameEncoding.TableReplyParts.prependTime [true])
    intro n
    simp [unary, List.replicate_succ]
  have hw : polyTime ordinalStateWord id (fun p : Nat × Word => p.2 ++ pairWords (unary p.1) []) :=
    polyTime_comp
      (RetainedPair.fanout hSecond (polyTime_comp hFirst
        (RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) RetainedPair.frameReportTime)))
      RetainedPair.concatTime
  exact RetainedPair.reencode (id : Nat × Word → Nat × Word) (eb := separatePair)
    (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout (polyTime_comp hFirst hs) hw)

private theorem ordinal_state_iterate (i k : Nat) (out : Word) :
    (ordinalStep^[i] (k, out)) =
      (k + i, out ++ recordStream ((List.range' k i).map unary)) := by
  induction i generalizing k out with
  | zero => simp [recordStream]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    simp only [ordinalStep, ih, List.range'_succ, List.map_cons, recordStream,
      List.flatMap_cons, List.append_assoc]
    congr 1
    omega

private theorem ordinalState_length (p : Nat × Word) :
    (ordinalStateWord p).length = 2 * (p.1 + 1) + p.2.length + 1 := by
  rw [ordinalStateWord, TopicsUA.CSP.separatePair_length]
  simp [unary]
  omega

private theorem ordinalState_size (n : Nat) (p : Nat × Word) i (hi : i ≤ n) :
    (ordinalStateWord (ordinalStep^[i] p)).length ≤
      ((C 10 * (X + 1)^2 : Polynomial Nat).eval (CountedWordLoop.encodeWith ordinalStateWord (n, p)).length) := by
  obtain ⟨k, out⟩ := p
  let s := (CountedWordLoop.encodeWith ordinalStateWord (n, (k, out))).length
  have hNat : n + k ≤ s := by
    simp only [s, CountedWordLoop.encodeWith, List.length_append, ordinalState_length,
      unary, List.length_replicate, List.length_singleton]
    omega
  have ho : out.length ≤ s := by
    simp only [s, CountedWordLoop.encodeWith, List.length_append, ordinalState_length]
    omega
  have hs : (recordStream ((List.range' k i).map unary)).length ≤ i * (2 * s + 3) := by
    unfold recordStream
    rw [List.flatMap_map, List.length_flatMap]
    have h := List.sum_le_length_nsmul (((List.range' k i).map
      (fun a => (pairWords (unary a) []).length))) (2 * s + 3) (by
      rintro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp ha
      change (unary (unary (k + 1 * j)).length ++ unary (k + 1 * j) ++ []).length ≤ _
      simp [unary]
      omega)
    simpa [nsmul_eq_mul] using h
  rw [ordinal_state_iterate, ordinalState_length, List.length_append]
  change 2 * (k + i + 1) + (out.length + (recordStream ((List.range' k i).map unary)).length) + 1 ≤ _
  change _ ≤ (C 10 * (X + 1)^2 : Polynomial Nat).eval s
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hi' : i ≤ s := by omega
  have htotal := hs.trans (Nat.mul_le_mul_right (2 * s + 3) hi')
  have hFactor : s * (2 * s + 3) = 2 * (s * s) + 3 * s := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm s 2, Nat.mul_assoc, Nat.mul_comm s 3]
  have hSquare : (s + 1)^2 = s * s + 2 * s + 1 := by
    simp only [pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  rw [hFactor] at htotal
  rw [hSquare]
  omega

/-- Enumerate the unary ordinals below a unary length, with each ordinal
stored as a length-delimited record. -/
def ordinalStream (n : Nat) : Word := recordStream ((List.range n).map unary)

theorem ordinalStream_time : polyTime unary id ordinalStream := by
  let initial : Nat × Word := (0, [])
  have hInit : polyTime unary (CountedWordLoop.encodeWith ordinalStateWord) (fun n => (n, initial)) := by
    have hc := FrameEncoding.TableReplyParts.constantTime (ordinalStateWord initial)
    have h := polyTime_comp (RetainedPair.fanout wordIdTime hc) RetainedPair.concatTime
    exact RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) h
  have hl := CountedWordLoop.iterateEncodedTime ordinalStep_time _ ordinalState_size
  have hp : polyTime ordinalStateWord id (Prod.snd : Nat × Word → Word) :=
    ScopeMask.pairSecond unary id
  apply RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_
    (polyTime_comp (polyTime_comp hInit hl) hp)
  intro n
  change ordinalStream n = (ordinalStep^[n] (0, [])).2
  rw [ordinal_state_iterate]
  simp [ordinalStream, List.range_eq_range']

theorem countedOrdinals_time : polyTime unary id (fun n => writeCounted ((List.range n).map unary)) := by
  have hu : polyTime unary unary (id : Nat → Nat) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) wordIdTime
  apply RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_
    (polyTime_comp (RetainedPair.fanout hu ordinalStream_time) RetainedPair.concatTime)
  intro n
  simp [writeCounted, ordinalStream, recordStream]

/-- Index and transform each record with access to the same read-only word. -/
def mapReports (f : Word × Word → Word) (p : Word × Word) : Word :=
  ((TableScan.collect (mapReport f) (some p)).map Prod.snd).getD []

theorem mapReports_time {f : Word × Word → Word} (hf : polyTime separatePair id f)
    (c : Nat) (hbound : ∀ p, (f p).length ≤ c * (p.1.length + p.2.length + 1)) :
    polyTime separatePair id (mapReports f) := by
  have hstart : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have hcollect := mapReportsTime f c hf (fun a b => hbound (a,b))
  have hfinish : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.secondTime)
  exact polyTime_comp (polyTime_comp hstart hcollect) hfinish

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem mapReports_written (f : Word × Word → Word) (store : Word) (args : List Word) :
    mapReports f (store, writeCounted args) = recordStream (args.map fun arg => f (store, arg)) := by
  simp [mapReports, mapReports_exact]

/-- Count a framed stream while preserving all records. -/
theorem countReports_time : polyTime recordStream writeCounted (id : List Word → List Word) :=
  RetainedPair.reencode (eb := (id : Word → Word)) (f := countStream)
    recordStream (fun _ => rfl) (fun xs => (countStream_exact xs).symm)
    countStream_time

/-- Remove record framing while keeping the payloads in their original order. -/
theorem flattenReports_time : polyTime recordStream id (List.flatten : List Word → Word) :=
  RetainedPair.reencode (eb := (id : Word → Word)) (f := flattenReportStream)
    recordStream (fun _ => rfl) (fun xs => (flattenReportStream_exact xs).symm)
    flattenReportStream_time

theorem reportCount_time : polyTime writeCounted unary (List.length : List Word → Nat) := by
  apply RetainedPair.reencode writeCounted (fun _ => rfl) ?_ DomainHeader.unaryPrefixTime
  intro xs
  simp [DomainHeader.unaryPrefix, writeCounted, readUnary_encode]

/-- Scan each valid ordinal of a read-only counted record list. -/
def scanOrdinals (f : Word × Word → Word) (xs : List Word) : List Word :=
  (List.range xs.length).map fun i => f (writeCounted xs, unary i)

theorem scanOrdinals_time {f : Word × Word → Word} (hf : polyTime separatePair id f)
    (c : Nat) (hbound : ∀ p, (f p).length ≤ c * (p.1.length + p.2.length + 1)) :
    polyTime writeCounted recordStream (scanOrdinals f) := by
  have hinput : polyTime writeCounted id writeCounted :=
    RetainedPair.reencode writeCounted (fun _ => rfl) (fun _ => rfl) wordIdTime
  have hord := polyTime_comp reportCount_time countedOrdinals_time
  apply RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) ?_
    (polyTime_comp (RetainedPair.fanout hinput hord) (mapReports_time hf c hbound))
  intro xs
  simp [scanOrdinals, mapReports_written, List.map_map, Function.comp_def]

/-- Decode the list on which the charged scan operates. Invalid counted
record words have no records. -/
def reportList (f : Word × Word → Word) (p : Word × Word) : List Word :=
  ((FrameWordScansSpec.readWhole p.2).map (fun xs => xs.map fun w => f (p.1, w))).getD []

theorem reportList_time {f : Word × Word → Word} (hf : polyTime separatePair id f)
    (c : Nat) (hbound : ∀ p, (f p).length ≤ c * (p.1.length + p.2.length + 1)) :
    polyTime separatePair recordStream (reportList f) := by
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (mapReports_time hf c hbound)
  rintro ⟨store, raw⟩
  simp only [reportList, mapReports, id_eq, mapReports_agrees]
  cases FrameWordScansSpec.readWhole raw <;> rfl

/-- Concatenate the results of finitely many fixed word routines. -/
theorem concatenateStatic_time {α : Type} (enc : α → Word) (fs : List (α → Word))
    (h : ∀ f ∈ fs, polyTime enc id f) :
    polyTime enc id (fun a => (fs.map fun f => f a).flatten) := by
  induction fs with
  | nil =>
    exact RetainedPair.reencode enc (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.constantTime [])
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht := ih (fun g hg => h g (by simp [hg]))
    exact polyTime_comp (RetainedPair.fanout hf ht) RetainedPair.concatTime

/-- Fixed report producers evaluated on the same input. Each output is
framed separately in the resulting stream. -/
theorem staticReports_time {α : Type} (enc : α → Word) (fs : List (α → Word))
    (h : ∀ f ∈ fs, polyTime enc id f) :
    polyTime enc recordStream (fun a => fs.map fun f => f a) := by
  let gs := fs.map fun f => (fun a => pairWords (f a) [])
  have hg : ∀ g ∈ gs, polyTime enc id g := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact polyTime_comp (h f hf) RetainedPair.frameReportTime
  apply RetainedPair.reencode (id : α → α) (fun _ => rfl) ?_
    (concatenateStatic_time enc gs hg)
  intro a
  simp [gs, recordStream, List.flatMap, List.map_map, Function.comp_def]


end Assembly

section LocalFields



set_option backward.isDefEq.respectTransparency false

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec FieldArithmeticSpec
open TimeModelSpec (Word polyTime unary separatePair)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open FrameWordScans (polyTime_comp)
open FrameLocalTablesSpec (domainWord)

def indexedLookup (tbl : List (Word × Word)) (p : Word × Word) : Word :=
  FieldArithmetic.lookupWord tbl (IndexedDomains.lookup (p.2, p.1))

theorem indexedLookup_time (tbl : List (Word × Word)) :
    polyTime separatePair id (indexedLookup tbl) := by
  have h := polyTime_comp RetainedPair.swapTime IndexedDomains.lookupTime
  exact polyTime_comp h (FieldArithmetic.lookupWord_polyTime tbl)

theorem indexedLookup_bound (tbl : List (Word × Word)) (p : Word × Word) :
    (indexedLookup tbl p).length ≤ (tbl.map (·.2.length)).sum := by
  unfold indexedLookup FieldArithmetic.lookupWord
  cases hf : tbl.find? (fun r => r.1 == IndexedDomains.lookup (p.2, p.1)) with
  | some v =>
    have hm := List.mem_of_find?_eq_some hf
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hm)
  | none => exact Nat.zero_le _

theorem indexedLookup_linear (tbl : List (Word × Word)) (p : Word × Word) :
    (indexedLookup tbl p).length ≤ (tbl.map (·.2.length)).sum * (p.1.length + p.2.length + 1) :=
  (indexedLookup_bound tbl p).trans (Nat.le_mul_of_pos_right _ (by omega))

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

noncomputable def localDim (data : FixedData w) (p : Nat) (U : Finset A) : Nat :=
  ((lookupQuotient data.quotient U).map (fun entry => blockDimension entry.space.toPrimeSpace p)).getD 0

noncomputable def localTally (data : FixedData w) (p : Nat) (U : Finset A) : Word :=
  List.replicate (localDim data p U) true


end LocalFields

section GroupedHeaderWord

set_option backward.isDefEq.respectTransparency false

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec
open TimeModelSpec (Word unary polyTime separatePair)
open FrameEncoding
open FrameWordScans (recordStream)
open FrameWordScansSpec (writeCounted)
open private FrameEncoding.TableReplyParts.prependTime FrameEncoding.TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Collect the unary dimension ticks and omit an empty prime block. -/
def headerPiece (tally : Word × Word → Word) (p : Nat) (xs : List Word) : Word :=
  let ticks := (scanOrdinals tally xs).flatten
  RetainedPair.selectPayload (unary p ++ ticks ++ [false], ticks)

private theorem headerPiece_time (f : Word × Word → Word) (p : Nat)
    (hf : polyTime separatePair id f) (c : Nat)
    (hbound : ∀ q, (f q).length ≤ c * (q.1.length + q.2.length + 1)) :
    polyTime writeCounted id (headerPiece f p) := by
  have hscan := FrameWordScans.polyTime_comp (scanOrdinals_time hf c hbound) flattenReports_time
  have hid : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hlast : polyTime id id (fun bits : Word => bits ++ [false]) := by
    exact FrameWordScans.polyTime_comp
      (RetainedPair.fanout hid (FrameEncoding.TableReplyParts.constantTime [false]))
      RetainedPair.concatTime
  have hfirst := FrameWordScans.polyTime_comp (FrameEncoding.TableReplyParts.prependTime (unary p)) hlast
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hfirst hid) RetainedPair.selectPayloadTime
  exact FrameWordScans.polyTime_comp hscan h

private def keptHeaderPieces (pieces : List Word) : Word :=
  encodeList id (pieces.filter fun w => !w.isEmpty)

private theorem keptHeaderPieces_time : polyTime recordStream id keptHeaderPieces := by
  have h := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime)
    (FrameWordScans.polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime)
  apply RetainedPair.reencode recordStream (fun _ => rfl) ?_ h
  intro pieces
  simp [Function.comp_def, CountedRecords.dropEmpty_recordStream, QueryDispatch.strip,
    RetainedPair.nextArgument, CountedRecords.flatten_writeCounted, keptHeaderPieces, encodeList,
    List.flatMap_id]

/-- Assemble the increasing nonzero-width prime entries in the public header. -/
def groupedHeaderWord (tally : Nat → Word × Word → Word) (bound : Nat)
    (xs : List Word) : Word :=
  keptHeaderPieces ((List.range bound).map fun p => headerPiece (tally p) p xs)

theorem groupedHeaderWord_time (tally : Nat → Word × Word → Word) (bound : Nat)
    (ht : ∀ p, polyTime separatePair id (tally p))
    (budget : Nat → Nat)
    (hbound : ∀ p q, (tally p q).length ≤ budget p * (q.1.length + q.2.length + 1)) :
    polyTime writeCounted id (groupedHeaderWord tally bound) := by
  let plans := (List.range bound).map fun p => headerPiece (tally p) p
  have hplans : ∀ f ∈ plans, polyTime writeCounted id f := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact headerPiece_time (tally p) p (ht p) (budget p) (hbound p)
  have h := FrameWordScans.polyTime_comp (staticReports_time writeCounted plans hplans)
    keptHeaderPieces_time
  apply RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) ?_ h
  intro xs
  simp [groupedHeaderWord, List.map_map, plans, Function.comp_def]

/-- A checked ordinal scan gives the corresponding value map on a written list. -/
theorem scanOrdinals_map {α : Type*} (xs : List α) (key value : α → Word)
    (f : Word × Word → Word)
    (h : ∀ (i : Nat) (hi : i < xs.length),
      f (writeCounted (xs.map key), unary i) = value (xs[i]'hi)) :
    scanOrdinals f (xs.map key) = xs.map value := by
  apply List.ext_getElem
  · simp [scanOrdinals]
  · intro i _ hi
    have hi' : i < xs.length := by simpa using hi
    simp [scanOrdinals, h i hi']

private theorem flatten_ticks {α : Type*} (xs : List α) (f : α → Nat) :
    (xs.map (fun x => List.replicate (f x) true)).flatten =
      List.replicate (xs.map f).sum true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, ih, List.sum_cons, List.replicate_append_replicate]

/-- Stable enumeration of the prime intervals builds the typed header exactly. -/
theorem groupedHeaderWord_exact {V : Type*} [Fintype V] [LinearOrder V] {m : Nat}
    (G : V → PrimeLinearSpace m) (bound : Nat)
    (tally : Nat → Word × Word → Word) (key : V → Word)
    (ht : ∀ (p i : Nat) (hi : i < ((Finset.univ : Finset V).sort (· ≤ ·)).length),
      tally p (writeCounted (((Finset.univ : Finset V).sort (· ≤ ·)).map key), unary i) =
        List.replicate (AffineInitialPreparationTimeSpec.blockDimension
          (G (((Finset.univ : Finset V).sort (· ≤ ·))[i]'hi)).toPrimeSpace p) true) :
    groupedHeaderWord tally bound (((Finset.univ : Finset V).sort (· ≤ ·)).map key) =
      encodeList (fun pn : Nat × Nat => unary pn.1 ++ unary pn.2) (numericGroupedHeader G bound) := by
  let vars := (Finset.univ : Finset V).sort (· ≤ ·)
  have hp (p : Nat) :
      headerPiece (tally p) p (vars.map key) =
        if groupedPrimeWidth G p = 0 then [] else unary p ++ unary (groupedPrimeWidth G p) := by
    unfold headerPiece
    dsimp only
    rw [scanOrdinals_map vars key (fun x => List.replicate (AffineInitialPreparationTimeSpec.blockDimension
      (G x).toPrimeSpace p) true) _ (ht p), flatten_ticks]
    change RetainedPair.selectPayload
      (unary p ++ List.replicate (groupedPrimeWidth G p) true ++ [false],
        List.replicate (groupedPrimeWidth G p) true) = _
    cases h : groupedPrimeWidth G p <;> simp [RetainedPair.selectPayload, unary, List.replicate_succ, List.append_assoc]
  have hmap (ps : List Nat) :
      (((ps.map fun p => headerPiece (tally p) p (vars.map key)).filter fun bits => !bits.isEmpty)) =
        (ps.filter fun p => groupedPrimeWidth G p != 0).map
          (fun p => unary p ++ unary (groupedPrimeWidth G p)) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons]
      rw [hp p]
      have hne : (unary p ++ unary (groupedPrimeWidth G p)).isEmpty = false := by simp [unary]
      by_cases hz : groupedPrimeWidth G p = 0 <;> simp [hz, ih, hne]
  unfold groupedHeaderWord keptHeaderPieces
  rw [hmap]
  simp [numericGroupedHeader, encodeList, List.flatMap_map]

section FixedHeader

open FiniteDecisionSpec AffineInitialPreparationTimeSpec
open WalksSpec (domainAlgebras)
open FrameLocalTablesSpec (domainWord)

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Produce the ambient prime header from the fixed domain dictionary. -/
noncomputable def assembleHeader (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : List Word → Word :=
  groupedHeaderWord (fun p => indexedLookup (domainLookup number (localTally data p))) m

theorem assembleHeader_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime writeCounted id (assembleHeader data number) := by
  unfold assembleHeader
  apply groupedHeaderWord_time _ _ (fun p => indexedLookup_time _)
    (fun p => ((domainLookup number (localTally data p)).map (·.2.length)).sum)
  intro p q
  exact indexedLookup_linear _ q

private theorem localTally_quotient (data : FixedData w) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) (p : Nat) :
    localTally data p (S.domains x) = List.replicate (blockDimension (Q x).space.toPrimeSpace p) true := by
  unfold getQuotients at hQ
  split at hQ
  · rename_i h
    obtain rfl := Option.some.inj hQ
    let dim (o : Option (QuotientData m (S.D x))) :=
      (o.map (fun q => blockDimension q.space.toPrimeSpace p)).getD 0
    have he := congrArg dim (Option.some_get (h x))
    exact congrArg (fun n : Nat => List.replicate n true) he.symm
  · contradiction

theorem assembleHeader_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) :
    assembleHeader data number (S.vars.map fun x => domainWord number (S.domains x)) =
      encodeSpace (groupQuotients (fun x => (Q x).space) data.validArity).space.toPrimeSpace := by
  rw [encodeSpace_grouped _ data.validArity m le_rfl]
  unfold assembleHeader
  apply groupedHeaderWord_exact (fun x => (Q x).space) m
    (fun p => indexedLookup (domainLookup number (localTally data p)))
    (fun x => domainWord number (S.domains x))
  intro p i hi
  change i < S.vars.length at hi
  change indexedLookup (domainLookup number (localTally data p))
    (writeCounted (S.vars.map fun x => domainWord number (S.domains x)), unary i) =
    List.replicate (blockDimension (Q (S.vars[i]'hi)).space.toPrimeSpace p) true
  have hget : (S.vars.map fun x => domainWord number (S.domains x))[i]? =
      some (domainWord number (S.domains (S.vars[i]'hi))) := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  unfold indexedLookup
  rw [IndexedDomains.lookup_exact, hget]
  simp only [FrameWordScansSpec.reply]
  rw [domainLookup_exact, localTally_quotient data S Q hQ]

end FixedHeader

end GroupedHeaderWord

section RawOrdinalSchedule

open TimeModelSpec (Word readUnary unary polyTime optionalPair separatePair)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- A unary source count determines the schedule of ordinal visits. -/
def rawCountedOrdinals (store : Word) : Word :=
  ((readUnary store).map (fun (n, _) => writeCounted ((List.range n).map unary))).getD []

theorem rawCountedOrdinals_time
    (hcounted : polyTime unary id (fun n => writeCounted ((List.range n).map unary))) :
    polyTime id id rawCountedOrdinals := by
  let fields (p : Nat × Word) := separatePair (unary p.1, p.2)
  let optFields (p : Option (Nat × Word)) := (p.map fun x => true :: fields x).getD []
  have hparse : polyTime id optFields readUnary := by
    apply RetainedPair.reencode id (eb := optionalPair) (fun _ => rfl) ?_ readScopeIdentifier_time
    intro store
    cases h : readUnary store with
    | none => simp [readScopeIdentifier, h, optFields, TimeModelSpec.optionalPair]
    | some p =>
      rcases p with ⟨n, tail⟩
      simp [readScopeIdentifier, h, optFields, fields, TimeModelSpec.optionalPair]
  have hOne : polyTime fields id (fun p : Nat × Word =>
      writeCounted ((List.range p.1).map unary)) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst unary (id : Word → Word)) hcounted
  have h := FrameWordScans.polyTime_comp hparse (RetainedPair.runOptional hOne)
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h

theorem rawCountedOrdinals_exact (xs : List Word) :
    rawCountedOrdinals (writeCounted xs) = writeCounted ((List.range xs.length).map unary) := by
  have h : readUnary (writeCounted xs) = some (xs.length,
      xs.flatMap (fun w => TimeModelSpec.pairWords w [])) := readUnary_exact.mpr rfl
  simp [rawCountedOrdinals, h]

end RawOrdinalSchedule

section ValueAssembly



set_option backward.isDefEq.respectTransparency false

open TimeModelSpec (Word polyTime unary readUnary separatePair pairWords unpairWords optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def cellWire (q : Word × Word × Word) : Word :=
  separatePair (q.1, separatePair q.2)

/-- The outer caller passes the visited ordinal and a framed pair of
the target ordinal and the domain store. -/
private def withValueFields (f : Word × Word × Word → Word) (p : Word × Word) : Word :=
  ((unpairWords p.1).map fun q => f (p.2, q)).getD []

private theorem withValueFields_time {f : Word × Word × Word → Word}
    (hf : polyTime cellWire id f) : polyTime separatePair id (withValueFields f) := by
  have hsplit : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl)
        TopicsUA.CSP.unpairWords_polyTime)
  have hp : polyTime RetainedPair.spliceEncoding
      (FrameEncodingSpec.frameReply ∘ Option.map cellWire)
      (fun p : Word × Option (Word × Word) => p.2.map fun q => (p.1, q)) := by
    refine RetainedPair.reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word))
      (fun _ => rfl) ?_ RetainedPair.promoteOptionalTime
    rintro ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have hr : polyTime (FrameEncodingSpec.frameReply ∘ Option.map cellWire) id
      (fun o : Option (Word × Word × Word) => (o.map f).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word × Word) → Option (Word × Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hf)
  have h := polyTime_comp
    (polyTime_comp (polyTime_comp RetainedPair.swapTime hsplit) hp) hr
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  simp [withValueFields, Function.comp_def, Option.map_map]

private def equalityCode (p : Word × Word) : Word :=
  true :: FrameWordScansSpec.orderCode (compare p.1 p.2)

private theorem equalityCode_time : polyTime separatePair id equalityCode := by
  have h := polyTime_comp TopicsUA.CSP.pairWords_polyTime
    (RetainedPair.forget FrameWordScans.compareWordsTime)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  simp [equalityCode, FrameWordScansSpec.compareWords, FrameWordScansSpec.reply]

private def equalTag (eqBranch : Bool) : List (Word × Word) :=
  if eqBranch then [([true, false, true], [true])]
  else [([true, false, false], [true]), ([true, true, false], [true])]

private theorem equalTag_exact (eqBranch : Bool) (p : Word × Word) :
    FieldArithmetic.lookupWord (equalTag eqBranch) (equalityCode p) =
      if (compare p.1 p.2 == .eq) = eqBranch then [true] else [] := by
  cases h : compare p.1 p.2 <;> cases eqBranch <;>
    simp [equalityCode, h, equalTag, FrameWordScansSpec.orderCode, FieldArithmetic.lookupWord]

private theorem pickCell_time {α : Type} (enc : α → Word)
    (key : α → Word × Word) (hkey : polyTime enc separatePair key)
    (yes no : α → Word) (hy : polyTime enc id yes) (hn : polyTime enc id no) :
    polyTime enc id (fun a => if compare (key a).1 (key a).2 = .eq then yes a else no a) := by
  let tag (b : Bool) (a : α) := FieldArithmetic.lookupWord (equalTag b) (equalityCode (key a))
  have ht (b : Bool) : polyTime enc id (tag b) :=
    polyTime_comp (polyTime_comp hkey equalityCode_time) (FieldArithmetic.lookupWord_polyTime _)
  let pick (b : Bool) (f : α → Word) (a : α) := RetainedPair.selectPayload (f a, tag b a)
  have hp (b : Bool) (f : α → Word) (hf : polyTime enc id f) : polyTime enc id (pick b f) :=
    polyTime_comp (RetainedPair.fanout hf (ht b)) RetainedPair.selectPayloadTime
  have h := polyTime_comp (RetainedPair.fanout (hp true yes hy) (hp false no hn))
    RetainedPair.concatTime
  apply RetainedPair.reencode (id : α → α) (fun _ => rfl) ?_ h
  intro a
  simp only [Function.comp_apply, id_eq, pick, tag, equalTag_exact]
  cases compare (key a).1 (key a).2 <;> simp [RetainedPair.selectPayload]

private def scalarCell (zero own : List (Word × Word)) (p : Word × Word) : Word :=
  withValueFields (fun q =>
    if compare q.1 q.2.1 = .eq then indexedLookup own (q.2.2, q.1)
    else indexedLookup zero (q.2.2, q.1)) p

private theorem scalarCell_time (zero own : List (Word × Word)) :
    polyTime separatePair id (scalarCell zero own) := by
  unfold scalarCell
  apply withValueFields_time
  have hvisit : polyTime cellWire id (Prod.fst : Word × Word × Word → Word) :=
    ScopeMask.pairFirst id separatePair
  have hpair : polyTime cellWire separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have howner : polyTime cellWire id (fun q : Word × Word × Word => q.2.1) :=
    polyTime_comp hpair (ScopeMask.pairFirst id id)
  have hstore : polyTime cellWire id (fun q : Word × Word × Word => q.2.2) :=
    polyTime_comp hpair RetainedPair.secondTime
  have hk : polyTime cellWire separatePair (fun q : Word × Word × Word => (q.1, q.2.1)) :=
    RetainedPair.fanout (f := Prod.fst) (g := fun q : Word × Word × Word => q.2.1)
      (eb := id) (ec := id) hvisit howner
  have hfields : polyTime cellWire separatePair (fun q : Word × Word × Word => (q.2.2, q.1)) :=
    RetainedPair.fanout (f := fun q : Word × Word × Word => q.2.2) (g := Prod.fst)
      (eb := id) (ec := id) hstore hvisit
  have ht (tbl : List (Word × Word)) :
      polyTime cellWire id (fun q => indexedLookup tbl (q.2.2, q.1)) := by
    have h := polyTime_comp hfields (indexedLookup_time tbl)
    exact h
  exact pickCell_time cellWire _ hk _ _ (ht own) (ht zero)

private def cellBound (zero own : List (Word × Word)) : Nat :=
  (zero.map (·.2.length)).sum + (own.map (·.2.length)).sum

private theorem scalarCell_bound (zero own : List (Word × Word)) (p : Word × Word) :
    (scalarCell zero own p).length ≤ cellBound zero own := by
  unfold scalarCell withValueFields
  cases h : unpairWords p.1 with
  | none => exact Nat.zero_le _
  | some q =>
    have hzero := indexedLookup_bound zero (q.2, p.2)
    have hown := indexedLookup_bound own (q.2, p.2)
    simp only [Option.map_some, Option.getD_some, cellBound]
    split <;> omega

private def expandedBlock (zero own : List (Word × Word)) (p : Word × Word) : Word :=
  (reportList (scalarCell zero own) (pairWords p.2 p.1, rawCountedOrdinals p.1)).flatten

private theorem expandedBlock_time (zero own : List (Word × Word)) :
    polyTime separatePair id (expandedBlock zero own) := by
  have hstore : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hpair := polyTime_comp RetainedPair.swapTime TopicsUA.CSP.pairWords_polyTime
  have hargs : polyTime separatePair separatePair
      (fun p : Word × Word => (pairWords p.2 p.1, rawCountedOrdinals p.1)) :=
    RetainedPair.fanout (eb := id) (ec := id)
      (f := fun p : Word × Word => pairWords p.2 p.1)
      (g := rawCountedOrdinals ∘ Prod.fst) hpair
      (polyTime_comp hstore (rawCountedOrdinals_time countedOrdinals_time))
  have hlist := reportList_time (scalarCell_time zero own) (cellBound zero own)
    (fun p => (scalarCell_bound zero own p).trans (Nat.le_mul_of_pos_right _ (by omega)))
  exact polyTime_comp (polyTime_comp hargs hlist) flattenReports_time

private theorem readWhole_writeCounted (xs : List Word) :
    FrameWordScansSpec.readWhole (writeCounted xs) = some xs := by
  have h := FrameWordScans.codec.1 xs []
  rw [List.append_nil] at h
  simp [FrameWordScansSpec.readWhole, h]

private theorem reportList_written (f : Word × Word → Word) (store : Word) (xs : List Word) :
    reportList f (store, writeCounted xs) = xs.map (fun x => f (store, x)) := by
  simp [reportList, readWhole_writeCounted]

private theorem expandedBlock_length (zero own : List (Word × Word)) (p : Word × Word) :
    (expandedBlock zero own p).length ≤ cellBound zero own * p.1.length := by
  unfold expandedBlock rawCountedOrdinals
  cases h : readUnary p.1 with
  | none => simp [reportList, FrameWordScansSpec.readWhole, FrameWordScansSpec.readCounted,
      FrameWordScansSpec.readCountedWith, readUnary]
  | some q =>
    obtain ⟨n, tail⟩ := q
    simp only [Option.map_some, Option.getD_some, reportList_written, List.length_flatten,
      List.map_map]
    have hlen : n ≤ p.1.length := by
      rw [readUnary_exact.mp h]
      simp [unary]
    have hs := List.sum_le_length_nsmul (((List.range n).map unary).map
      (fun w => (scalarCell zero own (pairWords p.2 p.1, w)).length)) (cellBound zero own) (by
      intro d hd
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
      exact scalarCell_bound zero own _)
    have hn : n * cellBound zero own ≤ cellBound zero own * p.1.length := by
      rw [Nat.mul_comm n]
      exact Nat.mul_le_mul_left _ hlen
    apply Nat.le_trans _ hn
    simpa [nsmul_eq_mul, List.map_map, Function.comp_def] using hs

/-- Local dictionaries specify the count of values, which local value
indices occur, and the scalar payload in the present or other owner. -/
structure InitialValueTables where
  count : List (Word × Word)
  valid : Nat → List (Word × Word)
  zero : Nat → List (Word × Word)
  own : Nat → Nat → List (Word × Word)

private def expandedValue (T : InitialValueTables) (bound v : Nat) (p : Word × Word) : Word :=
  ((List.range bound).map (fun prime => expandedBlock (T.zero prime) (T.own prime v) p)).flatten

private theorem expandedValue_time (T : InitialValueTables) (bound v : Nat) :
    polyTime separatePair id (expandedValue T bound v) := by
  let fs := (List.range bound).map (fun p => expandedBlock (T.zero p) (T.own p v))
  have h : ∀ f ∈ fs, polyTime separatePair id f := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact expandedBlock_time _ _
  unfold expandedValue
  simpa [fs, List.map_map, Function.comp_def] using concatenateStatic_time separatePair fs h

private theorem expandedValue_length (T : InitialValueTables) (bound v : Nat) (p : Word × Word) :
    (expandedValue T bound v p).length ≤
      ((List.range bound).map fun prime => cellBound (T.zero prime) (T.own prime v)).sum * p.1.length := by
  unfold expandedValue
  generalize List.range bound = primes
  induction primes with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (expandedBlock_length _ _ _) ih

private def checkedValue (T : InitialValueTables) (bound v : Nat) (p : Word × Word) : Word :=
  RetainedPair.selectPayload (expandedValue T bound v p, indexedLookup (T.valid v) p)

private theorem checkedValue_time (T : InitialValueTables) (bound v : Nat) :
    polyTime separatePair id (checkedValue T bound v) :=
  polyTime_comp
    (RetainedPair.fanout (eb := id) (ec := id) (f := expandedValue T bound v)
      (g := indexedLookup (T.valid v)) (expandedValue_time T bound v)
      (indexedLookup_time (T.valid v))) RetainedPair.selectPayloadTime

private def checkedValueBound (T : InitialValueTables) (bound v : Nat) : Nat :=
  ((List.range bound).map fun prime => cellBound (T.zero prime) (T.own prime v)).sum +
    (((T.valid v).map (·.2.length)).sum)

private theorem checkedValue_length (T : InitialValueTables) (bound v : Nat) (p : Word × Word) :
    (checkedValue T bound v p).length ≤ checkedValueBound T bound v * (p.1.length + p.2.length + 1) := by
  unfold checkedValue RetainedPair.selectPayload
  split
  · exact (expandedValue_length T bound v p).trans (Nat.mul_le_mul (Nat.le_add_right _ _) (by omega))
  · exact (indexedLookup_bound _ _).trans (Nat.le_trans (Nat.le_add_left _ _)
      (Nat.le_mul_of_pos_right _ (by omega)))

private def valueRecord (T : InitialValueTables) (bound values : Nat) (p : Word × Word) : Word :=
  indexedLookup T.count p ++ ((List.range values).map (fun v => checkedValue T bound v p)).flatten

private theorem valueRecord_time (T : InitialValueTables) (bound values : Nat) :
    polyTime separatePair id (valueRecord T bound values) := by
  let fs := (List.range values).map (fun v => checkedValue T bound v)
  have h : ∀ f ∈ fs, polyTime separatePair id f := by
    intro f hf
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    exact checkedValue_time T bound v
  have hbody : polyTime separatePair id (fun p : Word × Word =>
      ((List.range values).map (fun v => checkedValue T bound v p)).flatten) := by
    simpa [fs, List.map_map, Function.comp_def] using concatenateStatic_time separatePair fs h
  exact polyTime_comp
    (RetainedPair.fanout (eb := id) (ec := id) (indexedLookup_time T.count) hbody)
    RetainedPair.concatTime

private def valueRecordBound (T : InitialValueTables) (bound values : Nat) : Nat :=
  (T.count.map (·.2.length)).sum + ((List.range values).map (checkedValueBound T bound)).sum

private theorem valueRecord_length (T : InitialValueTables) (bound values : Nat) (p : Word × Word) :
    (valueRecord T bound values p).length ≤ valueRecordBound T bound values * (p.1.length + p.2.length + 1) := by
  have hcount := indexedLookup_linear T.count p
  unfold valueRecord valueRecordBound
  rw [List.length_append, Nat.add_mul]
  apply Nat.add_le_add hcount
  generalize List.range values = slots
  induction slots with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (checkedValue_length T bound q p) ih

/-- Serialize the ambient value lists in owner order. -/
def initialValuePayload (T : InitialValueTables) (bound values : Nat) (xs : List Word) : Word :=
  (scanOrdinals (valueRecord T bound values) xs).flatten

theorem initialValuePayload_time (T : InitialValueTables) (bound values : Nat) :
    polyTime writeCounted id (initialValuePayload T bound values) :=
  polyTime_comp (scanOrdinals_time (valueRecord_time T bound values) _
    (valueRecord_length T bound values)) flattenReports_time

section ExactValues

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec FieldArithmeticSpec
open WalksSpec (domainAlgebras)

private theorem getOptional_flatMap {β : Type*} (xs : List β) (f : β → Word)
    (n : Nat) (hn : xs.length ≤ n) :
    (List.range n).flatMap (fun i => (xs[i]?.map f).getD []) = xs.flatMap f := by
  induction xs generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hn
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getElem?_cons_zero, Option.map_some,
        Option.getD_some, List.getElem?_cons_succ, List.flatMap_cons]
      rw [ih n (by omega)]

private theorem unary_inj {i j : Nat} : unary i = unary j ↔ i = j := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp [unary] at hlen
    omega
  · rintro rfl
    rfl

/-- An indexed field of the written store queries the dictionary with
exactly the selected domain key and its success tag. -/
theorem indexedLookup_map {β : Type*} (tbl : List (Word × Word))
    (xs : List β) (key : β → Word) (i : Nat) (hi : i < xs.length) :
    indexedLookup tbl (writeCounted (xs.map key), unary i) =
      FieldArithmetic.lookupWord tbl (true :: key (xs[i]'hi)) := by
  unfold indexedLookup
  rw [IndexedDomains.lookup_exact, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] in
/-- Exactness of all value slots, in frame-variable order and then
frame-value order, once the fixed local dictionary entries are identified. -/
theorem initialValuePayload_frame (T : InitialValueTables) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (key : S.Variable → Word)
    (block : (x : S.Variable) → S.D x → Nat → Word) (bound values : Nat)
    (hcap : ∀ x, (S.values x).length ≤ values)
    (hcount : ∀ x, FieldArithmetic.lookupWord T.count (true :: key x) = unary (S.values x).length)
    (hvalid : ∀ x v, FieldArithmetic.lookupWord (T.valid v) (true :: key x) =
      if v < (S.values x).length then [true] else [])
    (hzero : ∀ x p, FieldArithmetic.lookupWord (T.zero p) (true :: key x) =
      List.replicate (blockDimension (Q x).space.toPrimeSpace p) false)
    (hown : ∀ x p v (hv : v < (S.values x).length),
      FieldArithmetic.lookupWord (T.own p v) (true :: key x) = block x ((S.values x)[v]'hv) p) :
    initialValuePayload T bound values (S.vars.map key) =
      S.vars.flatMap (fun x => encodeList (fun a =>
        (List.range bound).flatMap fun p => S.vars.flatMap fun y =>
          if y = x then block x a p
          else List.replicate (blockDimension (Q y).space.toPrimeSpace p) false) (S.values x)) := by
  classical
  let row (x : S.Variable) (a : S.D x) : Word :=
    (List.range bound).flatMap fun p => S.vars.flatMap fun y =>
      if y = x then block x a p
      else List.replicate (blockDimension (Q y).space.toPrimeSpace p) false
  let store := writeCounted (S.vars.map key)
  have hv (i : Nat) (hi : i < S.vars.length) (v : Nat)
      (hv : v < (S.values (S.vars[i]'hi)).length) :
      expandedValue T bound v (store, unary i) = row (S.vars[i]'hi) ((S.values (S.vars[i]'hi))[v]'hv) := by
    let x := S.vars[i]'hi
    unfold expandedValue row
    rw [← List.flatMap_def]
    apply List.flatMap_congr
    intro p _
    let act (q : Word × Word) := scalarCell (T.zero p) (T.own p v) (pairWords (unary i) q.1, q.2)
    let want (y : S.Variable) : Word :=
      if y = x then block x ((S.values x)[v]'hv) p
      else List.replicate (blockDimension (Q y).space.toPrimeSpace p) false
    have hact (j : Nat) (hj : j < S.vars.length) :
        act (store, unary j) = want (S.vars[j]'hj) := by
      have hn : S.vars.Nodup := Finset.sort_nodup _ _
      have heq : compare (unary j) (unary i) = .eq ↔ (S.vars[j]'hj) = x := by
        rw [Std.compare_eq_iff_eq, unary_inj]
        exact (hn.getElem_inj_iff (hi := hj) (hj := hi)).symm
      unfold act scalarCell withValueFields want
      simp only [TopicsUA.CSP.unpairWords_pair, Option.map_some, Option.getD_some]
      by_cases he : (S.vars[j]'hj) = x
      · have hij : j = i := hn.getElem_inj_iff (hi := hj) (hj := hi) |>.mp he
        subst j
        rw [ite_eq_left (heq.mpr rfl), ite_eq_left rfl]
        exact (indexedLookup_map _ S.vars key i hi).trans (hown _ _ _ hv)
      · rw [ite_eq_right (mt heq.mp he), ite_eq_right he]
        exact (indexedLookup_map _ S.vars key j hj).trans (hzero _ _)
    unfold expandedBlock
    change (reportList (scalarCell (T.zero p) (T.own p v))
      (pairWords (unary i) store, rawCountedOrdinals store)).flatten = S.vars.flatMap want
    have hs : rawCountedOrdinals store = writeCounted ((List.range (S.vars.map key).length).map unary) :=
      rawCountedOrdinals_exact _
    rw [hs, reportList_written, List.map_map]
    change (scanOrdinals act (S.vars.map key)).flatten = _
    rw [scanOrdinals_map S.vars key want act hact]
    rfl
  unfold initialValuePayload
  change (scanOrdinals (valueRecord T bound values) (S.vars.map key)).flatten =
    S.vars.flatMap (fun x => encodeList (row x) (S.values x))
  have hrec (i : Nat) (hi : i < S.vars.length) :
      valueRecord T bound values (store, unary i) = encodeList (row (S.vars[i]'hi)) (S.values (S.vars[i]'hi)) := by
    let x := S.vars[i]'hi
    unfold valueRecord encodeList
    rw [(indexedLookup_map _ S.vars key i hi).trans (hcount x), ← List.flatMap_def]
    congr 1
    rw [← getOptional_flatMap (S.values x) (row x) values (hcap x)]
    apply List.flatMap_congr
    intro v _
    unfold checkedValue
    rw [(indexedLookup_map _ S.vars key i hi).trans (hvalid x v)]
    by_cases hv' : v < (S.values x).length
    · rw [ite_eq_left hv', List.getElem?_eq_getElem hv']
      simp only [RetainedPair.selectPayload, List.head?_cons, ite_true, Option.map_some, Option.getD_some]
      exact hv i hi v hv'
    · rw [ite_eq_right hv', List.getElem?_eq_none (by omega)]
      rfl
  rw [scanOrdinals_map S.vars key (fun x => encodeList (row x) (S.values x)) _ hrec]
  rfl

end ExactValues


end ValueAssembly


section ValueDictionaries

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open TimeModelSpec (Word unary)
open FrameLocalTablesSpec (domainWord)
open UniversalAlgebra

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The fixed template determines the bounded data used for each local
value. The full store and its variable ordinals are supplied at runtime. -/
private noncomputable def initialValueTables (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : InitialValueTables where
  count := domainLookup number (fun U => unary U.card)
  valid v := domainLookup number (fun U => if v < U.card then [true] else [])
  zero p := domainLookup number (fun U => List.replicate (localDim data p U) false)
  own p v := domainLookup number (localOwnValue data p v)

private theorem initialValueTables_count (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) :
    FieldArithmetic.lookupWord (initialValueTables data number).count
      (true :: domainWord number (S.domains x)) = unary (S.values x).length := by
  rw [initialValueTables, domainLookup_exact, domainValueCount S x]

private theorem initialValueTables_valid (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) (v : Nat) :
    FieldArithmetic.lookupWord ((initialValueTables data number).valid v)
      (true :: domainWord number (S.domains x)) = if v < (S.values x).length then [true] else [] := by
  rw [initialValueTables, domainLookup_exact, domainValueCount S x]

private theorem initialValueTables_zero (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) (p : Nat) :
    FieldArithmetic.lookupWord ((initialValueTables data number).zero p)
      (true :: domainWord number (S.domains x)) =
      List.replicate (AffineInitialPreparationTimeSpec.blockDimension (Q x).space.toPrimeSpace p) false := by
  rw [initialValueTables, domainLookup_exact]
  unfold localDim
  rw [lookupQuotient_map_frame data S Q hQ
    (fun _ P _ => AffineInitialPreparationTimeSpec.blockDimension P.toPrimeSpace p) x]
  rfl

private theorem initialValueTables_own (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) (x : S.Variable) (p v : Nat) (hv : v < (S.values x).length) :
    FieldArithmetic.lookupWord ((initialValueTables data number).own p v)
      (true :: domainWord number (S.domains x)) =
      localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun (S.values x)[v]) p := by
  rw [initialValueTables, domainLookup_exact, localOwnValue_frame data S Q hQ,
    List.getElem?_eq_getElem hv]
  rfl

private noncomputable def assembleValues (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) : List Word → Word :=
  initialValuePayload (initialValueTables data number) m (Fintype.card A)

private theorem assembleValues_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    TimeModelSpec.polyTime FrameWordScansSpec.writeCounted id (assembleValues data number) :=
  initialValuePayload_time _ _ _

private theorem assembleValues_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x))
    (hQ : getQuotients data S = some Q) :
    assembleValues data number (S.vars.map fun x => domainWord number (S.domains x)) =
      S.vars.flatMap (fun x => FieldArithmeticSpec.encodeList (fun a =>
        (List.range m).flatMap fun p => S.vars.flatMap fun y =>
          if y = x then localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun a) p
          else List.replicate (AffineInitialPreparationTimeSpec.blockDimension (Q y).space.toPrimeSpace p) false)
        (S.values x)) :=
  initialValuePayload_frame (initialValueTables data number) S Q (fun x => domainWord number (S.domains x))
    (fun x a p => localPrimeWord (Q x).space.toPrimeSpace ((quotientMap (Q x)).toFun a) p)
    m (Fintype.card A) (domainValueCount_le S) (initialValueTables_count data number S)
    (initialValueTables_valid data number S) (initialValueTables_zero data number S Q hQ)
    (initialValueTables_own data number S Q hQ)

end ValueDictionaries




section OwnerAssembly

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec FieldArithmeticSpec
open TimeModelSpec (Word polyTime unary separatePair pairWords)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open FrameWordScans (polyTime_comp recordStream)
open FrameLocalTablesSpec (domainWord)
open WalksSpec (domainAlgebras)

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private noncomputable def ownerSlotCount (data : FixedData w) (p : Nat) : Nat :=
  ((Finset.univ : Finset (Finset A)).toList.map (localDim data p)).sum

private theorem localDim_le_ownerSlotCount (data : FixedData w) (p : Nat) (U : Finset A) :
    localDim data p U ≤ ownerSlotCount data p := by
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  exact List.mem_map.mpr ⟨U, by simp, rfl⟩

private noncomputable def ownerMarkerTable (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p j : Nat) : List (Word × Word) :=
  domainLookup number fun U => if j < localDim data p U then [true] else []

private theorem ownerMarker_reply (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p j : Nat) (arg : Word × Word) :
    indexedLookup (ownerMarkerTable data number p j) arg = [] ∨
      indexedLookup (ownerMarkerTable data number p j) arg = [true] := by
  unfold indexedLookup FieldArithmetic.lookupWord
  cases hf : (ownerMarkerTable data number p j).find?
      (fun r => r.1 == IndexedDomains.lookup (arg.2, arg.1)) with
  | none => exact Or.inl rfl
  | some row =>
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    change (if j < localDim data p U then [true] else []) = [] ∨
      (if j < localDim data p U then [true] else []) = [true]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

private noncomputable def ownerCopiesForPrime (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : Nat) (arg : Word × Word) : List Word :=
  (List.range (ownerSlotCount data p)).filterMap fun j =>
    if (indexedLookup (ownerMarkerTable data number p j) arg).head? = some true
    then some arg.2 else none

private theorem ownerSlot_time (data : FixedData w) (number : A ≃ Fin (Fintype.card A))
    (p j : Nat) : polyTime separatePair id (fun arg : Word × Word =>
      RetainedPair.selectPayload
        (pairWords arg.2 [], indexedLookup (ownerMarkerTable data number p j) arg)) := by
  have hcopy := polyTime_comp RetainedPair.secondTime RetainedPair.frameReportTime
  exact polyTime_comp
    (RetainedPair.fanout hcopy (indexedLookup_time (ownerMarkerTable data number p j)))
    RetainedPair.selectPayloadTime

private theorem ownerCopiesForPrime_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : Nat) :
    polyTime separatePair recordStream (ownerCopiesForPrime data number p) := by
  let out (j : Nat) (arg : Word × Word) :=
    RetainedPair.selectPayload (pairWords arg.2 [], indexedLookup (ownerMarkerTable data number p j) arg)
  let slots := List.range (ownerSlotCount data p)
  have ht := concatenateStatic_time separatePair (slots.map out)
    (fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact ownerSlot_time data number p j)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ ht
  intro arg
  simp only [id_eq, List.map_map]
  unfold ownerCopiesForPrime
  change recordStream (slots.filterMap _) = (slots.map fun j => out j arg).flatten
  induction slots with
  | nil => rfl
  | cons j js ih =>
    rcases ownerMarker_reply data number p j arg with hz | ho
    · simp [out, RetainedPair.selectPayload, hz, ih]
    · have hOut : out j arg = pairWords arg.2 [] := by simp [out, RetainedPair.selectPayload, ho]
      simp only [List.filterMap_cons, ho, List.head?_cons, ite_true, List.map_cons,
        List.flatten_cons, hOut]
      change pairWords arg.2 [] ++ recordStream _ = _
      rw [ih]

private theorem ownerCopiesForPrime_linear (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : Nat) (arg : Word × Word) :
    (recordStream (ownerCopiesForPrime data number p arg)).length ≤
      (2 * ownerSlotCount data p) * (arg.1.length + arg.2.length + 1) := by
  let cs := ownerCopiesForPrime data number p arg
  have hsame : cs = List.replicate cs.length arg.2 := by
    apply List.eq_replicate_of_mem
    intro x hx
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hx
    split at hj
    · exact (Option.some.inj hj).symm
    · contradiction
  have hlen : cs.length ≤ ownerSlotCount data p := by
    change (ownerCopiesForPrime data number p arg).length ≤ ownerSlotCount data p
    unfold ownerCopiesForPrime
    simpa only [List.length_range] using
      (List.length_filterMap_le (l := List.range (ownerSlotCount data p))
        (f := fun j => if (indexedLookup (ownerMarkerTable data number p j) arg).head? = some true
          then some arg.2 else none))
  change (recordStream cs).length ≤ _
  calc
    _ = cs.length * (2 * arg.2.length + 1) := by
      have h := congrArg (fun xs : List Word => (recordStream xs).length) hsame
      simpa [recordStream, List.length_flatMap, List.sum_replicate_nat,
        TopicsUA.CSP.pairWords_length] using h
    _ ≤ ownerSlotCount data p * (2 * arg.2.length + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ ownerSlotCount data p * (2 * (arg.1.length + arg.2.length + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

private noncomputable def ownersForPrime (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : Nat) (xs : List Word) : List Word :=
  (List.range xs.length).flatMap fun i =>
    ownerCopiesForPrime data number p (writeCounted xs, unary i)

private theorem ownersForPrime_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (p : Nat) :
    polyTime writeCounted recordStream (ownersForPrime data number p) := by
  have hf : polyTime separatePair id
      (fun arg => recordStream (ownerCopiesForPrime data number p arg)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (ownerCopiesForPrime_time data number p)
  have hscan := scanOrdinals_time hf (2 * ownerSlotCount data p)
    (ownerCopiesForPrime_linear data number p)
  apply RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) ?_
    (polyTime_comp hscan flattenReports_time)
  intro xs
  simp only [id_eq, Function.comp_apply, scanOrdinals, ownersForPrime]
  simp only [recordStream, List.flatMap_assoc]
  rfl

/-- Encode each scalar coordinate's owner in grouped-prime order. -/
noncomputable def assembleOwners (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (xs : List Word) : List Word :=
  (List.range m).flatMap fun p => ownersForPrime data number p xs

theorem assembleOwners_time (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) :
    polyTime writeCounted writeCounted (assembleOwners data number) := by
  let fs := (List.range m).map fun p => fun xs => recordStream (ownersForPrime data number p xs)
  have hf : ∀ f ∈ fs, polyTime writeCounted id f := by
    intro f h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) (fun _ => rfl)
      (ownersForPrime_time data number p)
  have hs : polyTime writeCounted recordStream (assembleOwners data number) := by
    apply RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl) ?_
      (concatenateStatic_time writeCounted fs hf)
    intro xs
    simp only [id_eq, assembleOwners, fs, List.map_map, Function.comp_def, recordStream, List.flatMap_assoc]
    rfl
  exact polyTime_comp (g := (id : List Word → List Word)) hs countReports_time

private theorem localDim_frame (data : FixedData w) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (p : Nat) (x : S.Variable) :
    localDim data p (S.domains x) = blockDimension (Q x).space.toPrimeSpace p := by
  have h : (lookupQuotient data.quotient (S.domains x)).map QuotientData.space = some (Q x).space := by
    unfold getQuotients at hQ
    split at hQ
    · rename_i hx
      cases hQ
      exact Option.map_eq_some_iff.mpr ⟨_, (Option.some_get (hx x)).symm, rfl⟩
    · cases hQ
  have he := congrArg (fun opt : Option (PrimeLinearSpace m) =>
    (opt.map (fun P => blockDimension P.toPrimeSpace p)).getD 0) h
  simpa [localDim, Option.map_map, Function.comp_def] using he

private theorem boundedSlotCount_exact (limit n : Nat) (h : n ≤ limit) (word : Word) :
    ((List.range limit).filterMap fun j => if j < n then some word else none) =
      List.replicate n word := by
  induction limit with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rfl
  | succ limit ih =>
    by_cases hn : n ≤ limit
    · have hlast : ¬ limit < n := by omega
      rw [List.range_succ, List.filterMap_append, ih hn]
      simp [hlast]
    · have hn' : n = limit + 1 := by omega
      subst n
      have he : (List.range (limit + 1)).filterMap
          (fun j => if j < limit + 1 then some word else none) =
          (List.range (limit + 1)).filterMap (fun _ => some word) := by
        apply List.filterMap_congr
        intro j hj
        rw [ite_eq_left (List.mem_range.mp hj)]
      rw [he, List.filterMap_eq_map', List.map_const', List.length_range]

private theorem ownersForPrime_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q)
    (p : Nat) :
    ownersForPrime data number p (S.vars.map fun x => domainWord number (S.domains x)) =
      S.vars.flatMap (fun x => List.replicate (blockDimension (Q x).space.toPrimeSpace p)
        (unary (S.vars.idxOf x))) := by
  unfold ownersForPrime
  rw [List.length_map, ← frameVars_ordinals S, List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  let xs := S.vars.map fun x => domainWord number (S.domains x)
  have hxord : S.vars.idxOf x < S.vars.length := List.idxOf_lt_length_iff.mpr hx
  have hkey : xs[S.vars.idxOf x]? = some (domainWord number (S.domains x)) := by
    simp only [xs, List.getElem?_map, List.getElem?_eq_getElem hxord,
      Option.map_some, List.getElem_idxOf hxord]
  have hmarker (j : Nat) :
      indexedLookup (ownerMarkerTable data number p j)
          (writeCounted xs, unary (S.vars.idxOf x)) =
        if j < localDim data p (S.domains x) then [true] else [] := by
    unfold indexedLookup
    rw [IndexedDomains.lookup_exact, hkey]
    exact domainLookup_exact number _ _
  change ownerCopiesForPrime data number p
    (writeCounted xs, unary (S.vars.idxOf x)) = _
  unfold ownerCopiesForPrime
  simp only [hmarker]
  have he : (List.range (ownerSlotCount data p)).filterMap
      (fun j => if (if j < localDim data p (S.domains x) then [true] else []).head? = some true
        then some (unary (S.vars.idxOf x)) else none) =
      (List.range (ownerSlotCount data p)).filterMap
        (fun j => if j < localDim data p (S.domains x) then some (unary (S.vars.idxOf x)) else none) := by
    apply List.filterMap_congr
    intro j _
    by_cases hj : j < localDim data p (S.domains x) <;> simp [hj]
  rw [he, boundedSlotCount_exact _ _ (localDim_le_ownerSlotCount data p (S.domains x)),
    localDim_frame data S Q hQ]

theorem assembleOwners_frame (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x)) (hQ : getQuotients data S = some Q) :
    let P := groupQuotients (fun x => (Q x).space) data.validArity
    assembleOwners data number (S.vars.map fun x => domainWord number (S.domains x)) =
      ((MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        (fun c => (quotientOwners (Q := Q) S P c).val)).map unary := by
  dsimp only
  rw [quotientOwners_grouped S Q data.validArity]
  unfold assembleOwners
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  rw [ownersForPrime_frame data number S Q hQ p, List.map_flatMap]
  simp only [List.map_replicate]

end OwnerAssembly



section InitialProducer

open Affine Affine.BasicSpec Affine.LiftingQueriesSpec FieldArithmeticSpec FiniteDecisionSpec
open AffineInitialPreparationTimeSpec (PrepareInitialTime quotientOwners)
open TimeModelSpec (unary polyTime)
open FrameWordScansSpec (writeCounted)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem prepareInitial_withOwners (data : FixedData w)
    (number : A ≃ Fin (Fintype.card A))
    (owners : List TimeModelSpec.Word → List TimeModelSpec.Word)
    (howners : polyTime writeCounted writeCounted owners)
    (howners_frame : ∀ (S : Frame.{u,0} w)
      (Q : ∀ x, LinearQuotient (WalksSpec.domainAlgebras S.operations x)),
      getQuotients data S = some Q →
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      let ordinals := (MembershipQuerySpec.coordinates P.space.toPrimeSpace).map
        fun c => (quotientOwners (Q := Q) S P c).val
      owners (S.vars.map fun x => FrameLocalTablesSpec.domainWord number (S.domains x)) =
        ordinals.map unary) :
    polyTime id id (prepareInitial data number) := by
  let header := assembleHeader data number
  let values := assembleValues data number
  let assemble := assembleFromParts header owners values
  let payload := prepareFromCollectors assemble (initialDomainRecords data number)
    (collectInitialScopeRecords data number)
  have ha := assembleFromParts_time header owners values (assembleHeader_time data number)
    howners (assembleValues_time data number)
  have ht : polyTime id id payload := prepareFromCollectors_time writeCounted assemble
    (initialDomainRecords data number) (collectInitialScopeRecords data number) ha
    (initialDomainRecords_time data number) (collectInitialScopeRecords_time data number)
  apply prepareInitialTime_of_frame data number payload ht
  apply prepareFromCollectors_frame data number assemble
  intro S Q hQ
  exact assembleFromParts_exact data number S Q m le_rfl header values owners
    (assembleHeader_frame data number S Q hQ) (howners_frame S Q hQ) (assembleValues_frame data number S Q hQ)

end InitialProducer

section ProducerTiming

open AffineInitialPreparationTimeSpec (PrepareInitialTime)
open FiniteDecisionSpec

/-- The canonical-frame affine preparation is computed by a finite TM2
with a polynomial bound in the entire input word length. -/
theorem prepareInitialTime : PrepareInitialTime.{u} := by
  intro A instFinite instOrder m w data number
  exact prepareInitial_withOwners data number (assembleOwners data number)
    (assembleOwners_time data number) (assembleOwners_frame data number)

end ProducerTiming

end TopicsUA.CSP.Runtime.AffineInitialPreparationTime
