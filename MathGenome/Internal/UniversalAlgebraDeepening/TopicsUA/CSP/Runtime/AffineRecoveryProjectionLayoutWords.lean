import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryProjectionLayoutWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.ProjectedRecovery

open Affine
open Affine.LiftingQueriesSpec (projectionSpace blockCoordinates)
open FieldArithmeticSpec (Request encodeList encodeSpace encodeSelected encodeVector)
open TimeModelSpec (Word unary)
/-- Numeric representation of the prime header, including blocks of dimension zero. -/
def spaceShape (P : PrimeSpace) : List (Nat × Nat) :=
  (Finset.univ : Finset P.primes).sort.map fun p => (p.val, P.dimension p)

/-- Keep the prime list and count selected scalar bits independently in each block. -/
def projectShape : List (Nat × Nat) → Word → List (Nat × Nat)
  | [], _ => []
  | (p, n) :: blocks, mask =>
    (p, (mask.take n).count true) :: projectShape blocks (mask.drop n)

private def blockMask {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) : Word :=
  (List.finRange (P.dimension p)).map fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s)

@[simp] private theorem blockMask_length {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) :
    (blockMask s p).length = P.dimension p := by
  simp [blockMask]

private theorem blockMask_count {P : PrimeSpace} (s : Finset P.Coordinate) (p : P.primes) :
    (blockMask s p).count true = (blockCoordinates P s p).card := by
  let keep : Fin (P.dimension p) → Bool := fun i => decide ((⟨p, i⟩ : P.Coordinate) ∈ s)
  let selected := (List.finRange (P.dimension p)).filter keep
  have h : selected.toFinset = blockCoordinates P s p := by
    ext i
    simp [selected, keep, blockCoordinates]
  rw [← h, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  unfold blockMask
  simp [List.count_eq_length_filter, List.filter_map, keep, Function.comp_def]

private theorem projectShape_blocks {P : PrimeSpace} (s : Finset P.Coordinate)
    (ps : List P.primes) :
    projectShape (ps.map fun p => (p.val, P.dimension p)) (ps.flatMap (blockMask s)) =
      ps.map fun p => (p.val, (blockCoordinates P s p).card) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatMap_cons, projectShape]
    have ht : ((blockMask s p) ++ ps.flatMap (blockMask s)).take (P.dimension p) =
        blockMask s p := by simpa only [blockMask_length] using
          (List.take_left (l₁ := blockMask s p) (l₂ := ps.flatMap (blockMask s)))
    have hd : ((blockMask s p) ++ ps.flatMap (blockMask s)).drop (P.dimension p) =
        ps.flatMap (blockMask s) := by simpa only [blockMask_length] using
          (List.drop_left (l₁ := blockMask s p) (l₂ := ps.flatMap (blockMask s)))
    rw [ht, hd, blockMask_count, ih]

theorem projectShape_encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) :
    projectShape (spaceShape P) (encodeSelected P s) = spaceShape (projectionSpace P s) := by
  let ps := (Finset.univ : Finset P.primes).sort
  have h : encodeSelected P s = ps.flatMap (blockMask s) := by
    simp only [encodeSelected, MembershipQuerySpec.coordinates, ps, List.map_flatMap,
      List.map_map, Function.comp_def]
    rfl
  rw [h]
  exact projectShape_blocks s ps

def encodeShape (ds : List (Nat × Nat)) : Word :=
  encodeList (fun b => TimeModelSpec.unary b.1 ++ TimeModelSpec.unary b.2) ds

theorem encodeShape_spaceShape (P : PrimeSpace) : encodeShape (spaceShape P) = encodeSpace P := by
  simp [encodeShape, spaceShape, encodeSpace, encodeList, List.flatMap_map]

def projectedSeedRequest (ds : List (Nat × Nat)) (mask : Word) : Word :=
  TimeModelSpec.unary 9 ++ encodeShape (projectShape ds mask)

theorem projectedSeedRequest_encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) :
    projectedSeedRequest (spaceShape P) (encodeSelected P s) =
      (Request.seeds (projectionSpace P s)).encode := by
  simp [projectedSeedRequest, projectShape_encodeSelected, encodeShape_spaceShape, Request.encode]

/-- The numeric address is the prime value followed by the block-local ordinal. -/
def coordinateAddress {P : PrimeSpace} (c : P.Coordinate) : Nat × Nat :=
  (c.1.val, c.2.val)

theorem coordinateAddress_injective (P : PrimeSpace) :
    Function.Injective (@coordinateAddress P) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ h
  change (p.val, i.val) = (q.val, j.val) at h
  have hp : p = q := Subtype.ext (congrArg Prod.fst h)
  subst q
  have hi : i = j := Fin.ext (congrArg Prod.snd h)
  subst j
  rfl

def scalarAddresses (ds : List (Nat × Nat)) : List (Nat × Nat) :=
  ds.flatMap fun b => (List.range b.2).map fun i => (b.1, i)


section AddressLayout

open Affine
open TimeModelSpec (Word unary)
open FieldArithmeticSpec (encodeList encodeSpace)
open AffineRecoveryWordsSpec (encodeCoordinate tagOption)

theorem scalarAddresses_spaceShape (P : PrimeSpace) :
    scalarAddresses (spaceShape P) =
      (MembershipQuerySpec.coordinates P).map coordinateAddress := by
  simp only [scalarAddresses, spaceShape, List.flatMap_map, MembershipQuerySpec.coordinates,
    List.map_flatMap]
  congr 1
  funext p
  simp only [List.map_map, Function.comp_def]
  apply List.ext_getElem
  · simp
  · intros
    simp [coordinateAddress]

theorem scalarAddresses_length (ds : List (Nat × Nat)) :
    (scalarAddresses ds).length = (ds.map Prod.snd).sum := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    obtain ⟨p, n⟩ := b
    simp only [scalarAddresses, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at *
    rw [ih]


namespace AddressBlock

open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open Polynomial (C X)
open private TableReplyParts.constantTime TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private abbrev State := Word × Nat × Word

private def stateWord (p : State) : Word :=
  separatePair (p.1, separatePair (unary p.2.1, p.2.2))

private def step (p : State) : State :=
  (p.1, p.2.1 + 1, p.2.2 ++ p.1 ++ unary p.2.1)

private theorem step_time : polyTime stateWord stateWord step := by
  let pairEncoding (p : Nat × Word) := separatePair (unary p.1, p.2)
  have prime := ScopeMask.pairFirst (id : Word → Word) pairEncoding
  have tail := ScopeMask.pairSecond (id : Word → Word) pairEncoding
  have idx := polyTime_comp tail (ScopeMask.pairFirst unary (id : Word → Word))
  have acc := polyTime_comp tail (ScopeMask.pairSecond unary (id : Word → Word))
  have hi : polyTime unary unary (fun i => i + 1) := by
    exact RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true])
  have next := polyTime_comp idx hi
  have copied := polyTime_comp (RetainedPair.fanout acc prime) RetainedPair.concatTime
  have suffix := polyTime_comp (RetainedPair.fanout copied idx) RetainedPair.concatTime
  have both := RetainedPair.fanout next suffix
  have assembled := RetainedPair.fanout prime both
  exact RetainedPair.reencode (id : State → State) (eb := separatePair) (ed := stateWord)
    (fun _ => rfl) (fun _ => rfl) assembled

private theorem prime_iterate (k : Nat) (p : State) :
    ((step^[k]) p).1 = p.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', step, ih]

private theorem ordinal_iterate (k : Nat) (p : State) :
    ((step^[k]) p).2.1 = p.2.1 + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', step]
    change (step^[k] p).2.1 + 1 = p.2.1 + (k + 1)
    rw [ih, Nat.add_assoc]

private theorem accumulated (p : State) (k bound : Nat) (hk : k ≤ bound) :
    ((step^[k]) p).2.2.length ≤
      p.2.2.length + k * (p.1.length + p.2.1 + bound + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', step]
    simp only [List.length_append, prime_iterate, ordinal_iterate, unary, List.length_replicate,
      List.length_cons, List.length_nil, Nat.succ_mul] at *
    omega

private theorem stateLength (p : State) :
    (stateWord p).length = 2 * p.1.length + 2 * p.2.1 + p.2.2.length + 4 := by
  simp only [stateWord, CSP.separatePair_length, unary, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private def loopInput (p : Nat × State) := CountedWordLoop.encodeWith stateWord p

private theorem loop_time :
    polyTime loopInput stateWord (fun p : Nat × State => (step^[p.1]) p.2) := by
  refine CountedWordLoop.iterateEncodedTime step_time (C 4 * X + C 4 * X ^ 2) ?_
  intro fuel p k hk
  let n := (loopInput (fuel, p)).length
  have hsize : n = fuel + 1 + (stateWord p).length := by
    simp only [n, loopInput, CountedWordLoop.encodeWith, unary, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
  have hbase := stateLength p
  have hbound := accumulated p k fuel hk
  rw [stateLength, prime_iterate, ordinal_iterate]
  have hu : p.1.length + p.2.1 + fuel + 1 ≤ 3 * n := by omega
  have hmul := Nat.mul_le_mul (show k ≤ n by omega) hu
  have hpow : n * (3 * n) = 3 * n ^ 2 := by
    rw [pow_two, Nat.mul_left_comm]
  rw [hpow] at hmul
  change _ ≤ (C 4 * X + C 4 * X ^ 2).eval n
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private def initial (p : Word) : State := (p, 0, [])

/-- Emit the ordered unary address pairs of one block. The word field supplies
the prime label and the unary field supplies the dimension of that block. -/
private def addressesIterate (p : Nat × Word) : Word :=
  ((step^[p.1]) (initial p.2)).2.2

abbrev pairWord := AffineRecoveryProjectionLayoutWordsSpec.AddressBlock.pairWord
abbrev addresses := AffineRecoveryProjectionLayoutWordsSpec.AddressBlock.addresses

private theorem addressesIterate_time : polyTime pairWord id addressesIterate := by
  have dimension := ScopeMask.pairFirst unary (id : Word → Word)
  have prime := ScopeMask.pairSecond unary (id : Word → Word)
  have rest : polyTime pairWord id (fun _ : Nat × Word => separatePair (unary 0, [])) :=
    RetainedPair.reencode pairWord (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime _)
  have start := RetainedPair.fanout prime rest
  have init := polyTime_comp (RetainedPair.fanout dimension start) RetainedPair.concatTime
  have beginLoop : polyTime pairWord loopInput (fun p : Nat × Word => (p.1, initial p.2)) :=
    RetainedPair.reencode (id : Nat × Word → Nat × Word) (eb := id) (ed := loopInput)
      (fun _ => rfl) (fun _ => rfl) init
  have out : polyTime stateWord id (fun p : State => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond (id : Word → Word)
    (fun p : Nat × Word => separatePair (unary p.1, p.2)))
    (ScopeMask.pairSecond unary (id : Word → Word))
  exact polyTime_comp (g := fun p : State => p.2.2) (polyTime_comp beginLoop loop_time) out

private theorem addressesIterate_eq (d : Nat) (p : Word) :
    addressesIterate (d, p) = (List.range d).flatMap (fun i => p ++ unary i) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold addressesIterate at ih ⊢
    rw [Function.iterate_succ_apply', step, ordinal_iterate, prime_iterate, ih, List.range_succ,
      List.flatMap_append, List.flatMap_singleton]
    simp [initial, List.append_assoc]

theorem addresses_time : polyTime pairWord id addresses := by
  apply RetainedPair.reencode (id : Nat × Word → Nat × Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ addressesIterate_time
  rintro ⟨d, p⟩
  exact (addressesIterate_eq d p).symm

theorem addresses_eq (d : Nat) (p : Word) :
    addresses (d, p) = (List.range d).flatMap (fun i => p ++ unary i) := rfl

theorem addresses_length_le (d : Nat) (p : Word) :
    (addresses (d, p)).length ≤ d * (p.length + d + 1) := by
  have h := accumulated (initial p) d d le_rfl
  change (addressesIterate (d,p)).length ≤ _ at h
  rw [addressesIterate_eq] at h
  rw [addresses_eq]
  simpa [initial] using h

end AddressBlock

section PendingAddresses

open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open TimeModelSpec (polyTime separatePair optionalPair readUnary readList pairWords)
open Polynomial (C X)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private TableReplyParts.prependTime TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private ProjectionFields.productWord ProjectionFields.resultWord ProjectionFields.resultPair_eq
  ProjectionFields.first_time ProjectionFields.second_time ProjectionFields.pair_time
  ProjectionFields.append_time ProjectionFields.composeOption_time ProjectionFields.withLeft_time
  ProjectionFields.unaryRead_time ProjectionFields.id_time ProjectionFields.headerTally
  ProjectionFields.headerTally_time ProjectionFields.headerTally_list
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

set_option backward.isDefEq.respectTransparency false

private def readAddressBlock (_ input : Word) : Option (Word × Word) := do
  let (p, mid) ← readUnary input
  let (d, tail) ← readUnary mid
  return (AddressBlock.addresses (d, unary p), tail)

private theorem readAddressBlock_time :
    polyTime separatePair optionalPair (fun p : Word × Word => readAddressBlock p.1 p.2) := by
  let ed := ProjectionFields.productWord unary (ProjectionFields.productWord unary id)
  have hsplit : polyTime (ProjectionFields.productWord unary id) (ProjectionFields.resultWord ed)
      (fun p : Nat × Word => (readUnary p.2).map (Prod.mk p.1)) :=
    ProjectionFields.withLeft_time (ProjectionFields.first_time unary id) (polyTime_comp (ProjectionFields.second_time unary id) ProjectionFields.unaryRead_time)
  have hd : polyTime ed unary (fun p : Nat × Nat × Word => p.2.1) :=
    polyTime_comp (ProjectionFields.second_time unary _) (ProjectionFields.first_time unary id)
  have hp : polyTime ed unary (fun p : Nat × Nat × Word => p.1) := ProjectionFields.first_time unary _
  have ht : polyTime ed id (fun p : Nat × Nat × Word => p.2.2) :=
    polyTime_comp (ProjectionFields.second_time unary _) (ProjectionFields.second_time unary id)
  have hdp : polyTime ed AddressBlock.pairWord (fun p : Nat × Nat × Word => (p.2.1, unary p.1)) :=
    RetainedPair.reencode (id : Nat × Nat × Word → Nat × Nat × Word) (fun _ => rfl)
      (fun _ => rfl) (ProjectionFields.pair_time hd hp)
  have hreport : polyTime ed (ProjectionFields.productWord id id)
      (fun p : Nat × Nat × Word => (AddressBlock.addresses (p.2.1, unary p.1), p.2.2)) :=
    ProjectionFields.pair_time (polyTime_comp (g := AddressBlock.addresses) hdp AddressBlock.addresses_time) ht
  have h := polyTime_comp (ProjectionFields.second_time id id)
    (polyTime_comp ProjectionFields.unaryRead_time
      (ProjectionFields.composeOption_time (polyTime_comp hsplit (RetainedPair.mapOptionalTime hreport))))
  rw [← ProjectionFields.resultPair_eq]
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  simp only [Function.comp_apply, id_eq, readAddressBlock]
  cases h1 : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨p, mid⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases h2 : readUnary mid <;> rfl

private theorem readAddressBlock_bound (store input report tail : Word)
    (h : readAddressBlock store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ (input.length + 1)^2 := by
  obtain ⟨⟨p, mid⟩, hp, hd⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, rest⟩, hr, he⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  have he := AddressBlock.addresses_length_le d (unary p)
  rw [readUnary_exact.mp hp, readUnary_exact.mp hr]
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton] at he ⊢
  refine ⟨by omega, he.trans ?_⟩
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem blockReports_bound (store : Word) (n : Nat) (input : Word)
    (reports : List Word) (tail : Word)
    (h : readList (readAddressBlock store) n input = some (reports, tail)) :
    tail.length ≤ input.length ∧
      (recordStream reports).length ≤ n * (2 * (input.length + 1)^2 + 1) := by
  induction n generalizing input reports tail with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    cases h
    simp [recordStream]
  | succ n ih =>
    change ((readAddressBlock store input).bind fun p =>
      (readList (readAddressBlock store) n p.2).bind fun q => some (p.1 :: q.1, q.2)) = _ at h
    obtain ⟨⟨report, rest⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, ending⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨hrest, hreport⟩ := readAddressBlock_bound store input report rest hfirst
    obtain ⟨htail, hout⟩ := ih rest out ending hn
    refine ⟨htail.trans hrest, ?_⟩
    simp only [recordStream, List.flatMap_cons, List.length_append, TopicsUA.CSP.pairWords_length,
      List.length_nil, Nat.add_zero]
    rw [Nat.succ_mul n]
    change (out.flatMap (fun w => TimeModelSpec.pairWords w [])).length ≤ _ at hout
    have hm : (rest.length + 1)^2 ≤ (input.length + 1)^2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hmul := Nat.mul_le_mul_left n
      (show 2 * (rest.length + 1)^2 + 1 ≤ 2 * (input.length + 1)^2 + 1 by omega)
    omega

private theorem blockLoop_bound (n : Nat) (start : TableScan.ScanState) i (hi : i ≤ n) :
    (TableScan.encodeState ((TableScan.stepState readAddressBlock)^[i] start)).length ≤
      (X + C 2 * X * (C 2 * (X + 1)^2 + 1) : Polynomial Nat).eval
        (CountedWordLoop.encodeWith TableScan.encodeState (n, start)).length := by
  rw [TableScan.iteratedState_agrees]
  cases start with
  | none =>
    change ((TableScan.step readAddressBlock)^[i] []).length ≤ _
    rw [Function.iterate_fixed (TableScan.step_empty readAddressBlock)]
    exact Nat.zero_le _
  | some v =>
    obtain ⟨store, written, remaining⟩ := v
    let s := (CountedWordLoop.encodeWith TableScan.encodeState (n, some (store, written, remaining))).length
    change ((TableScan.step readAddressBlock)^[i] (TableScan.state store written remaining)).length ≤ (X + C 2 * X * (C 2 * (X + 1)^2 + 1) : Polynomial Nat).eval s
    rw [TableScan.iterate_state]
    have hraw : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ s := by
      simp only [s, CountedWordLoop.encodeWith, TableScan.encodeState,
        List.length_append, TableScan.state_length]
      omega
    have hn : n ≤ s := by simp [s, CountedWordLoop.encodeWith, unary]
    change _ ≤ (X + C 2 * X * (C 2 * (X + 1)^2 + 1) : Polynomial Nat).eval s
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    cases h : readList (readAddressBlock store) i remaining with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨reports, tail⟩ := p
      simp only [Option.map_some, Option.getD_some, TableScan.state_length, List.length_append]
      obtain ⟨htail, hout⟩ := blockReports_bound store i remaining reports tail h
      have hp : (remaining.length + 1)^2 ≤ (s + 1)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hmul := Nat.mul_le_mul (hi.trans hn)
        (show 2 * (remaining.length + 1)^2 + 1 ≤ 2 * (s + 1)^2 + 1 by omega)
      have hacc := hout.trans hmul
      change (reports.flatMap (fun w => TopicsUA.CSP.pairWords w [])).length ≤ _ at hacc
      rw [Nat.mul_assoc 2 s]
      omega

private theorem blockCollect_time :
    polyTime optionalPair optionalPair (TableScan.collect readAddressBlock) := by
  have hprepare : polyTime optionalPair (CountedWordLoop.encodeWith TableScan.encodeState)
      TableScan.prepareState :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) (fun _ => rfl)
      (fun input => by
        unfold CountedWordLoop.encodeWith CountedWordLoop.encode
        change unary (TableScan.prepare input).1 ++ TableScan.encodeState (TableScan.prepareState input).2 =
          unary (TableScan.prepare input).1 ++ (TableScan.prepare input).2
        rw [TableScan.prepareState_enc]) TableScan.prepareTime
  have hfinish : polyTime TableScan.encodeState optionalPair (TableScan.finish ∘ TableScan.encodeState) :=
    RetainedPair.reencode TableScan.encodeState (fun _ => rfl) (fun _ => rfl) TableScan.finishTime
  have h := polyTime_comp (polyTime_comp hprepare
    (CountedWordLoop.iterateEncodedTime (TableScan.stepStateTime readAddressBlock readAddressBlock_time)
      (X + C 2 * X * (C 2 * (X + 1)^2 + 1)) blockLoop_bound)) hfinish
  convert h using 1
  funext input
  simp only [Function.comp_apply, TableScan.iteratedState_agrees, TableScan.prepareState_enc]
  exact (TableScan.collect_agrees readAddressBlock input).symm

private def reports (input : Word) : Option (Word × Word) :=
  TableScan.collect readAddressBlock (some (DomainHeader.unaryPrefix input, input))

private theorem reports_time : polyTime id optionalPair reports := by
  have hp := RetainedPair.fanout DomainHeader.unaryPrefixTime ProjectionFields.id_time
  have htag : polyTime separatePair optionalPair (fun p : Word × Word => some p) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true])
  exact polyTime_comp (polyTime_comp hp htag) blockCollect_time

private def flattenReports (pair : Word × Word) : Word :=
  ((readUnary (CountedRecords.flatten (pair.1 ++ pair.2)).tail).map Prod.snd).getD []

private theorem flattenReports_time : polyTime separatePair id flattenReports := by
  have hbody := polyTime_comp (polyTime_comp RetainedPair.concatTime CountedRecords.flattenTime)
    ScalarClosure.tail_time
  have htail : polyTime (ProjectionFields.resultWord (ProjectionFields.productWord unary id)) id
      (fun o : Option (Nat × Word) => (o.map Prod.snd).getD []) := by
    exact RetainedPair.runOptional (eb := (id : Word → Word)) (f := Prod.snd)
      (ProjectionFields.second_time unary id)
  exact polyTime_comp hbody (polyTime_comp ProjectionFields.unaryRead_time htail)

/-- Decode exactly the counted header, then emit all ordered scalar addresses. -/
def pendingAddresses (input : Word) : Option Word :=
  (reports input).map fun r => unary (ProjectionFields.headerTally input) ++ flattenReports r

theorem pendingAddresses_time : polyTime id tagOption pendingAddresses := by
  have hcount : polyTime (id : Word → Word) id (fun w => unary (ProjectionFields.headerTally w)) :=
    RetainedPair.reencode (eb := unary) (id : Word → Word) (fun _ => rfl) (fun _ => rfl) ProjectionFields.headerTally_time
  have hreports : polyTime (id : Word → Word) (ProjectionFields.resultWord (ProjectionFields.productWord id id)) reports := by
    rw [ProjectionFields.resultPair_eq]
    exact reports_time
  have h := ProjectionFields.withLeft_time hcount hreports
  have hjoin : polyTime (ProjectionFields.productWord id separatePair) id
      (fun p : Word × Word × Word => p.1 ++ flattenReports p.2) :=
    ProjectionFields.append_time (ProjectionFields.first_time id separatePair) (polyTime_comp (ProjectionFields.second_time id separatePair) flattenReports_time)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (polyTime_comp h (RetainedPair.mapOptionalTime hjoin))
  intro w
  cases h : reports w <;> simp [tagOption, pendingAddresses, h]

private def blockAddresses (shape : Nat × Nat) : Word :=
  AddressBlock.addresses (shape.2, unary shape.1)

private theorem readBlock_list (shape : List (Nat × Nat)) (store tail : Word) :
    readList (readAddressBlock store) shape.length
      (shape.flatMap (fun p => unary p.1 ++ unary p.2) ++ tail) =
      some (shape.map blockAddresses, tail) := by
  induction shape with
  | nil => rfl
  | cons p ps ih =>
    simp [readList, readAddressBlock, List.append_assoc, readUnary_encode, blockAddresses, ih]

private theorem reports_encodeShape (shape : List (Nat × Nat)) :
    reports (encodeShape shape) =
      some (unary shape.length, recordStream (shape.map blockAddresses)) := by
  let write := fun p : Nat × Nat => unary p.1 ++ unary p.2
  have hr := readBlock_list shape (unary shape.length) []
  simp only [List.append_nil] at hr
  change readList (readAddressBlock (unary shape.length)) shape.length (shape.flatMap write) =
    some (shape.map blockAddresses, []) at hr
  have h := readUnary_encode shape.length (shape.flatMap write)
  unfold reports TableScan.collect DomainHeader.unaryPrefix encodeShape encodeList
  simp [write, h, hr]

theorem pendingAddresses_encodeShape (shape : List (Nat × Nat)) :
    pendingAddresses (encodeShape shape) =
      some (encodeList (fun p : Nat × Nat => unary p.1 ++ unary p.2) (scalarAddresses shape)) := by
  have hflatten : flattenReports (unary shape.length, recordStream (shape.map blockAddresses)) =
      (shape.map blockAddresses).flatten := by
    have hw : unary shape.length ++ recordStream (shape.map blockAddresses) =
        FrameWordScansSpec.writeCounted (shape.map blockAddresses) := by
      simp [FrameWordScansSpec.writeCounted, recordStream]
    unfold flattenReports
    dsimp only
    rw [hw, CountedRecords.flatten_writeCounted]
    change ((readUnary (unary (shape.map blockAddresses).length ++
      (shape.map blockAddresses).flatten)).map Prod.snd).getD [] = _
    rw [readUnary_encode]
    rfl
  have hblocks :
      (shape.map blockAddresses).flatten =
        (scalarAddresses shape).flatMap (fun p : Nat × Nat => unary p.1 ++ unary p.2) := by
    simp only [scalarAddresses, List.flatMap_assoc, List.flatten_eq_flatMap, List.flatMap_map]
    congr 1
  simp only [pendingAddresses, reports_encodeShape, Option.map_some, hflatten, hblocks]
  have ht := ProjectionFields.headerTally_list Prod.fst Prod.snd shape
  change ProjectionFields.headerTally (encodeShape shape) = _ at ht
  rw [ht, ← scalarAddresses_length]
  rfl

theorem pendingAddresses_encodeSpace (P : PrimeSpace) :
    pendingAddresses (encodeSpace P) =
      some (encodeList encodeCoordinate (MembershipQuerySpec.coordinates P)) := by
  rw [← encodeShape_spaceShape, pendingAddresses_encodeShape, scalarAddresses_spaceShape]
  simp only [encodeList, List.length_map, List.flatMap_map]
  rfl

private theorem readBlock_layout {store input report tail : Word}
    (h : readAddressBlock store input = some (report, tail)) :
    ∃ b : Nat × Nat, input = (unary b.1 ++ unary b.2) ++ tail := by
  obtain ⟨⟨p, mid⟩, hp, hd⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, rest⟩, hr, he⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  refine ⟨(p, d), ?_⟩
  rw [readUnary_exact.mp hp, readUnary_exact.mp hr, List.append_assoc]

private theorem readBlocks_layout {store : Word} {n : Nat} {input : Word}
    {reports : List Word} {tail : Word}
    (h : readList (readAddressBlock store) n input = some (reports, tail)) :
    ∃ blocks : List (Nat × Nat), blocks.length = n ∧
      input = blocks.flatMap (fun b => unary b.1 ++ unary b.2) ++ tail := by
  induction n generalizing input reports tail with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    change ((readAddressBlock store input).bind fun p =>
      (readList (readAddressBlock store) n p.2).bind fun q => some (p.1 :: q.1, q.2)) = _ at h
    obtain ⟨⟨report, mid⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, rest⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨block, hblock⟩ := readBlock_layout hfirst
    change readList (readAddressBlock store) n mid = some (out, rest) at hn
    obtain ⟨blocks, hlen, hrest⟩ := ih hn
    refine ⟨block :: blocks, by simp [hlen], ?_⟩
    simp only [hblock, hrest, List.flatMap_cons, List.append_assoc]

/-- Every successful scan consumed the complete counted sequence of unary block pairs. -/
theorem pendingAddresses_success_layout {input pending : Word}
    (h : pendingAddresses input = some pending) :
    ∃ blocks : List (Nat × Nat), input = encodeShape blocks ∧
      pending = encodeList (fun b : Nat × Nat => unary b.1 ++ unary b.2) (scalarAddresses blocks) := by
  obtain ⟨report, hreport, _⟩ := Option.map_eq_some_iff.mp h
  generalize hstore : DomainHeader.unaryPrefix input = store at hreport
  simp only [reports, hstore, TableScan.collect, Option.bind_eq_bind, Option.bind_some] at hreport
  obtain ⟨⟨n, unread⟩, hn, hrest⟩ := Option.bind_eq_some_iff.mp hreport
  obtain ⟨⟨reports, tail⟩, hread, hend⟩ := Option.bind_eq_some_iff.mp hrest
  have ht : tail = [] := by cases tail <;> first | rfl | contradiction
  subst tail
  change readList (readAddressBlock store) n unread = some (reports, []) at hread
  obtain ⟨blocks, hlen, hbody⟩ := readBlocks_layout hread
  have hi : input = encodeShape blocks := by
    rw [readUnary_exact.mp hn, hbody, List.append_nil, ← hlen]
    rfl
  refine ⟨blocks, hi, ?_⟩
  rw [hi, pendingAddresses_encodeShape] at h
  exact (Option.some.inj h).symm


theorem pendingAddresses_length_bound :
    ∃ bound : Polynomial Nat, ∀ w, (tagOption (pendingAddresses w)).length ≤ bound.eval w.length :=
  FrameWordScans.encodedOutputSize pendingAddresses_time

end PendingAddresses

end AddressLayout

def setSelected (ds : List (Nat × Nat)) (address : Nat × Nat) (mask : Word) : Word :=
  (scalarAddresses ds).zipWith (fun a b => (a == address) || b) mask

theorem setSelected_encodeSelected (P : PrimeSpace) (c : P.Coordinate) (free : Finset P.Coordinate) :
    setSelected (spaceShape P) (coordinateAddress c) (encodeSelected P free) =
      encodeSelected P (insert c free) := by
  simp only [setSelected, scalarAddresses_spaceShape, encodeSelected, List.zipWith_map,
    List.zipWith_self]
  apply List.map_congr_left
  intro a _
  by_cases h : a = c
  · simp [h]
  · have ha : coordinateAddress a ≠ coordinateAddress c :=
      fun e => h (coordinateAddress_injective P e)
    simp [h, beq_eq_false_iff_ne.mpr ha]

theorem encodeSelected_empty (P : PrimeSpace) :
    encodeSelected P ∅ = List.replicate (scalarAddresses (spaceShape P)).length false := by
  simp [encodeSelected, scalarAddresses_spaceShape]

theorem encodeVector_emptyProjection (P : PrimeSpace)
    (x : (projectionSpace P ∅).Point) : encodeVector x = [] := by
  unfold encodeVector
  apply List.flatMap_eq_nil_iff.mpr
  intro p _
  apply List.flatMap_eq_nil_iff.mpr
  intro i _
  have hn : ¬ 0 < (projectionSpace P ∅).dimension p := by simp [blockCoordinates]
  exact (hn (Nat.zero_lt_of_lt i.isLt)).elim

private theorem encodeShape_cons_length (p n : Nat) (ds : List (Nat × Nat)) :
    (encodeShape ((p, n) :: ds)).length = (encodeShape ds).length + p + n + 3 := by
  simp [encodeShape, encodeList, TimeModelSpec.unary]
  omega

theorem encodeShape_projectShape_length_le (ds : List (Nat × Nat)) (mask : Word) :
    (encodeShape (projectShape ds mask)).length ≤ (encodeShape ds).length := by
  induction ds generalizing mask with
  | nil => rfl
  | cons b ds ih =>
    obtain ⟨p, n⟩ := b
    simp only [projectShape, encodeShape_cons_length]
    have hn : (mask.take n).count true ≤ n :=
      (List.count_le_length ..).trans (List.length_take_le n mask)
    have h := ih (mask.drop n)
    omega

theorem encodeSpace_projection_length_le (P : PrimeSpace) (s : Finset P.Coordinate) :
    (encodeSpace (projectionSpace P s)).length ≤ (encodeSpace P).length := by
  simpa only [projectShape_encodeSelected, encodeShape_spaceShape] using
    encodeShape_projectShape_length_le (spaceShape P) (encodeSelected P s)

namespace MaskPrefix

open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime)
open Turing
open FrameWordScansSpec
open Function (update)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

/-- Consume exactly the indicated number of mask bits and count selections. -/
def count : Nat → Word → Option (Nat × Word)
  | 0, input => some (0, input)
  | _ + 1, [] => none
  | n + 1, b :: input =>
    (count n input).map (fun (k, tail) => (k + if b then 1 else 0, tail))

def countInput (input : Word) : Option (Word × Word) := do
  let (n, mask) ← readUnary input
  let (k, rest) ← count n mask
  return (unary k, rest)

theorem count_append (front tail : Word) :
    count front.length (front ++ tail) = some (front.count true, tail) := by
  induction front with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [count, ih]

open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem countInput_encode (bits tail : Word) :
    countInput (unary bits.length ++ bits ++ tail) = some (unary (bits.count true), tail) := by
  simp only [List.append_assoc, countInput, readUnary_encode, count_append, Option.bind_some,
    Option.bind_eq_bind]
  rfl

theorem countInput_take {n : Nat} {mask : Word} (valid : n ≤ mask.length) :
    countInput (unary n ++ mask) =
      some (unary ((mask.take n).count true), mask.drop n) := by
  have hn : (mask.take n).length = n := List.length_take_of_le valid
  simpa only [hn, List.append_assoc, List.take_append_drop] using
    countInput_encode (mask.take n) (mask.drop n)

private theorem count_length {n : Nat} {mask : Word} {answer : Nat × Word}
    (h : count n mask = some answer) : n ≤ mask.length := by
  induction n generalizing mask answer with
  | zero => omega
  | succ n ih =>
    cases mask with
    | nil => simp [count] at h
    | cons bit tail =>
      obtain ⟨next, hn, _⟩ := Option.map_eq_some_iff.mp h
      exact Nat.succ_le_succ (ih hn)

theorem countInput_exact {input hits tail : Word}
    (h : countInput input = some (hits, tail)) :
    ∃ n mask, input = unary n ++ mask ∧ n ≤ mask.length ∧
      hits = unary ((mask.take n).count true) ∧ tail = mask.drop n := by
  obtain ⟨⟨n, mask⟩, hr, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨answer, ha, _⟩ := Option.bind_eq_some_iff.mp hbody
  have hn := count_length ha
  have hi := readUnary_exact.mp hr
  have ht := countInput_take hn
  rw [hi, ht] at h
  exact ⟨n, mask, hi, hn, congrArg Prod.fst (Option.some.inj h).symm,
    congrArg Prod.snd (Option.some.inj h).symm⟩

private inductive Stack
  | input | remaining | hits | buffer | output
  deriving DecidableEq, Fintype

private inductive Label
  | entry | more | loop | bit | hit | delimiter | reverse | restore | separator | encode
  | success | clearCount | clearHits | halt
  deriving DecidableEq, Fintype

private def code : Label → Instruction Stack Label
  | .entry => .pop .input (unaryNext .more .loop .clearCount)
  | .more => .push .remaining true .entry
  | .loop => .pop .remaining (unaryNext .bit .clearCount .delimiter)
  | .bit => .pop .input (unaryNext .hit .loop .clearCount)
  | .hit => .push .hits true .loop
  | .delimiter => .push .hits false .reverse
  | .reverse => .transfer .input .buffer (by decide) .restore
  | .restore => .transfer .buffer .output (by decide) .separator
  | .separator => .push .output false .encode
  | .encode => .tagTransfer .hits .output (by decide) .success
  | .success => .push .output true .halt
  | .clearCount => .discard .remaining .clearHits
  | .clearHits => .discard .hits .halt
  | .halt => .stop

private def stock (input remain hits buffer out : Word) : Stack → Word
  | .input => input
  | .remaining => remain
  | .hits => hits
  | .buffer => buffer
  | .output => out

@[local simp] private theorem setInput (i r h b o x : Word) :
    update (stock i r h b o) .input x = stock x r h b o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setRemain (i r h b o x : Word) :
    update (stock i r h b o) .remaining x = stock i x h b o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setHits (i r h b o x : Word) :
    update (stock i r h b o) .hits x = stock i r x b o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setBuffer (i r h b o x : Word) :
    update (stock i r h b o) .buffer x = stock i r h x o := by
  funext k; cases k <;> rfl

@[local simp] private theorem setOutput (i r h b o x : Word) :
    update (stock i r h b o) .output x = stock i r h b x := by
  funext k; cases k <;> rfl

private abbrev atLabel (l : Label) (r : Option Bool) (i c h b o : Word) : Config Stack Label :=
  ⟨some l, r, stock i c h b o⟩

private abbrev finished (out : Word) : Config Stack Label :=
  ⟨none, none, stock [] [] [] [] out⟩

private theorem reject (r h : Word) :
    Runs code (atLabel .clearCount none [] r h [] []) (finished []) (r.length + h.length + 3) := by
  have h₁ := discard_runs code .clearCount .clearHits .remaining rfl (stock [] r h [] []) none
  have h₂ := discard_runs code .clearHits .halt .hits rfl (stock [] [] h [] []) none
  have hh : ExactRuns code (atLabel .halt none [] [] [] [] []) (finished []) 1 := ExactRuns.one rfl
  simp only [stock, setRemain, setHits] at h₁ h₂
  exact ((h₁.append h₂).append hh).bounded (by omega)

private theorem accept (input : Word) (a : Nat) :
    Runs code (atLabel .delimiter none input [] (List.replicate a true) [] [])
      (finished (optionalPair (some (unary a, input)))) (2 * input.length + a + 8) := by
  let acc := false :: List.replicate a true
  have h₁ : ExactRuns code
      (atLabel .delimiter none input [] (List.replicate a true) [] [])
      (atLabel .reverse none input [] acc [] []) 1 :=
    ExactRuns.one (by simp [compile, code, stock, acc])
  have h₂ := transfer_runs code .reverse .restore .input .buffer (by decide) rfl
    (stock input [] acc [] []) none
  have h₃ := transfer_runs code .restore .separator .buffer .output (by decide) rfl
    (stock [] [] acc input.reverse []) none
  have h₄ : ExactRuns code (atLabel .separator none [] [] acc [] input)
      (atLabel .encode none [] [] acc [] (false :: input)) 1 :=
    ExactRuns.one (by simp [compile, code, stock])
  have h₅ := tagTransfer_runs code .encode .success .hits .output (by decide) rfl
    (stock [] [] acc [] (false :: input)) none
  have hr : acc.reverse = unary a := by
    simp [acc, unary, List.reverse_cons]
  simp only [stock, setInput, setBuffer, setOutput, setHits, List.append_nil, List.reverse_reverse,
    hr] at h₂ h₃ h₅
  change ExactRuns code (atLabel .encode none [] [] acc [] (false :: input))
    (atLabel .success none [] [] [] [] (separatePair (unary a, input))) (acc.length + 1) at h₅
  have h₆ : ExactRuns code (atLabel .success none [] [] [] [] (separatePair (unary a, input)))
      (atLabel .halt none [] [] [] [] (true :: separatePair (unary a, input))) 1 :=
    ExactRuns.one (by simp [compile, code, stock])
  have h₇ : ExactRuns code (atLabel .halt none [] [] [] [] (true :: separatePair (unary a, input)))
      (finished (optionalPair (some (unary a, input)))) 1 := ExactRuns.one rfl
  refine ((((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆).append h₇).bounded ?_
  simp [acc]
  omega

private def output (a : Nat) (value : Option (Nat × Word)) : Word :=
  optionalPair (value.map (fun (k, rest) => (unary (a + k), rest)))

private theorem scan (n : Nat) (input : Word) (a : Nat) (reg : Option Bool) :
    Runs code (atLabel .loop reg input (List.replicate n true) (List.replicate a true) [] [])
      (finished (output a (count n input))) (5 * input.length + 2 * n + 2 * a + 12) := by
  induction n generalizing input a reg with
  | zero =>
    have h : Runs code (atLabel .loop reg input [] (List.replicate a true) [] [])
        (atLabel .delimiter none input [] (List.replicate a true) [] []) 1 :=
      Runs.one (by simp [compile, code, stock, unaryNext])
    simpa only [count, output, Option.map_some, Nat.add_zero, List.replicate_zero] using
      (h.append (accept input a)).mono (m := 5 * input.length + 2 * 0 + 2 * a + 12) (by omega)
  | succ n ih =>
    let remain := List.replicate n true
    let hits := List.replicate a true
    have h : Runs code (atLabel .loop reg input (true :: remain) hits [] [])
        (atLabel .bit (some true) input remain hits [] []) 1 :=
      Runs.one (by simp [compile, code, stock, unaryNext])
    cases input with
    | nil =>
      have hb : Runs code (atLabel .bit (some true) [] remain hits [] [])
          (atLabel .clearCount none [] remain hits [] []) 1 :=
        Runs.one (by simp [compile, code, stock, unaryNext])
      simp only [List.replicate_succ, count, output, Option.map_none, optionalPair, List.length_nil]
      exact ((h.append hb).append (reject remain hits)).mono
        (by simp only [remain, hits, List.length_replicate]; omega)
    | cons bit tail =>
      have expected : output a (count (n+1) (bit :: tail)) =
          output (a + if bit then 1 else 0) (count n tail) := by
        cases hc : count n tail with
        | none => simp [output, count, hc]
        | some v =>
          obtain ⟨k, r⟩ := v
          cases bit <;> simp [output, count, hc, Nat.add_right_comm, Nat.add_assoc]
      rw [expected, List.replicate_succ]
      cases bit
      · have hb : Runs code (atLabel .bit (some true) (false :: tail) remain hits [] [])
            (atLabel .loop (some false) tail remain hits [] []) 1 :=
          Runs.one (by simp [compile, code, stock, unaryNext])
        simp only [Bool.false_eq_true, ite_false, Nat.add_zero, List.length_cons]
        exact ((h.append hb).append (ih tail a (some false))).mono (by omega)
      · have hb : Runs code (atLabel .bit (some true) (true :: tail) remain hits [] [])
            (atLabel .hit (some true) tail remain hits [] []) 1 :=
          Runs.one (by simp [compile, code, stock, unaryNext])
        have hc : Runs code (atLabel .hit (some true) tail remain hits [] [])
            (atLabel .loop (some true) tail remain (true :: hits) [] []) 1 :=
          Runs.one (by simp [compile, code, stock])
        simp only [ite_true, List.length_cons]
        have hfull := ih tail (a + 1) (some true)
        rw [List.replicate_succ] at hfull
        exact (((h.append hb).append hc).append hfull).mono (by omega)

private theorem allRuns (input : Word) :
    Runs code (atLabel .entry none input [] [] [] [])
      (finished (optionalPair (countInput input))) (12 * input.length + 16) := by
  have h := readUnary_runs code .input .remaining (by decide)
    .entry .more .loop .clearCount rfl rfl (stock input [] [] [] []) none input
  cases hread : readUnary input with
  | none =>
    simp only [hread, stock, setInput, setRemain, List.append_nil] at h
    simp only [countInput, hread, Option.bind_eq_bind, Option.bind_none, optionalPair]
    exact (h.append (reject (List.replicate input.length true) [])).mono
      (by simp only [List.length_replicate, List.length_nil]; omega)
  | some rec =>
    obtain ⟨n, mask⟩ := rec
    simp only [hread, stock, setInput, setRemain, List.append_nil] at h
    have hlen := congrArg List.length (readUnary_exact.mp hread)
    simp only [unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hlen
    have next := (h.append (scan n mask 0 (some false))).mono
      (m := 12 * input.length + 16) (by omega)
    have eq : output 0 (count n mask) = optionalPair (countInput input) := by
      cases hc : count n mask with
      | none => simp [output, countInput, hread, hc]
      | some val => obtain ⟨k, rest⟩ := val; simp [output, countInput, hread, hc]
    simpa only [eq] using next

/-- Count the selected bits in a block and retain the complete remaining mask.
Both exhaustion paths have checked linear-time finite-alphabet executions. -/
theorem countInput_time : polyTime id id (optionalPair ∘ countInput) := by
  let tm := machine code .input .output .entry
  apply words_polyTime_of_runs code .input .output .entry (C 12 * X + C 16)
  intro input
  have hi : initList tm input = atLabel .entry none input [] [] [] [] := by
    unfold initList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  have ho (out : Word) : haltList tm out = finished out := by
    unfold haltList
    congr 1
    funext k
    change Stack at k
    cases k <;> rfl
  rw [hi, ho]
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Function.comp_apply] using allRuns input

end MaskPrefix
section SetMaskBit

open TimeModelSpec (Word unary pairWords unpairWords polyTime optionalPair separatePair)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open AffineRecoveryWordsSpec (tagOption)

open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Set one indexed selection bit. The index is unary and precedes the
selection mask. A short mask gives the missing-result word. -/
def setMaskBit (input : Word) : Option Word := do
  let (front, back) ← unpairWords input
  let _ :: tail := back | none
  return front ++ true :: tail

private def setHead : Word → Option Word
  | [] => none
  | _ :: tail => some (true :: tail)

private theorem setHead_time : polyTime id tagOption setHead := by
  let pick : Word → Option Word
    | [_] => some [true]
    | _ => none
  have h := BoundedPrefix.time 1 1 pick (fun w out _ hw => by
    cases w with
    | nil => simp [pick] at hw
    | cons b bs =>
      cases bs with
      | nil =>
        change some [true] = some out at hw
        cases hw
        decide
      | cons c cs => simp [pick] at hw)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases w <;> rfl

private theorem rawSetMask_time :
    polyTime separatePair tagOption (fun p : Word × Word =>
      (setHead p.2).map (fun back => p.1 ++ back)) := by
  let intermediate (p : Word × Option Word) :=
    separatePair (p.1, FrameEncodingSpec.frameReply p.2)
  have setHeadWord : polyTime id id (tagOption ∘ setHead) :=
    RetainedPair.reencode (id : Word → Word) (eb := tagOption) (ed := id)
      (fun _ => rfl) (fun _ => rfl) setHead_time
  have hhead : polyTime separatePair intermediate (fun p => (p.1, setHead p.2)) := by
    apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
      (RetainedPair.mapRight false setHeadWord)
    intro p
    cases h : setHead p.2 <;>
      simp [intermediate, RetainedPair.nextArgument, Function.comp_apply, h, tagOption,
        FrameEncodingSpec.frameReply]
  have hp : polyTime intermediate optionalPair (fun p : Word × Option Word =>
      p.2.map fun back => (p.1, back)) := by
    simpa only [intermediate, Option.map_id, id_eq] using RetainedPair.promoteEncodedTime (id : Word → Word)
  have htag : polyTime id id (fun w : Word => true :: w) := TableReplyParts.prependTime [true]
  have hjoin : polyTime optionalPair tagOption
      (fun p : Option (Word × Word) => p.map fun a => a.1 ++ a.2) := by
    have h := RetainedPair.runOptional (polyTime_comp RetainedPair.concatTime htag)
    apply RetainedPair.reencode (id : Option (Word × Word) → _) (eb := id) ?_ ?_ h
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  have h := polyTime_comp (polyTime_comp hhead hp) hjoin
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hs : setHead p.2 <;> simp [Function.comp_apply, hs]

theorem setMaskBit_time : polyTime id tagOption setMaskBit := by
  have h := RetainedPair.runOptional rawSetMask_time
  have hl : polyTime optionalPair tagOption
      (fun p : Option (Word × Word) => p.bind (fun q => (setHead q.2).map (fun back => q.1 ++ back))) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) (eb := id) ?_ ?_ h
    · intro p
      cases p <;> rfl
    · intro p
      cases p with
      | none => rfl
      | some q => cases q.2 <;> rfl
  have h := polyTime_comp CSP.unpairWords_polyTime hl
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases h : unpairWords w with
  | none => simp [setMaskBit, h]
  | some q =>
    obtain ⟨front, back⟩ := q
    cases back <;> simp [setMaskBit, h, setHead]

theorem setMaskBit_encode (front tail : Word) (b : Bool) :
    setMaskBit (unary front.length ++ (front ++ b :: tail)) = some (front ++ true :: tail) := by
  have h : unary front.length ++ (front ++ b :: tail) = pairWords front (b :: tail) := by
    simp [TimeModelSpec.unary, TimeModelSpec.pairWords, List.append_assoc]
  simp [setMaskBit, h, CSP.unpairWords_pair]

theorem setMaskBit_index (bits : Word) (i : Nat) (hi : i < bits.length) :
    setMaskBit (unary i ++ bits) = some (bits.set i true) := by
  have hlen : (bits.take i).length = i := by simp [Nat.min_eq_left hi.le]
  cases hd : bits.drop i with
  | nil =>
    have hb := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at hb
    omega
  | cons b tail =>
    have hw : bits.take i ++ b :: tail = bits := by rw [← hd, List.take_append_drop]
    have harg : unary i ++ bits = unary (bits.take i).length ++ (bits.take i ++ b :: tail) := by
      rw [hlen, hw]
    rw [harg, setMaskBit_encode, List.set_eq_take_append_cons_drop]
    simp only [hi, ite_true]
    have ht : bits.drop (i + 1) = tail := by
      rw [← List.drop_drop, hd]
      rfl
    rw [ht]

theorem setMaskBit_length {input mask : Word} (h : setMaskBit input = some mask) :
    mask.length ≤ input.length := by
  obtain ⟨⟨front, back⟩, hu, hbody⟩ := Option.bind_eq_some_iff.mp h
  have hi := (TopicsUA.CSP.unpairWords_exact _ _ _).mp hu
  cases back with
  | nil => simp at hbody
  | cons bit tail =>
    have hm : mask = front ++ true :: tail := by simpa using hbody.symm
    rw [hm, ← hi, TopicsUA.CSP.pairWords_length]
    simp only [List.length_append, List.length_cons]
    omega

private theorem zip_select_eq_set {α : Type} [DecidableEq α] (address : α)
    (as : List α) (bits : Word) (hn : as.Nodup) (hlen : bits.length = as.length) :
    as.zipWith (fun a b => (a == address) || b) bits = bits.set (as.idxOf address) true := by
  induction as generalizing bits with
  | nil =>
    have hb : bits = [] := List.length_eq_zero_iff.mp hlen
    subst bits
    rfl
  | cons a as ih =>
    cases bits with
    | nil => simp at hlen
    | cons bit bs =>
      have ht : bs.length = as.length := by simpa using hlen
      have he := ih bs (List.nodup_cons.mp hn).2 ht
      by_cases h : a = address
      · subst a
        rw [List.zipWith_cons_cons, beq_self_eq_true, Bool.true_or, List.idxOf_cons_self,
          List.set_cons_zero, he]
        have hn' := (List.nodup_cons.mp hn).1
        rw [List.idxOf_eq_length hn', List.set_eq_of_length_le ht.le]
      · rw [List.zipWith_cons_cons, beq_eq_false_iff_ne.mpr h, Bool.false_or,
          List.idxOf_cons_ne _ h, List.set_cons_succ, he]

open Affine
open FieldArithmeticSpec (encodeSelected)
open private MembershipQuery.mem_coordinates MembershipQuery.coordinates_nodup
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.MembershipQueries

theorem setMaskBit_selected (P : PrimeSpace) (c : P.Coordinate) (free : Finset P.Coordinate) :
    setMaskBit (unary ((scalarAddresses (spaceShape P)).idxOf (coordinateAddress c)) ++
        encodeSelected P free) = some (encodeSelected P (insert c free)) := by
  let addresses := scalarAddresses (spaceShape P)
  let mask := encodeSelected P free
  have hn : addresses.Nodup := by
    unfold addresses
    rw [scalarAddresses_spaceShape]
    exact (MembershipQuery.coordinates_nodup P).map (coordinateAddress_injective P)
  have hmem : coordinateAddress c ∈ addresses := by
    unfold addresses
    rw [scalarAddresses_spaceShape]
    exact List.mem_map_of_mem (MembershipQuery.mem_coordinates c)
  have hm : mask.length = addresses.length := by simp [mask, addresses, scalarAddresses_spaceShape, encodeSelected]
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [← hm] at hlt
  rw [setMaskBit_index _ _ hlt]
  have hEq : setSelected (spaceShape P) (coordinateAddress c) mask =
      mask.set (addresses.idxOf (coordinateAddress c)) true :=
    zip_select_eq_set _ addresses mask hn hm
  rw [← hEq, setSelected_encodeSelected]

end SetMaskBit


section Compression

open TimeModelSpec (pairWords unpairWords readUnary optionalPair separatePair polyTime)
open AffineRecoveryWordsSpec (tagOption)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open Polynomial (X)
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.first_time ProjectionFields.second_time ProjectionFields.pair_time
  ProjectionFields.append_time ProjectionFields.composeOption_time ProjectionFields.withLeft_time
  ProjectionFields.unaryRead_time ProjectionFields.encode_value_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

/-- The accumulator, unread mask, and unread header, in that order. -/
private abbrev CompressionState := (Word × Word) × Word

private def compressionStateWord : CompressionState → Word :=
  ProjectionFields.productWord separatePair id

private def compressionResult : Option CompressionState → Word :=
  ProjectionFields.resultWord compressionStateWord

private def readBlock (input : Word) : Option (Nat × Nat × Word) :=
  (readUnary input).bind (fun a => (readUnary a.2).map (Prod.mk a.1))

private def blockWord : Nat × Nat × Word → Word :=
  ProjectionFields.productWord unary (ProjectionFields.productWord unary id)

private theorem readBlock_time : polyTime id (ProjectionFields.resultWord blockWord) readBlock := by
  have h := ProjectionFields.withLeft_time (ProjectionFields.first_time unary id)
    (polyTime_comp (ProjectionFields.second_time unary id) ProjectionFields.unaryRead_time)
  exact polyTime_comp ProjectionFields.unaryRead_time (ProjectionFields.composeOption_time h)

private abbrev CountArguments := (Word × Word) × (Nat × Nat × Word)
private abbrev CountOutcome := (Word × Nat × Word) × (Word × Word)

private def countArgumentsWord : CountArguments → Word := ProjectionFields.productWord separatePair blockWord
private def countOutcomeWord : CountOutcome → Word := ProjectionFields.productWord
  (ProjectionFields.productWord id (ProjectionFields.productWord unary id)) separatePair

private def countBlock (q : CountArguments) : Option CountOutcome :=
  (MaskPrefix.countInput (unary q.2.2.1 ++ q.1.2)).map
    (Prod.mk (q.1.1, q.2.1, q.2.2.2))

private theorem countBlock_time :
    polyTime countArgumentsWord (ProjectionFields.resultWord countOutcomeWord) countBlock := by
  have pair := ProjectionFields.first_time separatePair blockWord
  have block := ProjectionFields.second_time separatePair blockWord
  have out := polyTime_comp pair (ProjectionFields.first_time (id : Word → Word) (id : Word → Word))
  have mask := polyTime_comp pair (ProjectionFields.second_time (id : Word → Word) (id : Word → Word))
  have prime := polyTime_comp block (ProjectionFields.first_time unary (ProjectionFields.productWord unary id))
  have tail := polyTime_comp block (ProjectionFields.second_time unary (ProjectionFields.productWord unary id))
  have dimension := polyTime_comp tail (ProjectionFields.first_time unary id)
  have header := polyTime_comp tail (ProjectionFields.second_time unary id)
  have argument := ProjectionFields.append_time (ProjectionFields.encode_value_time dimension) mask
  have saved := ProjectionFields.pair_time out (ProjectionFields.pair_time prime header)
  have count : polyTime id (ProjectionFields.resultWord separatePair) MaskPrefix.countInput := by
    apply RetainedPair.reencode (eb := (id : Word → Word))
      (id : Word → Word) (fun _ => rfl) ?_ MaskPrefix.countInput_time
    intro input
    change ProjectionFields.resultWord separatePair (MaskPrefix.countInput input) =
      optionalPair (MaskPrefix.countInput input)
    cases MaskPrefix.countInput input <;> rfl
  exact ProjectionFields.withLeft_time saved (polyTime_comp argument count)

private def addBlock (q : CountOutcome) : CompressionState :=
  ((q.1.1 ++ unary q.1.2.1 ++ q.2.1, q.2.2), q.1.2.2)

private theorem addBlock_time : polyTime countOutcomeWord compressionStateWord addBlock := by
  let savedWord := ProjectionFields.productWord (id : Word → Word) (ProjectionFields.productWord unary id)
  have saved := ProjectionFields.first_time savedWord separatePair
  have counted := ProjectionFields.second_time savedWord separatePair
  have out := polyTime_comp saved (ProjectionFields.first_time (id : Word → Word) (ProjectionFields.productWord unary id))
  have info := polyTime_comp saved (ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord unary id))
  have prime := polyTime_comp info (ProjectionFields.first_time unary id)
  have header := polyTime_comp info (ProjectionFields.second_time unary id)
  have hits := polyTime_comp counted (ProjectionFields.first_time (id : Word → Word) (id : Word → Word))
  have mask := polyTime_comp counted (ProjectionFields.second_time (id : Word → Word) (id : Word → Word))
  have labeled := ProjectionFields.append_time out (ProjectionFields.encode_value_time prime)
  exact ProjectionFields.pair_time
    (ProjectionFields.pair_time (ProjectionFields.append_time labeled hits) mask) header

private def compressBlock (v : CompressionState) : Option CompressionState :=
  (((readBlock v.2).map (Prod.mk v.1)).bind countBlock).map addBlock

private theorem compressBlock_time :
    polyTime compressionStateWord compressionResult compressBlock := by
  have hread := ProjectionFields.withLeft_time (ProjectionFields.first_time separatePair (id : Word → Word))
    (polyTime_comp (ProjectionFields.second_time separatePair (id : Word → Word)) readBlock_time)
  have hcount := ProjectionFields.composeOption_time countBlock_time
  have hadd := RetainedPair.mapOptionalTime addBlock_time
  exact polyTime_comp (polyTime_comp hread hcount) hadd

private def compressionStep (s : Option CompressionState) : Option CompressionState :=
  s.bind compressBlock

private theorem compressionStep_time :
    polyTime compressionResult compressionResult compressionStep :=
  ProjectionFields.composeOption_time compressBlock_time

private theorem compressBlock_consumes {p q : CompressionState} (h : compressBlock p = some q) :
    ∃ label d : Nat,
      p.2 = unary label ++ unary d ++ q.2 ∧
      p.1.2.length = d + q.1.2.length ∧
      q.1.1.length ≤ p.1.1.length + label + d + 2 := by
  obtain ⟨⟨out, mask⟩, header⟩ := p
  obtain ⟨result, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨stage, hstage, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨label, d, tail⟩, hblock, rfl⟩ := Option.map_eq_some_iff.mp hstage
  obtain ⟨⟨label', rest⟩, hp, hrest⟩ := Option.bind_eq_some_iff.mp hblock
  obtain ⟨⟨d', suffix⟩, hd, he⟩ := Option.map_eq_some_iff.mp hrest
  change (label', d', suffix) = (label, d, tail) at he
  obtain ⟨⟨hits, remaining⟩, hcount, rfl⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨k, bits, hinput, hwidth, hhits, hremaining⟩ := MaskPrefix.countInput_exact hcount
  have e : some (d, mask) = some (k, bits) :=
    (readUnary_encode d mask).symm.trans (hinput ▸ readUnary_encode k bits)
  have hpair := Prod.mk.inj (Option.some.inj e)
  rcases hpair with ⟨hk, hb⟩
  subst k
  subst bits
  refine ⟨label, d, ?_, ?_, ?_⟩
  · change header = unary label ++ unary d ++ tail
    change readUnary header = some (label', rest) at hp
    change readUnary rest = some (d', suffix) at hd
    rw [readUnary_exact.mp hp, readUnary_exact.mp hd]
    simpa only [List.append_assoc] using
      congrArg (fun x : Nat × Nat × Word => unary x.1 ++ unary x.2.1 ++ x.2.2) he
  · change mask.length = d + remaining.length
    simp only [hremaining, List.length_drop]
    omega
  · have hle := (List.count_le_length (a := true) (l := mask.take d)).trans
      (List.length_take_le d mask)
    change (out ++ unary label ++ hits).length ≤ out.length + label + d + 2
    simp only [hhits, List.length_append, unary, List.length_replicate, List.length_singleton]
    omega

private def compressionMass : Option CompressionState → Nat
  | none => 0
  | some ((out, mask), header) => out.length + mask.length + header.length

private theorem compressionStep_mass (s : Option CompressionState) :
    compressionMass (compressionStep s) ≤ compressionMass s := by
  cases s with
  | none => rfl
  | some p =>
    cases h : compressBlock p with
    | none => simp [compressionStep, compressionMass, h]
    | some q =>
      obtain ⟨label, d, hp, hm, ho⟩ := compressBlock_consumes h
      obtain ⟨⟨out, mask⟩, header⟩ := p
      obtain ⟨⟨out', mask'⟩, header'⟩ := q
      simp only [compressionStep, Option.bind_some, h, compressionMass]
      change header = unary label ++ unary d ++ header' at hp
      change mask.length = d + mask'.length at hm
      change out'.length ≤ out.length + label + d + 2 at ho
      rw [hp]
      simp only [List.length_append, unary, List.length_replicate, List.length_singleton]
      omega

private theorem compressionResult_length (s : Option CompressionState) :
    compressionMass s ≤ (compressionResult s).length ∧
    (compressionResult s).length ≤ 4 * compressionMass s + 4 := by
  rcases s with _ | ⟨⟨out, mask⟩, header⟩
  · decide
  simp only [compressionResult, ProjectionFields.resultWord, compressionStateWord,
    ProjectionFields.productWord, id_eq, Option.map_some, Option.getD_some,
    CSP.separatePair_length, List.length_cons, compressionMass]
  omega

private def compressionLoop (p : Nat × CompressionState) : Option CompressionState :=
  (compressionStep^[p.1]) (some p.2)

private def compressionLoopInput (p : Nat × CompressionState) : Word :=
  CountedWordLoop.encodeWith compressionResult (p.1, some p.2)

private theorem compressionLoop_time :
    polyTime compressionLoopInput compressionResult compressionLoop := by
  have h := CountedWordLoop.iterateEncodedTime compressionStep_time
    (Polynomial.C 4 * X + Polynomial.C 4) (by
      intro n w i hi
      clear hi
      have hm : compressionMass ((compressionStep^[i]) w) ≤ compressionMass w := by
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact (compressionStep_mass _).trans ih
      have hi := (compressionResult_length ((compressionStep^[i]) w)).2
      have hw := (compressionResult_length w).1
      simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        CountedWordLoop.encodeWith, List.length_append]
      omega)
  exact RetainedPair.reencode (fun p : Nat × CompressionState => (p.1, some p.2))
    (fun _ => rfl) (fun _ => rfl) h

private def initCompression (pair : Word × Word) : Option (Nat × CompressionState) :=
  (readUnary pair.1).map (fun a => (a.1, ((unary a.1, pair.2), a.2)))

private theorem initCompression_time :
    polyTime separatePair (ProjectionFields.resultWord compressionLoopInput) initCompression := by
  let parsed := ProjectionFields.productWord (id : Word → Word) (ProjectionFields.productWord unary id)
  let format : Word × (Nat × Word) → Nat × CompressionState :=
    fun p => (p.2.1, ((unary p.2.1, p.1), p.2.2))
  have mask := ProjectionFields.first_time (id : Word → Word) (ProjectionFields.productWord unary id)
  have header := ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord unary id)
  have count := polyTime_comp header (ProjectionFields.first_time unary (id : Word → Word))
  have tail := polyTime_comp header (ProjectionFields.second_time unary (id : Word → Word))
  have hformat : polyTime parsed compressionLoopInput format := by
    have countWord := ProjectionFields.encode_value_time count
    have packed := ProjectionFields.pair_time (ProjectionFields.pair_time countWord mask) tail
    have tagged : polyTime compressionStateWord id (fun p => true :: compressionStateWord p) :=
      RetainedPair.reencode compressionStateWord (fun _ => rfl) (fun _ => rfl)
        (TableReplyParts.prependTime [true])
    exact RetainedPair.reencode (eb := (id : Word → Word)) (id : Word × (Nat × Word) → _)
      (fun _ => rfl) (fun _ => rfl)
      (ProjectionFields.append_time countWord (polyTime_comp packed tagged))
  have h := polyTime_comp
    (ProjectionFields.withLeft_time (ProjectionFields.second_time (id : Word → Word) (id : Word → Word))
      (polyTime_comp (ProjectionFields.first_time (id : Word → Word) (id : Word → Word))
        ProjectionFields.unaryRead_time)) (RetainedPair.mapOptionalTime hformat)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro v
  simp only [ProjectionFields.resultWord, Function.comp_def, Option.map_map, format,
    initCompression, id_eq]

private def emptyGate (w : Word) : Word := if w.isEmpty then [true] else []

private theorem emptyGate_time : polyTime id id emptyGate := by
  refine ControlSummary.boundedLookup 0 emptyGate [] ?_ (fun _ => Or.inr rfl)
  intro input h
  cases input with
  | nil => simp at h
  | cons b bs => rfl

private def finishCompression (p : CompressionState) : Option Word :=
  if (p.1.2 ++ p.2).isEmpty then some p.1.1 else none

private theorem finishCompression_time :
    polyTime compressionStateWord tagOption finishCompression := by
  have saved := ProjectionFields.first_time separatePair (id : Word → Word)
  have out := polyTime_comp saved (ProjectionFields.first_time (id : Word → Word) (id : Word → Word))
  have mask := polyTime_comp saved (ProjectionFields.second_time (id : Word → Word) (id : Word → Word))
  have header := ProjectionFields.second_time separatePair (id : Word → Word)
  have gate := polyTime_comp (ProjectionFields.append_time mask header) emptyGate_time
  have emit := polyTime_comp out (TableReplyParts.prependTime [true])
  have select := polyTime_comp (ProjectionFields.pair_time emit gate) RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : CompressionState → CompressionState) (fun _ => rfl) ?_ select
  rintro ⟨⟨out, mask⟩, header⟩
  cases mask <;> cases header <;> rfl

/-- Consume the whole counted header and split the mask at every block boundary. -/
def projectHeaderWord (input : Word) : Option Word :=
  (((unpairWords input).bind initCompression).bind compressionLoop).bind finishCompression

theorem projectHeaderWord_time : polyTime id tagOption projectHeaderWord := by
  have hunpair : polyTime id (ProjectionFields.resultWord separatePair) unpairWords :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
      (fun w => by
        change ProjectionFields.resultWord separatePair (unpairWords w) = optionalPair (unpairWords w)
        cases unpairWords w <;> rfl) TopicsUA.CSP.unpairWords_polyTime
  exact polyTime_comp
    (polyTime_comp (polyTime_comp hunpair (ProjectionFields.composeOption_time initCompression_time))
      (ProjectionFields.composeOption_time compressionLoop_time)) (ProjectionFields.composeOption_time finishCompression_time)

theorem projectHeaderWord_size :
    AffineRecoveryProjectionLayoutWordsSpec.OutputSize tagOption projectHeaderWord :=
  FrameWordScans.encodedOutputSize projectHeaderWord_time

private theorem compressionStep_block {P : PrimeSpace} (s : Finset P.Coordinate)
    (p : P.primes) (out mask header : Word) :
    compressionStep (some ((out, blockMask s p ++ mask),
      unary p.val ++ unary (P.dimension p) ++ header)) =
      some ((out ++ (unary p.val ++ unary (blockCoordinates P s p).card), mask), header) := by
  have h := MaskPrefix.countInput_encode (blockMask s p) mask
  rw [blockMask_length, List.append_assoc, blockMask_count] at h
  simp [compressionStep, compressBlock, readBlock, List.append_assoc, readUnary_encode,
    countBlock, h, addBlock]

private theorem compressionLoop_blocks {P : PrimeSpace} (s : Finset P.Coordinate)
    (ps : List P.primes) (out : Word) :
    (compressionStep^[ps.length])
      (some ((out, ps.flatMap (blockMask s)),
        ps.flatMap (fun p => unary p.val ++ unary (P.dimension p)))) =
      some ((out ++ ps.flatMap (fun p => unary p.val ++ unary (blockCoordinates P s p).card), []), []) := by
  induction ps generalizing out with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Function.iterate_succ_apply,
      List.flatMap_cons, ← List.append_assoc]
    rw [compressionStep_block, ih]
    simp only [List.append_assoc]

theorem projectHeaderWord_encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) :
    projectHeaderWord (AffineRecoveryProjectionLayoutWordsSpec.projectInput P s) =
      some (encodeSpace (projectionSpace P s)) := by
  let ps : List P.primes := (Finset.univ : Finset P.primes).sort
  have hm : encodeSelected P s = ps.flatMap (blockMask s) := by
    simp only [encodeSelected, MembershipQuerySpec.coordinates, ps, List.map_flatMap,
      List.map_map, Function.comp_def]
    rfl
  simp only [AffineRecoveryProjectionLayoutWordsSpec.projectInput, projectHeaderWord,
    TopicsUA.CSP.unpairWords_pair, Option.bind_some, initCompression, hm]
  change (((readUnary (unary ps.length ++
    ps.flatMap (fun p : P.primes => unary p.val ++ unary (P.dimension p)))).map _).bind
      compressionLoop).bind finishCompression = _
  rw [readUnary_encode]
  simp only [Option.map_some, Option.bind_some, compressionLoop]
  rw [compressionLoop_blocks]
  rfl

/-- Prefix the compressed header with the request tag for seed enumeration. -/
def projectedSeedRequestWord (input : Word) : Option Word :=
  (projectHeaderWord input).map (fun header => unary 9 ++ header)

theorem projectedSeedRequestWord_time : polyTime id tagOption projectedSeedRequestWord :=
  polyTime_comp projectHeaderWord_time
    (RetainedPair.mapOptionalTime (TableReplyParts.prependTime (unary 9)))

theorem projectedSeedRequestWord_size :
    AffineRecoveryProjectionLayoutWordsSpec.OutputSize tagOption projectedSeedRequestWord :=
  FrameWordScans.encodedOutputSize projectedSeedRequestWord_time

theorem projectedSeedRequestWord_encodeSelected (P : PrimeSpace) (s : Finset P.Coordinate) :
    projectedSeedRequestWord (AffineRecoveryProjectionLayoutWordsSpec.projectInput P s) =
      some ((Request.seeds (projectionSpace P s)).encode) := by
  simp [projectedSeedRequestWord, projectHeaderWord_encodeSelected, Request.encode]

private theorem compressionLoop_consumes (n : Nat) (out mask header out' : Word)
    (h : (compressionStep^[n]) (some ((out, mask), header)) = some ((out', []), [])) :
    ∃ blocks : List (Nat × Nat), blocks.length = n ∧
      header = blocks.flatMap (fun p => unary p.1 ++ unary p.2) ∧
      mask.length = (blocks.map Prod.snd).sum := by
  induction n generalizing out mask header with
  | zero =>
    change some ((out, mask), header) = some ((out', []), []) at h
    cases h
    exact ⟨[], rfl, rfl, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    cases hnext : compressionStep (some ((out, mask), header)) with
    | none =>
      rw [hnext, Function.iterate_fixed (show compressionStep none = none from rfl)] at h
      cases h
    | some next =>
      rcases next with ⟨⟨outNext, maskNext⟩, headerNext⟩
      rw [hnext] at h
      have hblock : compressBlock ((out, mask), header) = some ((outNext, maskNext), headerNext) :=
        hnext
      obtain ⟨label, dimension, hheader, hmask, _⟩ := compressBlock_consumes hblock
      obtain ⟨blocks, hlen, hrest, hwidth⟩ := ih outNext maskNext headerNext h
      refine ⟨(label, dimension) :: blocks, by simp [hlen], ?_, ?_⟩
      · change header = unary label ++ unary dimension ++ headerNext at hheader
        simp [hheader, hrest, List.append_assoc]
      · simpa [hwidth] using hmask

theorem projectHeaderWord_sound :
    AffineRecoveryProjectionLayoutWordsSpec.ProjectHeaderSound projectHeaderWord := by
  intro input output h
  unfold projectHeaderWord at h
  obtain ⟨⟨⟨out', mask'⟩, header'⟩, hloop, hfinish⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨state, hinit, hloop⟩ := Option.bind_eq_some_iff.mp hloop
  obtain ⟨⟨header, mask⟩, hpair, hinit⟩ := Option.bind_eq_some_iff.mp hinit
  obtain ⟨⟨n, body⟩, hread, hstate⟩ := Option.map_eq_some_iff.mp hinit
  change (n, ((unary n, mask), body)) = state at hstate
  subst state
  have hempty : mask' = [] ∧ header' = [] := by
    unfold finishCompression at hfinish
    split at hfinish
    · rename_i empty
      simpa only [List.isEmpty_iff, List.append_eq_nil_iff] using empty
    · cases hfinish
  obtain ⟨rfl, rfl⟩ := hempty
  obtain ⟨blocks, hlen, hbody, hwidth⟩ := compressionLoop_consumes n (unary n) mask body out' hloop
  refine ⟨header, mask, ((TopicsUA.CSP.unpairWords_exact input header mask).mp hpair).symm,
    blocks, ?_, hwidth⟩
  change readUnary header = some (n, body) at hread
  rw [readUnary_exact.mp hread, hbody]
  simp only [AffineRecoveryProjectionLayoutWordsSpec.encodeShape, FieldArithmeticSpec.encodeList, hlen]

theorem projectedSeedRequestWord_sound :
    AffineRecoveryProjectionLayoutWordsSpec.ProjectHeaderSound projectedSeedRequestWord := by
  intro input output h
  obtain ⟨header, hproj, _⟩ := Option.map_eq_some_iff.mp h
  exact projectHeaderWord_sound input header hproj

end Compression

section InitialProjection

open Affine
open AffineRecoveryWordsSpec (Port portWord tagOption askInput projectedFromInput)
open AffineRecoveryWordsSpec.ProjectionFields (Fields encodeFields assemble)
open FieldArithmeticSpec (encodeSelected encodeSpace encodeVector)
open TimeModelSpec (Word unary pairWords polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open private TopicsUA.CSP.FrameEncoding.TableReplyParts.constantTime
  TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.first_time ProjectionFields.second_time ProjectionFields.pair_time
  ProjectionFields.id_time ProjectionFields.withLeft_time
  ProjectionFields.headerTally ProjectionFields.headerTally_encode
  ProjectionFields.tallyBits_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

set_option backward.isDefEq.respectTransparency false

private theorem lengthZeros_time :
    polyTime (id : Word → Word) id (fun w => List.replicate w.length false) := by
  obtain ⟨m, hf⟩ := ScalarClosure.UnaryPolynomial.lengthBits_time
  let flip : Bool ≃ Bool :=
    ⟨Bool.not, Bool.not, fun b => by cases b <;> rfl, fun b => by cases b <;> rfl⟩
  refine ⟨{ tm := m.tm
            inputAlphabet := m.inputAlphabet
            outputAlphabet := m.outputAlphabet.trans flip
            time := m.time
            outputsFun := fun w => ?_ }, hf⟩
  simpa [ScalarClosure.UnaryPolynomial.bits, flip, Equiv.trans] using m.outputsFun w

private def emptyProjectionMask (input : Word) : Word :=
  List.replicate (ProjectionFields.headerTally input) false

private theorem emptyProjectionMask_time : polyTime id id emptyProjectionMask :=
  polyTime_comp ProjectionFields.tallyBits_time lengthZeros_time

private theorem emptyProjectionMask_encodeSpace (P : PrimeSpace) :
    emptyProjectionMask (encodeSpace P) = encodeSelected P ∅ := by
  rw [emptyProjectionMask, ProjectionFields.headerTally_encode]
  simp [encodeSelected]

private def initialFields (p : Word × Word) : Fields :=
  (p.1, p.2, emptyProjectionMask p.1, unary 0)

private theorem initialFields_time :
    polyTime (ProjectionFields.productWord id id) encodeFields initialFields := by
  have hh := ProjectionFields.first_time (id : Word → Word) (id : Word → Word)
  have hp := ProjectionFields.second_time (id : Word → Word) (id : Word → Word)
  have hm := polyTime_comp hh emptyProjectionMask_time
  have hzero := polyTime_comp hh (TopicsUA.CSP.FrameEncoding.TableReplyParts.constantTime (unary 0))
  exact ProjectionFields.pair_time hh (ProjectionFields.pair_time hp (ProjectionFields.pair_time hm hzero))

private def initialSaved (fields : Fields) : Word :=
  [true, false, false] ++ pairWords (assemble fields) []

private theorem initialSaved_time : polyTime encodeFields id initialSaved :=
  polyTime_comp (polyTime_comp TopicsUA.CSP.Runtime.AffineRecoveryWords.ProjectionFields.assemble_time
    RetainedPair.frameReportTime) (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime [true, false, false])

private def initialAsk (fields : Fields) : Port :=
  .ask (some fields.2.2.1) [] (initialSaved fields)

private theorem initialAsk_time : polyTime encodeFields portWord initialAsk := by
  let fieldsTail := ProjectionFields.productWord (id : Word → Word)
    (ProjectionFields.productWord (id : Word → Word) (id : Word → Word))
  have htail := ProjectionFields.second_time (id : Word → Word) fieldsTail
  have hmaskRows := ProjectionFields.second_time (id : Word → Word)
    (ProjectionFields.productWord (id : Word → Word) (id : Word → Word))
  have hproj := polyTime_comp htail (polyTime_comp hmaskRows (ProjectionFields.first_time id id))
  have hm : polyTime encodeFields id (fun fields : Fields => fields.2.2.1) := hproj
  have hs : polyTime encodeFields id (fun fields : Fields => true :: fields.2.2.1) :=
    polyTime_comp hm (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime [true])
  have hz : polyTime encodeFields id (fun _ : Fields => ([] : Word)) :=
    polyTime_comp hm (TopicsUA.CSP.FrameEncoding.TableReplyParts.constantTime [])
  have he : polyTime encodeFields askInput
      (fun fields : Fields => (some fields.2.2.1, ([] : Word), initialSaved fields)) := by
    exact reencode (id : Fields → Fields) (fun _ => rfl) (fun _ => rfl)
      (ProjectionFields.pair_time hs (ProjectionFields.pair_time hz initialSaved_time))
  exact polyTime_comp he portAsk_time

/-- The first projection visit fixes no coordinates. Store the checked ambient
header, all pending addresses in order, its false selection mask, and no rows. -/
def startProjected (input : Word) : Port :=
  ((pendingAddresses input).map fun pending => initialAsk (initialFields (input, pending))).getD
    (.done [false])

theorem startProjected_time : polyTime id portWord startProjected := by
  have hread : polyTime (id : Word → Word) (ProjectionFields.resultWord (ProjectionFields.productWord id id))
      (fun w : Word => (pendingAddresses w).map (Prod.mk w)) :=
    ProjectionFields.withLeft_time ProjectionFields.id_time pendingAddresses_time
  have hbuild := polyTime_comp initialFields_time initialAsk_time
  have hrun := polyTime_comp hread (RetainedPair.runOptional hbuild)
  have hdefault := ControlSummary.replyOr_polyTime (portWord (.done [false]))
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ (polyTime_comp hrun hdefault)
  intro w
  cases h : pendingAddresses w with
  | none => simp [startProjected, h, ControlSummary.replyOr, Function.comp_def]
  | some pending =>
    simp [startProjected, h, ControlSummary.replyOr, initialAsk, portWord, Function.comp_def]

theorem startProjected_encodeSpace (P : PrimeSpace) :
    startProjected (encodeSpace P) =
      .ask (some (encodeSelected P ∅)) (encodeVector (0 : (TopicsUA.CSP.Affine.LiftingQueriesSpec.projectionSpace P ∅).Point))
        ([true, false, false] ++ pairWords
          (projectedFromInput P (MembershipQuerySpec.coordinates P) ∅ []) []) := by
  rw [startProjected, pendingAddresses_encodeSpace, encodeVector_emptyProjection]
  simp only [Option.map_some, Option.getD_some, initialAsk, initialSaved, initialFields,
    emptyProjectionMask_encodeSpace]
  rfl

theorem startProjected_size :
    ∃ p : Polynomial Nat, ∀ input, (portWord (startProjected input)).length ≤ p.eval input.length :=
  FrameWordScans.encodedOutputSize startProjected_time

end InitialProjection

open Affine
open AffineRecoveryWordsSpec (encodeCoordinate tagOption)
open FieldArithmeticSpec (encodeSpace encodeSelected encodeList)
open TimeModelSpec (Word unary readUnary readList optionalPair separatePair pairWords unpairWords polyTime)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (compareIdentifiers orderCode reply writeCounted)
open FrameEncoding
open ScalarClosure.UnaryPolynomial (bits strip_time)
open private readUnary_encode readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private ProjectionFields.productWord ProjectionFields.resultWord ProjectionFields.resultPair_eq
  ProjectionFields.first_time ProjectionFields.second_time ProjectionFields.pair_time
  ProjectionFields.append_time ProjectionFields.composeOption_time ProjectionFields.optionDefault_time
  ProjectionFields.withLeft_time ProjectionFields.id_time ProjectionFields.unaryRead_time
  ProjectionFields.headerTally ProjectionFields.headerTally_time ProjectionFields.headerTally_encode
  ProjectionFields.headerTally_list
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

set_option backward.isDefEq.respectTransparency false

namespace CoordinateOrdinal

private theorem bind_time {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → Option β} {g : β → Option γ}
    (hf : polyTime ea (ProjectionFields.resultWord eb) f) (hg : polyTime eb (ProjectionFields.resultWord ec) g) :
    polyTime ea (ProjectionFields.resultWord ec) (fun x => (f x).bind g) :=
  polyTime_comp hf (ProjectionFields.composeOption_time hg)

private theorem value_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (h : polyTime ea eb f) : polyTime ea id (eb ∘ f) :=
  RetainedPair.reencode (eb := eb) (id : α → α) (fun _ => rfl) (fun _ => rfl) h

private theorem some_time {α : Type} (e : α → Word) :
    polyTime e (ProjectionFields.resultWord e) (some : α → Option α) :=
  RetainedPair.reencode e (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true])

private theorem map_time {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → Option β} {g : β → γ}
    (hf : polyTime ea (ProjectionFields.resultWord eb) f) (hg : polyTime eb ec g) :
    polyTime ea (ProjectionFields.resultWord ec) (fun x => (f x).map g) :=
  polyTime_comp hf (RetainedPair.mapOptionalTime hg)

private theorem unpair_time : polyTime id (ProjectionFields.resultWord (ProjectionFields.productWord id id)) unpairWords := by
  rw [ProjectionFields.resultPair_eq]
  exact TopicsUA.CSP.unpairWords_polyTime

private abbrev Address := Nat × Nat

private def addressWord : Address → Word := ProjectionFields.productWord unary unary

private def readAddress (input : Word) : Option (Address × Word) := do
  let (p, body) ← readUnary input
  let (j, tail) ← readUnary body
  some ((p, j), tail)

private theorem readAddress_time :
    polyTime id (ProjectionFields.resultWord (ProjectionFields.productWord addressWord id)) readAddress := by
  have tail := ProjectionFields.second_time unary (id : Word → Word)
  have second := ProjectionFields.withLeft_time (ProjectionFields.first_time unary (id : Word → Word))
    (polyTime_comp tail ProjectionFields.unaryRead_time)
  have reassoc : polyTime (ProjectionFields.productWord unary (ProjectionFields.productWord unary id))
      (ProjectionFields.productWord addressWord id) (fun x : Nat × Nat × Word => ((x.1, x.2.1), x.2.2)) := by
    apply ProjectionFields.pair_time _ (polyTime_comp (ProjectionFields.second_time unary _) (ProjectionFields.second_time unary id))
    exact ProjectionFields.pair_time (ProjectionFields.first_time unary _) (polyTime_comp (ProjectionFields.second_time unary _) (ProjectionFields.first_time unary id))
  have h := bind_time ProjectionFields.unaryRead_time (map_time second reassoc)
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
    (fun input => by
      cases hu : readUnary input with
      | none => simp [readAddress, hu]
      | some p => obtain ⟨p, body⟩ := p; cases hb : readUnary body <;> simp [readAddress, hu, Function.comp_def, hb])
    h

private theorem readAddress_encode (p j : Nat) (tail : Word) :
    readAddress (unary p ++ unary j ++ tail) = some ((p, j), tail) := by
  simp [readAddress, List.append_assoc, readUnary_encode]

private def emptyFlag (input : Word) : Word := if input = [] then [true] else []

private theorem emptyFlag_time : polyTime id id emptyFlag :=
  polyTime_comp (FrameLocalTables.finiteLookupTime 0 emptyFlag (fun w h => by
    cases w <;> simp [emptyFlag] at *)) RetainedPair.secondTime

private theorem whole_first_time {α : Type} (ea : α → Word) :
    polyTime (ProjectionFields.productWord ea id) (ProjectionFields.resultWord ea)
      (fun p : α × Word => if p.2 = [] then some p.1 else none) := by
  have hf := polyTime_comp (ProjectionFields.second_time ea id) emptyFlag_time
  have hw := polyTime_comp (ProjectionFields.first_time ea id) (some_time ea)
  have h := polyTime_comp (RetainedPair.fanout (value_time hw) hf) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : α × Word → α × Word) (fun _ => rfl) ?_ h
  intro p
  by_cases he : p.2 = [] <;> simp [Function.comp_apply, emptyFlag, he, RetainedPair.selectPayload, ProjectionFields.resultWord]

private def wholeAddress (input : Word) : Option Address :=
  (readAddress input).bind fun p => if p.2 = [] then some p.1 else none

private theorem wholeAddress_time : polyTime id (ProjectionFields.resultWord addressWord) wholeAddress :=
  bind_time readAddress_time (whole_first_time addressWord)

private theorem wholeAddress_encode (p j : Nat) :
    wholeAddress (unary p ++ unary j) = some (p, j) := by
  unfold wholeAddress
  rw [← List.append_nil (unary p ++ unary j), readAddress_encode]
  rfl

private def cmpFlag (accept : Ordering → Bool) (w : Word) : Word :=
  if w = reply (some (orderCode .lt)) then if accept .lt then [true] else []
  else if w = reply (some (orderCode .eq)) then if accept .eq then [true] else []
  else if w = reply (some (orderCode .gt)) then if accept .gt then [true] else []
  else []

private theorem cmpFlag_time (accept : Ordering → Bool) : polyTime id id (cmpFlag accept) :=
  polyTime_comp (FrameLocalTables.finiteLookupTime 3 (cmpFlag accept) (fun w h => by
    have hl : w ≠ reply (some (orderCode .lt)) := by rintro rfl; simp [reply, orderCode] at h
    have he : w ≠ reply (some (orderCode .eq)) := by rintro rfl; simp [reply, orderCode] at h
    have hg : w ≠ reply (some (orderCode .gt)) := by rintro rfl; simp [reply, orderCode] at h
    simp [cmpFlag, hl, he, hg])) RetainedPair.secondTime

private theorem compareFlag_time (accept : Ordering → Bool) :
    polyTime addressWord id (fun p : Address =>
      if accept (compare p.1 p.2) then [true] else []) := by
  have compare_time := RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have concat := ProjectionFields.append_time (value_time (ProjectionFields.first_time unary unary))
    (value_time (ProjectionFields.second_time unary unary))
  have h := polyTime_comp (polyTime_comp concat compare_time) (cmpFlag_time accept)
  refine RetainedPair.reencode (id : Address → Address) (fun _ => rfl) ?_ h
  intro p
  have hread : readUnary (unary p.2) = some (p.2, []) := by
    simpa using readUnary_encode p.2 []
  change _ = cmpFlag accept (compareIdentifiers (unary p.1 ++ unary p.2))
  have hcmp : compareIdentifiers (unary p.1 ++ unary p.2) =
      reply (some (orderCode (compare p.1 p.2))) := by
    unfold compareIdentifiers
    rw [readUnary_encode]
    simp [hread]
  rw [hcmp]
  cases compare p.1 p.2 <;> simp [cmpFlag, reply, orderCode]

private theorem compareGate_time {α : Type} {ea : α → Word} {numbers : α → Address}
    {out : α → Word} (accept : Ordering → Bool)
    (hn : polyTime ea addressWord numbers) (hw : polyTime ea id out) :
    polyTime ea id (fun a =>
      if accept (compare (numbers a).1 (numbers a).2) then out a else []) := by
  have h := polyTime_comp (RetainedPair.fanout hw (polyTime_comp hn (compareFlag_time accept)))
    RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : α → α) (fun _ => rfl) ?_ h
  intro a
  cases ht : accept (compare (numbers a).1 (numbers a).2) <;>
    simp [Function.comp_apply, RetainedPair.selectPayload, ht]

private def contribution (p : Address × Address) : Option Word :=
  if p.1.1 = p.2.1 then
    if p.1.2 < p.2.2 then some (unary p.1.2) else none
  else some (bits p.2.2)

private theorem contribution_time :
    polyTime (ProjectionFields.productWord addressWord addressWord) (ProjectionFields.resultWord id) contribution := by
  have a := ProjectionFields.first_time addressWord addressWord
  have b := ProjectionFields.second_time addressWord addressWord
  have ap := polyTime_comp a (ProjectionFields.first_time unary unary)
  have ai := polyTime_comp a (ProjectionFields.second_time unary unary)
  have bp := polyTime_comp b (ProjectionFields.first_time unary unary)
  have bd := polyTime_comp b (ProjectionFields.second_time unary unary)
  have primes := ProjectionFields.pair_time ap bp
  have dims := ProjectionFields.pair_time ai bd
  have matchWell := compareGate_time (· == .lt) dims
    (polyTime_comp (value_time ai) (value_time (some_time (id : Word → Word))))
  have onMatch := compareGate_time (· == .eq) primes matchWell
  have bl := polyTime_comp bd strip_time
  have block := polyTime_comp (value_time bl) (value_time (some_time (id : Word → Word)))
  have onMismatch := compareGate_time (· != .eq) primes block
  have h := ProjectionFields.append_time onMatch onMismatch
  refine RetainedPair.reencode (id : Address × Address → Address × Address) (fun _ => rfl) ?_ h
  rintro ⟨⟨p, i⟩, ⟨q, n⟩⟩
  by_cases hp : p = q
  · subst q
    by_cases hi : i < n
    · simp [Function.comp_apply, contribution, ProjectionFields.resultWord, hi, Nat.compare_eq_lt]
    · simp [Function.comp_apply, contribution, ProjectionFields.resultWord, hi, Nat.compare_eq_lt]
  · have hc : compare p q ≠ .eq := by simpa using hp
    cases hc' : compare p q <;> simp [Function.comp_apply, contribution, ProjectionFields.resultWord, hp, hc'] at *

private def block (store input : Word) : Option (Word × Word) := do
  let address ← wholeAddress store
  let (part, tail) ← readAddress input
  let report ← contribution (address, part)
  some (report, tail)

private theorem block_time :
    polyTime separatePair optionalPair (fun p : Word × Word => block p.1 p.2) := by
  have start := ProjectionFields.withLeft_time (ProjectionFields.second_time (id : Word → Word) id)
    (polyTime_comp (ProjectionFields.first_time (id : Word → Word) id) wholeAddress_time)
  have readPart := ProjectionFields.withLeft_time (ProjectionFields.second_time (id : Word → Word) addressWord)
    (polyTime_comp (ProjectionFields.first_time (id : Word → Word) addressWord) readAddress_time)
  have left := ProjectionFields.first_time addressWord (ProjectionFields.productWord addressWord id)
  have right := ProjectionFields.second_time addressWord (ProjectionFields.productWord addressWord id)
  have blockAddress := ProjectionFields.pair_time left (polyTime_comp right (ProjectionFields.first_time addressWord id))
  have finish := ProjectionFields.withLeft_time (polyTime_comp right (ProjectionFields.second_time addressWord id))
    (polyTime_comp blockAddress contribution_time)
  have swapped := ScopeMask.pairFirst (id : Word → Word) id
  have swapped := ProjectionFields.pair_time (ProjectionFields.second_time (id : Word → Word) id) swapped
  have h := bind_time start (bind_time readPart (map_time finish swapped))
  rw [← ProjectionFields.resultPair_eq]
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  cases hs : wholeAddress store with
  | none => simp [block, hs]
  | some address =>
    cases hi : readAddress input with
    | none => simp [block, hs, hi]
    | some result =>
      obtain ⟨part, tail⟩ := result
      cases hc : contribution (address, part) <;> simp [block, hs, hi, hc]

private theorem block_bound (store input report tail : Word)
    (h : block store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  obtain ⟨address, haddr, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨p, n⟩, rest⟩, hread, hbody⟩ := Option.bind_eq_some_iff.mp hbody
  obtain ⟨out, hout, he⟩ := Option.bind_eq_some_iff.mp hbody
  obtain ⟨⟨p', body⟩, hp, hd⟩ := Option.bind_eq_some_iff.mp hread
  obtain ⟨⟨n', tail'⟩, hn, he'⟩ := Option.bind_eq_some_iff.mp hd
  cases he
  cases he'
  have hinput : input = unary p ++ unary n ++ tail := by
    rw [readUnary_exact.mp hp, readUnary_exact.mp hn, List.append_assoc]
  rw [hinput]
  by_cases hmatch : address.1 = p
  · by_cases hindex : address.2 < n
    · simp [contribution, hmatch, hindex] at hout
      simp only [← hout, unary, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, Nat.one_mul]
      omega
    · simp [contribution, hmatch, hindex] at hout
  · simp [contribution, hmatch] at hout
    simp only [← hout, unary, bits, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.one_mul]
    omega

private theorem collect_time :
    polyTime optionalPair optionalPair (TableScan.collect block) :=
  TableScan.collectTypedTime block 1 block_bound (TableScan.stepStateTime block block_time)

private def reports (p : Word × Word) : Word :=
  ((TableScan.collect block (some p)).map fun q =>
    DomainHeader.unaryPrefix p.2 ++ q.2).getD []

private theorem reports_time : polyTime separatePair id reports := by
  have inputCount := polyTime_comp (ProjectionFields.second_time (id : Word → Word) id) DomainHeader.unaryPrefixTime
  have collect := polyTime_comp (some_time (ProjectionFields.productWord id id)) (by
    rw [ProjectionFields.resultPair_eq]
    exact collect_time : polyTime (ProjectionFields.resultWord (ProjectionFields.productWord id id))
      (ProjectionFields.resultWord (ProjectionFields.productWord id id)) (TableScan.collect block))
  have hkeep := ProjectionFields.withLeft_time inputCount collect
  have join := ProjectionFields.append_time (ProjectionFields.first_time (id : Word → Word) (ProjectionFields.productWord id id))
    (polyTime_comp (ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord id id))
      (ProjectionFields.second_time (id : Word → Word) id))
  have h := polyTime_comp hkeep (ProjectionFields.optionDefault_time join)
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hc : TableScan.collect block (some p) <;> simp [reports, Function.comp_apply, hc]

private def removeCount (input : Word) : Option Word :=
  (readUnary input).map Prod.snd

private theorem removeCount_time : polyTime id (ProjectionFields.resultWord id) removeCount :=
  map_time ProjectionFields.unaryRead_time (ProjectionFields.second_time unary id)

private def ordinal (p : Word × Word) : Option Nat := do
  let flat ← stripWirePrefix [true] (CountedRecords.flatten (reports p))
  let all ← removeCount flat
  (readUnary all).map Prod.fst

private theorem ordinal_time : polyTime separatePair (ProjectionFields.resultWord unary) ordinal := by
  have flat := polyTime_comp reports_time CountedRecords.flattenTime
  have strip := polyTime_comp flat (stripWirePrefix_time [true])
  exact bind_time strip (bind_time removeCount_time
    (map_time ProjectionFields.unaryRead_time (ProjectionFields.first_time unary id)))


private def typedContribution {P : PrimeSpace} (c : P.Coordinate) (p : P.primes) : Word :=
  if p = c.1 then unary c.2.val else bits (P.dimension p)

private theorem block_readList {P : PrimeSpace} (c : P.Coordinate) (ps : List P.primes)
    (tail : Word) :
    readList (block (encodeCoordinate c)) ps.length
      (ps.flatMap (fun p => unary p.val ++ unary (P.dimension p)) ++ tail) =
      some (ps.map (typedContribution c), tail) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ha : wholeAddress (encodeCoordinate c) = some (c.1.val, c.2.val) :=
      wholeAddress_encode _ _
    have hb : block (encodeCoordinate c)
        (unary p.val ++ unary (P.dimension p) ++
          (ps.flatMap (fun p => unary p.val ++ unary (P.dimension p)) ++ tail)) =
        some (typedContribution c p,
          ps.flatMap (fun p => unary p.val ++ unary (P.dimension p)) ++ tail) := by
      unfold block
      rw [ha, readAddress_encode]
      by_cases hp : p = c.1
      · subst p
        simp [contribution, typedContribution, c.2.isLt]
      · have hv : c.1.val ≠ p.val := fun eq => hp (Subtype.ext eq.symm)
        simp [contribution, typedContribution, hp, hv]
    simp [readList, List.flatMap_cons, List.append_assoc] at hb ⊢
    rw [hb]
    simp [ih]

private theorem reports_encode {P : PrimeSpace} (c : P.Coordinate) :
    reports (encodeCoordinate c, encodeSpace P) =
      writeCounted ((Finset.univ : Finset P.primes).sort.map (typedContribution c)) := by
  let ordered := (Finset.univ : Finset P.primes).sort
  let body := ordered.flatMap fun p => unary p.val ++ unary (P.dimension p)
  change reports (encodeCoordinate c, unary ordered.length ++ body) = _
  have hbody := block_readList c ordered []
  rw [List.append_nil] at hbody
  change readList (block (encodeCoordinate c)) ordered.length body =
    some (ordered.map (typedContribution c), []) at hbody
  unfold reports TableScan.collect DomainHeader.unaryPrefix
  simp only [readUnary_encode, Option.bind_eq_bind, Option.bind_some, hbody,
    Option.map_some, Option.getD_some]
  simp only [writeCounted, recordStream, List.length_map]
  rfl

private def typedAddresses (P : PrimeSpace) (ps : List P.primes) : List Address :=
  ps.flatMap fun p => (List.range (P.dimension p)).map fun j => (p.val, j)

private theorem block_local_index {P : PrimeSpace} (c : P.Coordinate) :
    (((List.range (P.dimension c.1)).map fun j => (c.1.val, j)).idxOf (coordinateAddress c)) =
      c.2.val := by
  let addresses := (List.range (P.dimension c.1)).map fun j => (c.1.val, j)
  have hn : addresses.Nodup := List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2)
  have hlen : c.2.val < addresses.length := by simp [addresses]
  have hi := hn.idxOf_getElem c.2.val hlen
  simpa [addresses, coordinateAddress] using hi

private theorem flattened_ordinal {P : PrimeSpace} (c : P.Coordinate) (ps : List P.primes)
    (hc : c.1 ∈ ps) :
    ((readUnary ((ps.map (typedContribution c)).flatten)).map Prod.fst) =
      some ((typedAddresses P ps).idxOf (coordinateAddress c)) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    by_cases he : p = c.1
    · subst p
      have hm : coordinateAddress c ∈
          ((List.range (P.dimension c.1)).map fun j => (c.1.val, j)) := by
        apply List.mem_map.mpr
        exact ⟨c.2.val, by simp, rfl⟩
      simp only [typedAddresses, List.flatMap_cons, List.idxOf_append_of_mem hm,
        block_local_index, List.map_cons, List.flatten_cons, typedContribution, ite_true]
      simp [readUnary_encode]
    · have hcps : c.1 ∈ ps := (List.mem_cons.mp hc).resolve_left (Ne.symm he)
      have h := ih hcps
      obtain ⟨⟨idx, tail⟩, hread, hidx⟩ := Option.map_eq_some_iff.mp h
      change idx = (typedAddresses P ps).idxOf (coordinateAddress c) at hidx
      have hprefix : coordinateAddress c ∉
          ((List.range (P.dimension p)).map fun j => (p.val, j)) := by
        intro hm
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
        exact he (Subtype.ext (congrArg Prod.fst hi))
      simp only [List.map_cons, List.flatten_cons, typedContribution, ite_eq_right he,
        typedAddresses, List.flatMap_cons, List.idxOf_append_of_notMem hprefix,
        List.length_map, List.length_range]
      rw [readUnary_exact.mp hread, ← List.append_assoc]
      have hunary : bits (P.dimension p) ++ unary idx = unary (P.dimension p + idx) := by
        simp only [bits, unary, List.replicate_add, List.append_assoc]
      rw [hunary, readUnary_encode]
      simp [hidx, typedAddresses]

private theorem ordinal_encode {P : PrimeSpace} (c : P.Coordinate) :
    ordinal (encodeCoordinate c, encodeSpace P) =
      some ((scalarAddresses (spaceShape P)).idxOf (coordinateAddress c)) := by
  let ordered := (Finset.univ : Finset P.primes).sort
  let reports := ordered.map (typedContribution c)
  have hstrip : stripWirePrefix [true] (true :: unary reports.length ++ reports.flatten) =
      some (unary reports.length ++ reports.flatten) :=
    (stripWirePrefix_exact _ _ _).mpr rfl
  unfold ordinal
  rw [reports_encode, CountedRecords.flatten_writeCounted]
  change (do
    let flat ← stripWirePrefix [true] (true :: unary reports.length ++ reports.flatten)
    let all ← removeCount flat
    (readUnary all).map Prod.fst) = _
  rw [hstrip]
  simp only [Option.bind_eq_bind, Option.bind_some, removeCount, readUnary_encode, Option.map_some]
  have ho := flattened_ordinal c ordered (by simp [ordered])
  simpa [spaceShape, scalarAddresses, typedAddresses, List.flatMap_map, ordered, reports] using ho

private def entryFields (input : Word) : Option (Word × Word × Word) := do
  let (header, payload) ← unpairWords input
  let (address, mask) ← unpairWords payload
  some (header, address, mask)

private theorem entryFields_time : polyTime id
    (ProjectionFields.resultWord (ProjectionFields.productWord id (ProjectionFields.productWord id id)))
    entryFields := by
  have h := bind_time unpair_time
    (ProjectionFields.withLeft_time (ProjectionFields.first_time (id : Word → Word) id)
      (polyTime_comp (ProjectionFields.second_time (id : Word → Word) id) unpair_time))
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hu : unpairWords input with
  | none => simp [entryFields, hu]
  | some p => obtain ⟨header, payload⟩ := p; cases hp : unpairWords payload <;> simp [entryFields, hu, hp]

private def validatedMask (p : Word × Word) : Option Word := do
  let (selected, []) ← unpairWords (unary (ProjectionFields.headerTally p.1) ++ p.2) | none
  some selected

private theorem validatedMask_time : polyTime separatePair (ProjectionFields.resultWord id) validatedMask := by
  have concat := ProjectionFields.append_time
    (value_time (polyTime_comp (ProjectionFields.first_time (id : Word → Word) id)
      ProjectionFields.headerTally_time))
    (ProjectionFields.second_time (id : Word → Word) id)
  have h := bind_time (polyTime_comp concat unpair_time) (whole_first_time (id : Word → Word))
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases he : unpairWords (unary (ProjectionFields.headerTally p.1) ++ p.2) with
  | none => simp [validatedMask, Function.comp_apply, he]
  | some q =>
    obtain ⟨a, tail⟩ := q
    cases tail <;> simp [validatedMask, Function.comp_apply, he]

private theorem validatedMask_encode (P : PrimeSpace) (s : Finset P.Coordinate) :
    validatedMask (encodeSpace P, encodeSelected P s) = some (encodeSelected P s) := by
  rw [validatedMask]
  have hu : unary (ProjectionFields.headerTally (encodeSpace P)) ++ encodeSelected P s =
      pairWords (encodeSelected P s) [] := by
    rw [ProjectionFields.headerTally_encode]
    simp [TimeModelSpec.pairWords, unary, encodeSelected]
  rw [hu, TopicsUA.CSP.unpairWords_pair]
  rfl

private def selectedAt (p : Word × Word × Word) : Option Word := do
  let idx ← ordinal (p.2.1, p.1)
  let mask ← validatedMask (p.1, p.2.2)
  setMaskBit (unary idx ++ mask)

private theorem selectedAt_time :
    polyTime (ProjectionFields.productWord id (ProjectionFields.productWord id id))
      (ProjectionFields.resultWord id) selectedAt := by
  have header := ProjectionFields.first_time (id : Word → Word) (ProjectionFields.productWord id id)
  have right := ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord id id)
  have address := polyTime_comp right (ProjectionFields.first_time (id : Word → Word) id)
  have mask := polyTime_comp right (ProjectionFields.second_time (id : Word → Word) id)
  have index := polyTime_comp (ProjectionFields.pair_time address header) ordinal_time
  have keep := ProjectionFields.withLeft_time (ProjectionFields.pair_time header mask) index
  have check := ProjectionFields.withLeft_time (ProjectionFields.second_time (ProjectionFields.productWord id id) unary)
    (polyTime_comp (ProjectionFields.first_time (ProjectionFields.productWord id id) unary) validatedMask_time)
  have setting := ProjectionFields.append_time
    (value_time (ProjectionFields.first_time unary (id : Word → Word)))
    (ProjectionFields.second_time unary (id : Word → Word))
  have h := bind_time keep (bind_time check (polyTime_comp setting setMaskBit_time))
  refine RetainedPair.reencode (id : (Word × Word × Word) → _) (fun _ => rfl) ?_ h
  intro p
  cases hi : ordinal (p.2.1, p.1) <;> cases hm : validatedMask (p.1, p.2.2) <;>
    simp [selectedAt, Function.comp_apply, hi, hm] <;> rfl

/-- Find the coordinate ordinal and change just its bit in the complete ambient mask. -/
def insertSelectedWord (input : Word) : Option Word :=
  (entryFields input).bind selectedAt

theorem insertSelectedWord_time : polyTime id tagOption insertSelectedWord :=
  bind_time entryFields_time selectedAt_time

theorem insertSelectedWord_encode (P : PrimeSpace) (c : P.Coordinate) (s : Finset P.Coordinate) :
    insertSelectedWord (pairWords (encodeSpace P) (pairWords (encodeCoordinate c) (encodeSelected P s))) =
      some (encodeSelected P (insert c s)) := by
  simp only [insertSelectedWord, entryFields, TopicsUA.CSP.unpairWords_pair, Option.bind_some,
    Option.bind_eq_bind, selectedAt, ordinal_encode, validatedMask_encode]
  exact setMaskBit_selected P c s

private theorem block_input {store input report tail : Word}
    (h : block store input = some (report, tail)) :
    ∃ p d, input = unary p ++ unary d ++ tail := by
  obtain ⟨address, _, hbody⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨⟨p, d⟩, rest⟩, hread, hbody⟩ := Option.bind_eq_some_iff.mp hbody
  obtain ⟨_, _, he⟩ := Option.bind_eq_some_iff.mp hbody
  obtain ⟨⟨p', body⟩, hp, hd⟩ := Option.bind_eq_some_iff.mp hread
  obtain ⟨⟨d', tail'⟩, hn, he'⟩ := Option.bind_eq_some_iff.mp hd
  cases he
  cases he'
  refine ⟨p, d, ?_⟩
  rw [readUnary_exact.mp hp, readUnary_exact.mp hn, List.append_assoc]

private theorem blocks_input {store : Word} (n : Nat) {input : Word} {rs : List Word}
    {tail : Word} (h : readList (block store) n input = some (rs, tail)) :
    ∃ blocks : List Address,
      blocks.length = n ∧
      input = blocks.flatMap (fun p => unary p.1 ++ unary p.2) ++ tail := by
  induction n generalizing input rs tail with
  | zero =>
    change some ([], input) = some (rs, tail) at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨⟨report, body⟩, hfirst, hremaining⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rest, ending⟩, hrest, he⟩ := Option.bind_eq_some_iff.mp hremaining
    cases he
    obtain ⟨p, d, hp⟩ := block_input hfirst
    obtain ⟨bs, hlen, hbody⟩ := ih hrest
    exact ⟨(p, d) :: bs, by simp [hlen], by simp [hp, hbody, List.append_assoc]⟩

private theorem ordinal_header {address header : Word} {idx : Nat}
    (h : ordinal (address, header) = some idx) :
    ∃ blocks : List Address, header = encodeList (fun p => unary p.1 ++ unary p.2) blocks := by
  obtain ⟨flat, hflat, _⟩ := Option.bind_eq_some_iff.mp h
  have hrefuse : stripWirePrefix [true] (CountedRecords.flatten []) = none := rfl
  cases hc : TableScan.collect block (some (address, header)) with
  | none => simp [reports, hc, hrefuse] at hflat
  | some q =>
    unfold TableScan.collect at hc
    simp only [Option.bind_eq_bind, Option.bind_some] at hc
    obtain ⟨⟨n, body⟩, hn, hcollect⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨⟨rs, tail⟩, hrs, he⟩ := Option.bind_eq_some_iff.mp hcollect
    cases tail with
    | nil =>
      obtain ⟨blocks, hlen, hbody⟩ := blocks_input n hrs
      change body = blocks.flatMap (fun p => unary p.1 ++ unary p.2) ++ [] at hbody
      refine ⟨blocks, ?_⟩
      rw [readUnary_exact.mp hn, hbody, encodeList, hlen, List.append_nil]
    | cons b tail => contradiction

private theorem validatedMask_exact {header mask out : Word}
    (h : validatedMask (header, mask) = some out) :
    out = mask ∧ mask.length = ProjectionFields.headerTally header := by
  obtain ⟨⟨selected, tail⟩, hp, he⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | nil =>
    cases he
    have hs : TimeModelSpec.splitPrefix (ProjectionFields.headerTally header) mask =
        some (out, []) := by
      simpa only [TimeModelSpec.unpairWords, readUnary_encode, Option.bind_eq_bind,
        Option.bind_some] using hp
    obtain ⟨hl, hm⟩ := splitPrefix_exact.mp hs
    rw [List.append_nil] at hm
    exact ⟨hm.symm, hm ▸ hl⟩
  | cons bit tail => contradiction

private theorem setMaskBit_exact_length {idx : Nat} {mask out : Word}
    (h : setMaskBit (unary idx ++ mask) = some out) : out.length = mask.length := by
  unfold setMaskBit at h
  simp only [TimeModelSpec.unpairWords, readUnary_encode, Option.bind_eq_bind,
    Option.bind_some] at h
  obtain ⟨⟨front, back⟩, hsplit, hout⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hm⟩ := splitPrefix_exact.mp hsplit
  cases back with
  | nil => contradiction
  | cons bit tail =>
    cases hout
    rw [hm]
    simp

private theorem entryFields_exact {input header address mask : Word}
    (h : entryFields input = some (header, address, mask)) :
    input = pairWords header (pairWords address mask) := by
  obtain ⟨⟨hword, payload⟩, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨addr, m⟩, ha, he⟩ := Option.bind_eq_some_iff.mp hrest
  cases he
  have hi := (TopicsUA.CSP.unpairWords_exact _ _ _).mp hp
  have hpayload := (TopicsUA.CSP.unpairWords_exact _ _ _).mp ha
  exact hi.symm.trans (congrArg (pairWords header) hpayload.symm)

theorem insertSelectedWord_sound {input output : Word}
    (h : insertSelectedWord input = some output) :
    ∃ header address mask : Word, input = pairWords header (pairWords address mask) ∧
      AffineRecoveryProjectionLayoutWordsSpec.CompleteMaskInput header mask := by
  obtain ⟨⟨header, address, mask⟩, hentry, hselected⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨idx, hord, hselected⟩ := Option.bind_eq_some_iff.mp hselected
  obtain ⟨checked, hm, _⟩ := Option.bind_eq_some_iff.mp hselected
  obtain ⟨blocks, hheader⟩ := ordinal_header hord
  have hwidth := (validatedMask_exact hm).2
  refine ⟨header, address, mask, entryFields_exact hentry, blocks, hheader, ?_⟩
  rw [hwidth, hheader]
  exact ProjectionFields.headerTally_list Prod.fst Prod.snd blocks

theorem insertSelectedWord_outputSize :
    AffineRecoveryProjectionLayoutWordsSpec.OutputSize tagOption insertSelectedWord := by
  refine ⟨Polynomial.X + 1, ?_⟩
  intro input
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  cases h : insertSelectedWord input with
  | none => simp [tagOption]
  | some out =>
    obtain ⟨⟨header, address, mask⟩, hentry, hselected⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨idx, _, hselected⟩ := Option.bind_eq_some_iff.mp hselected
    obtain ⟨checked, hm, hout⟩ := Option.bind_eq_some_iff.mp hselected
    have hmask : out.length = mask.length :=
      (setMaskBit_exact_length hout).trans (congrArg List.length (validatedMask_exact hm).1)
    rw [entryFields_exact hentry]
    simp only [tagOption, Option.map_some, Option.getD_some, List.length_cons,
      TopicsUA.CSP.pairWords_length, hmask]
    omega

end CoordinateOrdinal

/-- Checked insertion into an exactly sized ambient selection mask. -/
abbrev insertSelectedWord := CoordinateOrdinal.insertSelectedWord

theorem insertSelectedWord_time : polyTime id tagOption insertSelectedWord :=
  CoordinateOrdinal.insertSelectedWord_time

theorem insertSelectedWord_outputSize :
    AffineRecoveryProjectionLayoutWordsSpec.OutputSize tagOption insertSelectedWord :=
  CoordinateOrdinal.insertSelectedWord_outputSize

theorem insertSelectedWord_sound {input output : Word}
    (h : insertSelectedWord input = some output) :
    ∃ header address mask : Word, input = pairWords header (pairWords address mask) ∧
      AffineRecoveryProjectionLayoutWordsSpec.CompleteMaskInput header mask :=
  CoordinateOrdinal.insertSelectedWord_sound h

theorem insertSelectedWord_encode (P : PrimeSpace) (c : P.Coordinate) (s : Finset P.Coordinate) :
    insertSelectedWord (pairWords (encodeSpace P) (pairWords (encodeCoordinate c) (encodeSelected P s))) =
      some (encodeSelected P (insert c s)) :=
  CoordinateOrdinal.insertSelectedWord_encode P c s

theorem insertSelectedWord_correct :
    AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelectedWord :=
  ⟨⟨insertSelectedWord_time, insertSelectedWord_outputSize⟩,
    fun _ _ => insertSelectedWord_sound, insertSelectedWord_encode⟩

theorem projectionLayoutWords :
    AffineRecoveryProjectionLayoutWordsSpec.ProjectionLayoutWords :=
  ⟨projectHeaderWord, insertSelectedWord, projectedSeedRequestWord, pendingAddresses, startProjected,
    ⟨⟨projectHeaderWord_time, projectHeaderWord_size⟩, projectHeaderWord_sound,
      projectHeaderWord_encodeSelected⟩,
    insertSelectedWord_correct,
    ⟨⟨projectedSeedRequestWord_time, projectedSeedRequestWord_size⟩, projectedSeedRequestWord_sound,
      projectedSeedRequestWord_encodeSelected⟩,
    ⟨⟨pendingAddresses_time, pendingAddresses_length_bound⟩, pendingAddresses_encodeSpace⟩,
    ⟨startProjected_time, startProjected_size, startProjected_encodeSpace⟩⟩

end TopicsUA.CSP.Runtime.AffineRecoveryWords.ProjectedRecovery
