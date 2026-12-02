import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineHeaderScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineHeaderScans

open TimeModelSpec (Word unary readUnary readList polyTime optionalPair separatePair pairWords)
open FrameEncoding
open FrameEncoding.RetainedPair
open AffineHeaderScansSpec (readHeaderEntry writeHeaderEntry frameHeaderEntries)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readCounted_exact readShapeEntry_exact readNumericSpace readSeedDimension
  checkShape orderedShape_eq_true from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

abbrev SpaceHeader := AffineHeaderScansSpec.SpaceHeader
abbrev writeSpaceHeader := AffineHeaderScansSpec.writeSpaceHeader
abbrev validSpaceHeader := AffineHeaderScansSpec.validSpaceHeader
abbrev readSpaceHeader := AffineHeaderScansSpec.readSpaceHeader
abbrev blockWidth := AffineHeaderScansSpec.blockWidth
abbrev readUnaryField := AffineHeaderScansSpec.readUnaryField
abbrev readSpaceHeaderPrefix := AffineHeaderScansSpec.readSpaceHeaderPrefix
abbrev completeSpaceHeaderTag := AffineHeaderScansSpec.completeSpaceHeaderTag
abbrev readBlockWidth := AffineHeaderScansSpec.readBlockWidth
abbrev writeSpaceHeaderReply := AffineHeaderScansSpec.writeSpaceHeaderReply

private theorem readHeaderEntry_exact {w tail : Word} {r : Nat × Nat} :
    readHeaderEntry w = some (r, tail) ↔ w = writeHeaderEntry r ++ tail :=
  readShapeEntry_exact

theorem readHeaderSyntax_exact {w tail : Word} {header : SpaceHeader} :
    FrameEncodingSpec.readCounted readHeaderEntry w = some (header, tail) ↔
      w = writeSpaceHeader header ++ tail :=
  readCounted_exact (fun {_ _ _} => readHeaderEntry_exact)

theorem readSpaceHeader_exact (m : Nat) (input : Word) (header : SpaceHeader) (suffix : Word) :
    readSpaceHeader m input = some (header, suffix) ↔
      validSpaceHeader m header ∧ input = writeSpaceHeader header ++ suffix := by
  unfold readSpaceHeader AffineHeaderScansSpec.readSpaceHeader
  cases hr : FrameEncodingSpec.readCounted readHeaderEntry input with
  | none => simp [← readHeaderSyntax_exact, hr]
  | some data =>
    obtain ⟨ds, tail⟩ := data
    simp only [← readHeaderSyntax_exact, hr, Option.some.injEq, Prod.mk.injEq]
    change (if validSpaceHeader m ds then some (ds, tail) else none) =
      some (header, suffix) ↔ validSpaceHeader m header ∧ ds = header ∧ tail = suffix
    split
    · rename_i h
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨h, rfl, rfl⟩
      · rintro ⟨_, rfl, rfl⟩
        rfl
    · rename_i h
      constructor
      · intro he
        cases he
      · rintro ⟨hv, rfl, rfl⟩
        exact (h hv).elim

theorem readBlockWidth_encode (m : Nat) (header : SpaceHeader) (p : Nat)
    (h : validSpaceHeader m header) :
    readBlockWidth m (unary p ++ writeSpaceHeader header) = unary (blockWidth header p) := by
  have hr : readSpaceHeader m (writeSpaceHeader header) = some (header, []) :=
    (readSpaceHeader_exact _ _ _ _).mpr ⟨h, by simp⟩
  simp [readBlockWidth, AffineHeaderScansSpec.readBlockWidth, readUnary_encode, hr]

theorem writeSpaceHeaderReply_time : polyTime id id writeSpaceHeaderReply :=
  FrameEncoding.CountedRecords.flattenTime

theorem writeSpaceHeaderReply_encode (header : SpaceHeader) :
    writeSpaceHeaderReply (frameHeaderEntries header) = true :: writeSpaceHeader header := by
  change FrameEncoding.CountedRecords.flatten (frameHeaderEntries header) =
    true :: writeSpaceHeader header
  simpa [frameHeaderEntries, writeSpaceHeader,
    AffineHeaderScansSpec.writeSpaceHeader, List.flatMap_def] using
    FrameEncoding.CountedRecords.flatten_writeCounted (header.map writeHeaderEntry)

private theorem checkShape_eq_valid (m : Nat) (header : SpaceHeader) :
    checkShape m header = true ↔ validSpaceHeader m header := by
  simp only [validSpaceHeader, AffineHeaderScansSpec.validSpaceHeader, checkShape, Bool.and_eq_true,
    orderedShape_eq_true, List.pairwise_map, List.all_eq_true, ScopedFieldWords.trialPrime_eq,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
  apply and_congr_right'
  constructor
  · intro h p hp
    exact ⟨(h p hp).1, fun hk => (h p hp).2.resolve_left hk⟩
  · intro h p hp
    exact ⟨(h p hp).1, or_iff_not_imp_left.mpr (h p hp).2⟩

private theorem readNumericSpace_eq (m : Nat) (w : Word) :
    readNumericSpace m w = readSpaceHeader m w := by
  unfold readNumericSpace readSpaceHeader AffineHeaderScansSpec.readSpaceHeader
  let parse := FrameEncodingSpec.readCounted readHeaderEntry w
  change parse.bind _ = parse.bind _
  apply congrArg (fun f : SpaceHeader × Word → Option (SpaceHeader × Word) => parse.bind f)
  funext q
  obtain ⟨ds, tail⟩ := q
  change (if checkShape m ds then some (ds, tail) else none) =
    (if validSpaceHeader m ds then some (ds, tail) else none)
  by_cases hv : validSpaceHeader m ds
  · rw [ite_eq_left hv, ite_eq_left ((checkShape_eq_valid m ds).mpr hv)]
  · rw [ite_eq_right hv, ite_eq_right (mt (checkShape_eq_valid m ds).mp hv)]

private def completeSeedReply (m : Nat) (w : Word) : Word :=
  ScopedFieldWords.runSeeds m (unary 9 ++ w)

private theorem completeSeedReply_time {m : Nat} (hm : 3 ≤ m) :
    polyTime id id (completeSeedReply m) :=
  FrameWordScans.polyTime_comp (FrameEncoding.TableReplyParts.prependTime (unary 9)) (ScopedFieldWords.runSeeds_polyTime hm)

private theorem completeSeedReply_head (m : Nat) (w : Word) :
    (completeSeedReply m w).head? =
      match readSpaceHeader m w with
      | some (_, []) => some true
      | _ => none := by
  simp only [completeSeedReply, ScopedFieldWords.runSeeds,
    readSeedDimension, readUnary_encode, ne_eq, readNumericSpace_eq]
  cases hd : readSpaceHeader m w with
  | none => simp [hd]
  | some r =>
    obtain ⟨ds, tail⟩ := r
    cases tail <;> simp [hd, ScopedFieldWords.SeedWriter.seedWord]

private theorem completeSeedReply_valid (m : Nat) (header : SpaceHeader) :
    (completeSeedReply m (writeSpaceHeader header)).head? =
      if validSpaceHeader m header then some true else none := by
  have hs : FrameEncodingSpec.readCounted readHeaderEntry (writeSpaceHeader header) =
      some (header, []) := readHeaderSyntax_exact.mpr (by simp)
  rw [completeSeedReply_head]
  unfold readSpaceHeader AffineHeaderScansSpec.readSpaceHeader
  rw [hs]
  by_cases h : validSpaceHeader m header <;> simp [h]

section UnaryWordField

open TimeModelSpec (Word optionalPair separatePair polyTime unary readUnary)
open FrameEncoding
open FrameEncoding.RetainedPair
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Give a success tag for a nonempty input, preserving the remaining bits. -/
private def presentWord : Word → Word
  | [] => []
  | _ :: tail => true :: tail

private theorem presentWord_time : polyTime id id presentWord := by
  let first : Word → Option Word
    | [_] => some []
    | _ => none
  have h := FrameEncoding.BoundedPrefix.time 1 0 first (by
    intro pref output _ hp
    rcases pref with _ | ⟨b,pref⟩
    · cases hp
    rcases pref with _ | ⟨a,pref⟩
    · cases hp
      simp
    · cases hp)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨b,bits⟩)
  · rfl
  cases b <;> rfl

theorem readUnaryField_time : polyTime id optionalPair readUnaryField := by
  let front := FrameEncoding.DomainHeader.unaryPrefix
  let rest := FrameEncoding.DomainHeader.dropCounts ∘ fun w : Word => [false] ++ w
  have hfront : polyTime id id front := FrameEncoding.DomainHeader.unaryPrefixTime
  have hrest : polyTime id id rest := FrameWordScans.polyTime_comp
    (FrameEncoding.TableReplyParts.prependTime [false]) FrameEncoding.DomainHeader.dropCountsTime
  have hp : polyTime separatePair id (fun p : Word × Word => true :: separatePair p) :=
    RetainedPair.reencode separatePair (eb := id) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have hkeep := FrameWordScans.polyTime_comp (RetainedPair.fanout hfront hrest) hp
  have hcheck : polyTime id id (presentWord ∘ front) :=
    FrameWordScans.polyTime_comp hfront presentWord_time
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hkeep hcheck)
    RetainedPair.selectPayloadTime
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro input
  unfold readUnaryField AffineHeaderScansSpec.readUnaryField
  cases he : readUnary input with
  | none =>
    simp [RetainedPair.selectPayload, presentWord, front, FrameEncoding.DomainHeader.unaryPrefix,
      he, optionalPair, Function.comp_def]
    rfl
  | some p =>
    obtain ⟨n, tail⟩ := p
    have htag : (presentWord (unary n)).head? = some true := by cases n <;> rfl
    simp [RetainedPair.selectPayload, front, FrameEncoding.DomainHeader.unaryPrefix,
      rest, FrameEncoding.DomainHeader.dropCounts, TimeModelSpec.readUnary,
      he, optionalPair, Function.comp_def, htag]
    rfl

end UnaryWordField


private def emptySuffixTag : Word → Word
  | [] => [true]
  | _ :: _ => []

private theorem completePairTag_time :
    polyTime optionalPair id (fun p : Option (Word × Word) =>
      match p with
      | some (_, []) => [true]
      | _ => []) := by
  have he : polyTime id id emptySuffixTag :=
    ControlSummary.boundedLookup 0 emptySuffixTag [] (by intro w h; cases w <;> simp_all [emptySuffixTag])
      (by intro w; simp)
  have h := RetainedPair.runOptional (FrameWordScans.polyTime_comp RetainedPair.secondTime he)
  refine RetainedPair.reencode id (fun p => by cases p <;> rfl) ?_ h
  rintro (_ | ⟨_,rest⟩)
  · rfl
  cases rest <;> rfl

private theorem completeSpaceHeaderTag_of_prefix (m : Nat)
    (h : polyTime id optionalPair (readSpaceHeaderPrefix m)) :
    polyTime id id (completeSpaceHeaderTag m) := by
  refine RetainedPair.reencode id (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp h completePairTag_time)
  intro input
  unfold completeSpaceHeaderTag readSpaceHeaderPrefix
    AffineHeaderScansSpec.completeSpaceHeaderTag AffineHeaderScansSpec.readSpaceHeaderPrefix
  simp only [id_eq, Function.comp_apply]
  cases hread : AffineHeaderScansSpec.readSpaceHeader m input with
  | none => rfl
  | some p =>
    obtain ⟨header, tail⟩ := p
    cases tail <;> rfl

private theorem successHeadTag_time :
    polyTime id id (fun w : Word => if w.head? = some true then [true] else []) := by
  let lookup : Word → Option Word
    | [true] => some []
    | _ => none
  have hp : polyTime id id (BoundedPrefix.reply 1 lookup) := by
    apply BoundedPrefix.time 1 0
    rintro (_ | ⟨bit,rest⟩) output _ h
    · cases h
    cases bit <;> cases rest <;> cases h
    simp
  have hc : polyTime (id : Word → Word) id (fun _ => ([true] : Word)) :=
    ControlSummary.boundedLookup 0 _ [true] (fun _ _ => rfl) (fun _ => by simp)
  refine RetainedPair.reencode id (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (RetainedPair.fanout hc hp) RetainedPair.selectPayloadTime)
  rintro (_ | ⟨bit,tail⟩)
  · rfl
  cases bit <;> rfl

private def equalOrderTag (w : Word) : Word :=
  if w = [true, false, true] then [true] else []

private theorem equalWordsTag_time :
    polyTime separatePair id (fun p : Word × Word => if p.1 = p.2 then [true] else []) := by
  have hpair : polyTime separatePair id (fun p : Word × Word => pairWords p.1 p.2) :=
    TopicsUA.CSP.pairWords_polyTime
  have horder : polyTime id id FrameWordScansSpec.compareWords :=
    RetainedPair.forget FrameWordScans.compareWordsTime
  have htag : polyTime id id equalOrderTag :=
    ControlSummary.boundedLookup 3 equalOrderTag [] (by
      intro w h
      unfold equalOrderTag
      split
      · rename_i he
        simp [he] at h
      · rfl) (by intro w; simp)
  refine RetainedPair.reencode id (fun _ => rfl) ?_ (FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hpair horder) htag)
  rintro ⟨x,y⟩
  simp only [id_eq, Function.comp_apply, FrameWordScansSpec.compareWords,
    (FrameWordScans.codec.2.2 _ _ _).mpr rfl]
  change (if x = y then [true] else []) = equalOrderTag
    (FrameWordScansSpec.reply (some (FrameWordScansSpec.orderCode (compare x y))))
  have heq : compare x y = .eq ↔ x = y := Std.compare_eq_iff_eq
  cases h : compare x y <;>
    simp [FrameWordScansSpec.reply, FrameWordScansSpec.orderCode, equalOrderTag, ← heq, h]


open Function (update)
open Polynomial (C X)
open private readShapeEntry readShapeEntry_exact encodeShapeEntry
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private Action Action.perform Action.skip Action.push Action.pop Action.move
  Code Code.action Code.seq Code.test Code.loop Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.yes Code.Runs.no Code.Runs.stop Code.Runs.again Store only
  Code.polyTime readUnaryInto readUnaryInto_some readUnaryInto_none readUnary_none_iff
  clearStack clearStack_run moveStack moveStack_run copyStack copyStack_run
  readPairWith readPairWith_some readPairWith_none pairFields repeatUnlessError clearKeys clearKeys_run
  withoutKeys
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

namespace SyntaxScan

private abbrev tally (n : Nat) : Word := List.replicate n true

private def entry (zeroDimensions : Bool) (row : Nat × Nat) : Word :=
  unary row.1 ++ unary (if zeroDimensions then 0 else row.2)

private def fields (zeroDimensions : Bool) (rows : List (Nat × Nat)) : Word :=
  rows.flatMap (entry zeroDimensions)

/-- Parse the counted prime/dimension list without yet imposing its arithmetic conditions. -/
def readHeaderSyntax (zeroDimensions : Bool) (w : Word) : Option (Word × Word) :=
  (FrameEncodingSpec.readCounted readHeaderEntry w).map fun (rows, suffix) =>
    (writeSpaceHeader (if zeroDimensions then rows.map (fun row => (row.1, 0)) else rows), suffix)

private theorem write_normalized (z : Bool) (rows : SpaceHeader) :
    writeSpaceHeader (if z then rows.map (fun row => (row.1, 0)) else rows) =
      unary rows.length ++ fields z rows := by
  cases z <;>
    simp [writeSpaceHeader, AffineHeaderScansSpec.writeSpaceHeader, fields, List.flatMap_map] <;> rfl

private inductive Port
  | input | accum | count | prime | dim | error | temp | output
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .accum, .count, .prime, .dim, .error, .temp, .output}, by intro p; cases p <;> simp⟩

private structure Cursor where
  suffix : Word
  reversed : Word
  failed : Bool

private def stock (s : Cursor) (n : Nat := 0) (p d temp out : Word := []) : Store Port
  | .input => s.suffix
  | .accum => s.reversed
  | .count => tally n
  | .prime => p
  | .dim => d
  | .error => if s.failed then [true] else []
  | .temp => temp
  | .output => out

private def advance (zeroDimensions : Bool) (s : Cursor) : Cursor :=
  if s.failed then s else
    match readShapeEntry s.suffix with
    | none => ⟨[], s.reversed, true⟩
    | some (row, suffix) => ⟨suffix, (entry zeroDimensions row).reverse ++ s.reversed, false⟩

private def walk (zeroDimensions : Bool) : Nat → Cursor → Cursor
  | 0, s => s
  | n + 1, s => walk zeroDimensions n (advance zeroDimensions s)

private theorem walk_failed (z : Bool) (n : Nat) (s : Cursor) (h : s.failed = true) :
    walk z n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [walk, advance, h] using ih

private theorem walk_correct (z : Bool) (n : Nat) (w rev : Word) :
    match readList readShapeEntry n w with
    | none => (walk z n ⟨w, rev, false⟩).failed = true
    | some (rows, tail) =>
      walk z n ⟨w, rev, false⟩ = ⟨tail, (fields z rows).reverse ++ rev, false⟩ ∧
        rows.length = n := by
  induction n generalizing w rev with
  | zero => simp [readList, walk, fields]
  | succ n ih =>
    cases hp : readShapeEntry w with
    | none => simp [readList, hp, walk, advance, walk_failed]
    | some x =>
      obtain ⟨row, tail⟩ := x
      have hi := ih tail ((entry z row).reverse ++ rev)
      cases ht : readList readShapeEntry n tail with
      | none => simpa [readList, hp, ht, walk, advance] using hi
      | some x =>
        obtain ⟨rows, suffix⟩ := x
        simpa [readList, hp, ht, walk, advance, fields, List.reverse_append, List.append_assoc]
          using hi

private def extent (s : Cursor) : Nat := s.suffix.length + s.reversed.length

private theorem advance_extent (z : Bool) (s : Cursor) : extent (advance z s) ≤ extent s := by
  cases hf : s.failed
  · cases he : readShapeEntry s.suffix with
    | none => simp [extent, advance, hf, he]
    | some x =>
      obtain ⟨⟨p,d⟩, tail⟩ := x
      have hw := congrArg List.length (readShapeEntry_exact.mp he)
      cases z <;>
        simp only [extent, advance, hf, he, entry, encodeShapeEntry, unary, Bool.false_eq_true,
          ite_false, ite_true, List.length_append, List.length_replicate, List.length_cons,
          List.length_reverse] at hw ⊢ <;> omega
  · simp [advance, hf]

private theorem walk_extent (z : Bool) (n : Nat) (s : Cursor) :
    extent (walk z n s) ≤ extent s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih => exact (ih _).trans (advance_extent z s)

private def emitRow (z : Bool) : Code Port :=
  Code.seq (moveStack .prime .accum)
    (Code.seq (Code.action (Action.push .accum false))
      (Code.seq (if z then clearStack .dim else moveStack .dim .accum)
        (Code.action (Action.push .accum false))))

private theorem emitRow_run (z : Bool) (p d n : Nat) (tail rev : Word) :
    Code.Runs (emitRow z) (stock ⟨tail, rev, false⟩ n (tally p) (tally d))
      (stock ⟨tail, (entry z (p,d)).reverse ++ rev, false⟩ n) (2 * (p + d) + 4) := by
  let a : Cursor := ⟨tail, rev, false⟩
  let rev₁ := tally p ++ rev
  let rev₂ := false :: rev₁
  let rev₃ := tally (if z then 0 else d) ++ rev₂
  let s₀ := stock a n (tally p) (tally d)
  let s₁ := stock ⟨tail, rev₁, false⟩ n [] (tally d)
  let s₂ := stock ⟨tail, rev₂, false⟩ n [] (tally d)
  let s₃ := stock ⟨tail, rev₃, false⟩ n
  have h₁ := moveStack_run Port.prime Port.accum (by decide) s₀
  have he₁ : update (update s₀ Port.prime []) Port.accum ((s₀ Port.prime).reverse ++ s₀ Port.accum) = s₁ := by
    funext k; cases k <;> simp [s₀, s₁, a, stock, rev₁]
  rw [he₁] at h₁
  simp only [s₀, stock, List.length_replicate] at h₁
  have h₂ := Code.Runs.action (Action.push Port.accum false) s₁
  have he₂ : Action.perform (Action.push Port.accum false) s₁ = s₂ := by
    funext k; cases k <;> simp [Action.perform, s₁, s₂, stock, rev₂]
  rw [he₂] at h₂
  have h₃ : Code.Runs (if z then clearStack .dim else moveStack .dim .accum) s₂ s₃ (2*d+1) := by
    cases z
    · have hh := moveStack_run Port.dim Port.accum (by decide) s₂
      have he : update (update s₂ Port.dim []) Port.accum ((s₂ Port.dim).reverse ++ s₂ Port.accum) = s₃ := by
        funext k; cases k <;> simp [s₂, s₃, stock, rev₃]
      rw [he] at hh
      simpa only [Bool.false_eq_true, ite_false, s₂, stock, List.length_replicate] using hh
    · have hh := clearStack_run Port.dim s₂
      have he : update s₂ Port.dim [] = s₃ := by
        funext k; cases k <;> simp [s₂, s₃, stock, rev₃]
      rw [he] at hh
      simpa only [ite_true, s₂, stock, List.length_replicate] using hh
  have h₄ := Code.Runs.action (Action.push Port.accum false) s₃
  have he₄ : Action.perform (Action.push Port.accum false) s₃ =
      stock ⟨tail, (entry z (p,d)).reverse ++ rev, false⟩ n := by
    funext k; cases k <;>
      simp [Action.perform, s₃, stock, rev₃, rev₂, rev₁, entry, unary, List.reverse_append, List.append_assoc]
  rw [he₄] at h₄
  have h := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))
  have hh : (2*p+1)+(1+((2*d+1)+1)) = 2*(p+d)+4 := by omega
  rw [hh] at h
  exact h

private def readRow (z : Bool) : Code Port :=
  readPairWith .input .prime .dim .error (emitRow z)

private theorem readRow_run (z : Bool) (s : Cursor) (n : Nat) (hf : s.failed = false) :
    ∃ t ≤ 4 * s.suffix.length + 12,
      Code.Runs (readRow z) (stock s n) (stock (advance z s) n) t := by
  cases he : readShapeEntry s.suffix with
  | none =>
    obtain ⟨t, ht, hr⟩ := readPairWith_none Port.input Port.prime Port.dim Port.error (emitRow z)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (stock s n) rfl rfl (by simp [stock, hf]) he
    have hh : update (update (stock s n) Port.input []) Port.error [true] =
        stock (advance z s) n := by
      funext k; cases k <;> simp [stock, advance, hf, he]
    rw [hh] at hr
    exact ⟨t, by simpa [stock] using (ht.trans (Nat.le_succ _)), hr⟩
  | some x =>
    obtain ⟨⟨p,d⟩, tail⟩ := x
    have hw : s.suffix = unary p ++ unary d ++ tail := by
      simpa [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp he
    have hh : pairFields (stock s n) Port.input Port.prime Port.dim p d tail =
        stock ⟨tail, s.reversed, false⟩ n (tally p) (tally d) := by
      funext k; cases k <;> simp [pairFields, stock, hf]
    have hr := emitRow_run z p d n tail s.reversed
    rw [← hh] at hr
    have ha := readPairWith_some Port.input Port.prime Port.dim Port.error (emitRow z)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (stock s n) _ rfl rfl (by simp [stock, hf]) p d tail _ hr
    rw [← hw, show update (stock s n) Port.input s.suffix = stock s n from
      Function.update_eq_self _ _] at ha
    have hl := congrArg List.length hw
    simp only [List.length_append, unary, List.length_cons, List.length_replicate, List.length_nil] at hl
    exact ⟨2 * (p+d) + 8 + (2 * (p+d)+4), by omega, by simpa [readRow, advance, hf, he] using ha⟩

private def scanRows (z : Bool) : Code Port := repeatUnlessError .count .error (readRow z)

private theorem scanRows_run (z : Bool) (n N : Nat) (s : Cursor) (hs : extent s ≤ N) :
    ∃ t ≤ (4*N+16)*n+1,
      Code.Runs (scanRows z) (stock s n) (stock (walk z n s)) t := by
  induction n generalizing s with
  | zero => exact ⟨1, by simp, Code.Runs.stop rfl⟩
  | succ n ih =>
    have hp := Code.Runs.action (Action.pop Port.count) (stock s (n+1))
    have hpop : Action.perform (Action.pop Port.count) (stock s (n+1)) = stock s n := by
      funext k; cases k <;> simp [Action.perform, stock, List.replicate_succ]
    rw [hpop] at hp
    have hbody : ∃ t ≤ 4*N+14,
        Code.Runs (Code.test Port.error Option.isSome (Code.action Action.skip) (readRow z))
          (stock s n) (stock (advance z s) n) t := by
      cases hf : s.failed
      · obtain ⟨t, ht, hr⟩ := readRow_run z s n hf
        unfold extent at hs
        exact ⟨1+t, by omega, Code.Runs.no (by simp [stock, hf]) hr⟩
      · rw [show advance z s = s by simp [advance, hf]]
        exact ⟨2, by omega, Code.Runs.yes (by simp [stock, hf]) (Code.Runs.action Action.skip _)⟩
    obtain ⟨t, ht, hb⟩ := hbody
    obtain ⟨r, hr, htail⟩ := ih (advance z s) ((advance_extent z s).trans hs)
    have hhead : (((stock s (n+1)) Port.count).head? == some true) = true := by
      simp [stock, List.replicate_succ]
    refine ⟨1+(1+t)+r, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again hhead (Code.Runs.seq hp hb) htail

private def rememberCount : Code Port :=
  Code.seq (copyStack .count .accum .temp) (Code.action (Action.push .accum false))

private theorem rememberCount_run (n : Nat) (tail : Word) :
    Code.Runs rememberCount (stock ⟨tail, [], false⟩ n)
      (stock ⟨tail, (unary n).reverse, false⟩ n) (6*n+3) := by
  let s := stock ⟨tail, [], false⟩ n
  let t := stock ⟨tail, tally n, false⟩ n
  have h₁ := copyStack_run Port.count Port.accum Port.temp
    (by decide) (by decide) (by decide) s rfl
  have e₁ : update s Port.accum (s Port.count ++ s Port.accum) = t := by
    funext k; cases k <;> simp [s, t, stock]
  rw [e₁] at h₁
  have h₂ := Code.Runs.action (Action.push Port.accum false) t
  have e₂ : Action.perform (Action.push Port.accum false) t =
      stock ⟨tail, (unary n).reverse, false⟩ n := by
    funext k; cases k <;> simp [t, stock, unary, Action.perform]
  rw [e₂] at h₂
  have h := Code.Runs.seq h₁ h₂
  simpa only [rememberCount, s, stock, List.length_replicate] using h

private def emitTagged (rev out : Port) : Code Port :=
  Code.loop rev Option.isSome
    (Code.seq (Code.action (Action.move rev out)) (Code.action (Action.push out true)))

private theorem emitTagged_run (w out : Word) :
    Code.Runs (emitTagged .accum .output) (stock ⟨[], w, false⟩ 0 [] [] [] out)
      (only .output (w.reverse.flatMap (fun bit => [true, bit]) ++ out)) (3*w.length+1) := by
  induction w generalizing out with
  | nil =>
    have h : stock ⟨[], [], false⟩ 0 [] [] [] out = only .output out := by
      funext k; cases k <;> rfl
    simp only [List.reverse_nil, List.flatMap_nil, List.nil_append, List.length_nil, Nat.mul_zero]
    rw [← h]
    exact Code.Runs.stop rfl
  | cons bit w ih =>
    let s := stock ⟨[], bit::w, false⟩ 0 [] [] [] out
    let a := stock ⟨[], w, false⟩ 0 [] [] [] (bit::out)
    let b := stock ⟨[], w, false⟩ 0 [] [] [] (true::bit::out)
    have h₁ := Code.Runs.action (Action.move Port.accum Port.output) s
    have h₂ := Code.Runs.action (Action.push Port.output true) a
    have e₁ : Action.perform (Action.move Port.accum Port.output) s = a := by
      funext k; cases k <;> rfl
    have e₂ : Action.perform (Action.push Port.output true) a = b := by
      funext k; cases k <;> rfl
    rw [e₁] at h₁
    rw [e₂] at h₂
    have h := Code.Runs.again (k := Port.accum) (f := Option.isSome)
      (show (s Port.accum).head?.isSome = true from rfl) (Code.Runs.seq h₁ h₂)
      (ih (true::bit::out))
    simpa [emitTagged, s, List.reverse_cons, List.flatMap_append, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private def accept : Code Port :=
  Code.seq (moveStack .input .temp)
    (Code.seq (moveStack .temp .output)
      (Code.seq (Code.action (Action.push .output false))
        (Code.seq (emitTagged .accum .output)
          (Code.action (Action.push .output true)))))

private theorem accept_run (w tail : Word) :
    Code.Runs accept (stock ⟨tail, w.reverse, false⟩)
      (only .output (optionalPair (some (w, tail))))
      (3*w.length+4*tail.length+5) := by
  let s := stock ⟨tail, w.reverse, false⟩
  let a := stock ⟨[], w.reverse, false⟩ 0 [] [] tail.reverse
  let b := stock ⟨[], w.reverse, false⟩ 0 [] [] [] tail
  let c := stock ⟨[], w.reverse, false⟩ 0 [] [] [] (false::tail)
  let d := only Port.output (separatePair (w, tail))
  have h₁ := moveStack_run Port.input Port.temp (by decide) s
  have h₂ := moveStack_run Port.temp Port.output (by decide) a
  have h₃ := Code.Runs.action (Action.push Port.output false) b
  have h₄ := emitTagged_run w.reverse (false::tail)
  have h₅ := Code.Runs.action (Action.push Port.output true) d
  have e₁ : update (update s Port.input []) Port.temp ((s Port.input).reverse ++ s Port.temp) = a := by
    funext k; cases k <;> simp [s, a, stock]
  have e₂ : update (update a Port.temp []) Port.output ((a Port.temp).reverse ++ a Port.output) = b := by
    funext k; cases k <;> simp [a, b, stock]
  have e₃ : Action.perform (Action.push Port.output false) b = c := by
    funext k; cases k <;> rfl
  have e₅ : Action.perform (Action.push Port.output true) d =
      only .output (optionalPair (some (w, tail))) := by
    funext k; cases k <;> rfl
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  rw [e₅] at h₅
  change Code.Runs _ c (only .output (w.reverse.reverse.flatMap (fun bit => [true, bit]) ++ false::tail)) _ at h₄
  rw [show only Port.output (w.reverse.reverse.flatMap (fun bit => [true, bit]) ++ false::tail) = d
    from by simp only [List.reverse_reverse, d]; rfl] at h₄
  have h := Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ (Code.Runs.seq h₄ h₅)))
  simp only [s, a, stock, List.length_reverse] at h
  convert h using 1 <;> first | rfl | omega

private def reject : Code Port := clearKeys [.input, .accum, .count, .error]

private theorem reject_run (s : Cursor) (n N : Nat) (hs : extent s ≤ N) (hn : n ≤ N) :
    ∃ t ≤ 8*N+13, Code.Runs reject (stock s n) (only .output []) t := by
  have hsize : ∀ k ∈ ([.input, .accum, .count, .error] : List Port), ((stock s n) k).length ≤ N+1 := by
    intro k hk
    unfold extent at hs
    cases hf : s.failed <;> cases k <;>
      simp [stock, hf] at hk ⊢ <;> omega
  obtain ⟨t, ht, hr⟩ := clearKeys_run _ _ _ hsize
  have hf : withoutKeys [.input, .accum, .count, .error] (stock s n) = only .output [] := by
    funext k; cases k <;> simp [withoutKeys, stock, only]
  rw [hf] at hr
  exact ⟨t, by simp at ht; omega, hr⟩

private def finish : Code Port :=
  Code.test .error Option.isSome reject accept

private def readSyntax (z : Bool) : Code Port :=
  Code.seq (readUnaryInto .input .count .error)
    (Code.test .error Option.isSome reject
      (Code.seq rememberCount (Code.seq (scanRows z) finish)))

theorem readHeaderSyntax_time (z : Bool) : polyTime id optionalPair (readHeaderSyntax z) := by
  let P : Polynomial Nat := C 4 * X ^ 2 + C 32 * X + C 23
  apply Code.polyTime (readSyntax z) .input .output id optionalPair (readHeaderSyntax z) P
  intro w
  have hrun : FrameEncodingSpec.readCounted readHeaderEntry w =
      (readUnary w).bind (fun (n, tail) => readList readShapeEntry n tail) := rfl
  cases hn : readUnary w with
  | none =>
    have hw : w = tally w.length := (readUnary_none_iff w).mp hn
    have h₁ := readUnaryInto_none Port.input Port.count Port.error
      (by decide) (by decide) (by decide) (fun _ => ([] : Word)) w.length
    have hi : update (fun _ : Port => ([] : Word)) .input (tally w.length) = only .input w := by
      rw [← hw]
      funext k; cases k <;> rfl
    have ht : update (update (update (fun _ : Port => ([] : Word)) .input []) .count
        (tally w.length ++ [])) .error [true] = stock ⟨[], [], true⟩ w.length := by
      funext k; cases k <;> simp [stock]
    rw [hi, ht] at h₁
    obtain ⟨t, ht, h₂⟩ := reject_run ⟨[], [], true⟩ w.length w.length (by simp [extent]) le_rfl
    have h := Code.Runs.seq h₁ (Code.Runs.yes
      (k := Port.error) (f := Option.isSome)
      (b := Code.seq rememberCount (Code.seq (scanRows z) finish)) rfl h₂)
    refine ⟨2 * w.length + 3 + (1 + t), ?_, ?_⟩
    · simp [P]; omega
    · simpa [readSyntax, readHeaderSyntax, hrun, hn, TimeModelSpec.optionalPair] using h
  | some x =>
    obtain ⟨n, tail⟩ := x
    let N := w.length
    let s : Cursor := ⟨tail, (unary n).reverse, false⟩
    have hw : w = unary n ++ tail := readUnary_exact.mp hn
    have hs : extent s = N := by simp [s, N, hw, extent, Nat.add_comm]
    have hlen : n + 1 + tail.length = N := by
      simp [N, hw, unary, Nat.add_comm, Nat.add_left_comm]
    have h₁ := readUnaryInto_some Port.input Port.count Port.error (by decide)
      (fun _ => ([] : Word)) n tail
    have hi : update (fun _ : Port => ([] : Word)) .input (unary n ++ tail) = only .input w := by
      rw [← hw]
      funext k; cases k <;> rfl
    have he : update (update (fun _ : Port => ([] : Word)) .input tail) .count
        (tally n ++ []) = stock ⟨tail, [], false⟩ n := by
      funext k; cases k <;> simp [stock]
    rw [hi, he] at h₁
    have h₂ := rememberCount_run n tail
    obtain ⟨t, ht, h₃⟩ := scanRows_run z n N s hs.le
    have hb := (walk_extent z n s).trans hs.le
    have hi := walk_correct z n tail (unary n).reverse
    change (match readList readShapeEntry n tail with
      | none => (walk z n s).failed = true
      | some (rows, suffix) =>
        walk z n s = ⟨suffix, (fields z rows).reverse ++ (unary n).reverse, false⟩ ∧
          rows.length = n) at hi
    have hfinish : ∃ r ≤ 8*N+14,
        Code.Runs finish (stock (walk z n s)) (only .output (optionalPair (readHeaderSyntax z w))) r := by
      cases hl : readList readShapeEntry n tail with
      | none =>
        simp only [hl] at hi
        obtain ⟨u, hu, hr⟩ := reject_run (walk z n s) 0 N hb (Nat.zero_le _)
        exact ⟨1+u, by omega, by
          simpa [finish, readHeaderSyntax, hrun, hn, hl, TimeModelSpec.optionalPair] using
            (Code.Runs.yes (k := Port.error) (f := Option.isSome) (b := accept) (by simp [stock, hi]) hr)⟩
      | some y =>
        obtain ⟨rows, suffix⟩ := y
        simp only [hl] at hi
        let headerWord := unary n ++ fields z rows
        have hrev : (fields z rows).reverse ++ (unary n).reverse = headerWord.reverse := by
          simp [headerWord, List.reverse_append]
        rw [hrev] at hi
        have h : headerWord.length + suffix.length ≤ N := by
          simpa [hi.1, extent, Nat.add_comm] using hb
        have hr := accept_run headerWord suffix
        refine ⟨1+(3*headerWord.length+4*suffix.length+5), by omega, ?_⟩
        rw [hi.1]
        simpa [finish, readHeaderSyntax, write_normalized, hrun, hn, hl, headerWord, hi.2] using
          (Code.Runs.no (k := Port.error) (f := Option.isSome) (a := reject) (by rfl) hr)
    obtain ⟨r, hr, h₄⟩ := hfinish
    have h := Code.Runs.seq h₁ (Code.Runs.no (k := Port.error) (f := Option.isSome) (a := reject) rfl
      (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄)))
    refine ⟨_, ?_, h⟩
    have hm := Nat.mul_le_mul_left (4*N+16) (show n ≤ N by omega)
    change 2*n+3+(1+(6*n+3+(t+r)))+1 ≤ P.eval N
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    have hmul : (4*N+16)*N = 4*N^2+16*N := by ring
    omega

end SyntaxScan

private def zeroWidths (header : SpaceHeader) : SpaceHeader :=
  header.map fun pn => (pn.1, 0)

private theorem zeroWidths_eq_iff (header : SpaceHeader) :
    zeroWidths header = header ↔ ∀ pn ∈ header, pn.2 = 0 := by
  induction header with
  | nil => simp [zeroWidths]
  | cons pn header ih =>
    obtain ⟨p, n⟩ := pn
    simp only [zeroWidths, List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and,
      List.forall_mem_cons] at *
    rw [ih, eq_comm (a := 0)]

private theorem valid_zeroWidths (m : Nat) (header : SpaceHeader) :
    validSpaceHeader m (zeroWidths header) ↔
      (header.map Prod.fst).Pairwise (· < ·) ∧ ∀ pn ∈ header, pn.1.Prime := by
  unfold validSpaceHeader AffineHeaderScansSpec.validSpaceHeader zeroWidths
  simp only [List.map_map, List.forall_mem_map, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
  rfl

private theorem valid_small (m : Nat) (hm : m ≤ 1) (header : SpaceHeader) :
    validSpaceHeader m header ↔ validSpaceHeader 3 (zeroWidths header) := by
  have hsub : m - 1 = 0 := by omega
  rw [valid_zeroWidths]
  simp [validSpaceHeader, AffineHeaderScansSpec.validSpaceHeader, hsub]

private theorem valid_two (header : SpaceHeader) :
    validSpaceHeader 2 header ↔
      validSpaceHeader 3 (zeroWidths header) ∧ zeroWidths header = header := by
  rw [valid_zeroWidths, zeroWidths_eq_iff]
  unfold validSpaceHeader AffineHeaderScansSpec.validSpaceHeader
  constructor
  · rintro ⟨horder, hentries⟩
    refine ⟨⟨horder, fun pn hp => (hentries pn hp).1⟩, ?_⟩
    intro pn hp
    by_contra hd
    have h := hentries pn hp
    exact h.1.ne_one (Nat.dvd_one.mp (h.2 hd))
  · rintro ⟨⟨horder, hprimes⟩, hz⟩
    exact ⟨horder, fun pn hp => ⟨hprimes pn hp, fun hn => (hn (hz pn hp)).elim⟩⟩

private theorem writeSpaceHeader_injective : Function.Injective writeSpaceHeader := by
  intro h₁ h₂ he
  have h (header : SpaceHeader) :
      FrameEncodingSpec.readCounted readHeaderEntry (writeSpaceHeader header) = some (header, []) :=
    readHeaderSyntax_exact.mpr (by simp)
  have hf := h h₁
  rw [he, h h₂] at hf
  exact (congrArg Prod.fst (Option.some.inj hf)).symm

private theorem optionalPair_injective : Function.Injective optionalPair :=
  TopicsUA.CSP.optionalPair_injective

private abbrev primitiveHeaderSyntax := SyntaxScan.readHeaderSyntax

private def headerSyntaxWire (zero : Bool) (input : Word) : Word :=
  optionalPair (primitiveHeaderSyntax zero input)

private theorem headerSyntaxWire_time
    (syntaxTime : ∀ z, polyTime id optionalPair (primitiveHeaderSyntax z)) (zero : Bool) :
    polyTime id id (headerSyntaxWire zero) :=
  reencode id (eb := optionalPair) (fun _ => rfl) (fun _ => rfl) (syntaxTime zero)

private def successfulTag (w : Word) : Word :=
  if w.head? = some true then [true] else []

private def headerSeedTag (m : Nat) (zero : Bool) (input : Word) : Word :=
  ((primitiveHeaderSyntax zero input).map (fun p => successfulTag (completeSeedReply m p.1))).getD []

private theorem headerSeedTag_time
    (syntaxTime : ∀ z, polyTime id optionalPair (primitiveHeaderSyntax z))
    (tagTime : polyTime id id successfulTag) {m : Nat} (hm : 3 ≤ m) (zero : Bool) :
    polyTime id id (headerSeedTag m zero) := by
  have hfirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      FrameWordScans.polyTime_comp swapTime secondTime
  have hseed := FrameWordScans.polyTime_comp hfirst
    (FrameWordScans.polyTime_comp (completeSeedReply_time hm) tagTime)
  have hpass : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map (fun q =>
        successfulTag (completeSeedReply m q.1))).getD []) :=
    reencode id (fun p => by cases p <;> rfl) (fun _ => rfl) (runOptional hseed)
  exact FrameWordScans.polyTime_comp (syntaxTime zero) hpass

private theorem headerSeedTag_of_parse {m : Nat} {zero : Bool} {input tail : Word}
    {header : SpaceHeader}
    (h : FrameEncodingSpec.readCounted readHeaderEntry input = some (header, tail)) :
    headerSeedTag m zero input =
      if validSpaceHeader m (if zero then zeroWidths header else header) then [true] else [] := by
  simp only [headerSeedTag, primitiveHeaderSyntax, SyntaxScan.readHeaderSyntax, h, Option.map_some, Option.getD_some,
    successfulTag, completeSeedReply_valid, zeroWidths]
  split <;> simp

private def headerCompatibilityTag (input : Word) : Word :=
  if headerSyntaxWire false input = headerSyntaxWire true input then [true] else []

private theorem headerCompatibilityTag_time
    (syntaxTime : ∀ z, polyTime id optionalPair (primitiveHeaderSyntax z)) :
    polyTime id id headerCompatibilityTag :=
  FrameWordScans.polyTime_comp
    (fanout (headerSyntaxWire_time syntaxTime false) (headerSyntaxWire_time syntaxTime true))
    equalWordsTag_time

private theorem headerCompatibilityTag_of_parse {input tail : Word} {header : SpaceHeader}
    (h : FrameEncodingSpec.readCounted readHeaderEntry input = some (header, tail)) :
    headerCompatibilityTag input = if zeroWidths header = header then [true] else [] := by
  unfold headerCompatibilityTag headerSyntaxWire primitiveHeaderSyntax SyntaxScan.readHeaderSyntax
  simp only [h, Option.map_some, Bool.false_eq_true, ite_false, ite_true,
    optionalPair_injective.eq_iff, Option.some.injEq, Prod.mk.injEq, and_true,
    writeSpaceHeader_injective.eq_iff, zeroWidths, eq_comm (a := header)]
  split <;> rename_i hsame <;> simp [hsame]

/-- A zero-width copy tests every prime and its position. At arities zero and
one divisibility is automatic. At arity two the original widths must all be zero. -/
private def validationTag (m : Nat) (input : Word) : Word :=
  if m ≤ 1 then headerSeedTag 3 true input
  else if m = 2 then selectPayload (headerSeedTag 3 true input, headerCompatibilityTag input)
  else headerSeedTag m false input

private theorem validationTag_time
    (syntaxTime : ∀ z, polyTime id optionalPair (primitiveHeaderSyntax z))
    (tagTime : polyTime id id successfulTag) (m : Nat) :
    polyTime id id (validationTag m) := by
  by_cases h : m ≤ 1
  · exact reencode id (fun _ => rfl) (fun w => by simp [validationTag, h])
      (headerSeedTag_time syntaxTime tagTime (by decide : 3 ≤ 3) true)
  by_cases h₂ : m = 2
  · have ht := FrameWordScans.polyTime_comp
      (fanout (headerSeedTag_time syntaxTime tagTime (by decide : 3 ≤ 3) true)
        (headerCompatibilityTag_time syntaxTime)) selectPayloadTime
    exact reencode id (fun _ => rfl) (fun w => by simp [validationTag, h₂]) ht
  · have hm : 3 ≤ m := by omega
    exact reencode id (fun _ => rfl) (fun w => by simp [validationTag, h, h₂])
      (headerSeedTag_time syntaxTime tagTime hm false)

private theorem validationTag_of_parse {m : Nat} {input tail : Word} {header : SpaceHeader}
    (h : FrameEncodingSpec.readCounted readHeaderEntry input = some (header, tail)) :
    validationTag m input = if validSpaceHeader m header then [true] else [] := by
  unfold validationTag
  split
  · rename_i hm
    rw [headerSeedTag_of_parse h]
    simp only [ite_true, (valid_small m hm header).symm]
  split
  · subst m
    rw [headerSeedTag_of_parse h, headerCompatibilityTag_of_parse h]
    simp only [ite_true, valid_two]
    by_cases hv : validSpaceHeader 3 (zeroWidths header) <;>
      by_cases hz : zeroWidths header = header <;> simp [hv, hz, selectPayload]
  · rw [headerSeedTag_of_parse h]
    rfl

private theorem readSpaceHeaderPrefix_of_syntax
    (syntaxTime : ∀ z, polyTime id optionalPair (primitiveHeaderSyntax z))
    (tagTime : polyTime id id successfulTag) (m : Nat) :
    polyTime id optionalPair (readSpaceHeaderPrefix m) := by
  have h := FrameWordScans.polyTime_comp
    (fanout (headerSyntaxWire_time syntaxTime false) (validationTag_time syntaxTime tagTime m))
    selectPayloadTime
  refine reencode id (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq]
  change optionalPair (readSpaceHeaderPrefix m input) =
    selectPayload (headerSyntaxWire false input, validationTag m input)
  cases hr : FrameEncodingSpec.readCounted readHeaderEntry input with
  | none =>
    unfold readSpaceHeaderPrefix AffineHeaderScansSpec.readSpaceHeaderPrefix
      AffineHeaderScansSpec.readSpaceHeader
    simp only [hr, Bind.bind, Option.bind_none, Option.map_none]
    have hv : validationTag m input = [] := by
      unfold validationTag
      simp [headerSeedTag, primitiveHeaderSyntax, SyntaxScan.readHeaderSyntax, hr, selectPayload,
        headerCompatibilityTag, headerSyntaxWire]
    rw [hv]
    rfl
  | some p =>
    obtain ⟨header, tail⟩ := p
    rw [validationTag_of_parse hr]
    unfold readSpaceHeaderPrefix AffineHeaderScansSpec.readSpaceHeaderPrefix
      AffineHeaderScansSpec.readSpaceHeader
    by_cases hv : validSpaceHeader m header <;>
      simp [hr, hv, headerSyntaxWire, primitiveHeaderSyntax, SyntaxScan.readHeaderSyntax, selectPayload,
        TimeModelSpec.optionalPair]

theorem readSpaceHeaderPrefix_time (m : Nat) :
    polyTime id optionalPair (readSpaceHeaderPrefix m) :=
  readSpaceHeaderPrefix_of_syntax SyntaxScan.readHeaderSyntax_time successHeadTag_time m

theorem completeSpaceHeaderTag_time (m : Nat) : polyTime id id (completeSpaceHeaderTag m) :=
  completeSpaceHeaderTag_of_prefix m (readSpaceHeaderPrefix_time m)

theorem completeSpaceHeaderTag_head (m : Nat) (input : Word) :
    (completeSpaceHeaderTag m input).head? =
      match readSpaceHeader m input with
      | some (_, []) => some true
      | _ => none := by
  unfold completeSpaceHeaderTag AffineHeaderScansSpec.completeSpaceHeaderTag readSpaceHeader
  cases h : AffineHeaderScansSpec.readSpaceHeader m input with
  | none => rfl
  | some p =>
    obtain ⟨header, tail⟩ := p
    cases tail <;> rfl

namespace WidthLookup

set_option linter.unusedSimpArgs false
open private readShapeEntry readShapeEntry_exact encodeShapeEntry
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords
open private readUnary_exact readUnary_encode readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private Action Action.perform Action.skip Action.push Action.pop
  Code Code.action Code.seq Code.test Code.loop Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.yes Code.Runs.no Code.Runs.stop Code.Runs.again Code.polyTime Store only
  copyStack copyStack_run tallyPair cancelOnes cancelOnes_run clearKeys clearKeys_run withoutKeys
  readUnaryInto readUnaryInto_some readUnaryInto_none readUnary_none_iff
  readPairWith readPairWith_some readPairWith_none pairFields repeatUnlessError repeatOnes
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords


private inductive Register
  | input | key | count | error | prime | dimension | trial | scratch | guard | width | output
  deriving DecidableEq

private instance : Fintype Register :=
  ⟨{.input, .key, .count, .error, .prime, .dimension, .trial, .scratch, .guard, .width, .output},
    by intro r; cases r <;> simp⟩

private abbrev Tally (n : Nat) : Word := List.replicate n true

private structure Cursor where
  tail : Word
  width : Option Nat
  ok : Bool

private def Cursor.next (key : Nat) (s : Cursor) : Cursor :=
  if s.ok then
    match readShapeEntry s.tail with
    | none => {s with tail := [], ok := false}
    | some ((p, d), rest) =>
      ⟨rest, s.width.or (if p = key then some d else none), true⟩
  else s

private def Cursor.after (key : Nat) : Nat → Cursor → Cursor
  | 0, s => s
  | n + 1, s => Cursor.after key n (s.next key)

private def Cursor.result (s : Cursor) : Word :=
  if s.ok && s.tail.isEmpty then unary (s.width.getD 0) else []

private theorem cursor_result (key n : Nat) (s : Cursor) :
    (s.after key n).result = if s.ok then
      match readList readShapeEntry n s.tail with
      | some (entries, []) =>
        unary ((s.width.or ((entries.find? (fun pn => pn.1 == key)).map Prod.snd)).getD 0)
      | _ => []
    else [] := by
  induction n generalizing s with
  | zero =>
    cases h : s.ok <;> cases ht : s.tail <;>
      simp [Cursor.after, Cursor.result, h, ht, readList]
  | succ n ih =>
    rw [Cursor.after, ih]
    cases h : s.ok
    · simp [Cursor.next, h]
    · cases hread : readShapeEntry s.tail with
      | none => simp [Cursor.next, h, hread, readList]
      | some pair =>
        obtain ⟨⟨p, d⟩, rest⟩ := pair
        cases hmore : readList readShapeEntry n rest with
        | none => simp [Cursor.next, h, hread, readList, hmore]
        | some ans =>
          obtain ⟨entries, tail⟩ := ans
          cases tail <;> cases hw : s.width <;> by_cases he : p = key <;>
            simp [Cursor.next, h, hread, readList, hmore, hw, he, List.find?_cons]

/-- Key, then the raw counted header. Extra bits after the last pair are rejected. -/
def run (w : Word) : Word :=
  match readUnary w with
  | none => []
  | some (key, rest) =>
    match FrameEncodingSpec.readCounted readShapeEntry rest with
    | some (entries, []) =>
      unary (((entries.find? (fun pn => pn.1 == key)).map Prod.snd).getD 0)
    | _ => []

private def store (key : Nat) (s : Cursor) : Store Register
  | .input => s.tail
  | .key => Tally key
  | .error => if s.ok then [] else [true]
  | .width => (s.width.map unary).getD []
  | _ => []

private def save : Code Register :=
  Code.test .width Option.isSome (Code.action Action.skip)
    (Code.seq (Code.action (Action.push .width false)) (copyStack .dimension .width .scratch))

private theorem save_run (s : Store Register) (d : Nat)
    (hd : s .dimension = Tally d) (hs : s .scratch = []) :
    ∃ t ≤ 6 * d + 4, Code.Runs save s
      (if (s .width).isEmpty then Function.update s .width (unary d) else s) t := by
  cases hw : s .width with
  | nil =>
    let u : Store Register := Function.update s .width [false]
    have hp := Code.Runs.action (Action.push Register.width false) s
    change Code.Runs (Code.action (Action.push Register.width false)) s
      (Function.update s .width (false :: s .width)) 1 at hp
    rw [hw] at hp
    have hc := copyStack_run Register.dimension .width .scratch (by decide) (by decide)
      (by decide) u (by simpa [u] using hs)
    have hu : u .dimension = Tally d := by simpa [u] using hd
    rw [hu, show u .width = [false] by simp [u], List.length_replicate] at hc
    simp only [u, Function.update_idem, unary] at hc
    exact ⟨1 + (1 + (6 * d + 2)), by omega, by
      simpa only [save, hw, List.isEmpty_nil, ite_true, unary] using
        (Code.Runs.no (k := Register.width) (f := Option.isSome)
          (a := Code.action Action.skip) (by simp [hw]) (Code.Runs.seq hp hc))⟩
  | cons b bs =>
    exact ⟨2, by omega, by
      simpa only [save, hw, List.isEmpty_cons, Bool.false_eq_true, ite_false, Action.perform] using
        (Code.Runs.yes (k := Register.width) (f := Option.isSome)
          (b := Code.seq (Code.action (Action.push .width false)) (copyStack .dimension .width .scratch))
          (by simp [hw]) (Code.Runs.action Action.skip s))⟩

private def testEquality : Code Register :=
  Code.test .prime Option.isSome (Code.action Action.skip)
    (Code.test .trial Option.isSome (Code.action Action.skip) save)

private theorem testEquality_run (s : Store Register) (p key d : Nat)
    (hp : s .prime = Tally (p - key)) (ht : s .trial = Tally (key - p))
    (hd : s .dimension = Tally d) (hs : s .scratch = []) :
    ∃ t ≤ 6 * d + 6, Code.Runs testEquality s
      (if p = key ∧ (s .width).isEmpty then Function.update s .width (unary d) else s) t := by
  by_cases hpk : p = key
  · subst key
    obtain ⟨t, hb, hr⟩ := save_run s d hd hs
    have hnp : (s .prime).head?.isSome = false := by simp [hp]
    have hnt : (s .trial).head?.isSome = false := by simp [ht]
    refine ⟨1 + (1 + t), by omega, ?_⟩
    simpa only [testEquality, true_and] using
      Code.Runs.no (k := Register.prime) (f := Option.isSome) (a := Code.action Action.skip) hnp
        (Code.Runs.no (k := Register.trial) (f := Option.isSome) (a := Code.action Action.skip) hnt hr)
  · by_cases hlt : key < p
    · have hnp : (s .prime).head?.isSome = true := by
        have hn : 0 < p - key := by omega
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - key ≠ 0)
        simp [hp, hi, List.replicate_succ]
      refine ⟨2, by omega, ?_⟩
      simpa only [testEquality, hpk, false_and, ite_false, Action.perform] using
        Code.Runs.yes (k := Register.prime) (f := Option.isSome)
          (b := Code.test .trial Option.isSome (Code.action Action.skip) save) hnp (Code.Runs.action Action.skip s)
    · have hnp : (s .prime).head?.isSome = false := by simp [hp, show p - key = 0 by omega]
      have hnt : (s .trial).head?.isSome = true := by
        obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : key - p ≠ 0)
        simp [ht, hi, List.replicate_succ]
      refine ⟨3, by omega, ?_⟩
      simpa only [testEquality, hpk, false_and, ite_false, Action.perform] using
        Code.Runs.no (k := Register.prime) (f := Option.isSome) (a := Code.action Action.skip) hnp
          (Code.Runs.yes (k := Register.trial) (f := Option.isSome) (b := save) hnt
            (Code.Runs.action Action.skip s))

private def fieldKeys : List Register := [.prime, .trial, .dimension]

private def collect : Code Register :=
  Code.seq (copyStack .key .trial .scratch)
    (Code.seq (cancelOnes .prime .trial .guard)
      (Code.seq testEquality (clearKeys fieldKeys)))

private theorem collect_run (key p d N : Nat) (s : Cursor) (count : Word)
    (hp : p ≤ N) (hd : d ≤ N) (hk : key ≤ N) :
    ∃ t ≤ 24 * N + 20,
      Code.Runs collect
        (Function.update (Function.update (Function.update (store key s) .count count)
          .prime (Tally p)) .dimension (Tally d))
        (Function.update (store key {s with width := s.width.or (if p = key then some d else none)})
          .count count) t := by
  let base := Function.update (Function.update (store key s) .count count) .dimension (Tally d)
  let start := Function.update (tallyPair base .prime .trial p 0) .trial []
  have hstart : start = Function.update (Function.update
      (Function.update (store key s) .count count) .prime (Tally p)) .dimension (Tally d) := by
    funext r
    cases r <;> simp [start, base, tallyPair, store, Function.update_apply]
  let middle := tallyPair base .prime .trial p key
  let cancelled := tallyPair base .prime .trial (p - key) (key - p)
  have hx := copyStack_run Register.key .trial .scratch (by decide) (by decide) (by decide)
    start (by simp [start, base, tallyPair, store])
  have hkey : start .key = Tally key := by simp [start, base, tallyPair, store]
  rw [hkey, List.length_replicate] at hx
  have he : Function.update start .trial (Tally key ++ start .trial) = middle := by
    simp [start, middle, tallyPair, Function.update_idem]
  rw [he] at hx
  obtain ⟨t₁, ht₁, h₁⟩ := cancelOnes_run Register.prime .trial .guard
    (by decide) (by decide) (by decide) base (by simp [base, store]) p key
  change Code.Runs (cancelOnes Register.prime .trial .guard) middle cancelled t₁ at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := testEquality_run cancelled p key d
    (by simp [cancelled, tallyPair]) (by simp [cancelled, tallyPair])
    (by simp [cancelled, tallyPair, base]) (by simp [cancelled, tallyPair, base, store])
  let checked := if p = key ∧ (cancelled .width).isEmpty then
    Function.update cancelled .width (unary d) else cancelled
  change Code.Runs testEquality cancelled checked t₂ at h₂
  have hfields : ∀ k ∈ fieldKeys, (checked k).length ≤ N := by
    intro k h
    have hcases : k = .prime ∨ k = .trial ∨ k = .dimension := by simpa [fieldKeys] using h
    rcases hcases with rfl | rfl | rfl
    · unfold checked
      split <;> simp [cancelled, tallyPair] <;> omega
    · unfold checked
      split <;> simp [cancelled, tallyPair] <;> omega
    · unfold checked
      split <;> simpa [cancelled, tallyPair, base] using hd
  obtain ⟨t₃, ht₃, h₃⟩ := clearKeys_run fieldKeys checked N hfields
  have hresult : withoutKeys fieldKeys checked =
      Function.update (store key {s with width := s.width.or (if p = key then some d else none)})
        .count count := by
    funext r
    cases r <;> cases hw : s.width <;> by_cases hn : p = key <;>
      simp [withoutKeys, fieldKeys, checked, cancelled, tallyPair, base, store,
        Function.update_apply, hw, hn, unary]
  rw [hresult] at h₃
  have hmin := min_le_left p key
  refine ⟨(6 * key + 2) + (t₁ + (t₂ + t₃)), ?_, ?_⟩
  · simp [fieldKeys] at ht₃
    omega
  · rw [← hstart]
    exact Code.Runs.seq hx (Code.Runs.seq h₁ (Code.Runs.seq h₂ h₃))

private def readField := readPairWith Register.input .prime .dimension .error collect

private theorem field_run (key N : Nat) (s : Cursor) (count : Word)
    (hk : key ≤ N) (hb : s.tail.length ≤ N) (hs : s.ok = true) :
    ∃ t ≤ 28 * N + 31, Code.Runs readField (Function.update (store key s) .count count)
      (Function.update (store key (s.next key)) .count count) t := by
  let src := Function.update (store key s) .count count
  have he : src .error = [] := by simp [src, store, hs]
  have hp : src .prime = [] := by simp [src, store]
  have hd : src .dimension = [] := by simp [src, store]
  cases hread : readShapeEntry s.tail with
  | none =>
    obtain ⟨t, ht, hr⟩ := readPairWith_none Register.input .prime .dimension .error collect
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) src hp hd he
      (by simpa [src, store] using hread)
    have hout : Function.update (Function.update src .input []) .error [true] =
        Function.update (store key (s.next key)) .count count := by
      funext r
      cases r <;> simp [src, store, Cursor.next, hs, hread, Function.update_apply]
    rw [hout] at hr
    refine ⟨t, ?_, hr⟩
    simp only [src, Function.update_of_ne (show Register.input ≠ .count by decide), store] at ht
    omega
  | some row =>
    obtain ⟨⟨p, d⟩, tail⟩ := row
    have hword : s.tail = unary p ++ unary d ++ tail := by
      simpa [encodeShapeEntry, List.append_assoc] using readShapeEntry_exact.mp hread
    have hlen : s.tail.length = p + 1 + (d + 1) + tail.length := by
      simp [hword, unary, List.length_append, Nat.add_assoc]
      omega
    let cut := {s with tail := tail}
    obtain ⟨t, ht, hr⟩ := collect_run key p d N cut count (by omega) (by omega) hk
    have hfields : pairFields src .input .prime .dimension p d tail =
        Function.update (Function.update (Function.update (store key cut) .count count)
          .prime (Tally p)) .dimension (Tally d) := by
      funext r
      cases r <;> simp [pairFields, src, cut, store, Function.update_apply]
    have hout : ({cut with width := cut.width.or (if p = key then some d else none)} : Cursor) =
        s.next key := by
      simp [cut, Cursor.next, hs, hread]
    rw [← hfields, hout] at hr
    have hr' := readPairWith_some Register.input .prime .dimension .error collect
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      src _ hp hd he p d tail t hr
    have hsrc : src .input = unary p ++ unary d ++ tail := by simp [src, store, hword]
    rw [← hsrc, Function.update_eq_self] at hr'
    exact ⟨2 * (p + d) + 8 + t, by omega, hr'⟩

private def Cursor.bounded (s : Cursor) (N : Nat) : Prop :=
  s.tail.length ≤ N ∧ s.width.getD 0 ≤ N

private theorem next_bounded (key N : Nat) (s : Cursor) (hs : s.bounded N) :
    (s.next key).bounded N := by
  obtain ⟨ht, hw⟩ := hs
  by_cases h : s.ok
  · cases hread : readShapeEntry s.tail with
    | none => simpa [Cursor.next, h, hread, Cursor.bounded] using hw
    | some data =>
      obtain ⟨⟨p, d⟩, tail⟩ := data
      have hword := congrArg List.length (readShapeEntry_exact.mp hread)
      simp only [encodeShapeEntry, List.length_append, unary, List.length_replicate,
        List.length_singleton] at hword
      cases hx : s.width <;> by_cases he : p = key <;>
        simp [Cursor.next, h, hread, Cursor.bounded, hx, he] at hw ⊢ <;> omega
  · simpa [Cursor.next, h] using (show s.bounded N from ⟨ht, hw⟩)

private theorem after_bounded (key n N : Nat) (s : Cursor) (hs : s.bounded N) :
    (s.after key n).bounded N := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (next_bounded key N s hs)

private def scanFields := repeatUnlessError Register.count .error readField

private theorem scanFields_run (key n N : Nat) (s : Cursor)
    (hk : key ≤ N) (hs : s.bounded N) :
    ∃ t ≤ (28 * N + 35) * n + 1, Code.Runs scanFields
      (Function.update (store key s) .count (Tally n))
      (store key (s.after key n)) t := by
  induction n generalizing s with
  | zero =>
    have he : Function.update (store key s) .count (Tally 0) = store key s :=
      Function.update_eq_self _ _
    refine ⟨1, by simp, ?_⟩
    rw [he]
    exact Code.Runs.stop (by simp [store])
  | succ n ih =>
    let t := Function.update (store key s) .count (Tally n)
    let body := Code.test .error Option.isSome (Code.action Action.skip) readField
    have hd : ∃ a ≤ 28 * N + 33,
        Code.Runs body t (Function.update (store key (s.next key)) .count (Tally n)) a := by
      cases h : s.ok
      · have htest : (t .error).head?.isSome = true := by simp [t, store, h]
        refine ⟨2, by omega, ?_⟩
        simpa [body, Cursor.next, h, t, Action.perform] using
          Code.Runs.yes (b := readField) htest (Code.Runs.action Action.skip t)
      · obtain ⟨a, ha, hr⟩ := field_run key N s (Tally n) hk hs.1 h
        have htest : (t .error).head?.isSome = false := by simp [t, store, h]
        exact ⟨1 + a, by omega, Code.Runs.no (a := Code.action Action.skip) htest hr⟩
    obtain ⟨a, ha, hbody⟩ := hd
    obtain ⟨b, hb, hrest⟩ := ih (s.next key) (next_bounded key N s hs)
    let src := Function.update (store key s) .count (Tally (n + 1))
    have hpop : Action.perform (Action.pop Register.count) src = t := by
      simp [Action.perform, src, t, List.replicate_succ]
    have hstep := Code.Runs.action (Action.pop Register.count) src
    rw [hpop] at hstep
    have hnonempty : ((src .count).head? == some true) = true := by
      simp [src, List.replicate_succ]
    refine ⟨1 + (1 + a) + b, ?_, ?_⟩
    · rw [Nat.mul_succ]
      omega
    · exact Code.Runs.again hnonempty (Code.Runs.seq hstep hbody) hrest

private def cleanupKeys : List Register :=
  [.input, .key, .count, .error, .prime, .dimension, .trial, .scratch, .guard, .width]

private def emit : Code Register :=
  Code.test .error Option.isSome (Code.action Action.skip)
    (Code.test .input Option.isSome (Code.action Action.skip)
      (Code.test .width Option.isSome (copyStack .width .output .scratch)
        (Code.action (Action.push .output false))))

private def finish : Code Register := Code.seq emit (clearKeys cleanupKeys)

private theorem finish_run (key N : Nat) (s : Cursor) (count : Word)
    (hk : key ≤ N) (hc : count.length ≤ N) (hs : s.bounded N) :
    ∃ t ≤ 26 * N + 42,
      Code.Runs finish (Function.update (store key s) .count count) (only .output s.result) t := by
  let src := Function.update (store key s) .count count
  let tgt := Function.update src .output s.result
  have hwidth : (src .width).length ≤ N + 1 := by
    have hand := hs.2
    cases h : s.width <;> simp [src, store, h, unary] at hand ⊢
    omega
  have hnull : src .output = [] := by simp [src, store]
  have htest₁ : (src .error).head?.isSome = !s.ok := by
    cases h : s.ok <;> simp [src, store, h]
  have htest₂ : (src .input).head?.isSome = !s.tail.isEmpty := by
    cases h : s.tail <;> simp [src, store, h]
  have hEmit : ∃ a ≤ 6 * N + 11, Code.Runs emit src tgt a := by
    cases he : s.ok
    · have hsame : tgt = src := by
        simp [tgt, Cursor.result, he, ← hnull]
      refine ⟨2, by omega, ?_⟩
      rw [hsame]
      exact Code.Runs.yes (by simpa [he] using htest₁) (Code.Runs.action Action.skip src)
    · have hpass₁ : (src .error).head?.isSome = false := by simpa [he] using htest₁
      cases hi : s.tail with
      | cons b bs =>
        have hpass₂ : (src .input).head?.isSome = true := by simpa [hi] using htest₂
        have hsame : tgt = src := by simp [tgt, Cursor.result, he, hi, ← hnull]
        refine ⟨3, by omega, ?_⟩
        rw [hsame]
        exact Code.Runs.no hpass₁ (Code.Runs.yes hpass₂ (Code.Runs.action Action.skip src))
      | nil =>
        have hpass₂ : (src .input).head?.isSome = false := by simpa [hi] using htest₂
        cases hw : s.width with
        | none =>
          have hpass₃ : (src .width).head?.isSome = false := by simp [src, store, hw]
          have hpush := Code.Runs.action (Action.push Register.output false) src
          simp only [Action.perform, hnull] at hpush
          have hout : s.result = [false] := by simp [Cursor.result, he, hi, hw, unary]
          refine ⟨4, by omega, ?_⟩
          simpa only [emit, tgt, hout] using
            Code.Runs.no (a := Code.action Action.skip) hpass₁
              (Code.Runs.no (a := Code.action Action.skip) hpass₂
                (Code.Runs.no (a := copyStack Register.width .output .scratch) hpass₃ hpush))
        | some d =>
          have hx : src .width = unary d := by simp [src, store, hw]
          have hpass₃ : (src .width).head?.isSome = true := by
            cases d <;> simp [hx, unary, List.replicate_succ]
          have hcopy := copyStack_run Register.width .output .scratch (by decide) (by decide)
            (by decide) src (by simp [src, store])
          have hout : s.result = unary d := by simp [Cursor.result, he, hi, hw]
          rw [hnull, List.append_nil, hx, ← hout] at hcopy
          refine ⟨1 + (1 + (1 + (6 * (s.result).length + 2))), ?_, ?_⟩
          · rw [hout, ← hx]
            omega
          · exact Code.Runs.no hpass₁ (Code.Runs.no hpass₂ (Code.Runs.yes hpass₃ hcopy))
  obtain ⟨a, ha, h₁⟩ := hEmit
  have hkeys : ∀ r ∈ cleanupKeys, (tgt r).length ≤ N + 1 := by
    have ht := hs.1
    intro r hr
    cases r <;>
      simp [cleanupKeys, tgt, src, store, Function.update_apply] at hr ⊢ <;> try omega
    · cases s.ok <;> simp
    · simpa [src, store] using hwidth
  obtain ⟨b, hb, h₂⟩ := clearKeys_run cleanupKeys tgt (N+1) hkeys
  have hout : withoutKeys cleanupKeys tgt = only .output s.result := by
    funext r
    cases r <;> simp [withoutKeys, cleanupKeys, tgt, only]
  rw [hout] at h₂
  refine ⟨a + b, ?_, Code.Runs.seq h₁ h₂⟩
  simp [cleanupKeys] at hb
  omega

private def afterCount : Code Register :=
  Code.test .error Option.isSome (Code.action Action.skip) scanFields

private def readCount : Code Register :=
  Code.seq (readUnaryInto .input .count .error) afterCount

private def afterKey : Code Register :=
  Code.test .error Option.isSome (Code.action Action.skip) readCount

private def start : Code Register :=
  Code.seq (readUnaryInto .input .key .error) afterKey

private theorem start_run (w : Word) :
    ∃ key : Nat, ∃ s : Cursor, ∃ count : Word, ∃ t ≤
      (28 * w.length + 35) * w.length + 4 * w.length + 9,
      Code.Runs start (only .input w) (Function.update (store key s) .count count) t ∧
      s.result = run w ∧ key ≤ w.length ∧ count.length ≤ w.length ∧ s.bounded w.length := by
  let src : Store Register := only .input w
  let N := w.length
  have hin : src .input = w := by simp [src, only]
  cases hkey : readUnary w with
  | none =>
    have hword : w = Tally N := (readUnary_none_iff w).mp hkey
    have hread := readUnaryInto_none Register.input .key .error (by decide) (by decide)
      (by decide) src N
    have hinput : Function.update src Register.input (List.replicate N true) = src := by
      rw [← (show w = List.replicate N true from hword), ← hin, Function.update_eq_self]
    rw [hinput] at hread
    let s : Cursor := ⟨[], none, false⟩
    let tgt := Function.update (store N s) .count []
    have hout : Function.update
        (Function.update (Function.update src Register.input []) Register.key
          (Tally N ++ src Register.key)) Register.error (true :: src Register.error) = tgt := by
      funext r
      cases r <;> simp [src, only, tgt, store, s]
    rw [hout] at hread
    have herror : (tgt .error).head?.isSome = true := by simp [tgt, s, store]
    have hf : Code.Runs afterKey tgt tgt 2 :=
      Code.Runs.yes herror (Code.Runs.action Action.skip tgt)
    refine ⟨N, s, [], 2 * N + 3 + 2, ?_, Code.Runs.seq hread hf, ?_, le_rfl, ?_, ?_⟩
    · change _ ≤ (28 * N + 35) * N + 4 * N + 9
      omega
    · simp [s, Cursor.result, run, hkey]
    · simp
    · simp [s, Cursor.bounded]
  | some keyPair =>
    obtain ⟨key, tail⟩ := keyPair
    have hword : w = unary key ++ tail := readUnary_exact.mp hkey
    have hlen : N = key + 1 + tail.length := by
      simp [N, hword, unary, Nat.add_assoc, Nat.add_comm]
      omega
    have hread := readUnaryInto_some Register.input .key .error (by decide) src key tail
    rw [← hword, ← hin, Function.update_eq_self] at hread
    let first := store key ⟨tail, none, true⟩
    have hfirst : Function.update (Function.update src Register.input tail) Register.key
        (Tally key ++ src Register.key) = first := by
      funext r
      cases r <;> simp [src, only, first, store]
    rw [hfirst] at hread
    have herror : (first .error).head?.isSome = false := by simp [first, store]
    have htail : first .input = tail := rfl
    cases hcount : readUnary tail with
    | none =>
      let q := tail.length
      let s : Cursor := ⟨[], none, false⟩
      let tgt := Function.update (store key s) .count (Tally q)
      have hu : tail = Tally q := (readUnary_none_iff tail).mp hcount
      have hget := readUnaryInto_none Register.input .count .error (by decide) (by decide)
        (by decide) first q
      have hinput : Function.update first Register.input (List.replicate q true) = first := by
        rw [← (show tail = List.replicate q true from hu), ← htail, Function.update_eq_self]
      rw [hinput] at hget
      have hform : Function.update
          (Function.update (Function.update first Register.input []) Register.count
            (Tally q ++ first Register.count)) Register.error (true :: first Register.error) = tgt := by
        funext r
        cases r <;> simp [first, only, tgt, store, s]
      rw [hform] at hget
      have herr : (tgt .error).head?.isSome = true := by simp [tgt, store, s]
      have hskip : Code.Runs afterCount tgt tgt 2 :=
        Code.Runs.yes herr (Code.Runs.action Action.skip tgt)
      have hafter := Code.Runs.no (a := Code.action Action.skip) herror (Code.Runs.seq hget hskip)
      refine ⟨key, s, Tally q, 2 * key + 3 + (1 + (2 * q + 3 + 2)), ?_,
        Code.Runs.seq hread hafter, ?_, by omega, ?_, ?_⟩
      · change _ ≤ (28 * N + 35) * N + 4 * N + 9
        dsimp [q]
        omega
      · simp [s, Cursor.result, run, hkey, FrameEncodingSpec.readCounted, hcount]
      · simp [q]; omega
      · simp [s, Cursor.bounded]
    | some countPair =>
      obtain ⟨n, data⟩ := countPair
      have hd : tail = unary n ++ data := readUnary_exact.mp hcount
      have hl₀ : tail.length = n + 1 + data.length := by
        simp [hd, unary, Nat.add_assoc, Nat.add_comm]
        omega
      let s : Cursor := ⟨data, none, true⟩
      let tgt := Function.update (store key s) .count (Tally n)
      have hget := readUnaryInto_some Register.input .count .error (by decide) first n data
      rw [← hd, ← htail, Function.update_eq_self] at hget
      have hform : Function.update (Function.update first Register.input data) Register.count
          (Tally n ++ first Register.count) = tgt := by
        funext r
        cases r <;> simp [first, tgt, store, s]
      rw [hform] at hget
      have herr : (tgt .error).head?.isSome = false := by simp [tgt, store, s]
      have hs : s.bounded N := by simp [s, Cursor.bounded]; omega
      obtain ⟨a, ha, hscan⟩ := scanFields_run key n N s (by omega) hs
      have hafter := Code.Runs.no (a := Code.action Action.skip) herror
        (Code.Runs.seq hget (Code.Runs.no (a := Code.action Action.skip) herr hscan))
      have hstore : Function.update (store key (s.after key n)) .count [] =
          store key (s.after key n) := Function.update_eq_self _ _
      refine ⟨key, s.after key n, [], 2 * key + 3 + (1 + (2 * n + 3 + (1 + a))), ?_, ?_,
        ?_, by omega, by simp, after_bounded key n N s hs⟩
      · change _ ≤ (28 * N + 35) * N + 4 * N + 9
        have hmult := Nat.mul_le_mul_left (28 * N + 35) (show n ≤ N by omega)
        omega
      · rw [hstore]
        exact Code.Runs.seq hread hafter
      · simpa [s, run, hkey, FrameEncodingSpec.readCounted, hcount] using cursor_result key n s

private def machine : Code Register := Code.seq start finish

private noncomputable def budget : Polynomial Nat :=
  let X : Polynomial Nat := Polynomial.X
  (28 * X + 35) * X + 30 * X + 70

theorem run_time : polyTime id id run := by
  apply Code.polyTime machine .input .output id id run budget
  intro w
  obtain ⟨key, s, count, a, ha, hstart, hsem, hk, hc, hs⟩ := start_run w
  obtain ⟨b, hb, hfinish⟩ := finish_run key w.length s count hk hc hs
  rw [hsem] at hfinish
  refine ⟨a+b, ?_, Code.Runs.seq hstart hfinish⟩
  simp only [id, budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

theorem run_encoded (header : SpaceHeader) (p : Nat) :
    run (unary p ++ writeSpaceHeader header) = unary (blockWidth header p) := by
  unfold run
  rw [readUnary_encode]
  have hlist : readList readShapeEntry header.length (header.flatMap writeHeaderEntry) =
      some (header, []) := by
    exact (readList_exact (read := readShapeEntry) (write := writeHeaderEntry)
      (fun {_ _ _} => readShapeEntry_exact) header _ []).mpr (by simp)
  simp [writeSpaceHeader, AffineHeaderScansSpec.writeSpaceHeader, FrameEncodingSpec.readCounted,
    readUnary_encode, hlist, blockWidth, AffineHeaderScansSpec.blockWidth]

end WidthLookup

private theorem readBlockWidth_of_backend (m : Nat) (backend : Word → Word)
    (hUnary : polyTime id optionalPair readUnaryField)
    (hExact : AffineHeaderScansSpec.ReadSpaceHeaderExact)
    (hComplete : polyTime id id (completeSpaceHeaderTag m))
    (hBackend : polyTime id id backend)
    (hBackendExact : ∀ (header : SpaceHeader) p,
      backend (unary p ++ writeSpaceHeader header) = unary (blockWidth header p)) :
    polyTime id id (readBlockWidth m) := by
  let check (input : Word) : Word :=
    ((readUnaryField input).map (fun p => completeSpaceHeaderTag m p.2)).getD []
  have hc := RetainedPair.runOptional (FrameWordScans.polyTime_comp RetainedPair.secondTime hComplete)
  have hcheck : polyTime id id check :=
    FrameWordScans.polyTime_comp hUnary (RetainedPair.reencode
      (id : Option (Word × Word) → Option (Word × Word)) (fun p => by cases p <;> rfl)
      (fun _ => rfl) hc)
  refine RetainedPair.reencode id (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (RetainedPair.fanout hBackend hcheck) RetainedPair.selectPayloadTime)
  intro input
  unfold readBlockWidth check readUnaryField AffineHeaderScansSpec.readBlockWidth
    AffineHeaderScansSpec.readUnaryField
  simp only [id_eq, Function.comp_apply, RetainedPair.selectPayload, completeSpaceHeaderTag,
    AffineHeaderScansSpec.completeSpaceHeaderTag]
  cases hk : readUnary input with
  | none => rfl
  | some r =>
    obtain ⟨key, rest⟩ := r
    simp only [Option.map_some, Option.getD_some, Bind.bind, Option.bind_some]
    cases hh : AffineHeaderScansSpec.readSpaceHeader m rest with
    | none => rfl
    | some res =>
      obtain ⟨header, tail⟩ := res
      cases tail with
      | nil =>
        have hrest : rest = writeSpaceHeader header := by
          simpa using ((hExact m rest header []).mp hh).2
        have hinput := readUnary_exact.mp hk
        have hx : input = unary key ++ writeSpaceHeader header := hinput.trans (congrArg _ hrest)
        change unary (blockWidth header key) = backend input
        rw [hx, hBackendExact]
      | cons bit tail => rfl

theorem readBlockWidth_time (m : Nat) : polyTime id id (readBlockWidth m) :=
  readBlockWidth_of_backend m WidthLookup.run readUnaryField_time readSpaceHeader_exact
    (completeSpaceHeaderTag_time m) WidthLookup.run_time WidthLookup.run_encoded

end TopicsUA.CSP.Runtime.AffineHeaderScans
