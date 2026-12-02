import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineQuotientScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedOwnerMaskWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineQuotientScans

abbrev QuotientRecord := AffineQuotientScansSpec.QuotientRecord
abbrev QuotientParts := AffineQuotientScansSpec.QuotientParts
abbrev readQuotientWord := AffineQuotientScansSpec.readQuotientWord
abbrev quotientReply := AffineQuotientScansSpec.quotientReply
abbrev readQuotientParts := AffineQuotientScansSpec.readQuotientParts
abbrev partsReply := AffineQuotientScansSpec.partsReply
abbrev quotientHeaderReply := AffineQuotientScansSpec.quotientHeaderReply


section Grammar

open TimeModelSpec (Word unary readUnary readList)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader validSpaceHeader)
open AffineArrayScansSpec (readResidue readResidues readVectorBlocks writeVectorBlocks readCountedVectors)
open AffineQuotientScansSpec (ValidVector writeCountedVectors ReadQuotientWordExact
  ReadQuotientWordSound QuotientRecord.encode QuotientRecord.ownerWord QuotientRecord.valuesWord)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readList_guarded {α : Type} {read : Word → Option (α × Word)}
    {write : α → Word} {valid : α → Prop}
    (step : ∀ {input x tail}, read input = some (x, tail) ↔ valid x ∧ input = write x ++ tail)
    (n : Nat) (input : Word) (xs : List α) (tail : Word) :
    readList read n input = some (xs, tail) ↔
      xs.length = n ∧ (∀ x ∈ xs, valid x) ∧ input = xs.flatMap write ++ tail := by
  induction n generalizing input xs with
  | zero =>
    cases xs <;> simp [readList]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨⟨x, rest⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ys, more⟩, hys, h⟩ := Option.bind_eq_some_iff.mp h
      change some (x :: ys, more) = some (xs, tail) at h
      cases Option.some.inj h
      obtain ⟨hv, rfl⟩ := step.mp hx
      obtain ⟨hlen, hvalid, rfl⟩ := (ih _ _).mp hys
      simpa [hlen, hv, List.append_assoc] using hvalid
    · rintro ⟨hlen, hvalid, rfl⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        have hx : valid x := hvalid x (by simp)
        have hy : ∀ y ∈ ys, valid y := fun y hy => hvalid y (by simp [hy])
        have hlen' : ys.length = n := by simpa using hlen
        have hr : read (write x ++ (ys.flatMap write ++ tail)) =
            some (x, ys.flatMap write ++ tail) := step.mpr ⟨hx, rfl⟩
        have ht := (ih (ys.flatMap write ++ tail) ys).mpr ⟨hlen', hy, rfl⟩
        simp [readList, List.append_assoc, hr, ht]

private theorem readResidues_guarded (p n : Nat) (input : Word) (xs : List Nat) (tail : Word) :
    readResidues p n input = some (xs, tail) ↔
      xs.length = n ∧ (∀ x ∈ xs, x < p) ∧ input = xs.flatMap unary ++ tail :=
  readList_guarded (fun {_ _ _} => AffineArrayScans.readResidue_exact) n input xs tail

private theorem readVectorBlocks_guarded (header : SpaceHeader) (input : Word)
    (blocks : List (List Nat)) (tail : Word) :
    readVectorBlocks header input = some (blocks, tail) ↔
      ValidVector header blocks ∧ input = writeVectorBlocks blocks ++ tail := by
  induction header generalizing input blocks with
  | nil => cases blocks <;> simp [readVectorBlocks, ValidVector, writeVectorBlocks]
  | cons pn hs ih =>
    obtain ⟨p, n⟩ := pn
    constructor
    · intro h
      unfold readVectorBlocks at h
      obtain ⟨⟨xs, rest⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ys, more⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
      change some (xs :: ys, more) = some (blocks, tail) at h
      cases Option.some.inj h
      obtain ⟨hl, hr, rfl⟩ := (readResidues_guarded p n _ _ _).mp hx
      obtain ⟨hv, rfl⟩ := (ih _ _).mp hy
      simpa [ValidVector, writeVectorBlocks, hl, hv, List.append_assoc] using hr
    · rintro ⟨hv, rfl⟩
      cases blocks with
      | nil => contradiction
      | cons xs ys =>
        obtain ⟨hl, hr, hv⟩ := hv
        have hx := (readResidues_guarded p n
          (xs.flatMap unary ++ (writeVectorBlocks ys ++ tail)) xs
          (writeVectorBlocks ys ++ tail)).mpr ⟨hl, hr, rfl⟩
        have hy := (ih (writeVectorBlocks ys ++ tail) ys).mpr ⟨hv, rfl⟩
        simp only [writeVectorBlocks, List.flatMap_cons, List.append_assoc] at hx hy ⊢
        simp [readVectorBlocks, hx, hy]

private theorem readCountedVectors_guarded (header : SpaceHeader) (input : Word)
    (vectors : List (List (List Nat))) (tail : Word) :
    readCountedVectors header input = some (vectors, tail) ↔
      (∀ v ∈ vectors, ValidVector header v) ∧ input = writeCountedVectors vectors ++ tail := by
  constructor
  · intro h
    unfold readCountedVectors FrameEncodingSpec.readCounted at h
    obtain ⟨⟨n, rest⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hlen, hv, rfl⟩ :=
      (readList_guarded (fun {_ _ _} => readVectorBlocks_guarded header _ _ _) n rest vectors tail).mp h
    exact ⟨hv, by rw [readUnary_exact.mp hn, ← hlen, writeCountedVectors, List.append_assoc]⟩
  · rintro ⟨hv, rfl⟩
    unfold readCountedVectors FrameEncodingSpec.readCounted writeCountedVectors
    rw [List.append_assoc, readUnary_exact.mpr rfl]
    exact (readList_guarded (fun {_ _ _} => readVectorBlocks_guarded header _ _ _) _ _ _ _).mpr
      ⟨rfl, hv, rfl⟩

theorem readQuotientWord_exact : ReadQuotientWordExact := by
  intro m input q
  constructor
  · intro h
    unfold readQuotientWord AffineQuotientScansSpec.readQuotientWord at h
    obtain ⟨⟨header, rest⟩, hh, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨n, tail⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨owners, next⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨values, last⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
    cases last with
    | cons => contradiction
    | nil =>
      change some ⟨header, owners, values⟩ = some q at h
      cases Option.some.inj h
      obtain ⟨hheader, rfl⟩ := (AffineHeaderScans.readSpaceHeader_exact m _ _ _).mp hh
      obtain rfl := readUnary_exact.mp hn
      obtain ⟨hol, hob, rfl⟩ := (readResidues_guarded n _ _ _ _).mp ho
      obtain ⟨hvl, hvb, rfl⟩ :=
        (readList_guarded (fun {_ _ _} => readCountedVectors_guarded header _ _ _) n _ _ _).mp hv
      refine ⟨⟨hheader, hol, ?_, hvb⟩, ?_⟩
      · simpa [hvl] using hob
      · simp [QuotientRecord.encode, QuotientRecord.ownerWord, QuotientRecord.valuesWord, hvl, List.append_assoc]
  · rintro ⟨⟨hh, hol, hob, hv⟩, rfl⟩
    let valueBits := q.values.flatMap writeCountedVectors
    have hval :
        readList (readCountedVectors q.space) q.values.length valueBits = some (q.values, []) :=
      (readList_guarded (fun {_ _ _} => readCountedVectors_guarded q.space _ _ _) _ _ _ _).mpr
        ⟨rfl, hv, by simp [valueBits]⟩
    have hown : readResidues q.values.length (q.space.map Prod.snd).sum
          (q.owners.flatMap unary ++ valueBits) = some (q.owners, valueBits) :=
      (readResidues_guarded q.values.length _ _ _ _).mpr ⟨hol, hob, rfl⟩
    have hn : readUnary (unary q.values.length ++ (q.owners.flatMap unary ++ valueBits)) =
        some (q.values.length, q.owners.flatMap unary ++ valueBits) := readUnary_exact.mpr rfl
    have hhead : readSpaceHeader m (writeSpaceHeader q.space ++
        (unary q.values.length ++ (q.owners.flatMap unary ++ valueBits))) =
        some (q.space, unary q.values.length ++ (q.owners.flatMap unary ++ valueBits)) :=
      (AffineHeaderScans.readSpaceHeader_exact m _ _ _).mpr ⟨hh, rfl⟩
    change readQuotientWord m
      (writeSpaceHeader q.space ++ (unary q.values.length ++ q.owners.flatMap unary) ++ valueBits) = _
    change readList (readResidue q.values.length) (q.space.map Prod.snd).sum
      (q.owners.flatMap unary ++ valueBits) = _ at hown
    simp [readQuotientWord, AffineQuotientScansSpec.readQuotientWord, List.append_assoc, hhead, hn, hown, hval]

theorem readQuotientWord_sound : ReadQuotientWordSound := by
  intro m input q h
  exact ((readQuotientWord_exact m input q).mp h).2

end Grammar

namespace OwnerOrdinals

open TimeModelSpec (Word unary polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader writeHeaderEntry)
open Function (update)
open Polynomial (C X)
open ScopedOwnerMaskWords
open ScopedOwnerMaskWords.StackProgram
open private Action Action.perform Action.push Action.pop
  Code Code.action Code.seq Code.Runs Code.Runs.action Code.Runs.seq
  Code.Runs.stop Code.Runs.again Store only Code.polyTime readUnaryInto readUnaryInto_some
  clearStack clearStack_run moveStack moveStack_run
  readPairWith readPairWith_some pairFields repeatOnes
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedOwnerMaskWords

namespace DimensionSum

private inductive Port
  | input | count | key | dim | error | output
  deriving DecidableEq

private instance : Fintype Port :=
  ⟨{.input, .count, .key, .dim, .error, .output}, by intro p; cases p <;> simp⟩

private def fields (h : SpaceHeader) : Word := h.flatMap writeHeaderEntry

private def stock (w : Word) (n total : Nat) (p d : Word := []) : Store Port
  | .input => w
  | .count => List.replicate n true
  | .key => p
  | .dim => d
  | .error => []
  | .output => unary total

private def addWidth : Code Port :=
  Code.seq (clearStack .key) (moveStack .dim .output)

private def step : Code Port := readPairWith .input .key .dim .error addWidth

private theorem step_run (p d n total : Nat) (tail : Word) :
    Code.Runs step (stock (unary p ++ unary d ++ tail) n total)
      (stock tail n (d + total)) (4 * (p + d) + 10) := by
  let s := stock tail n total
  let r := stock tail n total (List.replicate p true) (List.replicate d true)
  let t := stock tail n total [] (List.replicate d true)
  have hk := clearStack_run Port.key r
  have e₁ : update r Port.key [] = t := by
    funext k
    cases k <;> rfl
  rw [e₁, show (r .key).length = p by simp [r, stock]] at hk
  have hd := moveStack_run Port.dim Port.output (by decide) t
  have e₂ : update (update t Port.dim []) Port.output ((t .dim).reverse ++ t .output) =
      stock tail n (d + total) := by
    funext k
    cases k <;> simp [t, stock, unary, ← List.append_assoc]
  rw [e₂, show (t .dim).length = d by simp [t, stock]] at hd
  have e₃ : pairFields s Port.input Port.key Port.dim p d tail = r := by
    funext k
    cases k <;> rfl
  have hbody : Code.Runs addWidth
      (pairFields s Port.input Port.key Port.dim p d tail) (stock tail n (d + total))
      ((2 * p + 1) + (2 * d + 1)) := by
    rw [e₃]
    exact Code.Runs.seq hk hd
  have h := readPairWith_some Port.input Port.key Port.dim Port.error addWidth
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s (stock tail n (d + total)) rfl rfl rfl p d tail _ hbody
  have e₄ : update s Port.input (unary p ++ unary d ++ tail) =
      stock (unary p ++ unary d ++ tail) n total := by
    funext k
    cases k <;> rfl
  rw [e₄, show 2 * (p + d) + 8 + ((2 * p + 1) + (2 * d + 1)) = 4 * (p + d) + 10 by omega] at h
  exact h

private def scan : Code Port := repeatOnes .count step

private theorem scan_run (h : SpaceHeader) (total N : Nat) (hN : (fields h).length ≤ N) :
    ∃ steps ≤ (4 * N + 12) * h.length + 1,
      Code.Runs scan (stock (fields h) h.length total)
        (stock [] 0 ((h.map Prod.snd).sum + total)) steps := by
  induction h generalizing total with
  | nil =>
    refine ⟨1, by simp, ?_⟩
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    exact Code.Runs.stop rfl
  | cons row h ih =>
    obtain ⟨p, d⟩ := row
    have hfields : fields ((p, d) :: h) = unary p ++ unary d ++ fields h := by
      simp [fields, writeHeaderEntry, List.append_assoc]
    have hlen : (fields ((p, d) :: h)).length = p + d + 2 + (fields h).length := by
      rw [hfields]
      simp [unary]
      omega
    rw [hlen] at hN
    have h₁ := step_run p d h.length total (fields h)
    obtain ⟨t, ht, h₂⟩ := ih (d + total) (by omega)
    let s := stock (fields ((p, d) :: h)) (((p, d) :: h).length) total
    have h₀ := Code.Runs.action (Action.pop Port.count) s
    have e₀ : Action.perform (Action.pop Port.count) s =
        stock (unary p ++ unary d ++ fields h) h.length total := by
      rw [← hfields]
      funext k
      cases k <;> simp [s, stock, Action.perform, List.replicate_succ]
    rw [e₀] at h₀
    have hguard : ((s Port.count).head? == some true) = true := by
      simp [s, stock, List.replicate_succ]
    have e₂ : (h.map Prod.snd).sum + (d + total) = (((p, d) :: h).map Prod.snd).sum + total := by
      simp
      omega
    rw [e₂] at h₂
    refine ⟨1 + (1 + (4 * (p + d) + 10)) + t, ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]
      omega
    · exact Code.Runs.again hguard (Code.Runs.seq h₀ h₁) h₂

private def machine : Code Port :=
  Code.seq (Code.action (Action.push .output false))
    (Code.seq (readUnaryInto .input .count .error) scan)

/-- Sum the dimensions by collecting the unary width fields of the encoded header. -/
private theorem time : polyTime writeSpaceHeader unary (fun h : SpaceHeader => (h.map Prod.snd).sum) := by
  apply Code.polyTime machine .input .output _ _ _ (C 4 * X * X + C 14 * X + C 7)
  intro h
  let M := (writeSpaceHeader h).length
  have hheader : writeSpaceHeader h = unary h.length ++ fields h := rfl
  have hlen : M = h.length + 1 + (fields h).length := by
    simp [M, hheader, unary]
    omega
  let s := stock (fields h) 0 0
  have h₀ := Code.Runs.action (Action.push Port.output false)
    (only Port.input (writeSpaceHeader h))
  have e₀ : Action.perform (Action.push Port.output false)
      (only Port.input (writeSpaceHeader h)) = stock (writeSpaceHeader h) 0 0 := by
    funext k
    cases k <;> rfl
  rw [e₀] at h₀
  have h₁ := readUnaryInto_some Port.input Port.count Port.error (by decide) s h.length (fields h)
  have e₁ : update s Port.input (unary h.length ++ fields h) = stock (writeSpaceHeader h) 0 0 := by
    rw [hheader]
    funext k
    cases k <;> rfl
  have e₂ : update (update s Port.input (fields h)) Port.count
      (List.replicate h.length true ++ s Port.count) = stock (fields h) h.length 0 := by
    funext k
    cases k <;> simp [s, stock]
  rw [e₁, e₂] at h₁
  obtain ⟨t, ht, h₂⟩ := scan_run h 0 M (by omega)
  have e₃ : stock [] 0 ((List.map Prod.snd h).sum + 0) =
      only Port.output (unary (List.map Prod.snd h).sum) := by
    funext k
    cases k <;> rfl
  rw [e₃] at h₂
  refine ⟨1 + ((2 * h.length + 3) + t), ?_, Code.Runs.seq h₀ (Code.Runs.seq h₁ h₂)⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  change _ ≤ 4 * M * M + 14 * M + 7
  have hm := Nat.mul_le_mul_left (4 * M + 12) (show h.length ≤ M by omega)
  have hb := ht.trans (Nat.add_le_add_right hm 1)
  rw [Nat.add_mul] at hb
  omega

end DimensionSum

open TimeModelSpec (readUnary optionalPair separatePair)
open FrameEncoding.RetainedPair (reencode fanout concatTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open private productWire optionWire
  keepTime bindTime
  productTime
  readLinearHead_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

abbrev Input := SpaceHeader × Word
abbrev Output := (SpaceHeader × Nat) × Word × Word

def inputWord : Input → Word := productWire writeSpaceHeader id

def outputWord (q : Option Output) : Word :=
  optionalPair (q.map fun p => (separatePair (writeSpaceHeader p.1.1, unary p.1.2), separatePair p.2))

private abbrev Head := SpaceHeader × Nat × Word
private def headWire : Head → Word := productWire writeSpaceHeader (productWire unary id)
private def resultWire : Output → Word := productWire (productWire writeSpaceHeader unary) separatePair

private def readOwners (h : Head) : Option Output :=
  (AffineArrayScansSpec.readResiduesWord ((h.2.1, (h.1.map Prod.snd).sum), h.2.2)).map
    fun pair => ((h.1, h.2.1), pair)

def read (x : Input) : Option Output :=
  ((readUnary x.2).map fun (count, tail) => (x.1, count, tail)).bind readOwners

theorem read_eq (x : Input) : read x = (do
    let (count, tail) ← readUnary x.2
    let (owners, body) ← AffineArrayScansSpec.readResidues count (x.1.map Prod.snd).sum tail
    pure ((x.1, count), owners.flatMap unary, body)) := by
  cases h : readUnary x.2 with
  | none => simp [read, h]
  | some p =>
    obtain ⟨n, tail⟩ := p
    cases hr : AffineArrayScansSpec.readResidues n (x.1.map Prod.snd).sum tail with
    | none => simp [read, readOwners, AffineArrayScansSpec.readResiduesWord, h, hr]
    | some r =>
      obtain ⟨owners, body⟩ := r
      simp [read, readOwners, AffineArrayScansSpec.readResiduesWord, h, hr]

private theorem readOwners_time : polyTime headWire (optionWire resultWire) readOwners := by
  have hh := pairFirst writeSpaceHeader (productWire unary id)
  have hr := pairSecond writeSpaceHeader (productWire unary id)
  have hn := polyTime_comp hr (pairFirst unary id)
  have ht := polyTime_comp hr (pairSecond unary id)
  have hd := polyTime_comp hh DimensionSum.time
  have hp := polyTime_comp (fanout hn hd) concatTime
  have hargs : polyTime headWire
      (fun q : (Nat × Nat) × Word => separatePair (unary q.1.1 ++ unary q.1.2, q.2))
      (fun h : Head => ((h.2.1, (h.1.map Prod.snd).sum), h.2.2)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) (fanout (eb := id) (ec := id) hp ht)
  have hbody : polyTime headWire (optionWire separatePair)
      (fun h : Head => AffineArrayScansSpec.readResiduesWord
        ((h.2.1, (h.1.map Prod.snd).sum), h.2.2)) :=
    reencode id (fun _ => rfl) (fun x => by
      change optionWire separatePair (AffineArrayScansSpec.readResiduesWord
        ((x.2.1, (x.1.map Prod.snd).sum), x.2.2)) =
          optionalPair (AffineArrayScansSpec.readResiduesWord
            ((x.2.1, (x.1.map Prod.snd).sum), x.2.2))
      cases AffineArrayScansSpec.readResiduesWord
        ((x.2.1, (x.1.map Prod.snd).sum), x.2.2) <;> rfl)
      (polyTime_comp hargs AffineArrayScans.readResidues_time)
  exact keepTime (productTime hh hn) hbody

theorem read_time : polyTime inputWord outputWord read := by
  have hh : polyTime inputWord (optionWire headWire)
      (fun x : Input => (readUnary x.2).map fun (count, tail) => (x.1, count, tail)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) readLinearHead_time
  refine reencode id (fun _ => rfl) ?_ (bindTime hh readOwners_time)
  intro x
  change outputWord (read x) = optionWire resultWire (read x)
  cases read x <;> rfl

end OwnerOrdinals

section OwnerValues

open TimeModelSpec (Word unary readList readUnary optionalPair separatePair polyTime)
open FrameEncoding.RetainedPair (reencode mapOptionalTime mapLeft)
open FrameWordScans (recordStream polyTime_comp)
open AffineArrayScans (SpaceHeader writeSpaceHeader readCountedVectors
  readCountedVectorsWord readCountedVectors_time readCountedVectors_splits)
open private scanProfile scanProfile_time finishProfile finishProfile_time initProfile profileIterate
  readMappedRows plainReports_recordStream encodedReadList encodeProfileState eraseProfile
  emit_recordStream AffineArrayScans.EquationTiming.tailUnaryTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev OwnerValues := List (List (List Nat))

private abbrev writeOwnerValues := AffineQuotientScansSpec.writeCountedVectors

/-- The count followed by one checked vector list per owner, with the unread suffix. -/
private def readOwnerValueLists (p : SpaceHeader × Word) : Option (List OwnerValues × Word) :=
  FrameEncodingSpec.readCounted (readCountedVectors p.1) p.2

/-- Read the owner count and vector lists, returning their original bytes and the suffix. -/
private def readOwnerValuesWord (p : SpaceHeader × Word) : Option (Word × Word) :=
  (readOwnerValueLists p).map fun (lists, tail) =>
    (unary lists.length ++ lists.flatMap writeOwnerValues, tail)

private def readOneOwner (header : SpaceHeader) (input : Word) : Option (Word × Word) :=
  readCountedVectorsWord (header, input)

private theorem ownerValueBounds (header : SpaceHeader) (input output tail : Word)
    (h : readOneOwner header input = some (output, tail)) :
    output.length ≤ input.length ∧ tail.length ≤ input.length := by
  obtain ⟨⟨vectors, rest⟩, hParse, hPack⟩ := Option.map_eq_some_iff.mp h
  change (writeOwnerValues vectors, rest) = (output, tail) at hPack
  cases hPack
  have hSplit : input = writeOwnerValues vectors ++ tail := readCountedVectors_splits hParse
  rw [hSplit, List.length_append]
  omega

private theorem ownerValueScan_exact (p : SpaceHeader × Word) :
    scanProfile readOneOwner p =
      (readOwnerValueLists p).map fun (lists, tail) =>
        (p.1, recordStream (lists.map writeOwnerValues), tail) := by
  obtain ⟨header, input⟩ := p
  simp only [scanProfile, initProfile, readOwnerValueLists, FrameEncodingSpec.readCounted]
  cases hn : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [profileIterate]
    simp only [Option.bind_some, List.nil_append]
    have h := readMappedRows (readCountedVectors header) writeOwnerValues n rest
    change readList (readOneOwner header) n rest =
      (readList (readCountedVectors header) n rest).map
        (fun p => (p.1.map writeOwnerValues, p.2)) at h
    rw [h]
    cases readList (readCountedVectors header) n rest with
    | none => rfl
    | some p => cases p; rfl

private theorem readOwnerValuesWord_time :
    polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      optionalPair readOwnerValuesWord := by
  have h := polyTime_comp
    (scanProfile_time readOneOwner ownerValueBounds readCountedVectors_time) finishProfile_time
  refine reencode id (fun _ => rfl) ?_ h
  intro p
  simp only [Function.comp_apply, id_eq, ownerValueScan_exact]
  cases hv : readOwnerValueLists p with
  | none => simp [readOwnerValuesWord, hv, finishProfile]
  | some q =>
    obtain ⟨lists, tail⟩ := q
    simp [readOwnerValuesWord, hv, finishProfile, plainReports_recordStream,
      AffineArrayScansSpec.encodeEquationList, List.flatMap_def]

/-- Read the values field with the owner count supplied as an input prefix. -/
private def readOwnerValuesBody (p : SpaceHeader × Word) : Option (Word × Word) :=
  (readOwnerValueLists p).map fun (lists, tail) =>
    (lists.flatMap writeOwnerValues, tail)

private theorem readOwnerValuesBody_count (header : SpaceHeader) (n : Nat) (input : Word) :
    readOwnerValuesBody (header, unary n ++ input) =
      (readList (readCountedVectors header) n input).map
        (fun (lists, tail) => (lists.flatMap writeOwnerValues, tail)) := by
  simp [readOwnerValuesBody, readOwnerValueLists, FrameEncodingSpec.readCounted, readUnary_encode]

private theorem readOwnerValuesBody_time :
    polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      optionalPair readOwnerValuesBody := by
  let dropCount (w : Word) := ((readUnary w).map Prod.snd).getD []
  have hDrop : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (dropCount p.1, p.2))) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (mapOptionalTime (mapLeft AffineArrayScans.EquationTiming.tailUnaryTime))
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp readOwnerValuesWord_time hDrop)
  intro p
  cases h : readOwnerValueLists p with
  | none => simp [readOwnerValuesBody, readOwnerValuesWord, h]
  | some q =>
    obtain ⟨lists, tail⟩ := q
    simp [readOwnerValuesBody, readOwnerValuesWord, h, dropCount,
      readUnary_encode]

end OwnerValues

section CompleteScan

open TimeModelSpec (Word unary readUnary readList separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader)
open AffineArrayScansSpec (readResidue readCountedVectors)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.RetainedPair (reencode fanout concatTime selectPayload selectPayloadTime)
open FrameWordScans (polyTime_comp)
open private optionWire productWire productTime keepTime bindTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def completion (p : Word × Word) : Option Word :=
  match p.2 with
  | [] => some p.1
  | _ :: _ => none

private theorem completion_time : polyTime separatePair (optionWire id) completion := by
  let emptyTag : Word → Word
    | [] => [true]
    | _ :: _ => []
  have htag : polyTime id id emptyTag :=
    FrameEncoding.ControlSummary.boundedLookup 0 emptyTag []
      (by intro w h; cases w <;> simp_all [emptyTag]) (by intro w; simp)
  have hleft : polyTime separatePair id (fun p : Word × Word => true :: p.1) :=
    polyTime_comp (pairFirst id id) (prependTime [true])
  have hright := polyTime_comp (pairSecond (id : Word → Word) id) htag
  refine reencode id (fun _ => rfl) ?_ (polyTime_comp (fanout hleft hright) selectPayloadTime)
  rintro ⟨left, _ | ⟨b, rest⟩⟩ <;> rfl

private abbrev ownerStateWire : OwnerOrdinals.Output → Word :=
  productWire (productWire writeSpaceHeader unary) separatePair

private def valuesInput (p : OwnerOrdinals.Output) : SpaceHeader × Word :=
  (p.1.1, unary p.1.2 ++ p.2.2)

private def readValuesParts (p : OwnerOrdinals.Output) : Option QuotientParts := do
  let values ← (readOwnerValuesBody (valuesInput p)).bind completion
  pure (writeSpaceHeader p.1.1, unary p.1.2 ++ p.2.1, values)

private theorem readValuesParts_time :
    polyTime ownerStateWire (optionWire (productWire id separatePair)) readValuesParts := by
  have left := pairFirst (productWire writeSpaceHeader unary) separatePair
  have right := pairSecond (productWire writeSpaceHeader unary) separatePair
  have hheader := polyTime_comp left (pairFirst writeSpaceHeader unary)
  have hcount := polyTime_comp left (pairSecond writeSpaceHeader unary)
  have howner := polyTime_comp right (pairFirst (id : Word → Word) id)
  have htail := polyTime_comp right (pairSecond (id : Word → Word) id)
  have hownerWord := polyTime_comp (fanout hcount howner) concatTime
  have hcounted := polyTime_comp (fanout hcount htail) concatTime
  have hinput : polyTime ownerStateWire (productWire writeSpaceHeader id) valuesInput :=
    productTime hheader hcounted
  have hvalues : polyTime (productWire writeSpaceHeader id) (optionWire separatePair)
      readOwnerValuesBody := by
    refine reencode id (fun _ => rfl) ?_ readOwnerValuesBody_time
    intro p
    change optionWire separatePair (readOwnerValuesBody p) = optionalPair (readOwnerValuesBody p)
    cases readOwnerValuesBody p <;> rfl
  have hbody := bindTime (polyTime_comp hinput hvalues) completion_time
  have hwire := keepTime hheader (keepTime hownerWord hbody)
  refine reencode id (fun _ => rfl) ?_ hwire
  intro p
  simp only [id_eq, Function.comp_apply]
  cases h : (readOwnerValuesBody (valuesInput p)).bind completion <;>
    simp [readValuesParts, h, optionWire, productWire]

private def scanParts (m : Nat) (input : Word) : Option QuotientParts := do
  let head ← readSpaceHeader m input
  let owners ← OwnerOrdinals.read head
  readValuesParts owners

private theorem scanParts_exact (m : Nat) (input : Word) :
    scanParts m input = readQuotientParts m input := by
  unfold scanParts readQuotientParts AffineQuotientScansSpec.readQuotientParts
    AffineQuotientScansSpec.readQuotientWord
  cases hh : readSpaceHeader m input with
  | none => rfl
  | some pair =>
    obtain ⟨header, headTail⟩ := pair
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [OwnerOrdinals.read_eq]
    cases readUnary headTail with
    | none => simp
    | some pair =>
      obtain ⟨n, countTail⟩ := pair
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases ho : readList (readResidue n) (header.map Prod.snd).sum countTail with
      | none => simp [AffineArrayScansSpec.readResidues, ho]
      | some pair =>
        obtain ⟨owners, ownerTail⟩ := pair
        simp only [AffineArrayScansSpec.readResidues, ho, Option.bind_some, Option.pure_def]
        unfold readValuesParts valuesInput
        simp only [readOwnerValuesBody_count]
        cases hv : readList (readCountedVectors header) n ownerTail with
        | none => rfl
        | some pair =>
          obtain ⟨vs, ending⟩ := pair
          cases ending with
          | cons => rfl
          | nil =>
            have hlen := readList_length (readCountedVectors header) hv
            simp [completion, AffineQuotientScansSpec.QuotientRecord.parts,
              AffineQuotientScansSpec.QuotientRecord.ownerWord,
              AffineQuotientScansSpec.QuotientRecord.valuesWord, hlen,
              writeOwnerValues]

theorem readQuotientParts_time : AffineQuotientScansSpec.ReadQuotientPartsTime := by
  intro m
  have hhead : polyTime id (optionWire (productWire writeSpaceHeader id)) (readSpaceHeader m) := by
    refine reencode id (fun _ => rfl) ?_ (AffineHeaderScans.readSpaceHeaderPrefix_time m)
    intro input
    change optionWire (productWire writeSpaceHeader id) (readSpaceHeader m input) =
      optionalPair (AffineHeaderScansSpec.readSpaceHeaderPrefix m input)
    unfold AffineHeaderScansSpec.readSpaceHeaderPrefix
    cases readSpaceHeader m input <;> rfl
  have howner : polyTime (productWire writeSpaceHeader id) (optionWire ownerStateWire)
      OwnerOrdinals.read := by
    refine reencode id (fun _ => rfl) ?_ OwnerOrdinals.read_time
    intro p
    change optionWire ownerStateWire (OwnerOrdinals.read p) =
      OwnerOrdinals.outputWord (OwnerOrdinals.read p)
    cases OwnerOrdinals.read p <;> rfl
  refine reencode id (fun _ => rfl) ?_ (bindTime (bindTime hhead howner) readValuesParts_time)
  intro input
  change AffineQuotientScansSpec.partsReply (readQuotientParts m input) =
    optionWire (productWire id separatePair)
      (((readSpaceHeader m input).bind OwnerOrdinals.read).bind readValuesParts)
  rw [← scanParts_exact]
  simp only [scanParts, Option.bind_eq_bind, Option.bind_assoc]
  cases (readSpaceHeader m input).bind (fun p => (OwnerOrdinals.read p).bind readValuesParts) <;> rfl

end CompleteScan

section Replies

open AffineQuotientScansSpec (ReadQuotientWordTime QuotientHeaderReplyTime
  QuotientRecord.parts QuotientRecord.encode)
open TimeModelSpec (Word separatePair optionalPair polyTime)
open FrameEncoding.RetainedPair
open FrameWordScans (polyTime_comp)

private theorem concatParts_time :
    polyTime (fun p : QuotientParts => separatePair (p.1, separatePair p.2)) id
      (fun p => p.1 ++ p.2.1 ++ p.2.2) := by
  have h := mapRightEncoded false separatePair some (fun _ => rfl) concatTime
  have h' := polyTime_comp h concatTime
  apply reencode (id : QuotientParts → QuotientParts) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h'
  intro p
  simp [List.append_assoc]

private theorem partsHeader_time :
    polyTime (fun p : QuotientParts => separatePair (p.1, separatePair p.2)) id Prod.fst := by
  have h := polyTime_comp swapTime secondTime
  exact reencode (fun p : QuotientParts => (p.1, separatePair p.2))
    (fun _ => rfl) (fun _ => rfl) h

private theorem mapParts_time {f : QuotientParts → Word}
    (hf : polyTime (fun p : QuotientParts => separatePair (p.1, separatePair p.2)) id f) :
    polyTime partsReply id (fun p => FrameWordScansSpec.reply (p.map f)) := by
  exact reencode (id : Option QuotientParts → Option QuotientParts)
    (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (mapOptionalTime hf)

theorem readQuotientWord_time : ReadQuotientWordTime := by
  intro m
  refine reencode id (eb := (id : Word → Word)) (fun _ => rfl) ?_
    (polyTime_comp (readQuotientParts_time m) (mapParts_time concatParts_time))
  intro input
  cases h : AffineQuotientScansSpec.readQuotientWord m input <;>
    simp [AffineQuotientScansSpec.readQuotientParts, AffineQuotientScansSpec.quotientReply,
      QuotientRecord.parts, QuotientRecord.encode, h]

theorem quotientHeaderReply_time : QuotientHeaderReplyTime := by
  intro m
  refine reencode id (eb := (id : Word → Word)) (fun _ => rfl) ?_
    (polyTime_comp (readQuotientParts_time m) (mapParts_time partsHeader_time))
  intro input
  cases h : AffineQuotientScansSpec.readQuotientWord m input <;>
    simp [AffineQuotientScansSpec.readQuotientParts, AffineQuotientScansSpec.quotientHeaderReply,
      QuotientRecord.parts, h]


end Replies

end TopicsUA.CSP.Runtime.AffineQuotientScans
