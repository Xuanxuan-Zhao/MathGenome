import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ExplicitCSPTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameExternalStream
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.DeriveFintype

namespace TopicsUA.CSP.FrameEncoding

open FrameEncodingSpec FiniteDecisionSpec
open TimeModelSpec (unary readUnary readList)
open ExplicitCSPTablesSpec (explicitTableDecidableEq)

universe u v

set_option linter.checkUnivs false

abbrev frameWord := @FrameEncodingSpec.frameWord
abbrev writeRecord := @FrameEncodingSpec.writeRecord
abbrev readRecord := @FrameEncodingSpec.readRecord
abbrev parseFrame := @FrameEncodingSpec.parseFrame
abbrev externalFrame {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : ExplicitCSPTablesSpec.RelationData B)
    (symbols : TimeModelSpec.SymbolEnumeration L) (input : Word) : Word :=
  FrameEncodingSpec.externalFrame B number w rel symbols input
abbrev initialFrame {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : ExplicitCSPTablesSpec.RelationData B)
    (symbols : TimeModelSpec.SymbolEnumeration L) (input : Word) : Word :=
  FrameEncodingSpec.initialFrame B number w rel symbols input
abbrev normalizeFrame := @FrameEncodingSpec.normalizeFrame
abbrev baseCaseFrame := @FrameEncodingSpec.baseCaseFrame
abbrev rankFrame := @FrameEncodingSpec.rankFrame
abbrev queryFrame := @FrameEncodingSpec.queryFrame
abbrev restartFrame := @FrameEncodingSpec.restartFrame


section Parsing

open private readUnary_exact readList_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readCounted_exact {X : Type} {read : Word → Option (X × Word)}
    {write : X → Word}
    (hread : ∀ {w a rest}, read w = some (a, rest) ↔ w = write a ++ rest)
    (xs : List X) (input rest : Word) :
    readCounted read input = some (xs, rest) ↔ input = writeList write xs ++ rest := by
  constructor
  · intro h
    obtain ⟨⟨n, tail⟩, hn, hxs⟩ := Option.bind_eq_some_iff.mp h
    have hlen := readList_length read hxs
    subst n
    rw [readUnary_exact.mp hn, (readList_exact hread _ _ _).mp hxs,
      writeList, List.append_assoc]
  · rintro rfl
    unfold readCounted writeList
    rw [List.append_assoc, readUnary_exact.mpr rfl]
    exact (readList_exact hread _ _ _).mpr rfl

private theorem readValues_exact (xs : List Nat) (input rest : Word) :
    readCounted readUnary input = some (xs, rest) ↔
      input = writeList unary xs ++ rest :=
  readCounted_exact readUnary_exact xs input rest

private theorem readValueLists_exact (xs : List (List Nat)) (input rest : Word) :
    readCounted (readCounted readUnary) input = some (xs, rest) ↔
      input = writeList (writeList unary) xs ++ rest :=
  readCounted_exact (fun {w a r} => readValues_exact a w r) xs input rest

private theorem readTable_exact {T : TableRecord} {input rest : Word} :
    readTable input = some (T, rest) ↔ input = writeTable T ++ rest := by
  constructor
  · intro h
    obtain ⟨⟨scope, tail⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨rows, suffix⟩, hr, hp⟩ := Option.bind_eq_some_iff.mp h
    change some ((⟨scope, rows⟩ : TableRecord), suffix) = some (T, rest) at hp
    cases hp
    rw [(readValues_exact _ _ _).mp hs, (readValueLists_exact _ _ _).mp hr,
      writeTable, List.append_assoc]
  · rintro rfl
    unfold readTable writeTable
    rw [List.append_assoc, (readValues_exact _ _ _).mpr rfl]
    change ((readCounted (readCounted readUnary)
      (writeList (writeList unary) T.rows ++ rest)).bind fun (rows, rest) =>
        some ((⟨T.scope, rows⟩ : TableRecord), rest)) = some (T, rest)
    rw [(readValueLists_exact _ _ _).mpr rfl]
    cases T
    rfl

private theorem readTables_exact (ts : List TableRecord) (input rest : Word) :
    readCounted readTable input = some (ts, rest) ↔ input = writeList writeTable ts ++ rest :=
  readCounted_exact readTable_exact ts input rest

theorem recordRoundTrip : RecordRoundTrip := by
  constructor
  · rintro ⟨domains, tables⟩
    unfold FrameEncodingSpec.readRecord FrameEncodingSpec.writeRecord
    rw [show readCounted (readCounted readUnary)
      (writeList (writeList unary) domains ++ writeList writeTable tables) =
        some (domains, writeList writeTable tables) from (readValueLists_exact _ _ _).mpr rfl]
    change ((readCounted readTable (writeList writeTable tables)).bind fun
      | (ts, []) => some (⟨domains, ts⟩ : FrameRecord)
      | _ => none) = some ⟨domains, tables⟩
    rw [(readTables_exact _ _ []).mpr (List.append_nil _).symm]
    rfl
  · intro input R h
    obtain ⟨⟨domains, tail⟩, hd, ht⟩ := Option.bind_eq_some_iff.mp h
    change ((readCounted readTable tail).bind fun
      | (ts, []) => some (⟨domains, ts⟩ : FrameRecord)
      | _ => none) = some R at ht
    cases hs : readCounted readTable tail with
    | none => simp [hs] at ht
    | some p =>
      obtain ⟨ts, suffix⟩ := p
      cases suffix with
      | cons b bs => simp [hs] at ht
      | nil =>
        rw [hs] at ht
        change some (⟨domains, ts⟩ : FrameRecord) = some R at ht
        obtain rfl := Option.some.inj ht
        simp [FrameEncodingSpec.writeRecord, (readValueLists_exact _ _ _).mp hd,
          (readTables_exact _ _ _).mp hs]

end Parsing

section Bounds

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

private theorem pinFamilySize_le (S : Frame.{u,v} w) (x : S.Variable) :
    (S.values x).length ≤ Fintype.card A := by
  simpa [Frame.values] using Finset.card_le_univ (S.domains x)

private theorem frameWord_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    frameWord number S =
      let values := fun xs : List A => unary xs.length ++ xs.flatMap (fun a => unary (number a).val)
      unary S.vars.length ++
        (S.vars.flatMap fun x => values ((S.values x).map Subtype.val)) ++
        unary S.tables.length ++
        (S.tables.flatMap fun T =>
          let scope := (T.scope.sort (· ≤ ·)).map S.vars.idxOf
          let rows := (ofLex (tableKey T)).2
          unary scope.length ++ scope.flatMap unary ++ unary rows.length ++ rows.flatMap values) := by
  simp [FrameEncodingSpec.frameWord, recordOf, FrameEncodingSpec.writeRecord, writeList,
    writeTable, List.flatMap_map, List.append_assoc]

private def boundedScopes (V : Type v) [DecidableEq V] [Fintype V] (k : ℕ) : Finset (Finset V) :=
  (Finset.range (k + 1)).biUnion (fun j => (Finset.univ : Finset V).powersetCard j)

private theorem mem_boundedScopes {V : Type v} [DecidableEq V] [Fintype V]
    {k : ℕ} {p : Finset V} : p ∈ boundedScopes V k ↔ p.card ≤ k := by
  simp only [boundedScopes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  exact ⟨fun ⟨j, hj, e⟩ => e.symm ▸ Nat.le_of_lt_succ hj,
    fun hp => ⟨p.card, Nat.lt_succ_of_le hp, rfl⟩⟩

private theorem boundedScopes_card_le (V : Type v) [DecidableEq V] [Fintype V] (k : ℕ) :
    (boundedScopes V k).card ≤ (k + 1) * (Fintype.card V + 1) ^ k := by
  unfold boundedScopes
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (k + 1), (Fintype.card V + 1) ^ k := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    _ = _ := by simp

private theorem rowsUniverse_le (S : Frame.{u,v} w) {p : Finset S.Variable} {k : ℕ}
    (hd : 0 < Fintype.card A) (h : p.card ≤ k) :
    Fintype.card (ScopeTuple S.D p) ≤ Fintype.card A ^ k := by
  have hh := ExplicitCSPTables.enumeration_bounds S.operations (Fintype.card A) k
    (⟨p, ∅⟩ : ExplicitTable S.D) hd
    (fun x => by simpa using Finset.card_le_univ (S.domains x)) h
  exact hh.1

private theorem tableCount_le (S : Frame.{u,v} w) (k : ℕ) (hd : 0 < Fintype.card A)
    (arity : arityBounded k S) (nodup : S.tables.Nodup) :
    S.tables.length ≤
      (k + 1) * (Fintype.card S.Variable + 1) ^ k * 2 ^ (Fintype.card A ^ k) := by
  let catalogue : Finset (ExplicitTable S.D) :=
    (boundedScopes S.Variable k).biUnion (fun p =>
      ((Finset.univ : Finset (ScopeTuple S.D p)).powerset).image (ExplicitTable.mk p))
  have hsub : S.tables.toFinset ⊆ catalogue := by
    intro T hT
    cases T with
    | mk p R =>
      have hp := arity ⟨p, R⟩ (List.mem_toFinset.mp hT)
      exact Finset.mem_biUnion.mpr ⟨p, mem_boundedScopes.mpr hp,
        Finset.mem_image.mpr ⟨R, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩⟩
  rw [← List.toFinset_card_of_nodup nodup]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _ ∈ boundedScopes S.Variable k, 2 ^ (Fintype.card A ^ k) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.card_image_le.trans
      rw [Finset.card_powerset, Finset.card_univ]
      exact Nat.pow_le_pow_right (by decide) (rowsUniverse_le S hd (mem_boundedScopes.mp hp))
    _ = (boundedScopes S.Variable k).card * 2 ^ (Fintype.card A ^ k) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (boundedScopes_card_le S.Variable k)

private theorem length_flatMap_le {X : Type*} {Y : Type*} (xs : List X) (g : X → List Y)
    (k : ℕ) (h : ∀ x ∈ xs, (g x).length ≤ k) :
    (xs.flatMap g).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))).trans_eq
      (Nat.add_comm _ _)

private theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by
  simp [unary]

/-- Exact use of unary indices avoids any assumption of constant-time
identifier operations. Each variable index uses at most one bit per
retained variable, plus its terminating zero. -/
private theorem frameWord_length_le (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (k : ℕ) (hd : 0 < Fintype.card A) (arity : arityBounded k S) :
    let n := Fintype.card S.Variable
    let d := Fintype.card A
    let t := S.tables.length
    let valueBits := fun l => l + 1 + l * d
    (frameWord number S).length ≤
      n + 1 + n * valueBits d + (t + 1) +
        t * (k + 1 + k * (n + 1) + (d ^ k + 1) + d ^ k * valueBits k) := by
  dsimp
  let n := Fintype.card S.Variable
  let d := Fintype.card A
  let values := fun xs : List A => unary xs.length ++ xs.flatMap (fun a => unary (number a).val)
  have hv (xs : List A) : (values xs).length ≤ xs.length + 1 + xs.length * d := by
    simp only [values, List.length_append, length_unary]
    apply Nat.add_le_add_left
    apply length_flatMap_le
    intro a _
    simpa only [length_unary] using Nat.succ_le_of_lt (number a).isLt
  have hb (xs : List A) {l : ℕ} (hl : xs.length ≤ l) : (values xs).length ≤ l + 1 + l * d :=
    (hv xs).trans (Nat.add_le_add (Nat.add_le_add_right hl 1) (Nat.mul_le_mul_right d hl))
  have hn : S.vars.length = n := by simp [Frame.vars, n]
  have doms := length_flatMap_le S.vars (fun x => values ((S.values x).map Subtype.val))
    (d + 1 + d * d) (fun x _ => hb _ (by simp only [List.length_map]; exact pinFamilySize_le S x))
  let record := fun T : ExplicitTable S.D =>
    let scope := (T.scope.sort (· ≤ ·)).map S.vars.idxOf
    let rows := (ofLex (tableKey T)).2
    unary scope.length ++ scope.flatMap unary ++ unary rows.length ++ rows.flatMap values
  have ht (T : ExplicitTable S.D) (hT : T ∈ S.tables) :
      (record T).length ≤ k + 1 + k * (n + 1) + (d ^ k + 1) + d ^ k * (k + 1 + k * d) := by
    have hk := arity T hT
    let scope := (T.scope.sort (· ≤ ·)).map S.vars.idxOf
    let rows := (ofLex (tableKey T)).2
    have hs : scope.length = T.scope.card := by simp [scope]
    have hi : (scope.flatMap unary).length ≤ scope.length * (n + 1) := by
      apply length_flatMap_le
      intro i hi
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
      rw [length_unary, ← hn]
      exact Nat.succ_le_succ List.idxOf_le_length
    have hr : rows.length ≤ d ^ k := by
      change ((T.rows.image rowKey).sort (· ≤ ·)).length ≤ _
      rw [Finset.length_sort]
      exact Finset.card_image_le.trans
        ((Finset.card_le_univ _).trans (rowsUniverse_le S hd hk))
    have hrl : (rows.flatMap values).length ≤ rows.length * (k + 1 + k * d) := by
      apply length_flatMap_le
      intro row hm
      change row ∈ (T.rows.image rowKey).sort (· ≤ ·) at hm
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hm)
      apply hb
      simpa [rowKey] using hk
    change (unary scope.length ++ scope.flatMap unary ++ unary rows.length ++ rows.flatMap values).length ≤ _
    simp only [List.length_append, length_unary]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.succ_le_succ (hs ▸ hk)) (hi.trans (Nat.mul_le_mul_right _ (hs ▸ hk))))
        (Nat.succ_le_succ hr)) (hrl.trans (Nat.mul_le_mul_right _ hr))
  have hh := length_flatMap_le S.tables record _ ht
  rw [frameWord_eq]
  simp only [List.length_append, length_unary, hn] at *
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left doms _) (le_refl _)) hh

private theorem normalize_shape (S T : Frame.{u,v} w) (k : ℕ) (h : S.normalize = some T)
    (arity : arityBounded k S) :
    arityBounded k T ∧ T.tables.Nodup ∧ T.tables.length ≤ S.tables.length ∧
      Fintype.card T.Variable = Fintype.card S.Variable := by
  obtain ⟨ts, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  change ExplicitCSPTablesSpec.normalizeInput S.tables = some ts at hn
  refine ⟨?_, (ExplicitCSPTables.normalize_input_form S.tables ts hn).1,
    ExplicitCSPTables.normalize_input_size _ _ hn, rfl⟩
  unfold ExplicitCSPTablesSpec.normalizeInput at hn
  split at hn
  · injection hn with ht
    subst ts
    intro R hR
    change R ∈ (((S.tables.map ExplicitCSPTablesSpec.normalize).filter
      (fun T => decide (¬ ExplicitCSPTablesSpec.isFull T))).dedup) at hR
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_dedup.mp hR)).1
    exact (Finset.card_filter_le _ _).trans (arity _ hQ)
  · contradiction

private theorem cap_shape (S T : Frame.{u,v} w) (C : ∀ x, Finset (S.D x))
    (k : ℕ) (h : S.cap C = some T) (arity : arityBounded k S) :
    arityBounded k T ∧ T.tables.length = S.tables.length ∧
      Fintype.card T.Variable = Fintype.card S.Variable := by
  unfold Frame.cap at h
  split at h
  · injection h with ht
    subst T
    constructor
    · intro R hR
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
      exact arity Q hQ
    · exact ⟨List.length_map _, rfl⟩
  · contradiction

private theorem projectTable_scope_le (S : Frame.{u,v} w) (U : Finset S.Variable)
    (R : ExplicitTable S.D) :
    (IrreducibilityQueriesSpec.projectTable U R).scope.card ≤ R.scope.card := by
  rw [show (IrreducibilityQueriesSpec.projectTable U R).scope = R.scope.subtype (· ∈ U) from rfl,
    Finset.card_subtype]
  exact Finset.card_filter_le _ _

private theorem weakenings_shape (S : Frame.{u,v} w) (d k : ℕ)
    (hd : 0 < d) (hD : Fintype.card A ≤ d) (arity : arityBounded k S) :
    arityBounded k (allWeakened S) ∧
      (allWeakened S).tables.length ≤ S.tables.length * 2 ^ (d ^ k) := by
  let order := occurrenceOrder (U := S.domains)
  let replacements := ExplicitCSPTablesSpec.replaceAll S.operations S.tables
  have hnodup : (order.list replacements).Nodup := order.nodup _
  have he : (order.list replacements).toFinset = replacements := by
    ext Q
    simp only [List.mem_toFinset]
    exact order.complete replacements Q
  have hb (T : ExplicitTable S.D) (hT : T ∈ S.tables.toFinset) :
      (ExplicitCSPTablesSpec.weakenings S.operations T).card ≤ 2 ^ (d ^ k) :=
    (ExplicitCSPTables.enumeration_bounds S.operations d k T hd
      (fun x => (show Fintype.card (S.D x) ≤ Fintype.card A by
        simpa using Finset.card_le_univ (S.domains x)).trans hD)
      (arity T (List.mem_toFinset.mp hT))).2.2
  constructor
  · intro Q hQ
    obtain ⟨T, hT, hmem⟩ := Finset.mem_biUnion.mp ((order.complete replacements Q).mp hQ)
    obtain ⟨hs, _, _⟩ := ((ExplicitCSPTables.weakening_cylinder S.operations T Q).mp hmem).2.2
    exact (Finset.card_le_card hs).trans (arity T (List.mem_toFinset.mp hT))
  · change (order.list replacements).length ≤ _
    rw [← List.toFinset_card_of_nodup hnodup, he]
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _T ∈ S.tables.toFinset, 2 ^ (d ^ k) := Finset.sum_le_sum hb
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ (List.toFinset_card_le _)

private theorem templateFrame_arity {L : Signature} (B : Template.{0,u} L) [LinearOrder B.Carrier]
    {m : ℕ} {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B) (I : Instance L) :
    arityBounded (TimeModelSpec.maxArity L) (templateFrame B rel (w := w) I) := by
  intro T hT
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hT
  change (Finset.univ.image c.2).card ≤ TimeModelSpec.maxArity L
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact Finset.le_sup (f := L.arity) (Finset.mem_univ c.1)

private theorem retained_projection_shape (S : Frame.{u,v} w) (U : Finset S.Variable) (k : ℕ)
    (arity : arityBounded k S) :
    let C := S.retained (fun x : U => x.val)
      (S.tables.map (IrreducibilityQueriesSpec.projectTable U))
    arityBounded k C ∧ Fintype.card C.Variable ≤ Fintype.card S.Variable ∧
      C.tables.length = S.tables.length := by
  refine ⟨?_, Fintype.card_subtype_le _, List.length_map _⟩
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hQ
  exact (projectTable_scope_le S U P).trans (arity _ hP)

private theorem testComponent_shape (S : Frame.{u,v} w) (root : S.Variable) (k : ℕ)
    (arity : arityBounded k S) :
    let C := testComponent S root
    arityBounded k C ∧ Fintype.card C.Variable ≤ Fintype.card S.Variable ∧
      C.tables.length = S.tables.length :=
  retained_projection_shape S (Affine.LearningSpec.reachedScope S.tables root) k arity


theorem rawSizeBound : RawSizeBound (w := w) := frameWord_length_le

theorem normalizeShape : NormalizeShape (w := w) := normalize_shape

theorem capShape : CapShape (w := w) := cap_shape

theorem componentShape : ComponentShape (w := w) := testComponent_shape

theorem weakeningShape : WeakeningShape (w := w) := by
  intro S k hd ha
  obtain ⟨ha', ht⟩ := weakenings_shape S (Fintype.card A) k hd le_rfl ha
  exact ⟨ha', rfl, ht⟩

private theorem recordBound_mono {d k n t n' t' : Nat} (hn : n ≤ n') (ht : t ≤ t') :
    recordBound d k n t ≤ recordBound d k n' t' := by
  dsimp [recordBound]
  gcongr

theorem normalizedSizeBound : NormalizedSizeBound (w := w) := by
  intro number S k hd ha hdup
  exact (rawSizeBound number S k hd ha).trans
    (recordBound_mono le_rfl (tableCount_le S k hd ha hdup))

/-- Capping a retained query does not require a duplicate-free table list. The
table count in the bound is that of the raw projected list supplied to the cap. -/
theorem cappedQueryWord_bound (number : A ≃ Fin (Fintype.card A))
    (S Q : Frame.{u,0} w) (query : IrreducibilityQueriesSpec.Query S.D) (k : Nat)
    (hd : 0 < Fintype.card A) (h : FiniteDecisionSpec.queryFrame S query = some Q)
    (hk : ∀ T ∈ query.tables, T.scope.card ≤ k) :
    (frameWord number Q).length ≤
      recordBound (Fintype.card A) k (Fintype.card S.Variable) query.tables.length := by
  let raw := S.retained (fun x : query.retained => x.val) query.tables
  have he : raw.cap query.caps = some Q := h
  obtain ⟨ha, ht, hv⟩ := cap_shape raw Q query.caps k he hk
  have hvars : Fintype.card raw.Variable ≤ Fintype.card S.Variable :=
    Fintype.card_subtype_le _
  apply (rawSizeBound number Q k hd ha).trans
  exact recordBound_mono (hv.le.trans hvars) ht.le

/-- Simultaneous weakening is encoded before any of its pin caps are normalized. -/
theorem allWeakenedWord_bound (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (k : Nat) (hd : 0 < Fintype.card A) (hk : arityBounded k S) :
    (frameWord number (allWeakened S)).length ≤ recordBound (Fintype.card A) k
      (Fintype.card S.Variable) (S.tables.length * 2 ^ (Fintype.card A ^ k)) := by
  obtain ⟨ha, hv, ht⟩ := weakeningShape S k hd hk
  exact (rawSizeBound number (allWeakened S) k hd ha).trans (recordBound_mono hv.le ht)

end Bounds

theorem externalSizeBound : ExternalSizeBound.{u,v} := by
  intro L B _ number m w rel symbols input I hdec
  dsimp
  let S := templateFrame B rel (w := w) I
  let k := TimeModelSpec.maxArity L
  have ha : arityBounded k S := by
    intro T hT
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hT
    change (Finset.univ.image c.2).card ≤ TimeModelSpec.maxArity L
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Finset.le_sup (f := L.arity) (Finset.mem_univ c.1)
  have he := (decodeInstance_exact symbols input I).mp hdec
  have hlen := (encodeInstance_size symbols I).1
  change TimeModelSpec.encodeInstance symbols I = input at he
  rw [he] at hlen
  have hv : Fintype.card S.Variable = I.numVars := Fintype.card_fin _
  have ht : S.tables.length = I.constraints.length := List.length_map _
  have hlen' : Fintype.card S.Variable + S.tables.length ≤ input.length := by
    rw [hv, ht]
    omega
  have hd := Fintype.card_pos (α := B.Carrier)
  refine ⟨ha, hlen', (rawSizeBound number S k hd ha).trans (recordBound_mono ?_ ?_), ?_⟩
  · omega
  · omega
  · intro T hnorm
    obtain ⟨ha', hnd, ht', hv'⟩ := normalizeShape S T k hnorm ha
    refine ⟨ha', hnd, by omega,
      (rawSizeBound number T k hd ha').trans (recordBound_mono ?_ ?_)⟩ <;> omega

section Restoration

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def variableOrder (S : Frame.{u,0} w) : S.Variable ≃o Fin S.vars.length :=
  (Fintype.orderIsoFinOfCardEq S.Variable (by simp [Frame.vars])).symm

private theorem variableOrder_val (S : Frame.{u,0} w) (x : S.Variable) :
    (variableOrder S x).val = S.vars.idxOf x := by
  change ((Finset.univ.orderIsoOfFin (by simp [Frame.vars])).symm ⟨x, Finset.mem_univ _⟩).val = _
  exact Finset.orderIsoOfFin_symm_apply _ _ _

private theorem variableOrder_get (S : Frame.{u,0} w) (i : Fin S.vars.length) :
    (variableOrder S).symm i = S.vars.get i := by
  change (Finset.univ.orderEmbOfFin (by simp [Frame.vars]) i : S.Variable) = _
  exact Finset.orderEmbOfFin_apply _ _ _

private theorem mem_domainOf (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord)
    (i : Fin R.domains.length) (a : A) :
    a ∈ domainOf number R i ↔ (number a).val ∈ R.domains[i] := by
  constructor
  · intro ha
    obtain ⟨j, hj, ha⟩ := Finset.mem_biUnion.mp ha
    simp only [List.mem_toFinset] at hj
    split at ha
    · rename_i h
      obtain rfl := Finset.mem_singleton.mp ha
      simpa using hj
    · simp at ha
  · intro ha
    apply Finset.mem_biUnion.mpr
    refine ⟨(number a).val, List.mem_toFinset.mpr ha, ?_⟩
    simp [(number a).isLt]

private theorem record_domains_length (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (recordOf number S).domains.length = S.vars.length := List.length_map _

private def recordOrder (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    S.Variable ≃o Fin (recordOf number S).domains.length :=
  (variableOrder S).trans (Fin.castOrderIso (record_domains_length number S).symm)

private theorem recordOrder_val (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) : (recordOrder number S x).val = S.vars.idxOf x :=
  variableOrder_val S x

private theorem domainOf_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) : domainOf number (recordOf number S) (recordOrder number S x) =
      S.domains x := by
  ext a
  rw [mem_domainOf]
  have hi : S.vars.get (variableOrder S x) = x := by
    rw [← variableOrder_get, OrderIso.symm_apply_apply]
  change (number a).val ∈ (S.vars.map (fun y => (S.values y).map
    (fun b => (number b.val).val)))[(recordOrder number S x).val] ↔ _
  rw [List.getElem_map]
  change (number a).val ∈ (S.values (S.vars.get (variableOrder S x))).map
    (fun b => (number b.val).val) ↔ a ∈ S.domains x
  rw [hi]
  constructor
  · intro ha
    obtain ⟨b, _, hb⟩ := List.mem_map.mp ha
    have hab := number.injective (Fin.ext hb)
    rw [← hab]
    exact b.property
  · intro ha
    exact List.mem_map.mpr ⟨⟨a, ha⟩, (Finset.mem_sort _).mpr (Finset.mem_univ _), rfl⟩

private theorem arityBounded_iff (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (k : Nat) :
    arityBounded k S ↔ ∀ T ∈ (recordOf number S).tables, T.scope.length ≤ k := by
  unfold arityBounded
  simp only [recordOf, List.mem_map]
  constructor
  · intro h T hT
    obtain ⟨P, hP, rfl⟩ := hT
    simpa using h P hP
  · intro h T hT
    have h' := h _ ⟨T, hT, rfl⟩
    simpa using h'

private theorem restore_shape (number : A ≃ Fin (Fintype.card A))
    (k : Nat) (R : FrameRecord) (S : Frame.{u,0} w)
    (h : restore number w k R = some S) :
    recordOf number S = R ∧ arityBounded k S := by
  unfold restore at h
  split at h
  · rename_i hk
    split at h
    · dsimp only at h
      split at h
      · rename_i he
        injection h with hs
        subst S
        refine ⟨he, (arityBounded_iff number _ k).mpr ?_⟩
        rw [he]
        exact hk
      · contradiction
    · contradiction
  · contradiction

theorem parseExact : ParseExact (w := w) := by
  intro number k input S h
  obtain ⟨R, hread, hrestore⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he, hk⟩ := restore_shape number k R S hrestore
  exact ⟨congrArg writeRecord he |>.trans (recordRoundTrip.2 input R hread), hk⟩

private theorem sort_univ_map {X Y : Type*} [Fintype X] [Fintype Y]
    [LinearOrder X] [LinearOrder Y] (e : X ≃o Y) :
    ((Finset.univ : Finset X).sort (· ≤ ·)).map e =
      (Finset.univ : Finset Y).sort (· ≤ ·) := by
  change ((Finset.univ : Finset X).sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
  rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm), Finset.map_univ_equiv]

private theorem values_sorted (S : Frame.{u,0} w) (x : S.Variable) :
    (S.values x).map Subtype.val = (S.domains x).sort (· ≤ ·) := by
  change ((Finset.univ : Finset (S.D x)).sort (· ≤ ·)).map
    (Function.Embedding.subtype _) = _
  let f : S.D x ↪ A := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset (S.D x)).map f = S.domains x := by
    ext a
    simp [Finset.mem_map, f]
  exact (Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)).trans (congrArg (fun U : Finset A => U.sort (· ≤ ·)) hmap)

private theorem idxOf_map {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp
    · have h' : f y ≠ f x := fun he => h (hf he)
      simp only [List.map_cons, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ h', ih]

private theorem forall₂_map_eq {X Y Z : Type*} {P : X → Y → Prop}
    {f : X → Z} {g : Y → Z} (h : ∀ a b, P a b → f a = g b)
    {xs : List X} {ys : List Y} (hxy : List.Forall₂ P xs ys) :
    xs.map f = ys.map g := by
  induction hxy with
  | nil => rfl
  | cons hab _ ih => simp [h _ _ hab, ih]

private theorem sameFrame_record (number : A ≃ Fin (Fintype.card A)) {S T : Frame.{u,0} w}
    (h : SameFrame S T) : recordOf number S = recordOf number T := by
  obtain ⟨e, hD, ht⟩ := h
  have hv : S.vars.map e = T.vars := sort_univ_map e
  have hi (x) : T.vars.idxOf (e x) = S.vars.idxOf x := by
    rw [← hv, idxOf_map _ e.injective]
  dsimp only [recordOf]
  congr 1
  · rw [← hv, List.map_map]
    apply List.map_congr_left
    intro x _
    let idx : A → Nat := fun a => (number a).val
    change (S.values x).map (idx ∘ Subtype.val) =
      (T.values (e x)).map (idx ∘ Subtype.val)
    rw [← List.map_map, ← List.map_map, values_sorted, values_sorted, hD]
  · refine forall₂_map_eq (fun P Q hPQ => ?_) ht
    obtain ⟨hs, hr⟩ := hPQ
    simp only [hr, ← hs, List.map_map]
    congr 1
    exact List.map_congr_left fun x _ => (hi x).symm

private def tableRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : ExplicitTable S.D) : TableRecord :=
  ⟨(P.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey P)).2.map fun r => r.map fun a => (number a).val⟩

private theorem restored_scope (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : ExplicitTable S.D) (x : S.Variable) :
    recordOrder number S x ∈ (tableOf number (recordOf number S) (tableRecord number S P)).scope
      ↔ x ∈ P.scope := by
  change (recordOrder number S x) ∈ Finset.univ.filter
    (fun i => i.val ∈ (P.scope.sort (· ≤ ·)).map S.vars.idxOf) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, recordOrder_val, List.mem_map,
    Finset.mem_sort]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hy' : y ∈ S.vars := (Finset.mem_sort _).mpr (Finset.mem_univ _)
    rwa [(List.idxOf_inj hy').mp hxy] at hy
  · exact fun hx => ⟨x, hx, rfl⟩

private def scopeOrder {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    {p : Finset X} {q : Finset Y} (e : X ≃o Y) (h : ∀ x, e x ∈ q ↔ x ∈ p) :
    p ≃o q where
  toFun x := ⟨e x.val, (h x.val).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (h _).mp (by simpa using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.le_iff_le

set_option backward.isDefEq.respectTransparency false in
private theorem restored_rows (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (P : ExplicitTable S.D) :
    let Q := tableOf number (recordOf number S) (tableRecord number S P)
    Q.rows.image rowKey = P.rows.image rowKey := by
  dsimp only
  let Q := tableOf number (recordOf number S) (tableRecord number S P)
  let e := scopeOrder (recordOrder number S) (restored_scope number S P)
  let token := fun a : A => (number a).val
  have injectiveToken : Function.Injective token := fun _ _ h => number.injective (Fin.ext h)
  change Q.rows.image rowKey = P.rows.image rowKey
  have memQ (r : ScopeTuple (Domains (domainOf number (recordOf number S))) Q.scope) :
      r ∈ Q.rows ↔ (rowKey r).map token ∈
        ((P.rows.image rowKey).sort (· ≤ ·)).map (List.map token) := by
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ r))
  ext key
  constructor
  · intro hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨key, hkey, heq⟩ := List.mem_map.mp ((memQ q).mp hq)
    rw [← List.map_injective_iff.mpr injectiveToken heq]
    exact (Finset.mem_sort _).mp hkey
  · intro hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    let q : ScopeTuple (Domains (domainOf number (recordOf number S))) Q.scope := fun i =>
      ⟨(p (e.symm i)).val, by
        have hi : recordOrder number S (e.symm i).val = i.val :=
          congrArg Subtype.val (e.apply_symm_apply i)
        rw [← hi, domainOf_recordOf]
        exact (p (e.symm i)).property⟩
    have hkey : rowKey q = rowKey p := by
      change ((Finset.univ : Finset Q.scope).sort (· ≤ ·)).map
        ((fun j => (p j).val) ∘ e.symm) = _
      rw [← List.map_map, sort_univ_map e.symm]
      rfl
    refine Finset.mem_image.mpr ⟨q, (memQ q).mpr ?_, hkey⟩
    rw [hkey]
    exact List.mem_map.mpr ⟨rowKey p, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hp), rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restore_recordOf (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (S : Frame.{u,0} w) (hS : arityBounded k S) :
    ∃ T, restore number w k (recordOf number S) = some T ∧
      Nonempty (T.Variable ≃ Fin S.vars.length) ∧ SameFrame S T := by
  let R := recordOf number S
  let e := recordOrder number S
  have hc (i : Fin R.domains.length) : Frame.operationClosed (w := w) (domainOf number R i) := by
    have hd : domainOf number R i = S.domains (e.symm i) := by
      rw [← domainOf_recordOf number S (e.symm i)]
      congr 1
      exact (e.apply_symm_apply i).symm
    intro a
    let arg : Fin m → A := fun j => (a j).val
    have hmem (b : A) : b ∈ domainOf number R i ↔ b ∈ S.domains (e.symm i) := by rw [hd]
    have ha (j : Fin m) : arg j ∈ S.domains (e.symm i) := (hmem _).mp (a j).property
    exact (hmem _).mpr (S.closed (e.symm i) () arg ha)
  let T : Frame.{u,0} w :=
    ⟨Fin R.domains.length, inferInstance, inferInstance, domainOf number R,
      fun i => (hc i).subuniverse, R.tables.map (tableOf number R)⟩
  have hsame : SameFrame S T := by
    refine ⟨e, domainOf_recordOf number S, ?_⟩
    change List.Forall₂ _ S.tables ((S.tables.map (tableRecord number S)).map (tableOf number R))
    rw [List.map_map]
    apply List.forall₂_map_right_iff.mpr
    suffices h : ∀ P : ExplicitTable S.D, (P.scope.sort (· ≤ ·)).map e =
          ((tableOf number R (tableRecord number S P)).scope.sort (· ≤ ·)) ∧
        (ofLex (tableKey P)).2 = (ofLex (tableKey (tableOf number R (tableRecord number S P)))).2 by
      induction S.tables with
      | nil => exact .nil
      | cons P ps ih => exact .cons (h P) ih
    intro P
    constructor
    · change (P.scope.sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
      rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm)]
      congr 1
      ext i
      rw [Finset.mem_map_equiv]
      have hh := (restored_scope number S P (e.symm i)).symm
      have hi : recordOrder number S (e.symm i) = i := e.apply_symm_apply i
      rw [hi] at hh
      exact hh
    · change (P.rows.image rowKey).sort (· ≤ ·) =
        ((tableOf number (recordOf number S) (tableRecord number S P)).rows.image rowKey).sort (· ≤ ·)
      exact congrArg (fun r : Finset (List A) => r.sort (· ≤ ·))
        (restored_rows number S P).symm
  refine ⟨T, ?_, ⟨finCongr (record_domains_length number S)⟩, hsame⟩
  have hcanon : recordOf number T = R := (sameFrame_record number hsame).symm
  unfold restore
  rw [ite_eq_left ((arityBounded_iff number S k).mp hS), dite_eq_left hc]
  change (if recordOf number T = R then some T else none) = some T
  rw [ite_eq_left hcanon]

theorem frameRoundTrip : FrameRoundTrip (w := w) := by
  intro number k S hS
  obtain ⟨T, hT, e, hh⟩ := restore_recordOf number k S hS
  refine ⟨T, ?_, e, hh⟩
  change (FrameEncodingSpec.readRecord (writeRecord (recordOf number S))).bind
    (restore number w k) = some T
  rw [recordRoundTrip.1]
  exact hT

section Transport

set_option backward.isDefEq.respectTransparency false

open ExplicitCSPTablesSpec (project cylinder supportTest essentialScope isFull unarySize unarySizeSum)

variable {S T : Frame.{u,0} w} (e : S.Variable ≃o T.Variable)
  (hD : ∀ x, T.domains (e x) = S.domains x)

private def valueEquiv (x : S.Variable) : S.D x ≃ T.D (e x) :=
  Equiv.subtypeEquivRight fun a => by
    change a ∈ S.domains x ↔ a ∈ T.domains (e x)
    rw [hD]

private def rowEquiv {p : Finset S.Variable} {q : Finset T.Variable}
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) :
    ScopeTuple S.D p ≃ ScopeTuple T.D q :=
  (scopeOrder e hs).toEquiv.piCongr (fun i => valueEquiv e hD i.val)

private theorem rowEquiv_val {p : Finset S.Variable} {q : Finset T.Variable}
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) (r : ScopeTuple S.D p) (i : p) :
    (rowEquiv e hD hs r (scopeOrder e hs i)).val = (r i).val := by
  let ep := (scopeOrder e hs).toEquiv
  let eqs : ∀ j : p, S.D j.val ≃ T.D (ep j).val :=
    fun j => valueEquiv e hD j.val
  change ((Equiv.piCongr (W := fun j : p => S.D j.val)
    (Z := fun j : q => T.D j.val) ep eqs) r (ep i)).val = (r i).val
  rw [Equiv.piCongr_apply_apply]
  rfl

private theorem rowEquiv_key {p : Finset S.Variable} {q : Finset T.Variable}
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) (r : ScopeTuple S.D p) :
    rowKey (rowEquiv e hD hs r) = rowKey r := by
  unfold rowKey
  rw [← sort_univ_map (scopeOrder e hs), List.map_map]
  exact List.map_congr_left fun i _ => rowEquiv_val e hD hs r i

private structure TableMatch (P : ExplicitTable S.D) (Q : ExplicitTable T.D) : Prop where
  scope : ∀ x, e x ∈ Q.scope ↔ x ∈ P.scope
  mem_rows : ∀ r, rowEquiv e hD scope r ∈ Q.rows ↔ r ∈ P.rows

private theorem tableMatch_of_key {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (hs : (P.scope.sort (· ≤ ·)).map e = Q.scope.sort (· ≤ ·))
    (hr : (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2) :
    TableMatch e hD P Q := by
  have hscope (x) : e x ∈ Q.scope ↔ x ∈ P.scope := by
    rw [← Finset.mem_sort (· ≤ ·), ← hs]
    simp [List.mem_map, e.injective.eq_iff]
  refine ⟨hscope, ?_⟩
  intro r
  have himage (R : Frame.{u,0} w) (P' : ExplicitTable R.D) (s : ScopeTuple R.D P'.scope) :
      rowKey s ∈ (ofLex (tableKey P')).2 ↔ s ∈ P'.rows := by
    change rowKey s ∈ (P'.rows.image rowKey).sort (· ≤ ·) ↔ s ∈ P'.rows
    simp [Finset.mem_image, (rowKey_injective P'.scope).eq_iff]
  rw [← himage T Q, ← himage S P, rowEquiv_key, hr]

private theorem TableMatch.scope_sort {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) : (P.scope.sort (· ≤ ·)).map e = Q.scope.sort (· ≤ ·) := by
  change (P.scope.sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
  rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm)]
  congr 1
  ext i
  exact Finset.mem_map_equiv.trans (by simpa using (h.scope (e.symm i)).symm)

private theorem TableMatch.rowKeys {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) : (ofLex (tableKey P)).2 = (ofLex (tableKey Q)).2 := by
  change (P.rows.image rowKey).sort (· ≤ ·) = (Q.rows.image rowKey).sort (· ≤ ·)
  congr 1
  ext r
  let er := rowEquiv e hD h.scope
  constructor
  · rintro (hr : r ∈ P.rows.image rowKey)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨er p, (h.mem_rows p).mpr hp, rowEquiv_key e hD _ p⟩
  · rintro (hr : r ∈ Q.rows.image rowKey)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨p, rfl⟩ := er.surjective q
    exact Finset.mem_image.mpr ⟨p, (h.mem_rows p).mp hq, (rowEquiv_key e hD _ p).symm⟩

private theorem TableMatch.rows_map {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) :
    P.rows.map (rowEquiv e hD h.scope).toEmbedding = Q.rows := by
  ext r
  obtain ⟨p, rfl⟩ := (rowEquiv e hD h.scope).surjective r
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  exact (h.mem_rows p).symm

private theorem TableMatch.nonempty {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) : P.rows.Nonempty ↔ Q.rows.Nonempty := by
  rw [← h.rows_map, Finset.map_nonempty]

private theorem TableMatch.isFull {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) : isFull P ↔ isFull Q := by
  unfold ExplicitCSPTablesSpec.isFull
  have he := Finset.map_univ_equiv (rowEquiv e hD h.scope)
  rw [← h.rows_map, ← he]
  exact (Finset.map_injective _).eq_iff.symm

private theorem restrict_rowEquiv {p p' : Finset S.Variable} {q q' : Finset T.Variable}
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) (hs' : ∀ x, e x ∈ q' ↔ x ∈ p')
    (hp : p' ⊆ p) (hq : q' ⊆ q) (r : ScopeTuple S.D p) :
    Table.restrictTupleSpec hq (rowEquiv e hD hs r) =
      rowEquiv e hD hs' (Table.restrictTupleSpec hp r) := by
  funext j
  obtain ⟨i, rfl⟩ := (scopeOrder e hs').surjective j
  apply Subtype.ext
  change (rowEquiv e hD hs r (scopeOrder e hs ⟨i.val, hp i.property⟩)).val =
    (rowEquiv e hD hs' (Table.restrictTupleSpec hp r) (scopeOrder e hs' i)).val
  rw [rowEquiv_val, rowEquiv_val]
  rfl

private theorem TableMatch.project {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    {p : Finset S.Variable} {q : Finset T.Variable} (hp : p ⊆ P.scope) (hq : q ⊆ Q.scope)
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) (h : TableMatch e hD P Q) :
    TableMatch e hD (project P p hp) (project Q q hq) := by
  refine ⟨hs, ?_⟩
  intro r
  change rowEquiv e hD hs r ∈ Q.rows.image (Table.restrictTupleSpec hq) ↔
    r ∈ P.rows.image (Table.restrictTupleSpec hp)
  constructor
  · intro hr
    obtain ⟨s, hmem, hEq⟩ := Finset.mem_image.mp hr
    obtain ⟨t, rfl⟩ := (rowEquiv e hD h.scope).surjective s
    apply Finset.mem_image.mpr
    refine ⟨t, (h.mem_rows t).mp hmem, (rowEquiv e hD hs).injective ?_⟩
    exact (restrict_rowEquiv e hD h.scope hs hp hq t).symm.trans hEq
  · intro hr
    obtain ⟨s, hmem, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr ⟨rowEquiv e hD h.scope s, (h.mem_rows s).mpr hmem,
      restrict_rowEquiv e hD h.scope hs hp hq s⟩

private theorem TableMatch.support {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    {p : Finset S.Variable} {q : Finset T.Variable} (hp : p ⊆ P.scope) (hq : q ⊆ Q.scope)
    (hs : ∀ x, e x ∈ q ↔ x ∈ p) (h : TableMatch e hD P Q) :
    supportTest P p hp ↔ supportTest Q q hq := by
  let er := rowEquiv e hD h.scope
  let R : Finset (ScopeTuple S.D P.scope) := (cylinder (ExplicitCSPTablesSpec.project P p hp) P.scope hp).rows
  let U : Finset (ScopeTuple T.D Q.scope) := (cylinder (ExplicitCSPTablesSpec.project Q q hq) Q.scope hq).rows
  have hRU : R.map er.toEmbedding = U := by
    ext r
    obtain ⟨a, rfl⟩ := er.surjective r
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    change ((_ : ScopeTuple S.D P.scope) ∈ Finset.univ.filter _) ↔
      ((_ : ScopeTuple T.D Q.scope) ∈ Finset.univ.filter _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change Table.restrictTupleSpec hp a ∈ (ExplicitCSPTablesSpec.project P p hp).rows ↔
      Table.restrictTupleSpec hq (rowEquiv e hD h.scope a) ∈ (ExplicitCSPTablesSpec.project Q q hq).rows
    rw [restrict_rowEquiv]
    exact ((TableMatch.project e hD hp hq hs h).mem_rows _).symm
  change R = P.rows ↔ U = Q.rows
  rw [← hRU, ← h.rows_map]
  exact (Finset.map_injective _).eq_iff.symm

private theorem TableMatch.normalize {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) :
    TableMatch e hD (ExplicitCSPTablesSpec.normalize P) (ExplicitCSPTablesSpec.normalize Q) := by
  apply h.project
  intro x
  simp only [essentialScope, Finset.mem_filter, h.scope]
  apply and_congr_right
  intro _
  apply not_congr
  symm
  apply h.support
  intro y
  simp [Finset.mem_erase, h.scope, e.injective.eq_iff]

private theorem TableMatch.unarySize {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) (i : P.scope) :
    unarySize P i = unarySize Q (scopeOrder e h.scope i) := by
  let j := scopeOrder e h.scope i
  let f := rowEquiv e hD h.scope
  have hI : P.rows.image (fun r => (r i).val) = Q.rows.image (fun r => (r j).val) := by
    ext a
    constructor
    · intro ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨f r, (h.mem_rows r).mpr hr, rowEquiv_val e hD h.scope r i⟩
    · intro ha
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r, rfl⟩ := f.surjective s
      exact Finset.mem_image.mpr ⟨r, (h.mem_rows r).mp hs, (rowEquiv_val e hD h.scope r i).symm⟩
  have hc (R : Frame.{u,0} w) (U : ExplicitTable R.D) (x : U.scope) :
      ExplicitCSPTablesSpec.unarySize U x = (U.rows.image (fun r => (r x).val)).card := by
    let f : ScopeTuple R.D U.scope → R.D x.val := fun r => r x
    let g : R.D x.val → A := Subtype.val
    change (U.rows.image f).card = (U.rows.image (g ∘ f)).card
    rw [← Finset.image_image]
    exact (Finset.card_image_of_injective _ Subtype.val_injective).symm
  exact (hc S P i).trans ((congrArg Finset.card hI).trans (hc T Q j).symm)

private theorem TableMatch.rank {P : ExplicitTable S.D} {Q : ExplicitTable T.D}
    (h : TableMatch e hD P Q) (k : Nat) :
    ExplicitCSPTablesSpec.rank (Fintype.card A) k P =
      ExplicitCSPTablesSpec.rank (Fintype.card A) k Q := by
  have hs := Fintype.card_congr (scopeOrder e h.scope).toEquiv
  simp only [Fintype.card_coe] at hs
  have hr := congrArg Finset.card h.rows_map
  rw [Finset.card_map] at hr
  have hsum : unarySizeSum P = unarySizeSum Q :=
    Fintype.sum_equiv (scopeOrder e h.scope).toEquiv _ _ h.unarySize
  simp only [ExplicitCSPTablesSpec.rank, hs, hr, hsum]

private theorem TableMatch.eq_iff {P P' : ExplicitTable S.D} {Q Q' : ExplicitTable T.D}
    (h : TableMatch e hD P Q) (h' : TableMatch e hD P' Q') :
    P = P' ↔ Q = Q' := by
  constructor
  · rintro rfl
    apply tableKey_injective
    exact congrArg toLex (Prod.ext (h.scope_sort.symm.trans h'.scope_sort)
      (h.rowKeys.symm.trans h'.rowKeys))
  · rintro rfl
    apply tableKey_injective
    exact congrArg toLex (Prod.ext ((List.map_injective_iff.mpr e.injective)
      (h.scope_sort.trans h'.scope_sort.symm)) (h.rowKeys.trans h'.rowKeys.symm))

private theorem forall₂_mem_left {X Y : Type*} {P : X → Y → Prop} {xs : List X} {ys : List Y}
    (h : List.Forall₂ P xs ys) {x : X} (hx : x ∈ xs) :
    ∃ y ∈ ys, P x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨_, hy, h⟩ := ih hx'
      exact ⟨_, List.mem_cons_of_mem _ hy, h⟩

private theorem forall₂_mem_right {X Y : Type*} {P : X → Y → Prop} {xs : List X} {ys : List Y}
    (h : List.Forall₂ P xs ys) {y : Y} (hy : y ∈ ys) :
    ∃ x ∈ xs, P x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨_, hx, h⟩ := ih hy'
      exact ⟨_, List.mem_cons_of_mem _ hx, h⟩

private theorem forall₂_dedup {xs : List (ExplicitTable S.D)} {ys : List (ExplicitTable T.D)}
    (h : List.Forall₂ (TableMatch e hD) xs ys) :
    List.Forall₂ (TableMatch e hD) xs.dedup ys.dedup := by
  induction h with
  | nil => exact .nil
  | @cons P Q ps qs hPQ hs ih =>
    have hmem : P ∈ ps ↔ Q ∈ qs := by
      constructor
      · intro hp
        obtain ⟨Q', hq', hPQ'⟩ := forall₂_mem_left hs hp
        exact ((TableMatch.eq_iff e hD hPQ hPQ').mp rfl).symm ▸ hq'
      · intro hq
        obtain ⟨P', hp', hP'Q⟩ := forall₂_mem_right hs hq
        exact ((TableMatch.eq_iff e hD hPQ hP'Q).mpr rfl).symm ▸ hp'
    by_cases hm : P ∈ ps
    · rw [List.dedup_cons_of_mem hm, List.dedup_cons_of_mem (hmem.mp hm)]
      exact ih
    · rw [List.dedup_cons_of_notMem hm, List.dedup_cons_of_notMem (mt hmem.mpr hm)]
      exact .cons hPQ ih

private theorem forall₂_normalize {xs : List (ExplicitTable S.D)} {ys : List (ExplicitTable T.D)}
    (h : List.Forall₂ (TableMatch e hD) xs ys) :
    List.Forall₂ (TableMatch e hD)
      ((xs.map ExplicitCSPTablesSpec.normalize).filter (fun P => decide (¬ isFull P)))
      ((ys.map ExplicitCSPTablesSpec.normalize).filter (fun Q => decide (¬ isFull Q))) := by
  induction h with
  | nil => exact .nil
  | @cons P Q ps qs hPQ hs ih =>
    have h' := hPQ.normalize
    by_cases hf : isFull (ExplicitCSPTablesSpec.normalize P)
    · simpa [hf, h'.isFull.mp hf] using ih
    · simpa [hf, mt h'.isFull.mpr hf] using List.Forall₂.cons h' ih

private theorem sameFrame_normalize (h : SameFrame S T) :
    (S.normalize = none ∧ T.normalize = none) ∨
    ∃ S' T', S.normalize = some S' ∧ T.normalize = some T' ∧ SameFrame S' T' := by
  obtain ⟨e, hD, hT⟩ := h
  have hmatch := hT.imp (fun _ _ hkey => tableMatch_of_key e hD hkey.1 hkey.2)
  have hd : (∀ x, Fintype.card (S.D x) ≠ 0) ↔ (∀ x, Fintype.card (T.D x) ≠ 0) := by
    simp only [Fintype.card_coe]
    constructor
    · intro hs x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [hD]
      exact hs y
    · intro ht x
      simpa only [hD] using ht (e x)
  have ht : (∀ P ∈ S.tables, P.rows.Nonempty) ↔ (∀ Q ∈ T.tables, Q.rows.Nonempty) := by
    constructor
    · intro h Q hQ
      obtain ⟨P, hP, hPQ⟩ := forall₂_mem_right hmatch hQ
      exact hPQ.nonempty.mp (h P hP)
    · intro h P hP
      obtain ⟨Q, hQ, hPQ⟩ := forall₂_mem_left hmatch hP
      exact hPQ.nonempty.mpr (h Q hQ)
  have hn := and_congr hd ht
  unfold Frame.normalize ExplicitCSPTablesSpec.normalizeInput
  by_cases hs : (∀ x, Fintype.card (S.D x) ≠ 0) ∧ (∀ P ∈ S.tables, P.rows.Nonempty)
  · rw [ite_eq_left hs, ite_eq_left (hn.mp hs)]
    right
    refine ⟨_, _, rfl, rfl, e, hD, ?_⟩
    have h' := forall₂_dedup e hD (forall₂_normalize e hD hmatch)
    exact h'.imp fun _ _ hPQ => ⟨hPQ.scope_sort, hPQ.rowKeys⟩
  · rw [ite_eq_right hs, ite_eq_right (mt hn.mpr hs)]
    exact Or.inl ⟨rfl, rfl⟩

private theorem sameFrame_control (k : Nat) (h : SameFrame S T) :
    S.baseCase = T.baseCase ∧ S.rank k = T.rank k ∧ S.totalSize = T.totalSize := by
  obtain ⟨e, hD, hT⟩ := h
  have hmatch := hT.imp (fun _ _ hkey => tableMatch_of_key e hD hkey.1 hkey.2)
  have hD' (x : S.Variable) : (S.domains x).card = (T.domains (e x)).card :=
    congrArg Finset.card (hD x).symm
  have hsup : S.maximumSize = T.maximumSize := by
    apply le_antisymm
    · apply Finset.sup_le
      intro x _
      rw [hD']
      exact Finset.le_sup (f := fun v => (T.domains v).card) (Finset.mem_univ (e x))
    · apply Finset.sup_le
      intro x _
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [← hD']
      exact Finset.le_sup (f := fun v => (S.domains v).card) (Finset.mem_univ y)
  have hfold (xs : List (ExplicitTable S.D)) (ys : List (ExplicitTable T.D))
      (hxy : List.Forall₂ (TableMatch e hD) xs ys) :
      xs.foldr (fun P r => max (ExplicitCSPTablesSpec.rank (Fintype.card A) k P) r) 0 =
        ys.foldr (fun Q r => max (ExplicitCSPTablesSpec.rank (Fintype.card A) k Q) r) 0 := by
    induction hxy with
    | nil => rfl
    | cons hp _ ih => simp only [List.foldr_cons, TableMatch.rank e hD hp k, ih]
  have hempty (xs : List (ExplicitTable S.D)) (ys : List (ExplicitTable T.D))
      (hxy : List.Forall₂ (TableMatch e hD) xs ys) : xs.isEmpty = ys.isEmpty := by
    cases hxy <;> rfl
  have hall (xs : List (ExplicitTable S.D)) (ys : List (ExplicitTable T.D))
      (hxy : List.Forall₂ (TableMatch e hD) xs ys) :
      xs.all (fun P => decide P.rows.Nonempty) = ys.all (fun Q => decide Q.rows.Nonempty) := by
    induction hxy with
    | nil => rfl
    | @cons P Q ps qs hp _ ih =>
      have hb : decide P.rows.Nonempty = decide Q.rows.Nonempty := by
        by_cases hn : P.rows.Nonempty
        · simp [hn, hp.nonempty.mp hn]
        · simp [hn, mt hp.nonempty.mpr hn]
      simp only [List.all_cons, ih, hb]
  exact ⟨by simp only [Frame.baseCase, hempty _ _ hmatch, hsup, hall _ _ hmatch],
    Prod.ext hsup (hfold _ _ hmatch), Fintype.sum_equiv e.toEquiv _ _ hD'⟩

end Transport

theorem normalizeCorrespondence : NormalizeCorrespondence (w := w) := by
  intro number k S hs
  obtain ⟨S', hS', _, hh⟩ := frameRoundTrip number k S hs
  unfold FrameEncodingSpec.normalizeFrame
  rw [hS', Option.bind_some]
  rcases sameFrame_normalize hh with ⟨hS, hS'⟩ | ⟨T, T', ht, ht', he⟩
  · rw [hS, hS']
  · rw [ht, ht']
    exact congrArg (fun R => frameReply (some (writeRecord R))) (sameFrame_record number he).symm

theorem controlCorrespondence : ControlCorrespondence (w := w) := by
  intro number k S R hs hr
  obtain ⟨S', hS', _, eS⟩ := frameRoundTrip number k S hs
  obtain ⟨R', hR', _, eR⟩ := frameRoundTrip number k R hr
  have hS := sameFrame_control k eS
  have hR := sameFrame_control k eR
  have hpair :
      TimeModelSpec.unpairWords (TimeModelSpec.pairWords
        (FrameEncodingSpec.frameWord number R) (FrameEncodingSpec.frameWord number S)) =
          some (FrameEncodingSpec.frameWord number R, FrameEncodingSpec.frameWord number S) :=
    TopicsUA.CSP.unpairWords_pair _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FrameEncodingSpec.baseCaseFrame
    rw [hS', hS.1]
  · unfold FrameEncodingSpec.rankFrame
    simp only [hpair, hS', hR']
    rw [hS.2.1, hR.2.1]
  · unfold FrameEncodingSpec.queryFrame
    simp only [hpair, hS', hR']
    rcases sameFrame_normalize eR with ⟨hn, hn'⟩ | ⟨T, T', ht, ht', he⟩
    · simp [hn, hn']
    · have hc := sameFrame_control k he
      have hw : FrameEncodingSpec.frameWord number T = FrameEncodingSpec.frameWord number T' :=
        congrArg writeRecord (sameFrame_record number he)
      simp only [Option.bind_some, ht, ht', Option.map_some, Option.getD_some]
      rw [hc.1, hc.2.1, hS.2.1, hw]
  · unfold FrameEncodingSpec.restartFrame
    simp only [hpair, hS', hR']
    rcases sameFrame_normalize eR with ⟨hn, hn'⟩ | ⟨T, T', ht, ht', he⟩
    · simp [hn, hn', frameReply]
    · have hc := sameFrame_control k he
      have hw : FrameEncodingSpec.frameWord number T = FrameEncodingSpec.frameWord number T' :=
        congrArg writeRecord (sameFrame_record number he)
      simp only [Option.bind_some, ht, ht']
      rw [hc.2.1, hc.2.2, hS.2.1, hS.2.2, hw]
      split <;> rfl

end Restoration


namespace RecordSyntax

open FrameWordScansSpec
open TimeModelSpec (Word readUnary)

set_option backward.isDefEq.respectTransparency false in
inductive Counter where
  | domain | domains | scope | row | rows | tables
  deriving DecidableEq, Fintype

inductive Port where
  | stream
  | counter (field : Counter)
  | original | leftCopy | rightCopy | reversed | output
  deriving DecidableEq, Fintype

inductive Label where
  | count (field : Counter)
  | increment (field : Counter)
  | loop (field : Counter)
  | token (field : Counter)
  | eof | malformed
  | copy | restore | beginScan
  | reply (bit : Bool)
  | clean (port : Port)
  | separator | reverse | tag | halt
  deriving DecidableEq, Fintype

def item : Counter → Label
  | .domain => .token .domain
  | .domains => .count .domain
  | .scope => .token .scope
  | .row => .token .row
  | .rows => .count .row
  | .tables => .count .scope

def after : Counter → Label
  | .domain => .loop .domains
  | .domains => .count .tables
  | .scope => .count .rows
  | .row => .loop .rows
  | .rows => .loop .tables
  | .tables => .eof

/-- Finite-state scanner for the counted lists. The two terminal labels can
be linked to arbitrary continuations in a calling machine. -/
def code (finish : Label → Instruction Port Label) : Label → Instruction Port Label
  | .count f => .pop .stream (unaryNext (.increment f) (.loop f) .malformed)
  | .increment f => .push (.counter f) true (.count f)
  | .loop f => .pop (.counter f) (fun b => if b.isSome then item f else after f)
  | .token f => .pop .stream (unaryNext (.token f) (.loop f) .malformed)
  | l => finish l

def readFramePrefix : Word → Option (FrameRecord × Word) :=
  readThen FrameRecord.mk (readCounted (readCounted readUnary)) (readCounted readTable)

theorem readRecord_eq (input : Word) :
    readRecord input =
      (readFramePrefix input).bind fun
        | (frame, []) => some frame
        | _ => none := by
  change FrameEncodingSpec.readRecord input = _
  unfold FrameEncodingSpec.readRecord readFramePrefix readThen
  cases h : readCounted (readCounted readUnary) input with
  | none => rfl
  | some pair =>
    obtain ⟨domains, tail⟩ := pair
    cases h' : readCounted readTable tail with
    | none => change _ = _; simp [Bind.bind, h']
    | some data =>
      obtain ⟨tables, rest⟩ := data
      simp only [Bind.bind, Option.bind_some, h']
      cases rest <;> rfl

variable (finish : Label → Instruction Port Label)

private theorem scans_list (f : Counter) (hf : item f = .token f) :
    Scans (code finish) .stream {.counter f} (.count f) (after f) .malformed
      (readCounted readUnary) 4 := by
  have hs := scans_unary (code finish) Port.stream (Label.token f)
    (Label.loop f) Label.malformed rfl
  have hr := scans_counted (code finish) Port.stream (.counter f) (by intro h; cases h)
    ∅ (by simp) (.count f) (.increment f) (.loop f) (.token f) (after f) .malformed
    readUnary 1 rfl rfl (by simp [code, hf]) hs
  exact hr

private theorem scans_domains :
    Scans (code finish) .stream {.counter .domains, .counter .domain}
      (.count .domains) (.count .tables) .malformed (readCounted (readCounted readUnary)) 7 :=
  scans_counted (code finish) .stream (.counter .domains) (by decide)
    {.counter .domain} (by decide) (.count .domains) (.increment .domains) (.loop .domains)
    (.count .domain) (.count .tables) .malformed (readCounted readUnary) 4 rfl rfl rfl
    (scans_list finish .domain rfl)

private theorem scans_rows :
    Scans (code finish) .stream {.counter .rows, .counter .row}
      (.count .rows) (.loop .tables) .malformed (readCounted (readCounted readUnary)) 7 :=
  scans_counted (code finish) .stream (.counter .rows) (by decide)
    {.counter .row} (by decide) (.count .rows) (.increment .rows) (.loop .rows)
    (.count .row) (.loop .tables) .malformed (readCounted readUnary) 4 rfl rfl rfl
    (scans_list finish .row rfl)

private theorem scans_table :
    Scans (code finish) .stream ({.counter .scope} ∪ {.counter .rows, .counter .row})
      (.count .scope) (.loop .tables) .malformed readTable 11 :=
  scans_then (code finish) .stream _ _ (.count .scope) (.count .rows) (.loop .tables)
    .malformed TableRecord.mk _ _ 4 7 (scans_list finish .scope rfl)
    (scans_rows finish)

private theorem scans_tables :
    Scans (code finish) .stream (insert (.counter .tables)
        ({.counter .scope} ∪ {.counter .rows, .counter .row}))
      (.count .tables) .eof .malformed (readCounted readTable) 14 :=
  scans_counted (code finish) .stream (.counter .tables) (by decide)
    _ (by decide) (.count .tables) (.increment .tables) (.loop .tables)
    (.count .scope) .eof .malformed readTable 11 rfl rfl rfl (scans_table finish)

/-- A full prefix of the frame grammar needs at most twenty-one transitions
per input bit, with the same rate on malformed prefixes. The final suffix
distinguishes exact records from words with trailing data. -/
theorem readFramePrefix_runs :
    Scans (code finish) .stream
      ({.counter .domains, .counter .domain} ∪ insert (.counter .tables)
        ({.counter .scope} ∪ {.counter .rows, .counter .row}))
      (.count .domains) .eof .malformed readFramePrefix 21 :=
  scans_then (code finish) .stream _ _ (.count .domains) (.count .tables) .eof
    .malformed FrameRecord.mk _ _ 7 14 (scans_domains finish) (scans_tables finish)

open Turing
open Function (update)

def cleanup : List (Label × Port) :=
  [( .clean .stream, .stream),
    (.clean (.counter .domain), .counter .domain),
    (.clean (.counter .domains), .counter .domains),
    (.clean (.counter .scope), .counter .scope),
    (.clean (.counter .row), .counter .row),
    (.clean (.counter .rows), .counter .rows),
    (.clean (.counter .tables), .counter .tables)]

private def afterClean : Port → Label
  | .stream => .clean (.counter .domain)
  | .counter .domain => .clean (.counter .domains)
  | .counter .domains => .clean (.counter .scope)
  | .counter .scope => .clean (.counter .row)
  | .counter .row => .clean (.counter .rows)
  | .counter .rows => .clean (.counter .tables)
  | _ => .separator

private def finishCode : Label → Instruction Port Label
  | .eof => .pop .stream (fun b => .reply b.isNone)
  | .malformed => .go (.reply false)
  | .copy => .duplicate .original .leftCopy .rightCopy (by decide) (by decide) (by decide) .restore
  | .restore => .transfer .leftCopy .original (by decide) .beginScan
  | .beginScan => .transfer .rightCopy .stream (by decide) (.count .domains)
  | .reply b => .push .output b (.clean .stream)
  | .clean p => .discard p (afterClean p)
  | .separator => .push .output false .reverse
  | .reverse => .transfer .original .reversed (by decide) .tag
  | .tag => .tagTransfer .reversed .output (by decide) .halt
  | _ => .stop

/-- The scanner subroutine preserves its input and reports whether it is a
complete syntactically well-formed record. -/
def checkSyntax (input : Word) : Word :=
  TimeModelSpec.decisionBit (readRecord input).isSome

private abbrev syntaxCode := code finishCode

private def inputStock (input : Word) : Port → Word :=
  fun p => if p = .original then input else []

private def outputStock (output : Word) : Port → Word :=
  fun p => if p = .output then output else []

private def held : Finset Port := {.original, .leftCopy, .rightCopy, .reversed, .output}

private theorem syntaxRead_runs (input : Word) :
    ∃ out : Config Port Label,
      out.l = some (.reply (readRecord input).isSome) ∧
      (∀ p ∈ held, out.stk p = inputStock input p) ∧
      Runs syntaxCode ⟨some .copy, none, inputStock input⟩ out (25 * (input.length + 1)) := by
  let stk := inputStock input
  have hcopy := copy_runs syntaxCode .original .stream .leftCopy .rightCopy
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    .copy .restore .beginScan (.count .domains) rfl rfl rfl stk rfl rfl none
  have hcopy' : Runs syntaxCode ⟨some .copy, none, stk⟩
      ⟨some (.count .domains), none, update stk .stream input⟩ (3 * (input.length + 1)) := by
    have hs : stk Port.original = input := rfl
    have ht : stk Port.stream = [] := rfl
    rw [hs, ht, List.append_nil] at hcopy
    exact hcopy.bounded le_rfl
  have hscan := readFramePrefix_runs finishCode stk none input (by
    intro p hp
    cases p <;> simp_all [stk, inputStock])
  cases h : readFramePrefix input with
  | none =>
    rw [h] at hscan
    obtain ⟨S, hlabel, hkeep, hscan⟩ := hscan
    have hb : (readRecord input).isSome = false := by rw [readRecord_eq, h]; rfl
    let out : Config Port Label := ⟨some (.reply false), S.var, S.stk⟩
    have hstep : Runs syntaxCode S out 1 := by
      apply Runs.one
      rcases S with ⟨label, reg, st⟩
      change label = some .malformed at hlabel
      subst label
      rfl
    refine ⟨out, by rw [hb], ?_, ((hcopy'.append hscan).append hstep).mono (by omega)⟩
    intro p hp
    have hk : p ≠ Port.stream ∧ p ∉
        ({.counter .domains, .counter .domain} ∪ insert (.counter .tables)
          ({.counter .scope} ∪ {.counter .rows, .counter .row}) : Finset Port) := by
      cases p <;> simp_all [held]
    exact hkeep p hk.1 hk.2
  | some value =>
    obtain ⟨R, rest⟩ := value
    rw [h] at hscan
    obtain ⟨hlen, reg, hscan⟩ := hscan
    let out : Config Port Label :=
      ⟨some (.reply rest.isEmpty), rest.head?, update stk .stream rest.tail⟩
    have hb : (readRecord input).isSome = rest.isEmpty := by
      rw [readRecord_eq, h]
      cases rest <;> rfl
    have hstep : Runs syntaxCode ⟨some .eof, reg, update stk .stream rest⟩ out 1 := by
      apply Runs.one
      cases rest <;> simp [out, compile, code, finishCode]
    refine ⟨out, by rw [hb], ?_, ((hcopy'.append hscan).append hstep).mono (by omega)⟩
    intro p hp
    have hp' : p ≠ Port.stream := by
      intro he
      subst p
      exact (show Port.stream ∉ held by decide) hp
    exact Function.update_of_ne hp' _ _

private theorem finish_runs (input : Word) (b : Bool) (start : Config Port Label)
    (hlabel : start.l = some (.reply b))
    (hkeep : ∀ p ∈ held, start.stk p = inputStock input p)
    (size : Nat) (hsize : ∀ p, (start.stk p).length ≤ size) :
    Runs syntaxCode start
      ⟨none, none, outputStock (TimeModelSpec.separatePair (input, [b]))⟩
      (1 + cleanup.length * (size + 2) + 1 + (input.length + 1) + (input.length + 1) + 1) := by
  let saved := update start.stk Port.output [b]
  have hout : start.stk Port.output = [] := hkeep .output (by decide)
  have hb : Runs syntaxCode start ⟨some (.clean .stream), start.var, saved⟩ 1 := by
    apply Runs.one
    rcases start with ⟨label, reg, st⟩
    change label = some (.reply b) at hlabel
    subst label
    change st Port.output = [] at hout
    simp [saved, code, compile, finishCode, hout]
  have hcap (p : Port) : (saved p).length ≤ size + 1 := by
    by_cases hp : p = Port.output
    · simp [hp, saved]
    · simp [saved, Function.update_of_ne hp, (hsize p).trans (Nat.le_succ _)]
  let cleared := fun p : Port => if p ∈ cleanup.map Prod.snd then [] else saved p
  have hc : clears syntaxCode .separator cleanup := by
    simp [clears, clearEntry, cleanup, code, finishCode, afterClean]
  obtain ⟨reg, hclear⟩ := clear_runs syntaxCode .separator cleanup hc saved start.var (size + 1) hcap
  have hcOrig : cleared .original = input := hkeep .original (by decide)
  have hcRev : cleared .reversed = [] := hkeep .reversed (by decide)
  have hcOut : cleared .output = [b] := by simp [cleared, cleanup, saved]
  have hcOther (p : Port) (ha : p ≠ Port.original) (ho : p ≠ Port.output) : cleared p = [] := by
    cases p <;> simp_all [cleared, cleanup, saved, held, inputStock, Function.update_of_ne]
    case counter f => cases f <;> simp
  let marked := update cleared Port.output [false, b]
  have hmark : Runs syntaxCode ⟨some .separator, reg, cleared⟩ ⟨some .reverse, reg, marked⟩ 1 := by
    apply Runs.one
    simp only [syntaxCode, code, compile, finishCode, TM2.step, TM2.stepAux, hcOut, marked]
  have hrev := transfer_runs syntaxCode .reverse .tag Port.original Port.reversed
    (by decide) rfl marked reg
  have hmOrig : marked .original = input := hcOrig
  have hmRev : marked .reversed = [] := hcRev
  rw [hmOrig, hmRev, List.append_nil] at hrev
  let rev := update (update marked Port.original []) Port.reversed input.reverse
  have hrev' : Runs syntaxCode ⟨some .reverse, reg, marked⟩ ⟨some .tag, none, rev⟩
      (input.length + 1) := hrev.bounded le_rfl
  have htag := tagTransfer_runs syntaxCode .tag .halt Port.reversed Port.output
    (by decide) rfl rev none
  have hrevBits : rev .reversed = input.reverse := by simp [rev]
  have hrevOutput : rev .output = [false, b] := by rfl
  rw [hrevBits, hrevOutput, List.reverse_reverse, List.length_reverse] at htag
  have hfinal :
      update (update rev Port.reversed []) Port.output
        (input.flatMap (fun bit => [true, bit]) ++ [false, b]) =
        outputStock (TimeModelSpec.separatePair (input, [b])) := by
    funext p
    by_cases hp : p = Port.output
    · subst p
      simp [outputStock, TimeModelSpec.separatePair]
    · by_cases hs : p = Port.original
      · simp [hs, outputStock, rev, marked]
      · by_cases hr : p = Port.reversed
        · simp [hr, outputStock]
        · simp [outputStock, rev, marked, hp, Function.update_of_ne hp, Function.update_of_ne hs,
            Function.update_of_ne hr, hcOther p hs hp]
  rw [hfinal] at htag
  have hstop : Runs syntaxCode
      ⟨some .halt, none, outputStock (TimeModelSpec.separatePair (input, [b]))⟩
      ⟨none, none, outputStock (TimeModelSpec.separatePair (input, [b]))⟩ 1 :=
    Runs.one rfl
  exact (((((hb.append hclear).append hmark).append hrev').append (htag.bounded le_rfl)).append hstop)

/-- A retaining syntax subroutine on all Boolean words. The polynomial pays
for the copy, every scan, clearing temporary stacks, and writing the bit. -/
theorem syntaxTime : FrameEncodingSpec.RetainingTime checkSyntax := by
  unfold FrameEncodingSpec.RetainingTime
  let p : Polynomial Nat := Polynomial.C 410 * (Polynomial.X + 1)
  apply words_polyTime_of_runs syntaxCode Port.original Port.output Label.copy p
  intro input
  obtain ⟨S, hl, hm, hread⟩ := syntaxRead_runs input
  have hbound (k : Port) : (S.stk k).length ≤ 51 * (input.length + 1) := by
    have hh := hread.stackLength_le k
    have hk : (inputStock input k).length ≤ input.length := by
      unfold inputStock
      split <;> simp
    change (S.stk k).length ≤ (inputStock input k).length + 2 * (25 * (input.length + 1)) at hh
    omega
  have hfinish := finish_runs input _ S hl hm _ hbound
  change Runs syntaxCode ⟨some .copy, none, inputStock input⟩
    ⟨none, none, outputStock (TimeModelSpec.separatePair (input, [(readRecord input).isSome]))⟩ _
  apply (hread.append hfinish).mono
  simp [p, cleanup]
  omega

end RecordSyntax


section RetainingTransducers

open TimeModelSpec (Word polyTime separatePair)
open FrameWordScansSpec
open FrameWordScansSpec.Scoped
open Function (update)
open Polynomial (C X)
open Turing

namespace RetainedPair

set_option backward.isDefEq.respectTransparency false

/-- The next transducer can consume either the whole payload or its
success-tagged tail. Failure in the tagged mode returns an empty reply. -/
def nextArgument (tagged : Bool) (payload : Word) : Option Word :=
  if tagged then
    match payload with
    | true :: tail => some tail
    | _ => none
  else some payload

private inductive Port
  | argument | saved | buffer | left | result
  deriving DecidableEq, Fintype

private inductive Label
  | decode | bit | pushFalse | pushTrue | restore | inspect | invoke
  | reset | clear | emit | reverse | tag | done
  deriving DecidableEq, Fintype

private def ports : Ports (fun _ : Port => Bool) :=
  ⟨.argument, .result, .saved, .buffer, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Equiv.refl _, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def instructions (tagged : Bool) : Label → Instruction Port Label
  | .decode => .pop .argument (unaryNext .bit .restore .done)
  | .bit => .pop .argument (unaryNext .pushTrue .pushFalse .done)
  | .pushFalse => .push .buffer false .decode
  | .pushTrue => .push .buffer true .decode
  | .restore => .transfer .buffer .left (by decide) .inspect
  | .inspect =>
    if tagged then .pop .argument (fun b => if b = some true then .reset else .clear)
    else .go .invoke
  | .reset => .pop .saved (fun _ => .invoke)
  | .invoke => .stop
  | .clear => .discard .argument .emit
  | .emit => .push .result false .reverse
  | .reverse => .transfer .left .buffer (by decide) .tag
  | .tag => .tagTransfer .buffer .result (by decide) .done
  | .done => .stop

private def route (tm : FinTM2) : Label → Phase tm.Λ Label
  | .invoke => .copy
  | l => .caller l

private def host (tm : FinTM2) (tagged : Bool) (l : Label) :
    Statement tm (fun _ : Port => Bool) Label Unit :=
  match l with
  | .done => .load (fun _ => (tm.initialState, (), none)) .halt
  | l => liftBoolean tm (route tm) (compile (instructions tagged) l)

private def stock (left argument result : Word) : Port → Word
  | .left => left
  | .argument => argument
  | .result => result
  | _ => []

private theorem stock_update_argument (left argument result next : Word) :
    update (stock left argument result) .argument next = stock left next result := by
  funext p
  cases p <;> rfl

private theorem stock_update_left (left argument result next : Word) :
    update (stock left argument result) .left next = stock next argument result := by
  funext p
  cases p <;> rfl

private theorem stock_update_result (left argument result next : Word) :
    update (stock left argument result) .result next = stock left argument next := by
  funext p
  cases p <;> rfl

private theorem decode_runs (tagged : Bool) (left right : Word) :
    Runs (instructions tagged) ⟨some .decode, none, stock [] (separatePair (left, right)) []⟩
      ⟨some .inspect, none, stock left right []⟩ (4 * ((separatePair (left, right)).length + 1)) := by
  have h := FrameWordScans.separatePairDecodeTime (instructions tagged)
    Port.argument Port.left Port.buffer (by decide) (by decide) (by decide)
    Label.decode Label.bit Label.pushFalse Label.pushTrue Label.restore Label.inspect Label.done
    rfl rfl rfl rfl rfl (stock [] [] []) none (separatePair (left, right)) rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr rfl] at h
  simpa only [stock_update_argument, stock_update_left, stock, List.append_nil] using h

private theorem inspect_not_tagged (left right : Word) :
    Runs (instructions false) ⟨some .inspect, none, stock left right []⟩
      ⟨some .invoke, none, stock left right []⟩ 1 := by
  apply Runs.one
  rfl

private theorem inspect_success (left tail : Word) :
    Runs (instructions true) ⟨some .inspect, none, stock left (true :: tail) []⟩
      ⟨some .invoke, none, stock left tail []⟩ 2 := by
  have first : Runs (instructions true) ⟨some .inspect, none, stock left (true :: tail) []⟩
      ⟨some .reset, some true, stock left tail []⟩ 1 := by
    apply Runs.one
    simp [compile, instructions, TM2.step, TM2.stepAux, stock_update_argument, stock]
  have last : Runs (instructions true) ⟨some .reset, some true, stock left tail []⟩
      ⟨some .invoke, none, stock left tail []⟩ 1 := by
    apply Runs.one
    have h : update (stock left tail []) Port.saved ([] : Word) = stock left tail [] :=
      Function.update_eq_self _ _
    simp [compile, instructions, TM2.step, TM2.stepAux, stock, h]
  exact first.append last

private theorem inspect_failure (left right : Word) (h : nextArgument true right = none) :
    Runs (instructions true) ⟨some .inspect, none, stock left right []⟩
      ⟨some .clear, right.head?, stock left right.tail []⟩ 1 := by
  apply Runs.one
  cases right with
  | nil =>
    simp [compile, instructions, TM2.step, TM2.stepAux, stock_update_argument, stock]
  | cons b tail =>
    cases b
    · simp [compile, instructions, TM2.step, TM2.stepAux, stock_update_argument, stock]
    · simp [nextArgument] at h

private theorem finish_runs (tagged : Bool) (left right result : Word) (reg : Option Bool) :
    Runs (instructions tagged) ⟨some .clear, reg, stock left right result⟩
      ⟨some .done, none, stock [] [] (separatePair (left, result))⟩
      ((right.length + 1) + (2 * left.length + 3)) := by
  have hclear := discard_runs (instructions tagged) Label.clear Label.emit Port.argument rfl
    (stock left right result) reg
  have hout := FrameWordScans.finishRetainingTime (instructions tagged)
    Port.left Port.buffer Port.result (by decide) (by decide) (by decide)
    Label.emit Label.reverse Label.tag Label.done rfl rfl rfl (stock left [] result) none rfl
  exact (by simpa only [stock_update_argument, stock] using hclear :
    ExactRuns (instructions tagged) ⟨some .clear, reg, stock left right result⟩
      ⟨some .emit, none, stock left [] result⟩ (right.length + 1)).append
    (by simpa only [stock_update_left, stock_update_result, stock] using hout) |>.bounded le_rfl

private theorem lift_runs {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (m : TM2ComputableInPolyTime ea eb f) (tagged : Bool)
    {start finish : Config Port Label} {time : Nat}
    (hs : finish.l.isSome = true) (hrun : Runs (instructions tagged) start finish time) :
    ProgramRuns (Scoped.code m ports (host m.tm tagged) .clear)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState () start)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState () finish) time := by
  apply FrameWordScans.scopedBooleanSimulation m.tm (instructions tagged) _ (route m.tm) ?_
    (fun _ => []) m.tm.initialState () hs hrun
  intro l h
  cases l <;> first | rfl | exact (h rfl).elim

private theorem lift_init {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (m : TM2ComputableInPolyTime ea eb f) (tagged : Bool)
    (w : Word) :
    initList (Scoped.machine m ports (host m.tm tagged) .decode .clear () .argument .result) w =
      liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
        ⟨some .decode, none, stock [] w []⟩ := by
  unfold initList liftBooleanConfiguration
  congr 1
  funext p
  change m.tm.K ⊕ Port at p
  cases p with
  | inl k => simp [Scoped.machine]
  | inr k => cases k <;> simp [Scoped.machine, stock]

private theorem halt_runs {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (m : TM2ComputableInPolyTime ea eb f) (tagged : Bool)
    (w : Word) :
    ProgramRuns (Scoped.code m ports (host m.tm tagged) .clear)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
        ⟨some .done, none, stock [] [] w⟩)
      (haltList (Scoped.machine m ports (host m.tm tagged) .decode .clear () .argument .result) w)
      1 := by
  apply ProgramRuns.one
  change some (⟨none, (m.tm.initialState, (), none),
      stackContents m.tm (fun _ => []) (stock [] [] w)⟩ :
      Configuration m.tm (fun _ : Port => Bool) Label Unit) = _
  congr 1
  unfold haltList
  congr 1
  funext p
  change m.tm.K ⊕ Port at p
  cases p with
  | inl k => simp [Scoped.machine]
  | inr k => cases k <;> simp [Scoped.machine, stock]

private theorem length_bound (x y : Word) :
    x.length + y.length ≤ (separatePair (x, y)).length := by
  rw [TopicsUA.CSP.separatePair_length]
  omega

open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans in
/-- Apply a checked word transducer to the right field while retaining the
left field. Both words are read and emitted using the actual pair encoding. -/
theorem mapRightEncoded {α β ρ : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (tagged : Bool) (encode : ρ → Word) (resolve : ρ → Option α)
    (hresolve : ∀ x, nextArgument tagged (encode x) = (resolve x).map ea)
    (hf : polyTime ea eb f) :
    polyTime (fun p : Word × ρ => separatePair (p.1, encode p.2)) separatePair
      (fun p => (p.1, ((resolve p.2).map (eb ∘ f)).getD [])) := by
  classical
  obtain ⟨m, ⟨finite⟩⟩ := hf
  let tm := Scoped.machine m ports (host m.tm tagged) .decode .clear () .argument .result
  obtain ⟨time, hcall⟩ := FrameWordScans.scopedCallTime m finite ports (host m.tm tagged) .clear
  have alph (k : tm.K) : Fintype (tm.Γ k) := by
    cases k with
    | inl k => exact finite k
    | inr k => exact Bool.fintype
  refine FrameWordScans.programMachineTime tm alph (Equiv.refl Bool) (Equiv.refl Bool)
    (C 7 * X + C 11 + time) ?_
  rintro ⟨left, value⟩
  let right := encode value
  let input := separatePair (left, right)
  let answer := ((resolve value).map (eb ∘ f)).getD []
  let machineCode := Scoped.code m ports (host m.tm tagged) .clear
  change ProgramRuns machineCode (initList tm (input.map id))
    (haltList tm ((separatePair (left, answer)).map id)) _
  simp only [List.map_id_fun, id_eq]
  erw [lift_init m tagged input]
  have hdecode := lift_runs m tagged rfl (decode_runs tagged left right)
  have hhalt := halt_runs m tagged (separatePair (left, answer))
  have hsize := length_bound left right
  suffices ∃ (rest : Word) (r : Option Bool) (cost : Nat), cost ≤ time.eval input.length + 2 ∧
      rest.length ≤ right.length ∧ ProgramRuns machineCode
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
        ⟨some .inspect, none, stock left right []⟩)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
        ⟨some .clear, r, stock left rest answer⟩) cost by
    obtain ⟨rest, r, cost, hcost, hrest, hbody⟩ := this
    have hfinish := lift_runs m tagged rfl (finish_runs tagged left rest answer r)
    refine (((hdecode.append hbody).append hfinish).append hhalt).mono ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change 4 * (input.length + 1) + cost + (rest.length + 1 + (2 * left.length + 3)) + 1
      ≤ 7 * input.length + 11 + time.eval input.length
    change left.length + right.length ≤ input.length at hsize
    omega
  have successful (a : α) (cost : Nat) (hcost : cost ≤ 2)
      (ha : resolve value = some a) (hlen : (ea a).length ≤ right.length)
      (hrun : Runs (instructions tagged) ⟨some .inspect, none, stock left right []⟩
        ⟨some .invoke, none, stock left (ea a) []⟩ cost) :
      ∃ (rest : Word) (r : Option Bool) (cost : Nat), cost ≤ time.eval input.length + 2 ∧
        rest.length ≤ right.length ∧ ProgramRuns machineCode
        (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
          ⟨some .inspect, none, stock left right []⟩)
        (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
          ⟨some .clear, r, stock left rest answer⟩) cost := by
    have harg : (ea a).length ≤ input.length := by
      change left.length + right.length ≤ input.length at hsize
      omega
    have hs := lift_runs m tagged rfl hrun
    have ha' : answer = eb (f a) := by simp [answer, ha]
    rw [ha']
    refine ⟨ea a, none, cost + time.eval (ea a).length, ?_, hlen, ?_⟩
    · have ht := FrameWordScans.polynomial_eval_mono time harg
      change time.eval (ea a).length ≤ time.eval input.length at ht
      omega
    have argCall := hcall a (stock left (ea a) []) () (by simp [ports, stock]) rfl rfl
    have hsub : ProgramRuns machineCode
        (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
          ⟨some .invoke, none, stock left (ea a) []⟩)
        (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
          ⟨some .clear, none, stock left (ea a) (eb (f a))⟩) (time.eval (ea a).length) := by
      simpa [ProgramRuns, machineCode, liftBooleanConfiguration, route, ports,
        stock_update_result, stock] using argCall
    exact hs.append hsub
  have hr := hresolve value
  change nextArgument tagged right = (resolve value).map ea at hr
  cases ha : resolve value with
  | none =>
    have hnone : nextArgument tagged right = none := by simpa [ha] using hr
    cases tagged with
    | false => simp [nextArgument] at hnone
    | true =>
      refine ⟨right.tail, right.head?, 1, by omega, (by cases right <;> simp), ?_⟩
      have ht := lift_runs m true rfl (inspect_failure left right hnone)
      simpa [answer, ha] using ht
  | some a =>
    have hsome : nextArgument tagged right = some (ea a) := by simpa [ha] using hr
    cases tagged with
    | false =>
      have heq : right = ea a := by simpa [nextArgument] using hsome
      exact successful a 1 (by decide) ha (heq ▸ le_rfl)
        (by simpa only [← heq] using inspect_not_tagged left right)
    | true =>
      cases hh : right with
      | nil => simp [hh, nextArgument] at hsome
      | cons bit rest =>
        cases bit
        · simp [hh, nextArgument] at hsome
        · have heq : rest = ea a := by simpa [hh, nextArgument] using hsome
          have h := successful a 2 le_rfl ha (by simp [hh, ← heq])
            (by simpa only [hh, ← heq] using inspect_success left rest)
          simpa only [hh] using h

/-- Apply a checked word transducer to the right field while retaining the
left field. -/
theorem mapRight (tagged : Bool) {f : Word → Word} (hf : polyTime id id f) :
    polyTime separatePair separatePair
      (fun p => (p.1, ((nextArgument tagged p.2).map f).getD [])) := by
  simpa only [id_eq, Option.map_id, Function.comp_def] using
    mapRightEncoded tagged (id : Word → Word) (nextArgument tagged)
      (fun x => by simp) hf

/-- The same finite machine can be used for encodings that supply exactly
the same input and output words. -/
theorem reencode {A B C D : Type} {ea : A → Word} {eb : B → Word}
    {ec : C → Word} {ed : D → Word} {f : A → B} {g : C → D} (view : C → A)
    (hin : ∀ x, ec x = ea (view x)) (hout : ∀ x, ed (g x) = eb (f (view x)))
    (h : polyTime ea eb f) : polyTime ec ed g := by
  obtain ⟨m, hfinite⟩ := h
  refine ⟨{ tm := m.tm
            inputAlphabet := m.inputAlphabet
            outputAlphabet := m.outputAlphabet
            time := m.time
            outputsFun := fun x => ?_ }, hfinite⟩
  rw [hin x, hout x]
  exact m.outputsFun (view x)

private inductive CopyLabel
  | copy | restore | write | emit | reverse | tag | halt
  deriving DecidableEq, Fintype

private def copyCode : CopyLabel → Instruction Port CopyLabel
  | .copy => .duplicate .argument .saved .buffer (by decide) (by decide) (by decide) .restore
  | .restore => .transfer .saved .argument (by decide) .write
  | .write => .transfer .buffer .result (by decide) .emit
  | .emit => .push .result false .reverse
  | .reverse => .transfer .argument .buffer (by decide) .tag
  | .tag => .tagTransfer .buffer .result (by decide) .halt
  | .halt => .stop

private theorem duplicate_runs (w : Word) :
    Runs copyCode (initList (machine copyCode .argument .result .copy) w)
      (haltList (machine copyCode .argument .result .copy) (separatePair (w, w)))
      (5 * w.length + 7) := by
  have i : initList (machine copyCode .argument .result .copy) w =
      (⟨some .copy, none, stock [] w []⟩ : Config Port CopyLabel) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have j : haltList (machine copyCode .argument .result .copy) (separatePair (w, w)) =
      (⟨none, none, stock [] [] (separatePair (w, w))⟩ : Config Port CopyLabel) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have h := FrameWordScans.copyTime copyCode Port.argument Port.result Port.saved Port.buffer
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    CopyLabel.copy CopyLabel.restore CopyLabel.write CopyLabel.emit rfl rfl rfl (stock [] w []) rfl rfl none
  have first : ExactRuns copyCode ⟨some .copy, none, stock [] w []⟩
      ⟨some .emit, none, stock [] w w⟩ (3 * (w.length + 1)) := by
    simpa only [stock_update_result, stock, List.append_nil] using h
  have h' := FrameWordScans.finishRetainingTime copyCode Port.argument Port.buffer Port.result
    (by decide) (by decide) (by decide) CopyLabel.emit CopyLabel.reverse CopyLabel.tag CopyLabel.halt
    rfl rfl rfl (stock [] w w) none rfl
  have second : ExactRuns copyCode ⟨some .emit, none, stock [] w w⟩
      ⟨some .halt, none, stock [] [] (separatePair (w, w))⟩ (2 * w.length + 3) := by
    simpa only [stock_update_argument, stock_update_result, stock] using h'
  have last : ExactRuns copyCode ⟨some .halt, none, stock [] [] (separatePair (w, w))⟩
      ⟨none, none, stock [] [] (separatePair (w, w))⟩ 1 := by
    apply ExactRuns.one
    rfl
  rw [i, j]
  exact ((first.append second).append last).bounded (by omega)

/-- Duplicate a word into two explicitly encoded pair fields. -/
theorem duplicateTime : polyTime (id : Word → Word) separatePair (fun w => (w, w)) := by
  have h : polyTime (id : Word → Word) id (fun w => separatePair (w, w)) := by
    apply words_polyTime_of_runs copyCode .argument .result .copy (C 5 * X + C 7)
    intro w
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
      duplicate_runs w
  exact reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

/-- Keeping a caller copy costs a linear prefix scan in addition to the
subroutine's own running time. -/
theorem retain {f : Word → Word} (hf : polyTime id id f) : FrameEncodingSpec.RetainingTime f := by
  have h := FrameWordScans.polyTime_comp duplicateTime (mapRight false hf)
  exact reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

/-- Continue on the successful payload while preserving the original
invocation word from the first transducer. -/
theorem bind {f g : Word → Word} (hf : FrameEncodingSpec.RetainingTime f)
    (hg : polyTime id id g) :
    FrameEncodingSpec.RetainingTime (fun w => ((nextArgument true (f w)).map g).getD []) := by
  have h : polyTime (id : Word → Word) separatePair (fun w => (w, f w)) :=
    reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) hf
  exact reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
    (FrameWordScans.polyTime_comp h (mapRight true hg))

private def projectCode : Label → Instruction Port Label
  | .inspect => .discard .left .emit
  | .emit => .transfer .argument .buffer (by decide) .reverse
  | .reverse => .transfer .buffer .result (by decide) .done
  | l => instructions false l

private theorem project_runs (left right : Word) :
    Runs projectCode
      (initList (machine projectCode .argument .result .decode) (separatePair (left, right)))
      (haltList (machine projectCode .argument .result .decode) right)
      (7 * (separatePair (left, right)).length + 8) := by
  have i : initList (machine projectCode .argument .result .decode) (separatePair (left, right)) =
      (⟨some .decode, none, stock [] (separatePair (left, right)) []⟩ : Config Port Label) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have j : haltList (machine projectCode .argument .result .decode) right =
      (⟨none, none, stock [] [] right⟩ : Config Port Label) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have h := FrameWordScans.separatePairDecodeTime projectCode
    Port.argument Port.left Port.buffer (by decide) (by decide) (by decide)
    Label.decode Label.bit Label.pushFalse Label.pushTrue Label.restore Label.inspect Label.done
    rfl rfl rfl rfl rfl (stock [] [] []) none (separatePair (left, right)) rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr rfl] at h
  have hdecode : Runs projectCode ⟨some .decode, none, stock [] (separatePair (left, right)) []⟩
      ⟨some .inspect, none, stock left right []⟩ (4 * ((separatePair (left, right)).length + 1)) := by
    simpa only [stock_update_argument, stock_update_left, stock, List.append_nil] using h
  have hclear : ExactRuns projectCode ⟨some .inspect, none, stock left right []⟩
      ⟨some .emit, none, stock [] right []⟩ (left.length + 1) := by
    simpa only [stock_update_left, stock] using
      discard_runs projectCode Label.inspect Label.emit Port.left rfl (stock left right []) none
  let middle := update (stock [] [] []) Port.buffer right.reverse
  have hreverse : ExactRuns projectCode ⟨some .emit, none, stock [] right []⟩
      ⟨some .reverse, none, middle⟩ (right.length + 1) := by
    simpa only [stock_update_argument, stock, middle, List.append_nil] using
      transfer_runs projectCode Label.emit Label.reverse Port.argument Port.buffer (by decide)
        rfl (stock [] right []) none
  have hmove : ExactRuns projectCode ⟨some .reverse, none, middle⟩
      ⟨some .done, none, stock [] [] right⟩ (right.length + 1) := by
    have h' := transfer_runs projectCode Label.reverse Label.done Port.buffer Port.result
      (by decide) rfl middle none
    have hz : update middle Port.buffer ([] : Word) = stock [] [] [] := by
      rw [show middle = update (stock [] [] []) Port.buffer right.reverse by rfl,
        Function.update_idem]
      exact Function.update_eq_self _ _
    simpa only [middle, Function.update_self, Function.update_of_ne (by decide : Port.result ≠ Port.buffer),
      hz, stock, List.append_nil, List.reverse_reverse, List.length_reverse, stock_update_result] using h'
  have hhalt : ExactRuns projectCode ⟨some .done, none, stock [] [] right⟩
      ⟨none, none, stock [] [] right⟩ 1 := by
    apply ExactRuns.one
    rfl
  rw [i, j]
  have hsize := length_bound left right
  exact ((((hdecode.append (hclear.bounded le_rfl)).append (hreverse.bounded le_rfl)).append
    (hmove.bounded le_rfl)).append (hhalt.bounded le_rfl)).mono (by omega)

/-- Extract the right payload of an explicitly encoded pair. -/
theorem secondTime : polyTime separatePair id Prod.snd := by
  apply FrameWordScans.programMachineTime (machine projectCode .argument .result .decode)
    (fun _ => Bool.fintype) (Equiv.refl Bool) (Equiv.refl Bool) (C 7 * X + C 8)
  rintro ⟨left, right⟩
  change Runs projectCode
    (initList (machine projectCode .argument .result .decode) ((separatePair (left, right)).map id))
    (haltList (machine projectCode .argument .result .decode) (right.map id)) _
  simpa only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] using project_runs left right

/-- Invoke a typed subroutine when the payload has a success tag. Failed
payloads yield the empty word, without invoking the subroutine. -/
theorem runOptional {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) :
    polyTime (fun p : Option α => (p.map (fun a => true :: ea a)).getD []) id
      (fun p => (p.map (eb ∘ f)).getD []) := by
  let encode (p : Option α) := (p.map (fun a => true :: ea a)).getD []
  have hdecode : ∀ x, nextArgument true (encode x) = x.map ea := by
    intro x
    cases x <;> rfl
  have hcall := mapRightEncoded true encode id hdecode hf
  have hcopy : polyTime encode (fun p : Word × Option α => separatePair (p.1, encode p.2))
      (fun p => (encode p, p)) :=
    reencode encode (fun _ => rfl) (fun _ => rfl) duplicateTime
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hcopy hcall) secondTime

/-- Discard the outer caller copy after a retaining word computation. -/
theorem forget {f : Word → Word} (hf : FrameEncodingSpec.RetainingTime f) : polyTime id id f := by
  have h : polyTime (id : Word → Word) separatePair (fun w => (w, f w)) :=
    reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) hf
  have composed := FrameWordScans.polyTime_comp h secondTime
  exact reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) composed


private def swapCode : Label → Instruction Port Label
  | .inspect => .transfer .left .buffer (by decide) .emit
  | .emit => .transfer .buffer .result (by decide) .reverse
  | .reverse => .push .result false .tag
  | .tag => .transfer .argument .buffer (by decide) .clear
  | .clear => .tagTransfer .buffer .result (by decide) .done
  | l => instructions false l

private def buffered (left argument result buffer : Word) : Port → Word :=
  update (stock left argument result) .buffer buffer

@[simp] private theorem buffered_nil (left argument result : Word) :
    buffered left argument result [] = stock left argument result :=
  Function.update_eq_self _ _

private theorem buffered_steps (left right : Word) :
    Runs swapCode ⟨some .inspect, none, stock left right []⟩
      ⟨some .done, none, stock [] [] (separatePair (right, left))⟩
      (2 * left.length + 2 * right.length + 5) := by
  have clear₁ : ExactRuns swapCode ⟨some .inspect, none, stock left right []⟩
      ⟨some .emit, none, buffered [] right [] left.reverse⟩ (left.length + 1) := by
    simpa only [buffered, stock_update_left, stock, List.append_nil] using
      transfer_runs swapCode Label.inspect Label.emit Port.left Port.buffer
        (by decide) rfl (stock left right []) none
  have clear₂ : ExactRuns swapCode ⟨some .emit, none, buffered [] right [] left.reverse⟩
      ⟨some .reverse, none, stock [] right left⟩ (left.length + 1) := by
    simpa only [buffered, Function.update_idem, Function.update_self,
      Function.update_of_ne (by decide : Port.result ≠ Port.buffer),
      show update (stock [] right []) Port.buffer [] = stock [] right [] from
        Function.update_eq_self _ _,
      List.length_reverse, List.reverse_reverse, stock, List.append_nil,
      stock_update_result] using
      transfer_runs swapCode Label.emit Label.reverse Port.buffer Port.result
        (by decide) rfl (buffered [] right [] left.reverse) none
  have clear₃ : ExactRuns swapCode ⟨some .reverse, none, stock [] right left⟩
      ⟨some .tag, none, stock [] right (false :: left)⟩ 1 := by
    apply ExactRuns.one
    simp [TM2.step, TM2.stepAux, compile, swapCode, stock_update_result, stock]
  have clear₄ : ExactRuns swapCode ⟨some .tag, none, stock [] right (false :: left)⟩
      ⟨some .clear, none, buffered [] [] (false :: left) right.reverse⟩ (right.length + 1) := by
    simpa only [buffered, stock_update_argument, stock, List.append_nil] using
      transfer_runs swapCode Label.tag Label.clear Port.argument Port.buffer
        (by decide) rfl (stock [] right (false :: left)) none
  have clear₅ : ExactRuns swapCode
      ⟨some .clear, none, buffered [] [] (false :: left) right.reverse⟩
      ⟨some .done, none, stock [] [] (separatePair (right, left))⟩ (right.length + 1) := by
    simpa only [buffered, Function.update_idem, Function.update_self,
      show update (stock [] [] (false :: left)) Port.buffer [] =
        stock [] [] (false :: left) from Function.update_eq_self _ _,
      Function.update_of_ne (by decide : Port.result ≠ Port.buffer), stock,
      List.length_reverse, List.reverse_reverse, TimeModelSpec.separatePair, stock_update_result] using
      tagTransfer_runs swapCode Label.clear Label.done Port.buffer Port.result
        (by decide) rfl (buffered [] [] (false :: left) right.reverse) none
  exact ((((clear₁.append clear₂).append clear₃).append clear₄).append clear₅).bounded (by omega)

/-- Swap the two payloads of an explicitly encoded pair. -/
theorem swapTime : polyTime separatePair separatePair
    (fun p : Word × Word => (p.2, p.1)) := by
  let tm := machine swapCode .argument .result .decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 6 * X + C 10)
  rintro ⟨left, right⟩
  let input := separatePair (left, right)
  let output := separatePair (right, left)
  change Runs swapCode (initList tm (input.map id)) (haltList tm (output.map id))
    ((C 6 * X + C 10 : Polynomial Nat).eval input.length)
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  have hi : initList tm input = (⟨some .decode, none, stock [] input []⟩ : Config Port Label) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have ho : haltList tm output = (⟨none, none, stock [] [] output⟩ : Config Port Label) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have h := FrameWordScans.separatePairDecodeTime swapCode
    Port.argument Port.left Port.buffer (by decide) (by decide) (by decide)
    Label.decode Label.bit Label.pushFalse Label.pushTrue Label.restore Label.inspect Label.done
    rfl rfl rfl rfl rfl (stock [] [] []) none input rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr (show separatePair (left, right) = input from rfl)] at h
  have hdecode : Runs swapCode ⟨some .decode, none, stock [] input []⟩
      ⟨some .inspect, none, stock left right []⟩ (4 * (input.length + 1)) := by
    simpa only [stock_update_argument, stock_update_left, stock, List.append_nil] using h
  have hhalt : Runs swapCode ⟨some .done, none, stock [] [] output⟩
      ⟨none, none, stock [] [] output⟩ 1 := Runs.one rfl
  rw [hi, ho]
  have hs : left.length + right.length ≤ input.length := length_bound _ _
  exact ((hdecode.append (buffered_steps left right)).append hhalt).mono (by omega)

/-- Transform the left payload while preserving the right. -/
theorem mapLeft {f : Word → Word} (hf : polyTime id id f) :
    polyTime separatePair separatePair (fun p : Word × Word => (f p.1, p.2)) := by
  simpa only [Function.comp_def, nextArgument, Bool.false_eq_true, ite_false,
    Option.map_some, Option.getD_some] using
    FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp swapTime (mapRight false hf))
      swapTime

/-- Apply independently checked word computations to the two payloads. -/
theorem mapPair {f g : Word → Word} (hf : polyTime id id f) (hg : polyTime id id g) :
    polyTime separatePair separatePair (fun p : Word × Word => (f p.1, g p.2)) := by
  simpa only [Function.comp_def, nextArgument, Bool.false_eq_true, ite_false,
    Option.map_some, Option.getD_some] using
    FrameWordScans.polyTime_comp (mapLeft hf) (mapRight false hg)


/-- Compute two encoded views of the same input, with the cost of copying
the input and each encoded result included. -/
theorem fanout {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea separatePair (fun a => (eb (f a), ec (g a))) := by
  let tagged (a : α) := some a
  have hs (a : α) : nextArgument false (ea a) = (tagged a).map ea := rfl
  have h₁ := mapRightEncoded false ea tagged hs hf
  have h₂ := mapRightEncoded false ea tagged hs hg
  let input (a : α) := (ea a, a)
  let rightEncoding (p : Word × α) := separatePair (p.1, ea p.2)
  have copied : polyTime ea rightEncoding input :=
    reencode ea (fun _ => rfl) (fun _ => rfl) duplicateTime
  have first := FrameWordScans.polyTime_comp copied h₁
  have flipFirst : polyTime ea rightEncoding (fun a => (eb (f a), a)) :=
    reencode id (fun _ => rfl) (fun _ => rfl) (FrameWordScans.polyTime_comp first swapTime)
  exact reencode id (fun _ => rfl) (fun _ => rfl)
    (FrameWordScans.polyTime_comp flipFirst h₂)

/-- A successful control tag releases the saved payload. Other replies
are returned verbatim. -/
def selectPayload (p : Word × Word) : Word :=
  if p.2.head? = some true then p.1 else p.2

private def selectCode : Label → Instruction Port Label
  | .inspect => .pop .argument (unaryNext .clear .reset .emit)
  | .clear => .discard .argument .tag
  | .reset => .push .argument false .emit
  | .emit => .discard .left .reverse
  | .tag => .transfer .left .buffer (by decide) .invoke
  | .reverse => .transfer .argument .buffer (by decide) .invoke
  | .invoke => .transfer .buffer .result (by decide) .done
  | l => instructions false l

private theorem selectMove (left right : Word) :
    Runs selectCode ⟨some .tag, none, stock left [] []⟩
        ⟨some .done, none, stock [] [] left⟩ (2 * left.length + 2) ∧
      Runs selectCode ⟨some .reverse, none, stock [] right []⟩
        ⟨some .done, none, stock [] [] right⟩ (2 * right.length + 2) := by
  have finish (w : Word) :
      ExactRuns selectCode ⟨some .invoke, none, buffered [] [] [] w.reverse⟩
        ⟨some .done, none, stock [] [] w⟩ (w.length + 1) := by
    simpa only [buffered, Function.update_idem, Function.update_self,
      show update (stock [] [] []) Port.buffer [] = stock [] [] [] from
        Function.update_eq_self _ _,
      Function.update_of_ne (by decide : Port.result ≠ Port.buffer), stock,
      List.length_reverse, List.reverse_reverse, List.append_nil, stock_update_result] using
      transfer_runs selectCode Label.invoke Label.done Port.buffer Port.result (by decide)
        rfl (buffered [] [] [] w.reverse) none
  have hl : ExactRuns selectCode ⟨some .tag, none, stock left [] []⟩
      ⟨some .invoke, none, buffered [] [] [] left.reverse⟩ (left.length + 1) := by
    simpa only [buffered, stock_update_left, stock, List.append_nil] using
      transfer_runs selectCode Label.tag Label.invoke Port.left Port.buffer (by decide)
        rfl (stock left [] []) none
  have hr : ExactRuns selectCode ⟨some .reverse, none, stock [] right []⟩
      ⟨some .invoke, none, buffered [] [] [] right.reverse⟩ (right.length + 1) := by
    simpa only [buffered, stock_update_argument, stock, List.append_nil] using
      transfer_runs selectCode Label.reverse Label.invoke Port.argument Port.buffer (by decide)
        rfl (stock [] right []) none
  exact ⟨(hl.append (finish left)).bounded (by omega),
    (hr.append (finish right)).bounded (by omega)⟩

private theorem selectChoice (left right : Word) :
    Runs selectCode ⟨some .inspect, none, stock left right []⟩
      ⟨some .done, none, stock [] [] (selectPayload (left, right))⟩
      (3 * (left.length + right.length) + 5) := by
  have falsePath (right : Word) (reg : Option Bool) :
      Runs selectCode ⟨some .emit, reg, stock left right []⟩
        ⟨some .done, none, stock [] [] right⟩ (left.length + 1 + (2 * right.length + 2)) := by
    have hclear : ExactRuns selectCode ⟨some .emit, reg, stock left right []⟩
        ⟨some .reverse, none, stock [] right []⟩ (left.length + 1) := by
      simpa only [stock_update_left, stock] using
        discard_runs selectCode Label.emit Label.reverse Port.left rfl (stock left right []) reg
    exact (hclear.bounded le_rfl).append (selectMove left right).2
  cases right with
  | nil =>
    have h : Runs selectCode ⟨some .inspect, none, stock left [] []⟩
        ⟨some .emit, none, stock left [] []⟩ 1 := by
      apply Runs.one
      simp [TM2.step, TM2.stepAux, compile, selectCode, stock_update_argument,
        stock, unaryNext]
    simpa [selectPayload] using (h.append (falsePath [] none)).mono (by simp; omega)
  | cons b tail =>
    cases b
    · have h₁ : Runs selectCode ⟨some .inspect, none, stock left (false :: tail) []⟩
          ⟨some .reset, some false, stock left tail []⟩ 1 := by
        apply Runs.one
        simp [TM2.step, TM2.stepAux, compile, selectCode, stock_update_argument,
          stock, unaryNext]
      have h₂ : Runs selectCode ⟨some .reset, some false, stock left tail []⟩
          ⟨some .emit, some false, stock left (false :: tail) []⟩ 1 := by
        apply Runs.one
        simp [TM2.step, TM2.stepAux, compile, selectCode, stock_update_argument, stock]
      simpa [selectPayload] using
        ((h₁.append h₂).append (falsePath (false :: tail) (some false))).mono (by simp; omega)
    · have h₁ : Runs selectCode ⟨some .inspect, none, stock left (true :: tail) []⟩
          ⟨some .clear, some true, stock left tail []⟩ 1 := by
        apply Runs.one
        simp [TM2.step, TM2.stepAux, compile, selectCode, stock_update_argument,
          stock, unaryNext]
      have h₂ : ExactRuns selectCode ⟨some .clear, some true, stock left tail []⟩
          ⟨some .tag, none, stock left [] []⟩ (tail.length + 1) := by
        simpa only [stock_update_argument, stock] using
          discard_runs selectCode Label.clear Label.tag Port.argument rfl
            (stock left tail []) (some true)
      simpa [selectPayload] using
        ((h₁.append (h₂.bounded le_rfl)).append (selectMove left tail).1).mono (by omega)

/-- Dispatch on the tag of the right word, while allowing the selected left
word to have arbitrary length. -/
theorem selectPayloadTime : polyTime separatePair id selectPayload := by
  let tm := machine selectCode .argument .result .decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 7 * X + C 10)
  rintro ⟨left, right⟩
  let input := separatePair (left, right)
  let output := selectPayload (left, right)
  change Runs selectCode (initList tm (input.map id)) (haltList tm (output.map id))
    ((C 7 * X + C 10 : Polynomial Nat).eval input.length)
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  have hi : initList tm input = (⟨some .decode, none, stock [] input []⟩ : Config Port Label) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have ho : haltList tm output = (⟨none, none, stock [] [] output⟩ : Config Port Label) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have h := FrameWordScans.separatePairDecodeTime selectCode
    Port.argument Port.left Port.buffer (by decide) (by decide) (by decide)
    Label.decode Label.bit Label.pushFalse Label.pushTrue Label.restore Label.inspect Label.done
    rfl rfl rfl rfl rfl (stock [] [] []) none input rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr (show separatePair (left, right) = input from rfl)] at h
  have hdecode : Runs selectCode ⟨some .decode, none, stock [] input []⟩
      ⟨some .inspect, none, stock left right []⟩ (4 * (input.length + 1)) := by
    simpa only [stock_update_argument, stock_update_left, stock, List.append_nil] using h
  have hhalt : Runs selectCode ⟨some .done, none, stock [] [] output⟩
      ⟨none, none, stock [] [] output⟩ 1 := Runs.one rfl
  rw [hi, ho]
  have hs : left.length + right.length ≤ input.length := length_bound _ _
  exact ((hdecode.append (selectChoice left right)).append hhalt).mono (by omega)


private def dropCountCode : Label → Instruction Port Label
  | .decode => .pop .argument (unaryNext .decode .emit .done)
  | .emit => .transfer .argument .buffer (by decide) .reverse
  | .reverse => .transfer .buffer .result (by decide) .done
  | _ => .stop

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
/-- Concatenate two separately encoded payloads. The unary prefix of the
intermediate pair encoding is scanned before either word is emitted. -/
theorem concatTime : polyTime separatePair id (fun p : Word × Word => p.1 ++ p.2) := by
  let enc (p : Word × Word) := TimeModelSpec.pairWords p.1 p.2
  have dropTime : polyTime enc id (fun p : Word × Word => p.1 ++ p.2) := by
    let tm := machine dropCountCode .argument .result .decode
    apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
      (Equiv.refl Bool) (Equiv.refl Bool) (C 3 * X + C 4)
    rintro ⟨left, right⟩
    let input := enc (left, right)
    let output := left ++ right
    change Runs dropCountCode (initList tm (input.map id)) (haltList tm (output.map id))
      ((C 3 * X + C 4 : Polynomial Nat).eval input.length)
    simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    have hi : initList tm input = (⟨some .decode, none, stock [] input []⟩ : Config Port Label) := by
      unfold initList
      congr 1
      funext k
      change Port at k
      cases k <;> rfl
    have ho : haltList tm output = (⟨none, none, stock [] [] output⟩ : Config Port Label) := by
      unfold haltList
      congr 1
      funext k
      change Port at k
      cases k <;> rfl
    have hs : input = unary left.length ++ output := by
      simp [input, enc, output, TimeModelSpec.pairWords, TimeModelSpec.unary, List.append_assoc]
    have h := FrameWordScansSpec.skipUnary_runs dropCountCode Port.argument
      Label.decode Label.emit Label.done rfl (stock [] [] []) none input
    rw [readUnary_exact.mpr hs] at h
    have hread : ExactRuns dropCountCode ⟨some .decode, none, stock [] input []⟩
        ⟨some .emit, some false, stock [] output []⟩ (left.length + 1) := by
      simpa only [stock_update_argument] using h
    have hmove : ExactRuns dropCountCode ⟨some .emit, some false, stock [] output []⟩
        ⟨some .reverse, none, buffered [] [] [] output.reverse⟩ (output.length + 1) := by
      simpa only [buffered, stock_update_argument, stock, List.append_nil] using
        transfer_runs dropCountCode Label.emit Label.reverse Port.argument Port.buffer
          (by decide) rfl (stock [] output []) (some false)
    have hfinish : ExactRuns dropCountCode
        ⟨some .reverse, none, buffered [] [] [] output.reverse⟩
        ⟨some .done, none, stock [] [] output⟩ (output.length + 1) := by
      simpa only [buffered, Function.update_idem, Function.update_self,
        show update (stock [] [] []) Port.buffer [] = stock [] [] [] from
          Function.update_eq_self _ _,
        Function.update_of_ne (by decide : Port.result ≠ Port.buffer),
        List.length_reverse, List.reverse_reverse, stock, List.append_nil,
        stock_update_result] using
        transfer_runs dropCountCode Label.reverse Label.done Port.buffer Port.result
          (by decide) rfl (buffered [] [] [] output.reverse) none
    have hhalt : ExactRuns dropCountCode ⟨some .done, none, stock [] [] output⟩
        ⟨none, none, stock [] [] output⟩ 1 := ExactRuns.one rfl
    rw [hi, ho]
    apply (((hread.append hmove).append hfinish).append hhalt).bounded
    have hlen := congrArg List.length hs
    simp [TimeModelSpec.unary] at hlen
    omega
  have hEncode : polyTime separatePair enc (id : Word × Word → Word × Word) :=
    reencode (id : Word × Word → Word × Word) (eb := (id : Word → Word))
      (f := fun p => TimeModelSpec.pairWords p.1 p.2) (fun _ => rfl) (fun _ => rfl)
      TopicsUA.CSP.pairWords_polyTime
  exact FrameWordScans.polyTime_comp hEncode dropTime


/-- A prefix word and an optional pair to which the prefix can be prepended. -/
def spliceEncoding (p : Word × Option (Word × Word)) : Word :=
  separatePair (p.1, TimeModelSpec.optionalPair p.2)

private def spliceCode : Label → Instruction Port Label
  | .inspect => .pop .argument (fun b => if b = some true then .reverse else .clear)
  | .reverse => .transfer .left .buffer (by decide) .tag
  | .tag => .tagTransfer .buffer .argument (by decide) .reset
  | .reset => .push .argument true .emit
  | .emit => .transfer .argument .buffer (by decide) .invoke
  | .invoke => .transfer .buffer .result (by decide) .done
  | .clear => .discard .left .done
  | l => instructions false l

private theorem spliceRun (first : Word) (p : Option (Word × Word)) :
    Runs spliceCode ⟨some .inspect, none, stock first (TimeModelSpec.optionalPair p) []⟩
      ⟨some .done, none, stock [] [] (TimeModelSpec.optionalPair
        (p.map fun (mid, tail) => (first ++ mid, tail)))⟩
      (7 * (first.length + (TimeModelSpec.optionalPair p).length + 1) + 5) := by
  cases p with
  | none =>
    have h : Runs spliceCode ⟨some .inspect, none, stock first [] []⟩
        ⟨some .clear, none, stock first [] []⟩ 1 := Runs.one (by
      simp [compile, spliceCode, stock, stock_update_argument])
    have done : ExactRuns spliceCode ⟨some .clear, none, stock first [] []⟩
        ⟨some .done, none, stock [] [] []⟩ (first.length + 1) := by
      simpa only [stock, stock_update_left] using
        discard_runs spliceCode Label.clear Label.done Port.left rfl (stock first [] []) none
    exact (h.append (done.bounded le_rfl)).mono (by
      change 1 + (first.length + 1) ≤ 7 * (first.length + 0 + 1) + 5
      omega)
  | some p =>
    obtain ⟨mid, tail⟩ := p
    let right := separatePair (mid, tail)
    let appended := separatePair (first ++ mid, tail)
    let out := true :: appended
    have hstart : Runs spliceCode ⟨some .inspect, none, stock first (true :: right) []⟩
        ⟨some .reverse, some true, stock first right []⟩ 1 := Runs.one (by
      simp [compile, spliceCode, stock, stock_update_argument])
    have hrev : ExactRuns spliceCode ⟨some .reverse, some true, stock first right []⟩
        ⟨some .tag, none, buffered [] right [] first.reverse⟩ (first.length + 1) := by
      simpa only [buffered, stock_update_left, stock, List.append_nil] using
        transfer_runs spliceCode Label.reverse Label.tag Port.left Port.buffer (by decide)
          rfl (stock first right []) (some true)
    have htag : ExactRuns spliceCode ⟨some .tag, none, buffered [] right [] first.reverse⟩
        ⟨some .reset, none, stock [] appended []⟩ (first.length + 1) := by
      have he : first.flatMap (fun b => [true, b]) ++ right = appended := by
        simp [right, appended, TimeModelSpec.separatePair, List.flatMap_append, List.append_assoc]
      simpa only [buffered, Function.update_idem, Function.update_self,
        show update (stock [] right []) Port.buffer [] = stock [] right [] from
          Function.update_eq_self _ _,
        Function.update_of_ne (by decide : Port.argument ≠ Port.buffer), stock,
        List.length_reverse, List.reverse_reverse, he, stock_update_argument] using
        tagTransfer_runs spliceCode Label.tag Label.reset Port.buffer Port.argument
          (by decide) rfl (buffered [] right [] first.reverse) none
    have hflag : Runs spliceCode ⟨some .reset, none, stock [] appended []⟩
        ⟨some .emit, none, stock [] out []⟩ 1 := Runs.one (by
      simp [compile, spliceCode, stock, stock_update_argument, out])
    have hmove : ExactRuns spliceCode ⟨some .emit, none, stock [] out []⟩
        ⟨some .invoke, none, buffered [] [] [] out.reverse⟩ (out.length + 1) := by
      simpa only [buffered, stock_update_argument, stock, List.append_nil] using
        transfer_runs spliceCode Label.emit Label.invoke Port.argument Port.buffer (by decide)
          rfl (stock [] out []) none
    have hout : ExactRuns spliceCode ⟨some .invoke, none, buffered [] [] [] out.reverse⟩
        ⟨some .done, none, stock [] [] out⟩ (out.length + 1) := by
      simpa only [buffered, Function.update_idem, Function.update_self,
        show update (stock [] [] []) Port.buffer [] = stock [] [] [] from
          Function.update_eq_self _ _,
        Function.update_of_ne (by decide : Port.result ≠ Port.buffer), stock,
        List.length_reverse, List.reverse_reverse, List.append_nil, stock_update_result] using
        transfer_runs spliceCode Label.invoke Label.done Port.buffer Port.result (by decide)
          rfl (buffered [] [] [] out.reverse) none
    have hlen : out.length = 2 * first.length + (TimeModelSpec.optionalPair (some (mid, tail))).length := by
      simp only [out, appended, TimeModelSpec.optionalPair, List.length_cons,
        TopicsUA.CSP.separatePair_length, List.length_append]
      omega
    have run := (((((hstart.append (hrev.bounded le_rfl)).append (htag.bounded le_rfl)).append
      hflag).append (hmove.bounded le_rfl)).append (hout.bounded le_rfl))
    exact run.mono (by omega)

/-- Prepend a supplied prefix to the optional pair's first field. A missing
pair produces an empty reply. The original separator is scanned before
prepending the prefix's tags to the already encoded right field. -/
theorem spliceTime : polyTime spliceEncoding TimeModelSpec.optionalPair
    (fun p => p.2.map fun (mid, tail) => (p.1 ++ mid, tail)) := by
  let tm := machine spliceCode .argument .result .decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 11 * X + C 17)
  rintro ⟨first, pair⟩
  let right := TimeModelSpec.optionalPair pair
  let input := spliceEncoding (first, pair)
  let output := TimeModelSpec.optionalPair (pair.map fun (mid, tail) => (first ++ mid, tail))
  change Runs spliceCode (initList tm (input.map id)) (haltList tm (output.map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C]
  have hi : initList tm input = (⟨some .decode, none, stock [] input []⟩ : Config Port Label) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have ho : haltList tm output = (⟨none, none, stock [] [] output⟩ : Config Port Label) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have h := FrameWordScans.separatePairDecodeTime spliceCode
    Port.argument Port.left Port.buffer (by decide) (by decide) (by decide)
    Label.decode Label.bit Label.pushFalse Label.pushTrue Label.restore Label.inspect Label.done
    rfl rfl rfl rfl rfl (stock [] [] []) none input rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr (show input = separatePair (first, right) from rfl)] at h
  have hdecode : Runs spliceCode ⟨some .decode, none, stock [] input []⟩
      ⟨some .inspect, none, stock first right []⟩ (4 * (input.length + 1)) := by
    simpa only [stock_update_argument, stock_update_left, stock, List.append_nil] using h
  have hhalt : Runs spliceCode ⟨some .done, none, stock [] [] output⟩
      ⟨none, none, stock [] [] output⟩ 1 := Runs.one rfl
  rw [hi, ho]
  have hs : first.length + (TimeModelSpec.optionalPair pair).length ≤ input.length :=
    length_bound _ _
  change Runs spliceCode _ _ (11 * input.length + 17)
  exact ((hdecode.append (spliceRun first pair)).append hhalt).mono (by omega)

end RetainedPair

end RetainingTransducers

section CountedTransducers

open TimeModelSpec (Word polyTime unary)
open FrameWordScansSpec
open FrameWordScansSpec.Scoped
open Function (update)
open Polynomial (C X)
open Turing

namespace CountedWordLoop

set_option backward.isDefEq.respectTransparency false

private inductive Port
  | argument | saved | buffer | result | counter
  deriving DecidableEq, Fintype

private inductive Label
  | read | increment | loop | reset | invoke | clear | reverse | advance | done
  deriving DecidableEq, Fintype

private def ports : Ports (fun _ : Port => Bool) :=
  ⟨.argument, .result, .saved, .buffer, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Equiv.refl _, by decide, by decide, by decide, by decide, by decide, by decide⟩

def encodeWith {α : Type} (ea : α → Word) (p : Nat × α) : Word := unary p.1 ++ ea p.2

def encode : Nat × Word → Word := encodeWith id

private def instructions : Label → Instruction Port Label
  | .read => .pop .argument (unaryNext .increment .loop .done)
  | .increment => .push .counter true .read
  | .loop => .pop .counter (fun b => if b.isSome then .reset else .done)
  | .reset => .pop .saved (fun _ => .invoke)
  | .invoke => .stop
  | .clear => .discard .argument .reverse
  | .reverse => .transfer .result .buffer (by decide) .advance
  | .advance => .transfer .buffer .argument (by decide) .loop
  | .done => .stop

private def route (tm : FinTM2) : Label → Phase tm.Λ Label
  | .invoke => .copy
  | l => .caller l

private def host (tm : FinTM2) (l : Label) :
    Statement tm (fun _ : Port => Bool) Label Unit :=
  match l with
  | .done => .load (fun _ => (tm.initialState, (), none)) .halt
  | l => liftBoolean tm (route tm) (compile instructions l)

private def stock (n : Nat) (arg result buffer : Word) : Port → Word
  | .argument => arg
  | .result => result
  | .buffer => buffer
  | .counter => List.replicate n true
  | .saved => []

private theorem update_argument (n : Nat) (arg result buffer next : Word) :
    update (stock n arg result buffer) .argument next = stock n next result buffer := by
  funext p
  cases p <;> rfl

private theorem update_result (n : Nat) (arg result buffer next : Word) :
    update (stock n arg result buffer) .result next = stock n arg next buffer := by
  funext p
  cases p <;> rfl

private theorem update_buffer (n : Nat) (arg result buffer next : Word) :
    update (stock n arg result buffer) .buffer next = stock n arg result next := by
  funext p
  cases p <;> rfl

private theorem update_counter (n j : Nat) (arg result buffer : Word) :
    update (stock n arg result buffer) .counter (List.replicate j true) = stock j arg result buffer := by
  funext p
  cases p <;> rfl

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
private theorem read_runs (n : Nat) (w : Word) :
    Runs instructions ⟨some .read, none, stock 0 (encode (n, w)) [] []⟩
      ⟨some .loop, some false, stock n w [] []⟩ (2 * (encode (n, w)).length + 1) := by
  have h := readUnary_runs instructions Port.argument Port.counter (by decide)
    Label.read Label.increment Label.loop Label.done rfl rfl
    (stock 0 [] [] []) none (encode (n, w))
  have hr : TimeModelSpec.readUnary (encode (n, w)) = some (n, w) :=
    readUnary_exact.mpr rfl
  simpa [hr, update_counter, update_argument, stock] using h

private theorem enter_runs (n : Nat) (w : Word) (r : Option Bool) :
    Runs instructions ⟨some .loop, r, stock (n + 1) w [] []⟩
      ⟨some .invoke, none, stock n w [] []⟩ 2 := by
  have first : Runs instructions ⟨some .loop, r, stock (n + 1) w [] []⟩
      ⟨some .reset, some true, stock n w [] []⟩ 1 := by
    apply Runs.one
    simp [compile, instructions, TM2.step, TM2.stepAux, List.replicate_succ,
      update_counter, stock]
  have second : Runs instructions ⟨some .reset, some true, stock n w [] []⟩
      ⟨some .invoke, none, stock n w [] []⟩ 1 := by
    apply Runs.one
    have hz : update (stock n w [] []) Port.saved ([] : Word) = stock n w [] [] :=
      Function.update_eq_self _ _
    simp [compile, instructions, TM2.step, TM2.stepAux, stock, hz]
  exact first.append second

private theorem exit_runs (w : Word) (r : Option Bool) :
    Runs instructions ⟨some .loop, r, stock 0 w [] []⟩ ⟨some .done, none, stock 0 w [] []⟩ 1 := by
  apply Runs.one
  have hz : update (stock 0 w [] []) Port.counter ([] : Word) = stock 0 w [] [] :=
    Function.update_eq_self _ _
  simp [compile, instructions, TM2.step, TM2.stepAux, stock, hz]

private theorem advance_runs (n : Nat) (arg result : Word) :
    Runs instructions ⟨some .clear, none, stock n arg result []⟩
      ⟨some .loop, none, stock n result [] []⟩ (arg.length + 2 * result.length + 3) := by
  have first : ExactRuns instructions ⟨some .clear, none, stock n arg result []⟩
      ⟨some .reverse, none, stock n [] result []⟩ (arg.length + 1) := by
    simpa only [update_argument, stock] using
      discard_runs instructions Label.clear Label.reverse Port.argument rfl
        (stock n arg result []) none
  have second : ExactRuns instructions ⟨some .reverse, none, stock n [] result []⟩
      ⟨some .advance, none, stock n [] [] result.reverse⟩ (result.length + 1) := by
    simpa only [update_result, update_buffer, stock, List.append_nil] using
      transfer_runs instructions Label.reverse Label.advance Port.result Port.buffer (by decide) rfl
        (stock n [] result []) none
  have third : ExactRuns instructions ⟨some .advance, none, stock n [] [] result.reverse⟩
      ⟨some .loop, none, stock n result [] []⟩ (result.length + 1) := by
    simpa only [update_buffer, update_argument, stock, List.reverse_reverse, List.append_nil,
      List.length_reverse] using
      transfer_runs instructions Label.advance Label.loop Port.buffer Port.argument (by decide) rfl
        (stock n [] [] result.reverse) none
  exact ((first.append second).append third).bounded (by omega)

variable {α : Type} {ea : α → Word} {f : α → α}

private abbrev program (m : TM2ComputableInPolyTime ea ea f) :=
  Scoped.code m ports (host m.tm) .clear

private abbrev machineOf (m : TM2ComputableInPolyTime ea ea f) :=
  Scoped.machine m ports (host m.tm) .read .clear () .argument .argument

private abbrev config (m : TM2ComputableInPolyTime ea ea f) (l : Label) (r : Option Bool)
    (n : Nat) (arg result buffer : Word) :=
  liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState ()
    (⟨some l, r, stock n arg result buffer⟩ : Config Port Label)

private theorem lift_runs (m : TM2ComputableInPolyTime ea ea f)
    {start finish : Config Port Label} {time : Nat}
    (hs : finish.l.isSome = true) (hrun : Runs instructions start finish time) :
    ProgramRuns (program m)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState () start)
      (liftBooleanConfiguration m.tm (route m.tm) (fun _ => []) m.tm.initialState () finish) time := by
  apply FrameWordScans.scopedBooleanSimulation m.tm instructions _ (route m.tm) ?_
    (fun _ => []) m.tm.initialState () hs hrun
  intro l h
  cases l <;> first | rfl | exact (h rfl).elim

private theorem lift_init (m : TM2ComputableInPolyTime ea ea f) (w : Word) :
    initList (machineOf m) w = config m .read none 0 w [] [] := by
  unfold initList config liftBooleanConfiguration
  congr 1
  funext p
  change m.tm.K ⊕ Port at p
  cases p with
  | inl k => simp [machineOf, Scoped.machine]
  | inr k => cases k <;> simp [machineOf, Scoped.machine, stock]

private theorem halt_runs (m : TM2ComputableInPolyTime ea ea f) (w : Word) :
    ProgramRuns (program m) (config m .done none 0 w [] []) (haltList (machineOf m) w) 1 := by
  apply ProgramRuns.one
  change some (⟨none, (m.tm.initialState, (), none),
      stackContents m.tm (fun _ => []) (stock 0 w [] [])⟩ :
      Configuration m.tm (fun _ : Port => Bool) Label Unit) = _
  congr 1
  unfold haltList
  congr 1
  funext p
  change m.tm.K ⊕ Port at p
  cases p with
  | inl k => simp [machineOf, Scoped.machine]
  | inr k => cases k <;> simp [machineOf, Scoped.machine, stock]

open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans in
/-- Iterate a checked word transducer a unary-specified number of times.
The size bound holds at every intermediate iteration. The loop charges the
unary prefix scan, every subroutine call, and movement of each argument and reply. -/
theorem iterateEncodedTime (hf : polyTime ea ea f) (size : Polynomial Nat)
    (hsize : ∀ (n : Nat) (w : α) (i : Nat), i ≤ n →
      (ea (f^[i] w)).length ≤ size.eval (encodeWith ea (n, w)).length) :
    polyTime (encodeWith ea) ea (fun p => f^[p.1] p.2) := by
  classical
  obtain ⟨m, ⟨finite⟩⟩ := hf
  obtain ⟨time, hcall⟩ := FrameWordScans.scopedCallTime m finite ports (host m.tm) .clear
  have step (n : Nat) (w : α) :
      ProgramRuns (program m) (config m .invoke none n (ea w) [] [])
        (config m .clear none n (ea w) (ea (f w)) []) (time.eval (ea w).length) := by
    have h := hcall w (stock n (ea w) [] []) () (by simp [ports, stock]) rfl rfl
    simpa [ProgramRuns, program, config, liftBooleanConfiguration, route, ports,
      update_result, stock] using h
  have loop (bound n : Nat) (w : α) (reg : Option Bool)
      (hinv : ∀ i ≤ n, (ea (f^[i] w)).length ≤ bound) :
      ProgramRuns (program m) (config m .loop reg n (ea w) [] [])
        (config m .done none 0 (ea (f^[n] w)) [] [])
        (n * (time.eval bound + 3 * bound + 5) + 1) := by
    induction n generalizing w reg with
    | zero => simpa using lift_runs m rfl (exit_runs (ea w) reg)
    | succ n ih =>
      have harg : (ea w).length ≤ bound := hinv 0 (Nat.zero_le _)
      have hout : (ea (f w)).length ≤ bound := by simpa using hinv 1 (by omega)
      have htime : time.eval (ea w).length ≤ time.eval bound :=
        FrameWordScans.polynomial_eval_mono time harg
      have nextInv (i : Nat) (hi : i ≤ n) : (ea (f^[i] (f w))).length ≤ bound := by
        rw [← Function.iterate_succ_apply]
        exact hinv (i + 1) (Nat.succ_le_succ hi)
      have first := lift_runs m rfl (enter_runs n (ea w) reg)
      have second := step n w
      have third := lift_runs m rfl (advance_runs n (ea w) (ea (f w)))
      have rest := ih (f w) none nextInv
      rw [Function.iterate_succ_apply]
      refine (((first.append second).append third).append rest).mono ?_
      rw [Nat.succ_mul n (time.eval bound + 3 * bound + 5)]
      omega
  have alph (k : (machineOf m).K) : Fintype ((machineOf m).Γ k) := by
    cases k with
    | inl k => exact finite k
    | inr k => exact Bool.fintype
  refine FrameWordScans.programMachineTime (machineOf m) alph (Equiv.refl Bool) (Equiv.refl Bool)
    (C 2 * X + C 3 + X * (time.comp size + C 3 * size + C 5)) ?_
  rintro ⟨n, w⟩
  let input := encodeWith ea (n, w)
  let bound := size.eval input.length
  let out := ea (f^[n] w)
  change ProgramRuns (program m) (initList (machineOf m) (input.map id))
    (haltList (machineOf m) (out.map id)) _
  simp only [List.map_id_fun, id_eq]
  erw [lift_init m input]
  have hread := lift_runs m rfl (read_runs n (ea w))
  have hloop := loop bound n w (some false) (hsize n w)
  have hhalt := halt_runs m out
  refine ((hread.append hloop).append hhalt).mono ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_X]
  have hn : n ≤ input.length := by simp [input, encodeWith, unary]
  have hmul := Nat.mul_le_mul_right (time.eval bound + 3 * bound + 5) hn
  change 2 * input.length + 1 + (n * (time.eval bound + 3 * bound + 5) + 1) + 1
    ≤ 2 * input.length + 3 + input.length * (time.eval bound + 3 * bound + 5)
  omega

/-- Boolean-word specialization of the encoded counted loop. -/
theorem iterateTime {f : Word → Word} (hf : polyTime id id f) (size : Polynomial Nat)
    (hsize : ∀ (n : Nat) (w : Word) (i : Nat), i ≤ n →
      (f^[i] w).length ≤ size.eval (encode (n, w)).length) :
    polyTime encode id (fun p => f^[p.1] p.2) :=
  iterateEncodedTime hf size hsize

end CountedWordLoop

end CountedTransducers

section ExternalDecoding

open FrameEncodingSpec FiniteDecisionSpec TimeModelSpec
open ExplicitCSPTablesSpec (RelationData)


set_option backward.isDefEq.respectTransparency false

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem initialFrame_eq_normalizeExternal {L : Signature.{v}}
    (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) (input : Word) :
    initialFrame B number w rel symbols input =
      match externalFrame B number w rel symbols input with
      | true :: raw => normalizeFrame number w (maxArity L) raw
      | _ => [] := by
  classical
  change FrameEncodingSpec.initialFrame _ _ _ _ _ _ = _
  cases hdec : decodeInstance symbols input with
  | none =>
    simp [FrameEncodingSpec.initialFrame, FrameEncodingSpec.externalFrame, hdec, frameReply]
  | some I =>
    have hArity := (externalSizeBound B number w rel symbols input I hdec).1
    simpa [FrameEncodingSpec.initialFrame, FrameEncodingSpec.externalFrame, hdec, frameReply] using
      (normalizeCorrespondence number (maxArity L) (templateFrame B rel (w := w) I) hArity).symm

namespace ExternalStreamCompilation

open FrameLocalTablesSpec
open FrameExternalStreamSpec (constraintStream encodeStream decodeStream)

variable {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

/-- Encode distinct scope positions in increasing variable order and translate
each original occurrence to its zero-based position on that scope. -/
noncomputable def convertOccurrence (symbol : Nat) (occurrences : List Nat) : Option Word :=
  let scope := occurrences.toFinset.sort (· ≤ ·)
  let positions := occurrences.map scope.idxOf
  let pattern := unary scope.length ++ unary symbol ++ writeList unary positions
  match externalReply B rel number symbols (maxArity L) pattern with
  | true :: rows => some (writeList unary scope ++ rows)
  | _ => none

noncomputable def readOccurrence (stream : Word) : Option (Word × Word) := do
  let (symbol, tail) ← readUnary stream
  let (r, tail) ← readUnary tail
  if r ≤ maxArity L then
    let (occurrences, rest) ← readList readUnary r tail
    let table ← convertOccurrence B number rel symbols symbol occurrences
    pure (table, rest)
  else none

/-- The first pass has already checked all variable indices. This pass
retains every declared variable even if no constraint mentions it. -/
noncomputable def compileStream (stream : Word) : Word :=
  frameReply <| match stream with
    | true :: tail => do
      let (n, tail) ← readUnary tail
      let (t, tail) ← readUnary tail
      let (tables, []) ← readList (readOccurrence B number rel symbols) t tail | none
      pure (unary n ++ (List.replicate n (domainWord number Finset.univ)).flatten ++
        unary t ++ tables.flatten)
    | _ => none

private theorem readWrittenList {X Y : Type}
    (reader : Word → Option (Y × Word)) (write : X → Word) (value : X → Y)
    (xs : List X)
    (h : ∀ x ∈ xs, ∀ tail, reader (write x ++ tail) = some (value x, tail)) (tail : Word) :
    readList reader xs.length (xs.flatMap write ++ tail) = some (xs.map value, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.length_cons, List.flatMap_cons, List.append_assoc, readList, List.map_cons,
      h x (by simp), Bind.bind, ih (fun x hx => h x (by simp [hx]))]

private theorem ofFn_orderEmbedding_sort {n r : Nat}
    (e : Fin r ↪o Fin n) (s : Finset (Fin n)) (he : Finset.univ.map e.toEmbedding = s) :
    List.ofFn e = s.sort (· ≤ ·) := by
  rw [List.ofFn_eq_map, ← he, ← Finset.map_sort e.toEmbedding Finset.univ (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => e.le_iff_le.symm)]
  rw [Fin.sort_univ]
  rfl

private theorem scope_sorted_of_pattern {n r a : Nat} (positions : Fin a → Fin r)
    (e : Fin r ↪o Fin n) (hs : Function.Surjective positions) (labels : Fin a → Fin n)
    (he : ∀ i, e (positions i) = labels i) :
    ((List.ofFn fun i => (labels i).val).toFinset.sort (· ≤ ·)) =
      List.ofFn (fun i => (e i).val) := by
  let f : Fin r ↪ Nat := ⟨fun i => (e i).val, Fin.val_injective.comp e.injective⟩
  have hmap : (List.ofFn fun i => (labels i).val).toFinset = Finset.univ.map f := by
    ext j
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨positions i, congrArg Fin.val (he i)⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨p, rfl⟩ := hs i
      exact ⟨p, (congrArg Fin.val (he p)).symm⟩
  rw [hmap, ← Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
    (fun i _ j _ => show i ≤ j ↔ e i ≤ e j from e.le_iff_le.symm), Fin.sort_univ, List.ofFn_eq_map]
  rfl

private theorem position_indices_of_pattern {n r a : Nat} (positions : Fin a → Fin r)
    (e : Fin r ↪o Fin n) (labels : Fin a → Fin n)
    (he : ∀ i, e (positions i) = labels i) :
    (List.ofFn fun i => (labels i).val).map
      (List.ofFn fun i => (e i).val).idxOf =
      List.ofFn (fun i => (positions i).val) := by
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun j => (e j).val).idxOf (labels i).val = _
  rw [← he i, List.ofFn_eq_map,
    idxOf_map (fun j => (e j).val) (Fin.val_injective.comp e.injective), List.idxOf_finRange]

private theorem ofFn_cast {a b : Nat} (h : a = b) {X : Type} (f : Fin b → X) :
    List.ofFn (fun i => f (Fin.cast h i)) = List.ofFn f := by
  subst b
  rfl

private def tableAt {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (I : Instance L) (j : Fin I.constraints.length) : Word :=
  let S := templateFrame B rel (w := w) I
  let T := S.tables[j.val]'(by simp [S, templateFrame])
  writeTable ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (fun r => r.map fun a => (number a).val)⟩

private theorem occurrence_at {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (I : Instance L) (j : Fin I.constraints.length) (tail : Word) :
    readOccurrence B number rel symbols (constraintStream symbols I.constraints[j] ++ tail) =
      some (tableAt B number rel w I j, tail) := by
  classical
  let c := I.constraints[j]
  have hk : L.arity c.1 ≤ maxArity L := Finset.le_sup (f := L.arity) (Finset.mem_univ _)
  obtain ⟨r, p, e, Q, hs, hpos, hscope, htable, hrows⟩ :=
    FrameLocalTables.templateFrameRows B rel number symbols w I j (maxArity L) hk
  change p.val.1 = c.1 at hs
  have hp : ∀ i, e (p.val.2 (Fin.cast (congrArg L.arity hs.symm) i)) = c.2 i := by
    intro i
    simpa [c] using hpos (Fin.cast (congrArg L.arity hs.symm) i)
  let positions (i : Fin (L.arity c.1)) := p.val.2 (Fin.cast (congrArg L.arity hs.symm) i)
  have surj : Function.Surjective positions := p.property.comp (Fin.castOrderIso (congrArg L.arity hs.symm)).surjective
  let occ := List.ofFn fun i => (c.2 i).val
  have hocc : ((List.ofFn c.2).flatMap fun i => unary i.val) = occ.flatMap unary := by
    rw [← List.flatMap_map, List.map_ofFn]
    rfl
  have hsorted := scope_sorted_of_pattern positions e surj c.2 hp
  have hpositions := position_indices_of_pattern positions e c.2 hp
  have hpositionList : List.ofFn (fun i => (positions i).val) =
      List.ofFn (fun i => (p.val.2 i).val) := by
    exact ofFn_cast _ (fun i => (p.val.2 i).val)
  have hpattern : unary ((occ.toFinset.sort (· ≤ ·)).length) ++ unary (symbols c.1).val ++
      writeList unary (occ.map (occ.toFinset.sort (· ≤ ·)).idxOf) = patternWord symbols p := by
    rw [hsorted, hpositions, hpositionList]
    simp [patternWord, counted, writeList, hs]
  have hreadSymbol : readUnary
      (unary (symbols c.1).val ++ (unary (L.arity c.1) ++ (occ.flatMap unary ++ tail))) =
        some ((symbols c.1).val, unary (L.arity c.1) ++ (occ.flatMap unary ++ tail)) :=
    readUnary_exact.mpr rfl
  have hreadArity : readUnary (unary (L.arity c.1) ++ (occ.flatMap unary ++ tail)) =
      some (L.arity c.1, occ.flatMap unary ++ tail) := readUnary_exact.mpr rfl
  have hreadScope : readList readUnary (L.arity c.1) (occ.flatMap unary ++ tail) =
      some (occ, tail) := by
    have H := readWrittenList (X := Nat) readUnary unary id occ
      (fun _ _ _ => readUnary_exact.mpr rfl) tail
    simpa [occ] using H
  let S := templateFrame B rel (w := w) I
  have hindex (i : Fin I.numVars) : S.vars.idxOf i = i.val :=
    (congrArg (fun xs : List (Fin I.numVars) => xs.idxOf i) (Fin.sort_univ _)).trans (List.idxOf_finRange i)
  have heq : (S.tables[j.val]'(by simp [S, templateFrame])) = Q :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans htable)
  have htableWord : tableAt B number rel w I j =
      writeList unary (occ.toFinset.sort (· ≤ ·)) ++ rowsWord number (orderedRows Q) := by
    unfold tableAt
    change writeTable ⟨_, _⟩ = _
    rw [heq, hsorted]
    have hm : (Q.scope.sort (· ≤ ·)).map S.vars.idxOf = (List.ofFn fun i => (e i).val) := by
      have hmap := List.map_congr_left (l := Q.scope.sort (· ≤ ·))
        (f := S.vars.idxOf) (g := fun i : Fin I.numVars => i.val) (fun i _ => hindex i)
      exact hmap.trans (by rw [← ofFn_orderEmbedding_sort e Q.scope hscope, List.map_ofFn]; rfl)
    change writeTable ⟨(Q.scope.sort (· ≤ ·)).map S.vars.idxOf, _⟩ = _
    rw [hm]
    simp [writeTable, rowsWord, orderedRows, counted, writeList]
    rfl
  unfold readOccurrence
  change (do
    let (symbol, tail) ← readUnary (constraintStream symbols c ++ tail)
    let (r, tail) ← readUnary tail
    if r ≤ maxArity L then
      let (occurrences, rest) ← readList readUnary r tail
      let table ← convertOccurrence B number rel symbols symbol occurrences
      pure (table, rest)
    else none) = _
  rw [constraintStream, hocc]
  simp only [List.append_assoc, hreadSymbol, Bind.bind, Option.bind_some, hreadArity, ite_eq_left hk, hreadScope]
  change ((convertOccurrence B number rel symbols (symbols c.1).val occ).bind
    fun table => some (table, tail)) = _
  dsimp only [convertOccurrence]
  rw [hpattern, hrows, htableWord]
  rfl

private theorem compile_encode {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (I : Instance L) :
    compileStream B number rel symbols (encodeStream symbols I) =
      true :: frameWord number (templateFrame B rel (w := w) I) := by
  classical
  let S := templateFrame B rel (w := w) I
  have hv : S.vars = List.finRange I.numVars := Fin.sort_univ _
  have hl : S.tables.length = I.constraints.length := List.length_map _
  have hreadTables :
      readList (readOccurrence B number rel symbols) I.constraints.length
        (I.constraints.flatMap (constraintStream symbols)) =
        some (List.ofFn (tableAt B number rel w I), []) := by
    have h := readWrittenList (readOccurrence B number rel symbols) (fun j : Fin I.constraints.length =>
        constraintStream symbols I.constraints[j]) (tableAt B number rel w I)
        (List.finRange I.constraints.length)
        (fun j _ tail => occurrence_at B number rel symbols w I j tail) []
    have hflat : (List.finRange I.constraints.length).flatMap
        (fun j : Fin I.constraints.length => constraintStream symbols I.constraints[j]) =
        I.constraints.flatMap (constraintStream symbols) := by
      have hm : (List.finRange I.constraints.length).map (fun j : Fin I.constraints.length =>
          I.constraints[j]) = I.constraints := List.map_getElem_finRange I.constraints
      exact (List.flatMap_map (fun j : Fin I.constraints.length => I.constraints[j])
        (constraintStream symbols) (List.finRange I.constraints.length)).symm.trans
        (congrArg (List.flatMap (constraintStream symbols)) hm)
    rw [hflat, List.append_nil, List.length_finRange, ← List.ofFn_eq_map] at h
    exact h
  have hnum : readUnary
      (unary I.numVars ++ (unary I.constraints.length ++ I.constraints.flatMap (constraintStream symbols))) =
      some (I.numVars, unary I.constraints.length ++ I.constraints.flatMap (constraintStream symbols)) :=
    readUnary_exact.mpr rfl
  have hcount : readUnary (unary I.constraints.length ++ I.constraints.flatMap (constraintStream symbols)) =
      some (I.constraints.length, I.constraints.flatMap (constraintStream symbols)) := readUnary_exact.mpr rfl
  rw [show encodeStream symbols I = true :: (unary I.numVars ++
    (unary I.constraints.length ++ I.constraints.flatMap (constraintStream symbols))) by
    simp [encodeStream, List.append_assoc]]
  dsimp only [compileStream, Bind.bind]
  simp only [hnum, Option.bind_some, hcount, hreadTables, frameReply, Pure.pure,
    List.cons.injEq, true_and]
  change _ = frameWord number S
  let domain : Word := domainWord number Finset.univ
  let item (T : ExplicitTable S.D) : Word :=
    writeTable ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
      (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val))⟩
  have hvn : S.vars.length = I.numVars := by
    exact (congrArg List.length hv).trans List.length_finRange
  have hitems : (List.ofFn (tableAt B number rel w I)).flatten = S.tables.flatMap item := by
    rw [List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp [hl])
    intro i _ hi
    rw [List.getElem_ofFn, List.getElem_map]
    rfl
  rw [hitems]
  change unary I.numVars ++ (List.replicate I.numVars domain).flatten ++
    unary I.constraints.length ++ S.tables.flatMap item = _
  trans unary S.vars.length ++ (List.replicate S.vars.length domain).flatten ++
    unary S.tables.length ++ S.tables.flatMap item
  · exact congrArg₂ (fun n t => unary n ++ (List.replicate n domain).flatten ++ unary t ++
      S.tables.flatMap item) hvn.symm hl.symm
  rw [frameWord_eq]
  dsimp only
  have hd : ∀ x, (S.values x).map Subtype.val =
      (Finset.univ : Finset B.Carrier).sort (· ≤ ·) := values_sorted S
  simp only [hd]
  have hdom : S.vars.flatMap (fun _ => domain) = (List.replicate S.vars.length domain).flatten := by
    rw [List.flatMap_def, List.map_const']
  rw [← hdom]
  simp [domain, domainWord, domainTokens, tokens, counted, item, writeTable, writeList,
    List.flatMap_map, List.append_assoc]

theorem compile_decode {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier) (input : Word) :
    compileStream B number rel symbols (decodeStream symbols input).2 =
      externalFrame B number w rel symbols input := by
  cases h : decodeInstance symbols input with
  | none => simp [decodeStream, h, compileStream, FrameEncodingSpec.externalFrame, frameReply]
  | some I =>
    simpa [decodeStream, h, FrameEncodingSpec.externalFrame, frameReply] using
      compile_encode B number rel symbols w I

end ExternalStreamCompilation

end ExternalDecoding

section ExternalScope

namespace ExternalStreamCompilation

open Turing Function
open FrameWordScansSpec (ProgramRuns)
open TimeModelSpec (Word)

/-- Each active slot is a unary counter. The control stores the set of slots
with a strictly smaller input identifier for every slot that has expired. -/
@[ext] structure CountdownState (r : Nat) where
  seen : Finset (Fin r)
  emptySlots : Finset (Fin r)
  earlier : Fin r → Finset (Fin r)
  deriving Fintype

variable {K Label : Type} [DecidableEq K] {r : Nat}

abbrev CountdownStatement (K Label : Type) (r : Nat) :=
  TM2.Stmt (fun _ : K => Bool) Label (CountdownState r)

private def popSlot (i : Fin r) (s : CountdownState r) (b : Option Bool) : CountdownState r :=
  if b.isSome then s else { s with emptySlots := insert i s.emptySlots }

private def popSlots (port : Fin r ↪ K) (finish : CountdownStatement K Label r) :
    List (Fin r) → CountdownStatement K Label r
  | [] => finish
  | i :: is => .pop (port i) (popSlot i) (popSlots port finish is)

private def afterSlots (port : Fin r ↪ K) (slots : List (Fin r)) (stk : K → Word) :
    K → Word :=
  fun k => if k ∈ slots.map port then (stk k).tail else stk k

private theorem afterSlots_cons (port : Fin r ↪ K) (i : Fin r) (is : List (Fin r))
    (h : i ∉ is) (stk : K → Word) :
    afterSlots port is (update stk (port i) (stk (port i)).tail) =
    afterSlots port (i :: is) stk := by
  funext k
  by_cases hk : k = port i
  · subst k
    have hn : port i ∉ is.map port := by simpa using h
    simp [afterSlots, hn]
  · simp [afterSlots, hk]

private theorem emptySlots_cons (port : Fin r ↪ K) (i : Fin r) (is : List (Fin r))
    (h : i ∉ is) (stk : K → Word) (s : CountdownState r) :
    (popSlot i s (stk (port i)).head?).emptySlots ∪
      (is.toFinset.filter (fun j => (update stk (port i) (stk (port i)).tail) (port j) = [])) =
    s.emptySlots ∪ ((i :: is).toFinset.filter (fun j => stk (port j) = [])) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
  by_cases hj : j = i
  · subst j
    cases stk (port i) <;> simp [popSlot, h]
  · cases stk (port i) <;> simp [popSlot, hj]

private theorem popSlots_stepAux (port : Fin r ↪ K) (finish : CountdownStatement K Label r)
    (slots : List (Fin r)) (h : slots.Nodup) (s : CountdownState r) (stk : K → Word) :
    TM2.stepAux (popSlots port finish slots) s stk =
      TM2.stepAux finish
        {s with emptySlots := s.emptySlots ∪ (slots.toFinset.filter (fun j => stk (port j) = []))}
        (afterSlots port slots stk) := by
  induction slots generalizing stk s with
  | nil =>
    cases s
    simp [popSlots, List.toFinset_nil]
    rfl
  | cons i is ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    simp only [popSlots, TM2.stepAux]
    rw [ih ht, afterSlots_cons _ _ _ hn]
    apply congrArg (fun state => TM2.stepAux finish state _)
    apply CountdownState.ext
    · unfold popSlot; split <;> rfl
    · exact emptySlots_cons port i is hn stk s
    · unfold popSlot; split <;> rfl

private def settle (s : CountdownState r) : CountdownState r where
  earlier i := if i ∈ s.emptySlots \ s.seen then s.seen else s.earlier i
  seen := s.seen ∪ s.emptySlots
  emptySlots := ∅

/-- A round is one TM2 step with a fixed number of pops, determined by the
number of occurrence positions, which is bounded by the template arity. -/
def countdown (port : Fin r ↪ K) (loop finish : Label) : CountdownStatement K Label r :=
  .load (fun s => { s with emptySlots := ∅ })
    (popSlots port
      (.load settle (.goto fun s => if s.seen = Finset.univ then finish else loop))
      (List.finRange r))

private def expired (values : Fin r → Nat) (n : Nat) : Finset (Fin r) :=
  Finset.univ.filter (fun i => values i < n)

def precedes (values : Fin r → Nat) (i : Fin r) : Finset (Fin r) :=
  expired values (values i)

private def scanState (values : Fin r → Nat) (n : Nat) : CountdownState r where
  seen := expired values n
  emptySlots := ∅
  earlier i := if values i < n then precedes values i else ∅

private noncomputable def scanStack (port : Fin r ↪ K) (stock : K → Word)
    (values : Fin r → Nat) (n : Nat) : K → Word := fun k =>
  if h : ∃ i, port i = k then List.replicate (values h.choose - n) true else stock k

@[simp] private theorem scanStack_port (port : Fin r ↪ K) (stock : K → Word)
    (values : Fin r → Nat) (n : Nat) (i : Fin r) :
    scanStack port stock values n (port i) = List.replicate (values i - n) true := by
  unfold scanStack
  split
  · rename_i h
    rw [port.injective h.choose_spec]
  · exact False.elim (by expose_names; exact ‹¬ ∃ j, port j = port i› ⟨i, rfl⟩)

@[simp] private theorem scanStack_nonport {port : Fin r ↪ K} (stock : K → Word)
    (values : Fin r → Nat) (n : Nat) (k : K) (h : ¬ ∃ i, port i = k) :
    scanStack port stock values n k = stock k := by simp [scanStack, h]

private theorem scanStack_next (port : Fin r ↪ K) (stock : K → Word)
    (values : Fin r → Nat) (n : Nat) :
    afterSlots port (List.finRange r) (scanStack port stock values n) =
      scanStack port stock values (n + 1) := by
  funext k
  by_cases h : ∃ i, port i = k
  · obtain ⟨i, rfl⟩ := h
    simp [afterSlots, List.tail_replicate, Nat.sub_sub]
  · have hm : k ∉ (List.finRange r).map port := by simp [h]
    simp [afterSlots, hm, h]

private theorem scanState_next (port : Fin r ↪ K) (stock : K → Word)
    (values : Fin r → Nat) (n : Nat) :
    settle { scanState values n with emptySlots :=
      (List.finRange r).toFinset.filter (fun j => scanStack port stock values n (port j) = []) } =
    scanState values (n + 1) := by
  have hy (j : Fin r) : scanStack port stock values n (port j) = [] ↔ values j ≤ n := by
    rw [scanStack_port, List.replicate_eq_nil_iff, Nat.sub_eq_zero_iff_le]
  apply CountdownState.ext
  · ext i
    simp [scanState, settle, expired]
    omega
  · rfl
  · funext i
    simp only [scanState, settle, expired, Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset,
      List.mem_finRange, Finset.mem_univ, true_and, hy]
    by_cases hi : values i < n
    · simp [hi, show values i < n + 1 by omega]
    · by_cases he : values i = n
      · simp [he, precedes, expired]
      · simp [hi, show ¬ values i ≤ n by omega, show ¬ values i < n + 1 by omega]

private theorem countdown_step (code : Label → CountdownStatement K Label r)
    (port : Fin r ↪ K) (loop finish : Label) (hcode : code loop = countdown port loop finish)
    (stock : K → Word) (values : Fin r → Nat) (n : Nat) :
    TM2.step code ⟨some loop, scanState values n, scanStack port stock values n⟩ =
      some ⟨some (if expired values (n + 1) = Finset.univ then finish else loop),
        scanState values (n + 1), scanStack port stock values (n + 1)⟩ := by
  change some (TM2.stepAux (code loop) _ _) = _
  rw [hcode]
  simp only [countdown, TM2.stepAux]
  rw [popSlots_stepAux _ _ _ (List.nodup_finRange _), scanStack_next]
  simp only [scanState, Finset.empty_union]
  let emptySlots := (List.finRange r).toFinset.filter (fun j => scanStack port stock values n (port j) = [])
  let state := settle { scanState values n with emptySlots := emptySlots }
  change some (⟨some (if state.seen = Finset.univ then finish else loop), state, _⟩ :
    TM2.Cfg (fun _ : K => Bool) Label (CountdownState r)) = _
  rw [show state = scanState values (n + 1) from scanState_next _ _ _ _]
  rfl

/-- Complete the countdown from any stage. The bound is the number of unary
rounds in the longest slot. No stack outside the slot ports is modified. -/
theorem countdown_runs (code : Label → CountdownStatement K Label r)
    (port : Fin r ↪ K) (loop finish : Label) (hcode : code loop = countdown port loop finish)
    (stock : K → Word) (values : Fin r → Nat) (bound : Nat)
    (hbound : ∀ i, values i ≤ bound) :
    ProgramRuns code ⟨some loop, scanState values 0, scanStack port stock values 0⟩
      ⟨some finish, ⟨Finset.univ, ∅, precedes values⟩, scanStack port stock (fun _ => 0) 0⟩
      (bound + 1) := by
  have hdone (n : Nat) (hs : expired values n = Finset.univ) :
      scanState values n = ⟨Finset.univ, ∅, precedes values⟩ ∧
      scanStack port stock values n = scanStack port stock (fun _ => 0) 0 := by
    have hi (i : Fin r) : values i < n := by
      have hi : i ∈ expired values n := hs.symm ▸ Finset.mem_univ i
      simpa [expired] using hi
    constructor
    · simp [scanState, hs, hi]
    · funext k
      by_cases hk : ∃ i, port i = k
      · obtain ⟨i, rfl⟩ := hk
        simp [(hi i).le]
      · simp [hk]
  have hrun (remaining n : Nat) (hsize : ∀ i, values i < n + remaining + 1) :
      ProgramRuns code ⟨some loop, scanState values n, scanStack port stock values n⟩
        ⟨some finish, ⟨Finset.univ, ∅, precedes values⟩, scanStack port stock (fun _ => 0) 0⟩
        (remaining + 1) := by
    induction remaining generalizing n with
    | zero =>
      have he : expired values (n + 1) = Finset.univ :=
        Finset.eq_univ_of_forall fun i => by simpa [expired] using hsize i
      have ⟨hs, hk⟩ := hdone _ he
      have hp := countdown_step code port loop finish hcode stock values n
      rw [ite_eq_left he, hs, hk] at hp
      exact ProgramRuns.one hp
    | succ remaining ih =>
      have hp := countdown_step code port loop finish hcode stock values n
      by_cases he : expired values (n + 1) = Finset.univ
      · have ⟨hs, hk⟩ := hdone _ he
        rw [ite_eq_left he, hs, hk] at hp
        exact (ProgramRuns.one hp).mono (by omega)
      · rw [ite_eq_right he] at hp
        have run := ih (n + 1) (fun i => by have hh := hsize i; omega)
        exact ((ProgramRuns.one hp).append run).mono (by omega)
  exact hrun bound 0 (fun i => by have hi := hbound i; omega)

private def insertDistinct {X : Type} (lt : X → X → Prop) [DecidableRel lt] (x : X) :
    List X → List X
  | [] => [x]
  | y :: ys =>
    if lt x y then x :: y :: ys
    else if lt y x then y :: insertDistinct lt x ys else y :: ys

/-- Choose one representative for each identifier, in increasing order.
Only occurrence positions and their finite comparison data are inspected. -/
def representativeSlots {r : Nat} (earlier : Fin r → Finset (Fin r)) : List (Fin r) :=
  (List.finRange r).foldr (insertDistinct (fun i j => i ∈ earlier j)) []

/-- Encode each input occurrence by its zero-based coordinate on the
scope. Equality of the comparison data identifies equal identifiers. -/
def patternPositions {r : Nat} (earlier : Fin r → Finset (Fin r)) : List Nat :=
  let keys := (representativeSlots earlier).map earlier
  List.ofFn fun i => keys.idxOf (earlier i)

private theorem precedes_eq_iff {r : Nat} (values : Fin r → Nat) (i j : Fin r) :
    precedes values i = precedes values j ↔ values i = values j := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hi : i ∈ precedes values j := by simp [precedes, expired, hlt]
      rw [← h] at hi
      simp [precedes, expired] at hi
    · have hj : j ∈ precedes values i := by simp [precedes, expired, hgt]
      rw [h] at hj
      simp [precedes, expired] at hj
  · intro h
    simp only [precedes, h]

private theorem map_insertDistinct {r : Nat} (values : Fin r → Nat) (i : Fin r)
    (slots : List (Fin r)) :
    (insertDistinct (fun a b => a ∈ precedes values b) i slots).map values =
      insertDistinct (· < ·) (values i) (slots.map values) := by
  induction slots with
  | nil => rfl
  | cons j slots ih =>
    have hp (a b : Fin r) : a ∈ precedes values b ↔ values a < values b := by
      simp [precedes, expired]
    rw [insertDistinct, List.map_cons, insertDistinct]
    by_cases h₁ : values i < values j
    · simp [h₁, hp i j]
    · by_cases h₂ : values j < values i <;>
        simp [h₁, h₂, hp i j, hp j i, ih]

private theorem insertDistinct_mem (v y : Nat) (values : List Nat) :
    y ∈ insertDistinct (· < ·) v values ↔ y = v ∨ y ∈ values := by
  induction values with
  | nil => simp [insertDistinct]
  | cons x xs ih =>
    simp only [insertDistinct, List.mem_cons]
    split
    · simp
    · rename_i h₁
      split
      · simp only [List.mem_cons, ih, or_left_comm]
      · rename_i h₂
        have he : v = x := by omega
        simp [he]

private theorem insertDistinct_sorted (v : Nat) (values : List Nat)
    (hs : values.Pairwise (· < ·)) :
    (insertDistinct (· < ·) v values).Pairwise (· < ·) := by
  induction values with
  | nil => simp [insertDistinct]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    simp only [insertDistinct]
    split
    · rename_i hlt
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hlt
        · exact hlt.trans (hx y hy), hs⟩
    · split
      · rename_i hlt
        exact List.pairwise_cons.mpr ⟨fun y hy => by
          rcases (insertDistinct_mem v y xs).mp hy with rfl | hy
          · exact hlt
          · exact hx y hy, ih hxs⟩
      · exact hs

private theorem foldDistinct_sorted (values : List Nat) :
    (values.foldr (insertDistinct (· < ·)) []).Pairwise (· < ·) := by
  induction values with
  | nil => simp
  | cons x xs ih => exact insertDistinct_sorted x _ ih

private theorem foldDistinct_mem (values : List Nat) (x : Nat) :
    x ∈ values.foldr (insertDistinct (· < ·)) [] ↔ x ∈ values := by
  induction values with
  | nil => rfl
  | cons y ys ih => simp [insertDistinct_mem, ih]

private theorem map_foldSlots {r : Nat} (values : Fin r → Nat) (slots : List (Fin r)) :
    (slots.foldr (insertDistinct (fun a b => a ∈ precedes values b)) []).map values =
      (slots.map values).foldr (insertDistinct (· < ·)) [] := by
  induction slots with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.map_cons, map_insertDistinct, ih]

/-- The representatives give the sorted scope and the finite positions
give the same pattern indices as direct ranking in that scope. -/
theorem representativeSlots_correct {r : Nat} (values : Fin r → Nat) :
    let scope := (List.ofFn values).toFinset.sort (· ≤ ·)
    (representativeSlots (precedes values)).map values = scope ∧
      patternPositions (precedes values) = (List.ofFn values).map scope.idxOf := by
  dsimp only
  have hscope : (representativeSlots (precedes values)).map values =
      (List.ofFn values).toFinset.sort (· ≤ ·) := by
    rw [representativeSlots, map_foldSlots, ← List.ofFn_eq_map]
    exact (foldDistinct_sorted _).sortedLT.eq_of_mem_iff
      (((List.ofFn values).toFinset).sortedLT_sort) (by
        intro a
        simpa only [Finset.mem_sort, List.mem_toFinset] using foldDistinct_mem (List.ofFn values) a)
  refine ⟨hscope, ?_⟩
  rw [← hscope, patternPositions, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  let slots := representativeSlots (precedes values)
  change (slots.map (precedes values)).idxOf (precedes values i) =
    (slots.map values).idxOf (values i)
  generalize slots = selected
  induction selected with
  | nil => rfl
  | cons j js ih =>
    by_cases h : values j = values i
    · have hp := (precedes_eq_iff values j i).mpr h
      simp [h, hp]
    · have hp : precedes values j ≠ precedes values i :=
        fun H => h ((precedes_eq_iff values j i).mp H)
      simp only [List.map_cons, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ hp, ih]

end ExternalStreamCompilation

end ExternalScope

section RankComparison

open FiniteDecisionSpec TimeModelSpec
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace RankSummary


variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

def tableBound (d k : Nat) : Nat :=
  (k + 1) * (k * d + 1) * (d ^ k + 1)

private theorem maxFold_le {X : Type*} (f : X → Nat) (xs : List X) {b : Nat}
    (h : ∀ x ∈ xs, f x ≤ b) :
    xs.foldr (fun x n => max (f x) n) 0 ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le b
  | cons x xs ih =>
    exact max_le (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem rankBound {w : (Fin m → A) → A} (S : Frame.{u,0} w) {k : Nat}
    (h : arityBounded k S) : S.maximumSize ≤ Fintype.card A ∧
      S.tableRank k < tableBound (Fintype.card A) k := by
  have hcard (x : S.Variable) : (S.domains x).card ≤ Fintype.card A := by
    simpa using Finset.card_le_univ (S.domains x)
  have pos : 0 < tableBound (Fintype.card A) k :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  refine ⟨Finset.sup_le (fun x _ => hcard x), ?_⟩
  apply (Nat.le_sub_one_iff_lt pos).mp
  apply maxFold_le
  intro T hT
  apply (Nat.le_sub_one_iff_lt pos).mpr
  exact ExplicitCSPTables.rank_bound (Fintype.card A) k T
    (fun x => by simpa using hcard x) (h T hT)

/-- Ranks use two self-delimiting unary fields, with an empty word reserved
for a malformed frame. -/
def encode (r : Nat × Nat) : Word := unary r.1 ++ unary r.2

def decode (input : Word) : Option (Nat × Nat) := do
  let (a, tail) ← readUnary input
  let (b, []) ← readUnary tail | none
  pure (a, b)

@[simp] theorem decode_encode (r : Nat × Nat) : decode (encode r) = some r := by
  have ha : readUnary (unary r.1 ++ unary r.2) = some (r.1, unary r.2) :=
    readUnary_exact.mpr rfl
  have hb : readUnary (unary r.2) = some (r.2, []) :=
    readUnary_exact.mpr (by simp)
  simp [decode, encode, ha, hb]

@[simp] theorem decode_empty : decode [] = none := rfl

def frame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) : Word :=
  ((parseFrame number w k input).map (fun S => encode (S.rank k))).getD []

theorem frame_length (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) :
    (frame number w k input).length ≤ Fintype.card A + tableBound (Fintype.card A) k + 1 := by
  cases hp : parseFrame number w k input with
  | none => simp [frame, hp]
  | some S =>
    obtain ⟨ha, hb⟩ := rankBound S ((parseExact (w := w) number k input S hp).2)
    simp [frame, hp, encode, Frame.rank, unary] 
    omega

def limit (d k : Nat) : Nat := 3 * (d + tableBound d k + 1) + 2

/-- Interpret two summaries of the same fixed carrier and arity. -/
def compareRanks (d k : Nat) (input : Word) : Word :=
  decisionBit <|
    if input.length ≤ limit d k then
      match input with
      | true :: rest =>
        match FrameWordScansSpec.readSeparatePair rest with
        | some (left, right) =>
          match decode left, decode right with
          | some l, some r => decide (RankLess l r)
          | _, _ => false
        | none => false
      | _ => false
    else false

theorem compareRanks_outside (d k : Nat) (input : Word) (h : limit d k < input.length) :
    compareRanks d k input = [false] := by
  simp [compareRanks, TimeModelSpec.decisionBit, Nat.not_le_of_gt h]

def summarizePair (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    Option (Word × Word) → Option (Word × Word) :=
  Option.map fun (left, right) => (frame number w k left, frame number w k right)

theorem rankFrame_eq_compareRanks (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : Word) :
    rankFrame number w k input =
      compareRanks (Fintype.card A) k (optionalPair (summarizePair number w k (unpairWords input))) := by
  cases h : unpairWords input with
  | none => simp [FrameEncodingSpec.rankFrame, h, compareRanks, summarizePair, TimeModelSpec.optionalPair, TimeModelSpec.decisionBit]
  | some p =>
    rcases p with ⟨x, y⟩
    let r := frame number w k x
    let s := frame number w k y
    have bound :
        (true :: separatePair (r, s)).length ≤ limit (Fintype.card A) k := by
      simp only [List.length_cons, separatePair_length, limit]
      have hx : r.length ≤ _ := frame_length number w k x
      have hy : s.length ≤ _ := frame_length number w k y
      omega
    have ep : FrameWordScansSpec.readSeparatePair (separatePair (r, s)) = some (r, s) :=
      (FrameWordScans.separatePairCodec _ _ _).mpr rfl
    change _ = compareRanks _ _ (true :: separatePair (r, s))
    simp only [compareRanks, bound, ite_true, ep]
    cases hx : parseFrame number w k x <;> cases hy : parseFrame number w k y <;>
      simp [FrameEncodingSpec.rankFrame, h, r, s, frame, hx, hy, TimeModelSpec.decisionBit]


section FiniteLookup

open Turing
open FrameWordScansSpec (Instruction Config Runs machine)
open private ShortWord shortWord_finite collect extend extend_collect from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

private abbrev LookupLabel (bound : Nat) := Option (ShortWord bound) ⊕ (Bool ⊕ Unit)

private def lookupCode (bound : Nat) (f : Word → Bool) (fallback : Bool) :
    LookupLabel bound → Instruction Bool (LookupLabel bound)
  | .inl seen => .pop false fun
    | some bit => .inl (extend seen bit)
    | none => .inr (.inl ((seen.map fun x => f x.val).getD fallback))
  | .inr (.inl b) => .push true b (.inr (.inr ()))
  | .inr (.inr ()) => .stop

private def lookupMemory (input output : Word) : Bool → Word
  | false => input
  | true => output

@[simp] private theorem lookup_update_input (i o w : Word) :
    Function.update (lookupMemory i o) false w = lookupMemory w o := by
  funext b
  cases b <;> rfl

@[simp] private theorem lookup_update_output (i o w : Word) :
    Function.update (lookupMemory i o) true w = lookupMemory i w := by
  funext b
  cases b <;> rfl

private theorem lookupRuns (bound : Nat) (f : Word → Bool) (fallback : Bool)
    (outside : ∀ input, bound < input.length → f input = fallback)
    (rest seen : Word) (state : Option Bool) :
    Runs (lookupCode bound f fallback)
      ⟨some (.inl (collect bound seen)), state, lookupMemory rest []⟩
      ⟨none, none, lookupMemory [] [f (seen ++ rest)]⟩ (rest.length + 3) := by
  induction rest generalizing seen state with
  | nil =>
    have h : ((collect bound seen).unattach.map f).getD fallback = f seen := by
      by_cases hb : seen.length ≤ bound
      · simp [collect, hb]
      · simp [collect, hb, outside _ (by omega : bound < seen.length)]
    simp only [List.append_nil, List.length_nil, Nat.zero_add]
    apply Runs.append (m := 1) (n := 2) (b := ⟨some (.inr (.inl (f seen))), none, lookupMemory [] []⟩)
    · apply FrameWordScansSpec.Runs.one
      simp [FrameWordScansSpec.compile, lookupCode, lookupMemory, h]
    · apply Runs.append (m := 1) (n := 1) (b := ⟨some (.inr (.inr ())), none, lookupMemory [] [f seen]⟩)
      · apply FrameWordScansSpec.Runs.one
        simp [FrameWordScansSpec.compile, lookupCode, lookupMemory]
      · exact FrameWordScansSpec.Runs.one rfl
  | cons bit rest ih =>
    have h : Runs (lookupCode bound f fallback)
        ⟨some (.inl (collect bound seen)), state, lookupMemory (bit :: rest) []⟩
        ⟨some (.inl (collect bound (seen ++ [bit]))), some bit, lookupMemory rest []⟩ 1 := by
      apply FrameWordScansSpec.Runs.one
      simp [FrameWordScansSpec.compile, lookupCode, lookupMemory, extend_collect]
    simpa [List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      (FrameWordScansSpec.Runs.append h (ih (seen ++ [bit]) (some bit)))

/-- A finite dictionary whose value is constant on long arguments gives a
linear-time Boolean transducer. The oversized branch still reads its input. -/
theorem finiteBitPolyTime (bound : Nat) (f : Word → Bool) (fallback : Bool)
    (outside : ∀ input, bound < input.length → f input = fallback) :
    polyTime id id (fun input => [f input]) := by
  let : Finite (ShortWord bound) := shortWord_finite bound
  let : Fintype (ShortWord bound) := Fintype.ofFinite _
  let code := lookupCode bound f fallback
  refine FrameWordScans.machineTime code false true (.inl (collect bound [])) (Polynomial.X + 3)
    (fun input => [f input]) ?_
  intro input
  change Word at input
  have h := lookupRuns bound f fallback outside input [] none
  change Runs code ⟨some (.inl (collect bound [])), none, _⟩ ⟨none, none, _⟩ _
  have hin : (fun k : Bool => if k = false then input else []) = lookupMemory input [] := by
    funext k
    cases k <;> rfl
  have hout : (fun k : Bool => if k = true then [f input] else []) = lookupMemory [] [f input] := by
    funext k
    cases k <;> rfl
  change Runs code
    ⟨some (.inl (collect bound [])), none, fun k : Bool => if k = false then input else []⟩
    ⟨none, none, fun k : Bool => if k = true then [f input] else []⟩ _
  rw [hin, hout]
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
  change Runs _ _ _ (input.length + 3)
  simpa only [List.nil_append] using h

theorem compareRanks_polyTime (d k : Nat) : polyTime id id (compareRanks d k) := by
  let f := fun x => ((compareRanks d k x).head?).getD false
  have heq : (fun x => [f x]) = compareRanks d k := by
    funext x
    rfl
  rw [← heq]
  apply finiteBitPolyTime (limit d k) f false
  intro x h
  simp [f, compareRanks_outside d k x h]

end FiniteLookup

end RankSummary

end RankComparison

section RawStatistics

open FiniteDecisionSpec FrameEncodingSpec
open scoped BigOperators

namespace RecordStatistics


variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def domainMaximum (R : FrameRecord) : Nat :=
  R.domains.foldr (fun D a => max D.length a) 0

def domainTotal (R : FrameRecord) : Nat := (R.domains.map List.length).sum

def nonemptyRows (R : FrameRecord) : Bool := R.tables.all (fun T => !T.rows.isEmpty)

private theorem domainLengths (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    ((recordOf number S).domains.map List.length) = S.vars.map (fun x => (S.domains x).card) := by
  simp [recordOf, List.map_map, Function.comp_def, Frame.values]

private theorem maxFold_le_iff {X : Type*} (f : X → Nat) (xs : List X) (b : Nat) :
    xs.foldr (fun x n => max (f x) n) 0 ≤ b ↔ ∀ x ∈ xs, f x ≤ b := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, max_le_iff, ih, List.forall_mem_cons]

theorem domainMaximum_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    domainMaximum (recordOf number S) = S.maximumSize := by
  have hh (b : Nat) :
      domainMaximum (recordOf number S) ≤ b ↔ ∀ x, (S.domains x).card ≤ b := by
    unfold domainMaximum
    rw [← List.foldr_map, domainLengths, List.foldr_map, maxFold_le_iff]
    simp [Frame.vars]
  have hm (b : Nat) :
      S.maximumSize ≤ b ↔ ∀ x, (S.domains x).card ≤ b := by
    simp [Frame.maximumSize, Finset.sup_le_iff]
  exact le_antisymm ((hh _).2 ((hm _).1 le_rfl)) ((hm _).2 ((hh _).1 le_rfl))

theorem domainTotal_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    domainTotal (recordOf number S) = S.totalSize := by
  unfold domainTotal Frame.totalSize
  rw [domainLengths, Frame.vars]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

omit [Fintype A] in
private theorem rowCount {V : Type*} [LinearOrder V] {D : V → Finset A}
    (T : ExplicitTable (Domains D)) :
    (ofLex (tableKey T)).2.length = T.rows.card := by
  change ((T.rows.image rowKey).sort (· ≤ ·)).length = T.rows.card
  rw [Finset.length_sort, Finset.card_image_of_injective _ (rowKey_injective T.scope)]

theorem nonemptyRows_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    nonemptyRows (recordOf number S) = S.tables.all (fun T => decide T.rows.Nonempty) := by
  unfold nonemptyRows recordOf
  simp only [List.all_map, Function.comp_def]
  apply List.all_congr rfl
  intro T
  rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq, Bool.eq_false_iff]
  have hz := List.isEmpty_iff_length_eq_zero (l :=
    (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val)))
  rw [List.length_map, rowCount] at hz
  exact (not_congr hz).trans Finset.card_ne_zero


@[simp] theorem tablesEmpty_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (recordOf number S).tables.isEmpty = S.tables.isEmpty := by
  simp [recordOf]

/-- A raw frame's base case depends only on the displayed domain sizes and
whether the table list and its individual row lists are empty. -/
def baseCase (R : FrameRecord) : Option Bool :=
  if R.tables.isEmpty then some true
  else if domainMaximum R ≤ 1 then some (nonemptyRows R)
  else none

theorem baseCase_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    baseCase (recordOf number S) = S.baseCase := by
  simp only [baseCase, Frame.baseCase, tablesEmpty_recordOf, domainMaximum_recordOf,
    nonemptyRows_recordOf]

def tableMaximum (number : A ≃ Fin (Fintype.card A)) (k : Nat) (R : FrameRecord) : Nat :=
  R.tables.foldr (fun T a => max (ExplicitCSPTablesSpec.rank (Fintype.card A) k
    (tableOf number R T)) a) 0

def rank (number : A ≃ Fin (Fintype.card A)) (k : Nat) (R : FrameRecord) : Nat × Nat :=
  (domainMaximum R, tableMaximum number k R)

theorem rank_restore (number : A ≃ Fin (Fintype.card A)) (k : Nat) (R : FrameRecord)
    (S : Frame.{u,0} w) (h : restore number w k R = some S) : rank number k R = S.rank k := by
  have he := (restore_shape number k R S h).1
  have rankD : domainMaximum R = S.maximumSize := he ▸ domainMaximum_recordOf number S
  have rankT : tableMaximum number k R = S.tableRank k := by
    unfold restore at h
    split at h
    · split at h
      · dsimp only at h
        split at h
        · injection h with hs
          subst S
          simp [tableMaximum, Frame.tableRank, List.foldr_map]
        · contradiction
      · contradiction
    · contradiction
  rw [rank, Frame.rank, rankD, rankT]

theorem recordOf_parse (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word)
    (S : Frame.{u,0} w) (h : parseFrame number w k input = some S) :
    readRecord input = some (recordOf number S) := by
  rw [← (parseExact (w := w) number k input S h).1]
  exact recordRoundTrip.1 _

end RecordStatistics

end RawStatistics


section ExternalDomainEmission

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary readUnary polyTime)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

/-- Replace the declared variable count prefix by that prefix followed by
one full-domain record per variable. The already converted table stream
is copied verbatim. The empty word is the rejection response. -/
def attachDomains (domain : Word) : Word → Word
  | true :: input =>
    match readUnary input with
    | none => []
    | some (n, suffix) => true ::
      (unary n ++ (List.replicate n domain).flatten ++ suffix)
  | _ => []

private inductive DomainPort
  | input | count | reversed | output
  deriving Fintype, DecidableEq

private inductive DomainLabel
  | enter | read | domains | append | finish | clearInput | clearCount | clearReversed | done
  deriving Fintype, DecidableEq

private abbrev DomainStmt := TM2.Stmt (fun _ : DomainPort => Bool) DomainLabel (Option Bool)

private abbrev DomainCfg := TM2.Cfg (fun _ : DomainPort => Bool) DomainLabel (Option Bool)

private def domainJump (l : DomainLabel) : DomainStmt := .goto fun _ => l

private def domainEmit (k : DomainPort) (w : Word) (next : DomainStmt) : DomainStmt :=
  w.foldr (fun b stmt => .push k (fun _ => b) stmt) next

private def domainTransfer (src dst : DomainPort) (loop next : DomainLabel) : DomainStmt :=
  .pop src (fun _ b => b)
    (.branch Option.isSome (.push dst (fun b => b.getD false) (domainJump loop))
      (domainJump next))

private def domainClear (src : DomainPort) (loop next : DomainLabel) : DomainStmt :=
  .pop src (fun _ b => b) (.branch Option.isSome (domainJump loop) (domainJump next))

private def domainCode (domain : Word) : DomainLabel → DomainStmt
  | .enter => .pop .input (fun _ b => b)
      (.branch (· == some true) (.push .reversed (fun _ => true) (domainJump .read))
        (domainJump .clearInput))
  | .read => .pop .input (fun _ b => b)
      (.branch (· == some true)
        (.push .count (fun _ => true) (.push .reversed (fun _ => true) (domainJump .read)))
        (.branch Option.isSome (.push .reversed (fun _ => false) (domainJump .domains))
          (domainJump .clearCount)))
  | .domains => .pop .count (fun _ b => b)
      (.branch Option.isSome (domainEmit .reversed domain (domainJump .domains))
        (domainJump .append))
  | .append => domainTransfer .input .reversed .append .finish
  | .finish => domainTransfer .reversed .output .finish .done
  | .clearInput => domainClear .input .clearInput .clearCount
  | .clearCount => domainClear .count .clearCount .clearReversed
  | .clearReversed => domainClear .reversed .clearReversed .done
  | .done => .load (fun _ => none) .halt

private def domainStock (input count rev output : Word) : DomainPort → Word
  | .input => input
  | .count => count
  | .reversed => rev
  | .output => output

private def domainCfg (l : Option DomainLabel) (reg : Option Bool)
    (input count rev output : Word) : DomainCfg :=
  ⟨l, reg, domainStock input count rev output⟩

@[simp] private theorem domainUpdateInput (a b c d x : Word) :
    update (domainStock a b c d) .input x = domainStock x b c d := by
  funext k
  cases k <;> rfl

@[simp] private theorem domainUpdateCount (a b c d x : Word) :
    update (domainStock a b c d) .count x = domainStock a x c d := by
  funext k
  cases k <;> rfl

@[simp] private theorem domainUpdateReverse (a b c d x : Word) :
    update (domainStock a b c d) .reversed x = domainStock a b x d := by
  funext k
  cases k <;> rfl

@[simp] private theorem domainUpdateOutput (a b c d x : Word) :
    update (domainStock a b c d) .output x = domainStock a b c x := by
  funext k
  cases k <;> rfl

private theorem domainEmit_steps (w a b c d : Word) (reg : Option Bool) (next : DomainStmt) :
    TM2.stepAux (domainEmit .reversed w next) reg (domainStock a b c d) =
      TM2.stepAux next reg (domainStock a b (w.reverse ++ c) d) := by
  induction w generalizing c with
  | nil => simp [domainEmit]
  | cons x xs ih =>
    simp only [domainEmit, List.foldr_cons, TM2.stepAux, domainUpdateReverse]
    change TM2.stepAux (domainEmit .reversed xs next) reg (domainStock a b (x :: c) d) = _
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

local macro "domain_step" : tactic =>
  `(tactic| (apply ProgramRuns.one; simp [TM2.step, TM2.stepAux, domainCfg, domainCode, domainClear, domainTransfer,
      domainJump, domainStock, List.replicate_succ]))

private theorem domainRepetition (domain a rev : Word) (n : Nat) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .domains) reg a (List.replicate n true) rev [])
      (domainCfg (some .append) none a [] ((List.replicate n domain).flatten.reverse ++ rev) [])
      (n + 1) := by
  induction n generalizing rev reg with
  | zero => domain_step
  | succ n ih =>
    have one : ProgramRuns (domainCode domain)
        (domainCfg (some .domains) reg a (List.replicate (n + 1) true) rev [])
        (domainCfg (some .domains) (some true) a (List.replicate n true)
          (domain.reverse ++ rev) []) 1 := by
      apply ProgramRuns.one
      simp [TM2.step, TM2.stepAux, domainCfg, domainCode, domainJump,
        domainStock, List.replicate_succ, domainEmit_steps]
    simpa [List.replicate_succ, List.reverse_append, List.append_assoc, Nat.add_comm 1]
      using one.append (ih (domain.reverse ++ rev) (some true))

private theorem domainTransferInput (domain input rev : Word) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .append) reg input [] rev [])
      (domainCfg (some .finish) none [] [] (input.reverse ++ rev) []) (input.length + 1) := by
  induction input generalizing rev reg with
  | nil => domain_step
  | cons x xs ih =>
    have one : ProgramRuns (domainCode domain) (domainCfg (some .append) reg (x :: xs) [] rev [])
        (domainCfg (some .append) (some x) xs [] (x :: rev) []) 1 := by
      domain_step
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1]
      using one.append (ih (x :: rev) (some x))

private theorem domainTransferOutput (domain rev out : Word) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .finish) reg [] [] rev out)
      (domainCfg (some .done) none [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out reg with
  | nil => domain_step
  | cons x xs ih =>
    have one : ProgramRuns (domainCode domain) (domainCfg (some .finish) reg [] [] (x :: xs) out)
        (domainCfg (some .finish) (some x) [] [] xs (x :: out)) 1 := by
      domain_step
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using
      one.append (ih (x :: out) (some x))

private theorem domainClearInput (domain a b c : Word) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .clearInput) reg a b c [])
      (domainCfg (some .clearCount) none [] b c []) (a.length + 1) := by
  induction a generalizing reg with
  | nil => domain_step
  | cons x xs ih =>
    have one : ProgramRuns (domainCode domain) (domainCfg (some .clearInput) reg (x :: xs) b c [])
        (domainCfg (some .clearInput) (some x) xs b c []) 1 := by domain_step
    simpa [Nat.add_comm 1] using one.append (ih (some x))

private theorem domainClearCount (domain b c : Word) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .clearCount) reg [] b c [])
      (domainCfg (some .clearReversed) none [] [] c []) (b.length + 1) := by
  induction b generalizing reg with
  | nil => domain_step
  | cons x xs ih =>
    have one : ProgramRuns (domainCode domain) (domainCfg (some .clearCount) reg [] (x :: xs) c [])
        (domainCfg (some .clearCount) (some x) [] xs c []) 1 := by domain_step
    simpa [Nat.add_comm 1] using one.append (ih (some x))

private theorem domainClearReverse (domain c : Word) (reg : Option Bool) :
    ProgramRuns (domainCode domain) (domainCfg (some .clearReversed) reg [] [] c [])
      (domainCfg (some .done) none [] [] [] []) (c.length + 1) := by
  induction c generalizing reg with
  | nil => domain_step
  | cons x xs ih =>
    have one : ProgramRuns (domainCode domain) (domainCfg (some .clearReversed) reg [] [] (x :: xs) [])
        (domainCfg (some .clearReversed) (some x) [] [] xs []) 1 := by domain_step
    simpa [Nat.add_comm 1] using one.append (ih (some x))

private def domainResult (domain : Word) (saved : Nat) (input : Word) : Word :=
  match readUnary input with
  | none => []
  | some (n, tail) => true :: (unary (saved + n) ++
      (List.replicate (saved + n) domain).flatten ++ tail)

private theorem domainResult_step (d : Word) (n : Nat) (input : Word) :
    domainResult d (n + 1) input = domainResult d n (true :: input) := by
  cases h : readUnary input with
  | none => simp [domainResult, readUnary, h]
  | some p =>
    obtain ⟨j, tail⟩ := p
    simp [domainResult, readUnary, h, Nat.add_assoc, Nat.add_comm 1]

private theorem replicateFlattenLength (d : Word) (n : Nat) :
    ((List.replicate n d).flatten).length = n * d.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem domainRead (d input : Word) (n : Nat) (reg : Option Bool) :
    ProgramRuns (domainCode d)
      (domainCfg (some .read) reg input (List.replicate n true) (List.replicate n true ++ [true]) [])
      (domainCfg (some .done) none [] [] [] (domainResult d n input))
      ((d.length + 4) * (input.length + n) + input.length + 5) := by
  induction input generalizing n reg with
  | nil =>
    have one : ProgramRuns (domainCode d)
        (domainCfg (some .read) reg [] (List.replicate n true) (List.replicate n true ++ [true]) [])
        (domainCfg (some .clearCount) none [] (List.replicate n true) (List.replicate n true ++ [true]) []) 1 :=
      by domain_step
    have clear := (domainClearCount d (List.replicate n true) (List.replicate n true ++ [true]) none).append
      (domainClearReverse d (List.replicate n true ++ [true]) none)
    have hn := Nat.mul_le_mul_right n (show 2 ≤ d.length + 4 by omega)
    refine (one.append clear).mono ?_
    simp only [List.length_replicate, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    omega
  | cons x xs ih =>
    cases x with
    | true =>
      have one : ProgramRuns (domainCode d)
          (domainCfg (some .read) reg (true :: xs) (List.replicate n true) (List.replicate n true ++ [true]) [])
          (domainCfg (some .read) (some true) xs (List.replicate (n + 1) true)
            (List.replicate (n + 1) true ++ [true]) []) 1 := by domain_step
      rw [← domainResult_step]
      refine (one.append (ih (n + 1) (some true))).mono ?_
      simp only [List.length_cons, show xs.length + 1 + n = xs.length + (n + 1) by omega]
      omega
    | false =>
      let rev := false :: List.replicate n true ++ [true]
      let ds := (List.replicate n d).flatten
      have one : ProgramRuns (domainCode d)
          (domainCfg (some .read) reg (false :: xs) (List.replicate n true)
            (List.replicate n true ++ [true]) [])
          (domainCfg (some .domains) (some false) xs (List.replicate n true) rev []) 1 :=
        by
          domain_step
          rfl
      have gen := domainRepetition d xs rev n (some false)
      have append := domainTransferInput d xs (ds.reverse ++ rev) none
      have finish := domainTransferOutput d (xs.reverse ++ (ds.reverse ++ rev)) [] none
      have hout : (xs.reverse ++ (ds.reverse ++ rev)).reverse ++ [] =
          domainResult d n (false :: xs) := by
        simp [rev, ds, domainResult, readUnary, unary, List.reverse_append, List.reverse_cons,
          List.reverse_replicate, List.append_assoc]
      rw [hout] at finish
      refine (((one.append gen).append append).append finish).mono ?_
      simp only [List.length_append, List.length_reverse, rev, List.length_replicate,
        List.length_cons, List.length_nil, ds, replicateFlattenLength]
      have hmul := Nat.mul_le_mul_right (xs.length + 1 + n) (show 4 ≤ d.length + 4 by omega)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
      rw [Nat.mul_comm n d.length]
      omega

private def domainMachine (d : Word) : FinTM2 where
  K := DomainPort
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Bool
  Λ := DomainLabel
  main := .enter
  σ := Option Bool
  initialState := none
  m := domainCode d

private theorem domainRun (d input : Word) :
    ProgramRuns (domainCode d) (domainCfg (some .enter) none input [] [] [])
      (domainCfg none none [] [] [] (attachDomains d input))
      ((d.length + 5) * input.length + 6) := by
  have halt (result : Word) : ProgramRuns (domainCode d)
      (domainCfg (some .done) none [] [] [] result)
      (domainCfg none none [] [] [] result) 1 := by domain_step
  have reject (rest : Word) (b : Option Bool) :
      ProgramRuns (domainCode d) (domainCfg (some .clearInput) b rest [] [] [])
        (domainCfg none none [] [] [] []) (rest.length + 4) := by
    exact (((domainClearInput d rest [] [] b).append (domainClearCount d [] [] none)).append
      (domainClearReverse d [] none)).append (halt [])
  cases input with
  | nil =>
    have one : ProgramRuns (domainCode d) (domainCfg (some .enter) none [] [] [] [])
        (domainCfg (some .clearInput) none [] [] [] []) 1 := by domain_step
    exact (one.append (reject [] none)).mono (by simp)
  | cons x xs =>
    cases x with
    | false =>
      have one : ProgramRuns (domainCode d) (domainCfg (some .enter) none (false :: xs) [] [] [])
          (domainCfg (some .clearInput) (some false) xs [] [] []) 1 := by domain_step
      have hd := Nat.mul_le_mul_right xs.length (show 1 ≤ d.length + 5 by omega)
      exact (one.append (reject xs (some false))).mono (by simp only [List.length_cons, Nat.mul_succ]; omega)
    | true =>
      have one : ProgramRuns (domainCode d) (domainCfg (some .enter) none (true :: xs) [] [] [])
          (domainCfg (some .read) (some true) xs [] [true] []) 1 := by domain_step
      have read := domainRead d xs 0 (some true)
      have hr : domainResult d 0 xs = attachDomains d (true :: xs) := by
        simp [domainResult, attachDomains]
      rw [hr] at read
      refine ((one.append read).append (halt _)).mono ?_
      simp only [List.length_cons, Nat.add_zero, Nat.mul_succ, Nat.add_mul]
      omega

/-- Add all declared full-domain records in linear time for a fixed template. -/
theorem attachDomainsTime (domain : Word) : polyTime id id (attachDomains domain) := by
  refine FrameWordScans.programMachineTime (domainMachine domain) (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C (domain.length + 5) * X + C 6) ?_
  intro input
  change ProgramRuns (domainCode domain) (initList (domainMachine domain) (input.map id))
    (haltList (domainMachine domain) ((attachDomains domain input).map id))
    ((C (domain.length + 5) * X + C 6).eval input.length)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, List.map_id_fun, id_eq]
  have hin : initList (domainMachine domain) input = domainCfg (some .enter) none input [] [] [] := by
    unfold initList domainCfg
    congr 1
    funext k
    change DomainPort at k
    cases k <;> simp [domainMachine, domainStock]
  have hout : haltList (domainMachine domain) (attachDomains domain input) =
      domainCfg none none [] [] [] (attachDomains domain input) := by
    unfold haltList domainCfg
    congr 1
    funext k
    change DomainPort at k
    cases k <;> simp [domainMachine, domainStock]
  rw [hin, hout]
  exact domainRun domain input


open FrameEncodingSpec (frameReply RetainingTime normalizeFrame)
open FrameLocalTablesSpec (domainWord)
open FrameExternalStreamSpec (decodeStream)
open TimeModelSpec (SymbolEnumeration maxArity readList separatePair)
open ExplicitCSPTablesSpec (RelationData)

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

/-- Convert only the table portion of the stream. It leaves the declared
variable and table counts intact and requires the last record to end at
the end of input. -/
noncomputable def convertStreamTables (stream : Word) : Word :=
  frameReply <| match stream with
    | true :: tail => do
      let (n, tail) ← readUnary tail
      let (t, tail) ← readUnary tail
      let (tables, []) ← readList (readOccurrence B number rel symbols) t tail | none
      pure (unary n ++ unary t ++ tables.flatten)
    | _ => none

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
theorem attachDomains_convert (stream : Word) :
    attachDomains (domainWord number Finset.univ) (convertStreamTables B number rel symbols stream) =
      compileStream B number rel symbols stream := by
  cases stream with
  | nil => rfl
  | cons b tail =>
    cases b
    · rfl
    · cases hn : readUnary tail with
      | none => simp [convertStreamTables, compileStream, hn, frameReply, attachDomains]
      | some p =>
        obtain ⟨n, tail⟩ := p
        cases ht : readUnary tail with
        | none => simp [convertStreamTables, compileStream, hn, ht, frameReply, attachDomains]
        | some p =>
          obtain ⟨t, tail⟩ := p
          cases hs : readList (readOccurrence B number rel symbols) t tail with
          | none => simp [convertStreamTables, compileStream, hn, ht, hs, frameReply, attachDomains]
          | some p =>
            obtain ⟨tables, suffix⟩ := p
            cases suffix
            · have hread : readUnary (unary n ++ (unary t ++ tables.flatten)) =
                  some (n, unary t ++ tables.flatten) :=
                readUnary_exact.mpr rfl
              simp [convertStreamTables, compileStream, hn, ht, hs, hread, frameReply,
                attachDomains, List.append_assoc]
            · simp [convertStreamTables, compileStream, hn, ht, hs, frameReply, attachDomains]

/-- Compose the checked external parser, the record converter, and the
linear-time full-domain expansion. -/
theorem externalTime_of_stream {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (hstream : polyTime id id (convertStreamTables B number rel symbols)) :
    RetainingTime (externalFrame B number w rel symbols) := by
  have hcompile : polyTime id id (compileStream B number rel symbols) := by
    rw [show compileStream B number rel symbols =
      attachDomains (domainWord number Finset.univ) ∘ convertStreamTables B number rel symbols from
      funext fun x => (attachDomains_convert B number rel symbols x).symm]
    exact FrameWordScans.polyTime_comp hstream (attachDomainsTime (domainWord number Finset.univ))
  have h := FrameWordScans.polyTime_comp (FrameExternalStream.runtime symbols)
    (RetainedPair.mapRight false hcompile)
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
    (fun x => by
      rw [← compile_decode B number rel symbols w x]
      simp [RetainedPair.nextArgument, decodeStream]) h

theorem initialTime_of_external {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (hexternal : RetainingTime (externalFrame B number w rel symbols))
    (hnormalize : RetainingTime (normalizeFrame number w (maxArity L))) :
    RetainingTime (initialFrame B number w rel symbols) := by
  have h := RetainedPair.bind hexternal (RetainedPair.forget hnormalize)
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
    (fun x => by
      change separatePair (x, initialFrame B number w rel symbols x) =
        separatePair (x, ((RetainedPair.nextArgument true (externalFrame B number w rel symbols x)).map
          (normalizeFrame number w (maxArity L))).getD [])
      rw [initialFrame_eq_normalizeExternal]
      cases externalFrame B number w rel symbols x with
      | nil => rfl
      | cons b tail => cases b <;> rfl) h

end ExternalStreamCompilation

end ExternalDomainEmission


section ControlTransducers

open TimeModelSpec (Word polyTime unary separatePair optionalPair decisionBit)
open FiniteDecisionSpec
open Turing
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile machine)
open FrameWordScansSpec (Runs.append Runs.mono)
set_option backward.isDefEq.respectTransparency false

namespace ControlSummary

private inductive DefaultPort
  | input | buffer | output
  deriving DecidableEq, Fintype

private inductive DefaultLabel (n : Nat)
  | inspect | restoreBit (bit : Bool) | reverseInput | reverseOutput
  | emit (remaining : Fin (n + 1)) | done
  deriving DecidableEq, Fintype

private def defaultCode (fallback : Word) :
    DefaultLabel fallback.length → Instruction DefaultPort (DefaultLabel fallback.length)
  | .inspect => .pop .input fun
    | some bit => .restoreBit bit
    | none => .emit ⟨fallback.length, Nat.lt_succ_self _⟩
  | .restoreBit b => .push .input b .reverseInput
  | .reverseInput => .transfer .input .buffer (by decide) .reverseOutput
  | .reverseOutput => .transfer .buffer .output (by decide) .done
  | .emit ⟨0, _⟩ => .go .done
  | .emit ⟨i + 1, hi⟩ =>
    .push .output fallback[i] (.emit ⟨i, Nat.lt_of_succ_lt hi⟩)
  | .done => .stop

private def defaultMemory (input buffer output : Word) : DefaultPort → Word
  | .input => input
  | .buffer => buffer
  | .output => output

private theorem default_emit (fallback : Word) (i : Nat) (hi : i ≤ fallback.length)
    (output : Word) :
    Runs (defaultCode fallback)
      ⟨some (.emit ⟨i, Nat.lt_succ_of_le hi⟩), none, defaultMemory [] [] output⟩
      ⟨none, none, defaultMemory [] [] (fallback.take i ++ output)⟩ (i + 2) := by
  induction i generalizing output with
  | zero =>
    have hfirst : Runs (defaultCode fallback)
        ⟨some (.emit ⟨0, Nat.lt_succ_of_le hi⟩), none, defaultMemory [] [] output⟩
        ⟨some .done, none, defaultMemory [] [] output⟩ 1 :=
      FrameWordScansSpec.Runs.one rfl
    have hlast : Runs (defaultCode fallback)
        ⟨some .done, none, defaultMemory [] [] output⟩
        ⟨none, none, defaultMemory [] [] output⟩ 1 :=
      FrameWordScansSpec.Runs.one rfl
    simpa using hfirst.append hlast
  | succ i ih =>
    have hi' : i < fallback.length := Nat.lt_of_succ_le hi
    let bit := fallback[i]
    have hs : Function.update (defaultMemory [] [] output) .output (bit :: output) =
        defaultMemory [] [] (bit :: output) := by
      funext p
      cases p <;> rfl
    have hfirst : Runs (defaultCode fallback)
        ⟨some (.emit ⟨i + 1, Nat.lt_succ_of_le hi⟩), none, defaultMemory [] [] output⟩
        ⟨some (.emit ⟨i, Nat.lt_succ_of_le hi'.le⟩), none, defaultMemory [] [] (bit :: output)⟩ 1 := by
      apply FrameWordScansSpec.Runs.one
      change some (⟨some (.emit ⟨i, _⟩), none,
        Function.update (defaultMemory [] [] output) .output (bit :: output)⟩ :
        Config DefaultPort (DefaultLabel fallback.length)) = _
      rw [hs]
    rw [List.take_succ_eq_append_getElem hi', List.append_assoc, List.singleton_append]
    exact (hfirst.append (ih hi'.le (bit :: output))).mono (by omega)

/-- Default for an empty reply. Nonempty replies pass through intact. -/
def replyOr (fallback input : Word) : Word :=
  if input.isEmpty then fallback else input

theorem replyOr_polyTime (fallback : Word) : polyTime id id (replyOr fallback) := by
  let code := defaultCode fallback
  let tm := machine code DefaultPort.input DefaultPort.output DefaultLabel.inspect
  apply FrameWordScans.programMachineTime tm
    (fun _ => Bool.fintype) (Equiv.refl Bool) (Equiv.refl Bool)
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (fallback.length + 5))
  intro input
  change Runs code (initList tm (input.map id))
    (haltList tm (((replyOr fallback) input).map id)) _
  have hi : initList tm input =
      ⟨some .inspect, none, defaultMemory input [] []⟩ := by
    unfold initList
    congr 1
    funext port
    change DefaultPort at port
    cases port <;> rfl
  have hf (out : Word) : haltList tm out =
      ⟨none, none, defaultMemory [] [] out⟩ := by
    unfold haltList
    congr 1
    funext port
    change DefaultPort at port
    cases port <;> rfl
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  change Runs code (initList tm input) (haltList tm (replyOr fallback input)) _
  rw [hi, hf]
  cases input with
  | nil =>
    have hs : Runs code ⟨some .inspect, none, defaultMemory [] [] []⟩
        ⟨some (.emit ⟨fallback.length, Nat.lt_succ_self _⟩), none, defaultMemory [] [] []⟩ 1 :=
      FrameWordScansSpec.Runs.one (by
        have hm : Function.update (defaultMemory [] [] []) DefaultPort.input [] =
            defaultMemory [] [] [] := Function.update_eq_self _ _
        simp [code, compile, defaultCode, TM2.step, TM2.stepAux, defaultMemory, hm])
    have he := default_emit fallback fallback.length le_rfl []
    simp only [List.take_length, List.append_nil] at he
    exact (hs.append he).mono (by simp; omega)
  | cons b tail =>
    let input : Word := b :: tail
    have hpop : Runs code ⟨some .inspect, none, defaultMemory input [] []⟩
        ⟨some (.restoreBit b), some b, defaultMemory tail [] []⟩ 1 :=
      FrameWordScansSpec.Runs.one (by
        have hm : Function.update (defaultMemory input [] []) .input tail =
            defaultMemory tail [] [] := by
          funext p
          cases p <;> rfl
        change some (⟨some (.restoreBit b), some b, Function.update (defaultMemory input [] []) .input tail⟩ :
          Config DefaultPort (DefaultLabel fallback.length)) = _
        rw [hm])
    have hpush : Runs code ⟨some (.restoreBit b), some b, defaultMemory tail [] []⟩
        ⟨some .reverseInput, some b, defaultMemory input [] []⟩ 1 :=
      FrameWordScansSpec.Runs.one (by
        have hm : Function.update (defaultMemory tail [] []) .input input =
            defaultMemory input [] [] := by
          funext p
          cases p <;> rfl
        change some (⟨some .reverseInput, some b, Function.update (defaultMemory tail [] []) .input input⟩ :
          Config DefaultPort (DefaultLabel fallback.length)) = _
        rw [hm])
    have hm₁ : Function.update (Function.update (defaultMemory input [] []) .input [])
          .buffer input.reverse = defaultMemory [] input.reverse [] := by
      funext p
      cases p <;> rfl
    have hrev₁ : ExactRuns code ⟨some .reverseInput, some b, defaultMemory input [] []⟩
        ⟨some .reverseOutput, none, defaultMemory [] input.reverse []⟩ (input.length + 1) := by
      have h := FrameWordScansSpec.transfer_runs code DefaultLabel.reverseInput DefaultLabel.reverseOutput
        DefaultPort.input DefaultPort.buffer (by decide) rfl (defaultMemory input [] []) (some b)
      simp only [defaultMemory, List.append_nil] at h
      exact hm₁ ▸ h
    have hm₂ : Function.update (Function.update (defaultMemory [] input.reverse []) .buffer [])
          .output input = defaultMemory [] [] input := by
      funext p
      cases p <;> rfl
    have hrev₂ : ExactRuns code ⟨some .reverseOutput, none, defaultMemory [] input.reverse []⟩
        ⟨some .done, none, defaultMemory [] [] input⟩ (input.length + 1) := by
      have h := FrameWordScansSpec.transfer_runs code DefaultLabel.reverseOutput DefaultLabel.done
        DefaultPort.buffer DefaultPort.output (by decide) rfl (defaultMemory [] input.reverse []) none
      simp only [defaultMemory, List.reverse_reverse, List.length_reverse, List.append_nil] at h
      exact hm₂ ▸ h
    have hh : Runs code ⟨some .done, none, defaultMemory [] [] input⟩
        ⟨none, none, defaultMemory [] [] input⟩ 1 := FrameWordScansSpec.Runs.one rfl
    change Runs code _ ⟨none, none, defaultMemory [] [] input⟩ _
    exact ((((hpop.append hpush).append (hrev₁.bounded le_rfl)).append
      (hrev₂.bounded le_rfl)).append hh).mono (by change _ ≤ 2 * input.length + _; omega)

/-- A finite lookup with a fixed fallback processes arbitrary input words. -/
theorem boundedLookup (bound : Nat) (f : Word → Word) (fallback : Word)
    (outside : ∀ input, bound < input.length → f input = fallback)
    (nonempty : ∀ input, f input ≠ [] ∨ fallback = []) :
    polyTime id id f := by
  classical
  let g (input : Word) := if f input = fallback then [] else f input
  have lookup : FrameLocalTablesSpec.RetainingTime g :=
    FrameLocalTables.finiteLookupTime bound g fun input h => by simp [g, outside input h]
  have hg : polyTime id id g := FrameWordScans.polyTime_comp lookup RetainedPair.secondTime
  have hf : (fun input => replyOr fallback (g input)) = f := by
    funext input
    by_cases h : f input = fallback
    · simp [g, h, replyOr]
    · have hn : f input ≠ [] := by
        intro hz
        rcases nonempty input with hn | hf
        · exact hn hz
        · exact h (hz.trans hf.symm)
      simp [g, h, replyOr, List.isEmpty_iff, hn]
  rw [← hf]
  exact FrameWordScans.polyTime_comp hg (replyOr_polyTime fallback)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

/-- A validated raw record contributes table emptiness, row nonemptiness
and the two rank components. Malformed records give no summary. -/
def frame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) : Word :=
  match parseFrame number w k input with
  | none => []
  | some S => S.tables.isEmpty :: S.tables.all (fun T => decide T.rows.Nonempty) ::
      RankSummary.encode (S.rank k)

def width (d k : Nat) : Nat := d + RankSummary.tableBound d k + 3

theorem frame_length (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) : (frame number w k input).length ≤ width (Fintype.card A) k := by
  have hs := RankSummary.frame_length number w k input
  cases hp : parseFrame number w k input with
  | none => simp [frame, hp]
  | some S =>
    simp only [RankSummary.frame, hp, Option.map_some, Option.getD_some] at hs
    simp only [frame, hp, List.length_cons, width]
    omega

def rankOf (d k : Nat) (summary : Word) : Word :=
  if summary.length ≤ width d k then
    match summary with
    | _ :: _ :: rank => rank
    | _ => []
  else []

def baseCaseOf (d k : Nat) (summary : Word) : Word :=
  if summary.length ≤ width d k then
    match summary with
    | tablesEmpty :: nonemptyRows :: rank =>
      match RankSummary.decode rank with
      | none => [false, false]
      | some (maxSize, _) =>
        if tablesEmpty then [false, true]
        else if maxSize ≤ 1 then [false, nonemptyRows] else [true]
    | _ => [false, false]
  else [false, false]

theorem rankOf_frame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) :
    rankOf (Fintype.card A) k (frame number w k input) = RankSummary.frame number w k input := by
  unfold rankOf
  simp only [frame_length number w k input, ite_true]
  cases hp : parseFrame number w k input <;> simp [frame, RankSummary.frame, hp]

theorem baseCaseOf_frame (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) :
    baseCaseOf (Fintype.card A) k (frame number w k input) = baseCaseFrame number w k input := by
  unfold baseCaseOf
  simp only [frame_length number w k input, ite_true]
  cases hp : parseFrame number w k input with
  | none => simp [frame, hp, baseCaseFrame, FrameEncodingSpec.baseCaseFrame]
  | some S =>
    simp only [frame, hp, RankSummary.decode_encode, baseCaseFrame, FrameEncodingSpec.baseCaseFrame,
      Frame.rank, Frame.baseCase]
    split <;> split <;> simp_all

theorem rankOf_polyTime (d k : Nat) : polyTime id id (rankOf d k) := by
  have h : FrameLocalTablesSpec.RetainingTime (rankOf d k) :=
    FrameLocalTables.finiteLookupTime (width d k) _ fun input h => by
      simp [rankOf, Nat.not_le_of_gt h]
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

theorem baseCaseOf_polyTime (d k : Nat) : polyTime id id (baseCaseOf d k) := by
  refine boundedLookup (width d k) _ [false, false] (fun input h => ?_) (fun input => Or.inl ?_)
  · simp [baseCaseOf, Nat.not_le_of_gt h]
  · unfold baseCaseOf
    split
    · split
      · split
        · decide
        · split
          · decide
          · split <;> simp
      · decide
    · decide

/-- Reading the rank and testing the base case use a fixed finite
postprocessor after the validating frame scan. -/
theorem rankAndBaseTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (h : polyTime id id (frame number w k)) :
    polyTime id id (RankSummary.frame number w k) ∧
      FrameEncodingSpec.RetainingTime (baseCaseFrame number w k) := by
  constructor
  · have hs := FrameWordScans.polyTime_comp h (rankOf_polyTime (Fintype.card A) k)
    simpa only [Function.comp_def, rankOf_frame] using hs
  · apply RetainedPair.retain
    have hs := FrameWordScans.polyTime_comp h (baseCaseOf_polyTime (Fintype.card A) k)
    simpa only [Function.comp_def, baseCaseOf_frame] using hs


/-- The empty word cannot be a tagged pair payload. It therefore also
compares as false after a failed pair parse. -/
theorem compareRankPairTime (d k : Nat) :
    polyTime id id (fun input => RankSummary.compareRanks d k (true :: input)) := by
  refine boundedLookup (RankSummary.limit d k) _ [false] (fun input h => ?_)
    (fun input => Or.inl ?_)
  · exact RankSummary.compareRanks_outside d k _ (by simpa using Nat.lt_succ_of_lt h)
  · unfold RankSummary.compareRanks
    change [_] ≠ []
    simp

/-- Once both raw-frame summaries have been computed, the rank comparison
is a finite lookup on the two bounded operands. -/
theorem rankTimeOfPairSummary (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat)
    (h : polyTime id id (fun input =>
      ((RankSummary.summarizePair number w k (TimeModelSpec.unpairWords input)).map separatePair).getD [])) :
    FrameEncodingSpec.RetainingTime (rankFrame number w k) := by
  apply RetainedPair.retain
  have hp := FrameWordScans.polyTime_comp h (compareRankPairTime (Fintype.card A) k)
  convert hp using 1
  funext input
  rw [RankSummary.rankFrame_eq_compareRanks number w k input]
  simp only [Function.comp_apply]
  cases hs : RankSummary.summarizePair number w k (TimeModelSpec.unpairWords input) with
  | none =>
    simp [TimeModelSpec.optionalPair, RankSummary.compareRanks, FrameWordScansSpec.readSeparatePair,
      TimeModelSpec.decisionBit]
  | some p => rfl


theorem rankTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (h : polyTime id id (RankSummary.frame number w k)) :
    FrameEncodingSpec.RetainingTime (rankFrame number w k) := by
  apply rankTimeOfPairSummary number w k
  have hop : polyTime optionalPair id
      (fun p : Option (Word × Word) =>
        ((RankSummary.summarizePair number w k p).map separatePair).getD []) := by
    have hm := RetainedPair.runOptional (RetainedPair.mapPair h h)
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) ?_ ?_ hm
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  exact FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime hop


end ControlSummary

end ControlTransducers


namespace RecordNormalization

open FrameEncodingSpec FiniteDecisionSpec
open FrameLocalTablesSpec (RawTable orderedRows domainTokens domainWord rowsWord rawWord
  rawSummary tableReply domainReply normalizeReply)
open TimeModelSpec (unary readUnary readList)
open ExplicitCSPTablesSpec (explicitTableDecidableEq isFull)

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private theorem sorted_scope (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    ((Finset.univ : Finset P.scope).sort (· ≤ ·)).map Subtype.val = P.scope.sort (· ≤ ·) := by
  let f : P.scope ↪ S.Variable := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset P.scope).map f = P.scope := by
    ext x
    simp [Finset.mem_map, f]
  exact (Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)).trans (congrArg (fun U : Finset S.Variable => U.sort (· ≤ ·)) hmap)

private def scopeOrdinals (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    Fin P.scope.card ≃o P.scope := P.scope.orderIsoOfFin rfl

private theorem scopeOrdinals_sorted (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    (List.ofFn (scopeOrdinals S P)) = (Finset.univ : Finset P.scope).sort (· ≤ ·) := by
  rw [← sort_univ_map (scopeOrdinals S P)]
  rw [Fin.sort_univ, List.ofFn_eq_map]

private def localTable (S : Frame.{a,0} w) (P : ExplicitTable S.D) : RawTable A P.scope.card :=
  let e := scopeOrdinals S P
  ⟨fun i => S.domains (e i).val,
    P.rows.image fun p i => p (e i.val)⟩

private def localOrder (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    (localTable S P).table.scope ≃o P.scope :=
  { toFun := fun i => scopeOrdinals S P i.val
    invFun := fun j => ⟨(scopeOrdinals S P).symm j, Finset.mem_univ _⟩
    left_inv := fun i => Subtype.ext ((scopeOrdinals S P).symm_apply_apply i.val)
    right_inv := (scopeOrdinals S P).apply_symm_apply
    map_rel_iff' := (scopeOrdinals S P).le_iff_le }

private theorem localOrder_apply (S : Frame.{a,0} w) (P : ExplicitTable S.D)
    (i : (localTable S P).table.scope) : localOrder S P i = scopeOrdinals S P i.val := rfl

private theorem localRows (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    orderedRows (localTable S P).table = orderedRows P := by
  change ((localTable S P).rows.image rowKey).sort (· ≤ ·) =
    (P.rows.image rowKey).sort (· ≤ ·)
  congr 1
  rw [localTable, Finset.image_image]
  apply Finset.image_congr
  intro p _
  change ((Finset.univ : Finset (localTable S P).table.scope).sort (· ≤ ·)).map
      ((fun j => (p j).val) ∘ localOrder S P) = _
  rw [← List.map_map, sort_univ_map]
  rfl

private theorem getDomain_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (x : S.Variable) :
    (recordOf number S).domains[S.vars.idxOf x]? = some (domainTokens number (S.domains x)) := by
  let j := recordOrder number S x
  have hj : j.val < (recordOf number S).domains.length := j.isLt
  rw [← recordOrder_val number S x, List.getElem?_eq_getElem hj]
  change some (((S.vars.map (fun y => (S.values y).map
    (fun b => (number b.val).val)))[j.val]'hj)) = _
  rw [List.getElem_map]
  have hx : S.vars.get (variableOrder S x) = x := by rw [← variableOrder_get, OrderIso.symm_apply_apply]
  change some ((S.values (S.vars.get (variableOrder S x))).map (fun b => (number b.val).val)) = _
  rw [hx]
  congr 1
  unfold domainTokens FrameLocalTablesSpec.tokens
  rw [← values_sorted S x, List.map_map]
  rfl

private def atScope (domains : List (List Nat)) (T : TableRecord) : Option (List (List Nat)) :=
  T.scope.mapM fun i => domains[i]?

private theorem atScope_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (P : ExplicitTable S.D) :
    atScope (recordOf number S).domains (tableRecord number S P) =
      some (List.ofFn fun i => domainTokens number ((localTable S P).domains i)) := by
  unfold atScope tableRecord
  dsimp only
  rw [← sorted_scope S P, List.map_map, ← scopeOrdinals_sorted]
  rw [List.map_ofFn]
  rw [List.ofFn_eq_map, List.mapM_map]
  have h : ∀ i : Fin P.scope.card,
      (recordOf number S).domains[(fun a : P.scope => S.vars.idxOf a.val) (scopeOrdinals S P i)]? =
        some (domainTokens number ((localTable S P).domains i)) := fun i => getDomain_recordOf _ _ _
  rw [show (fun j => (recordOf number S).domains[j]?) ∘
      (((fun a => S.vars.idxOf a) ∘ Subtype.val) ∘ scopeOrdinals S P) =
        (fun i => pure (f := Option) (domainTokens number ((localTable S P).domains i))) from
          funext h, List.mapM_pure, ← List.ofFn_eq_map]
  rfl

private def rawInput (ds : List (List Nat)) (T : TableRecord) : Word :=
  writeList (writeList unary) ds ++ writeList (writeList unary) T.rows

private theorem rawInput_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (P : ExplicitTable S.D) :
    rawInput (List.ofFn fun i => domainTokens number ((localTable S P).domains i))
      (tableRecord number S P) = rawWord number (localTable S P) := by
  simp only [rawInput, rawWord, rowsWord, tableRecord, localRows]
  dsimp only [FrameLocalTablesSpec.counted, domainWord, writeList, FrameLocalTablesSpec.tokens]
  have h : (List.ofFn fun i => domainTokens number ((localTable S P).domains i)) =
      (List.ofFn (localTable S P).domains).map (domainTokens number) := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.length_map, List.flatMap_map]
  rfl

private theorem domainReply_written (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (x : S.Variable) :
    domainReply number w (writeList unary ((S.values x).map (fun a => (number a.val).val))) =
      [true, true] := by
  have hclosed : Frame.operationClosed (w := w) (S.domains x) :=
    fun a => S.closed x () (fun i => (a i).val) (fun i => (a i).property)
  have h : writeList unary ((S.values x).map (fun a => (number a.val).val)) =
      domainWord number (S.domains x) := by
    unfold domainWord domainTokens FrameLocalTablesSpec.tokens FrameLocalTablesSpec.counted
    rw [← values_sorted S x, List.map_map]
    rfl
  rw [h, (FrameLocalTables.localReplyCorrect number w 0).2.2.1]
  simp [hclosed]

private theorem tableRecord_scope_sorted (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    (tableRecord number S P).scope.Pairwise (· < ·) := by
  change ((P.scope.sort (· ≤ ·)).map S.vars.idxOf).Pairwise _
  rw [List.pairwise_map]
  exact P.scope.sortedLT_sort.pairwise.imp fun {x y} h => by
    rw [← recordOrder_val number S x, ← recordOrder_val number S y]
    exact (recordOrder number S).strictMono h

private theorem tableRecord_normalScope (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{a,0} w) (P : ExplicitTable S.D) :
    let Q := ExplicitCSPTablesSpec.normalize P
    ((tableRecord number S P).scope.zip
      (List.ofFn fun i : Fin P.scope.card => decide ((scopeOrdinals S P i).val ∈ Q.scope))).filterMap
        (fun p => if p.2 then some p.1 else none) = (tableRecord number S Q).scope := by
  dsimp only
  let Q := ExplicitCSPTablesSpec.normalize P
  have indexed : List.ofFn (fun i : Fin P.scope.card =>
      decide ((scopeOrdinals S P i).val ∈ Q.scope)) =
      (P.scope.sort (· ≤ ·)).map (fun x => decide (x ∈ Q.scope)) := by
    rw [← sorted_scope S P, ← scopeOrdinals_sorted, List.map_map, List.map_ofFn]
    rfl
  rw [indexed]
  change (((P.scope.sort (· ≤ ·)).map S.vars.idxOf).zip
     ((P.scope.sort (· ≤ ·)).map (fun x => decide (x ∈ Q.scope)))).filterMap
       (fun p => if p.2 then some p.1 else none) =
         (Q.scope.sort (· ≤ ·)).map S.vars.idxOf
  have combine (xs : List S.Variable) :
      ((xs.map S.vars.idxOf).zip (xs.map (fun x => decide (x ∈ Q.scope)))).filterMap
        (fun p => if p.2 then some p.1 else none) =
        (xs.filter (fun x => decide (x ∈ Q.scope))).map S.vars.idxOf := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x ∈ Q.scope <;> simp [hx, ih]
  rw [combine]
  congr 1
  have hsub : Q.scope ⊆ P.scope := Finset.filter_subset _ _
  apply List.SortedLT.eq_of_mem_iff
  · exact (P.scope.sortedLT_sort.pairwise.filter _).sortedLT
  · exact Q.scope.sortedLT_sort
  · intro x
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => hsub h)


/-- The raw table summary and, when normalization succeeds locally, its
fullness flag, normalized table, and normalized rank. -/
structure TableInspection where
  rowCount : Nat
  rank : Nat
  normalized : Option (Bool × TableRecord × Nat)
  deriving DecidableEq

private def readBit : Word → Option (Bool × Word)
  | [] => none
  | b :: bs => some (b, bs)

private theorem readBit_exact {input : Word} {b : Bool} {rest : Word} :
    readBit input = some (b, rest) ↔ input = [b] ++ rest := by
  cases input <;> simp [readBit]

/-- Interpret the fixed-template local lookup, retaining global variable numbers. -/
def inspectReply (scope : List Nat) (reply : Word) : Option TableInspection := do
  let true :: rest := reply | none
  let (_, rest) ← readCounted readUnary rest
  let (rowCount, rest) ← readUnary rest
  let (rank, rest) ← readUnary rest
  match rest with
  | [] => some ⟨rowCount, rank, none⟩
  | true :: full :: tail =>
    let (mask, tail) ← readCounted readBit tail
    let (rows, tail) ← readCounted (readCounted readUnary) tail
    let (normalizedRank, []) ← readUnary tail | none
    let scope' := (scope.zip mask).filterMap (fun p => if p.2 then some p.1 else none)
    some ⟨rowCount, rank, some (full, ⟨scope', rows⟩, normalizedRank)⟩
  | _ => none

/-- Check the unbounded scope identifiers and submit only the bounded table
with its coordinate domains to the local lookup. -/
noncomputable def inspectTable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (domains : List (List Nat)) (T : TableRecord) : Option TableInspection := do
  if T.scope.length ≤ k ∧ T.scope.Pairwise (· < ·) then
    let ds ← atScope domains T
    inspectReply T.scope (tableReply number w k (rawInput ds T))
  else none

private theorem rawSummary_local (S : Frame.{a,0} w) (P : ExplicitTable S.D) (k : Nat) :
    rawSummary k (localTable S P) =
      writeList unary (List.ofFn (fun i => ((localTable S P).domains i).card)) ++
        unary P.rows.card ++ unary (ExplicitCSPTablesSpec.rank (Fintype.card A) k P) := by
  have hcard : (localTable S P).rows.card = P.rows.card := by
    rw [localTable]
    apply Finset.card_image_of_injective
    intro p q hp
    funext j
    let i := (scopeOrdinals S P).symm j
    have eq : (scopeOrdinals S P) i = j := (scopeOrdinals S P).apply_symm_apply j
    have h := congrFun hp (⟨i, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin P.scope.card)))
    change p ((scopeOrdinals S P) i) = q ((scopeOrdinals S P) i) at h
    rw [eq] at h
    exact h
  have hRank := (FrameLocalTables.relabelCorrect (localTable S P) P k
    (localOrder S P) (fun _ => rfl) (localRows S P)).2.2.2.1
  unfold rawSummary
  change _ ++ unary (localTable S P).rows.card ++
    unary (ExplicitCSPTablesSpec.rank (Fintype.card A) k (localTable S P).table) = _
  rw [hcard, hRank]
  rfl

private theorem decodeInspection
    (scope : List Nat) (domainSizes : List Nat) (rowCount rank : Nat)
    (normalized : Option (Bool × List Bool × List (List Nat) × Nat)) :
    inspectReply scope (true :: (writeList unary domainSizes ++ unary rowCount ++ unary rank ++
      (match normalized with
      | none => []
      | some (full, mask, rows, newRank) => [true, full] ++ writeList (fun b => [b]) mask ++
          writeList (writeList unary) rows ++ unary newRank))) =
    some ⟨rowCount, rank, normalized.map (fun (full, mask, rows, newRank) =>
      (full, ⟨(scope.zip mask).filterMap (fun p => if p.2 then some p.1 else none), rows⟩,
        newRank))⟩ := by
  simp only [inspectReply, List.append_assoc]
  rw [(readValues_exact _ _ _).mpr rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  rcases normalized with _ | ⟨full, mask, rows, newRank⟩
  · rfl
  · simp only [List.cons_append, List.nil_append, Option.map_some]
    rw [(readCounted_exact readBit_exact mask _ _).mpr rfl]
    simp only [Option.bind_some]
    rw [(readValueLists_exact rows _ _).mpr rfl]
    simp only [Option.bind_some]
    rw [readUnary_exact.mpr (List.append_nil _).symm]
    rfl

theorem inspectTable_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (P : ExplicitTable S.D) (k : Nat) (hP : P.scope.card ≤ k) :
    let Q := ExplicitCSPTablesSpec.normalize P
    inspectTable number w k (recordOf number S).domains (tableRecord number S P) =
      some ⟨P.rows.card, ExplicitCSPTablesSpec.rank (Fintype.card A) k P,
        if (∀ i : P.scope, (S.domains i.val).Nonempty) ∧ P.rows.Nonempty then
          some (decide (isFull Q), tableRecord number S Q,
            ExplicitCSPTablesSpec.rank (Fintype.card A) k Q)
        else none⟩ := by
  dsimp only
  have hlen : (tableRecord number S P).scope.length ≤ k := by
    simpa [tableRecord] using hP
  have hguard : (tableRecord number S P).scope.length ≤ k ∧
      (tableRecord number S P).scope.Pairwise (· < ·) :=
    ⟨hlen, tableRecord_scope_sorted number S P⟩
  unfold inspectTable
  rw [ite_eq_left hguard, atScope_recordOf]
  change inspectReply _ (tableReply number w k (rawInput _ _)) = _
  rw [rawInput_recordOf, (FrameLocalTables.localReplyCorrect number w k).1 _ _ hP]
  have hclosed (i : Fin P.scope.card) :
      Frame.operationClosed (w := w) ((localTable S P).domains i) :=
    fun a => S.closed (scopeOrdinals S P i).val () (fun j => (a j).val) (fun j => (a j).property)
  rw [ite_eq_left hclosed, rawSummary_local, FrameLocalTables.normalizeReplyCorrect number
    (localTable S P) P k (localOrder S P) (fun _ => rfl) (localRows S P)]
  split
  · let Q := ExplicitCSPTablesSpec.normalize P
    let mask := List.ofFn fun i : Fin P.scope.card => decide ((scopeOrdinals S P i).val ∈ Q.scope)
    let rows := (orderedRows Q).map (FrameLocalTablesSpec.tokens number)
    let newRank := ExplicitCSPTablesSpec.rank (Fintype.card A) k Q
    have h := decodeInspection (tableRecord number S P).scope
      (List.ofFn fun i => ((localTable S P).domains i).card) P.rows.card
      (ExplicitCSPTablesSpec.rank (Fintype.card A) k P) (some (decide (isFull Q), mask, rows, newRank))
    change inspectReply _ (true :: (_ ++ _ ++ _ ++
      ([true, decide (isFull Q)] ++ writeList (fun b => [b]) mask ++
        writeList (writeList unary) rows ++ unary newRank))) = _
    rw [h]
    dsimp only [Option.map_some, mask]
    rw [tableRecord_normalScope]
    rfl
  · simpa only [Option.map_none] using decodeInspection (tableRecord number S P).scope
      (List.ofFn fun i => ((localTable S P).domains i).card) P.rows.card
      (ExplicitCSPTablesSpec.rank (Fintype.card A) k P) none


private theorem tableRecord_injective (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{a,0} w) : Function.Injective (tableRecord number S) := by
  intro P Q h
  have hidx : Function.Injective (S.vars.idxOf : S.Variable → Nat) := by
    intro x y hxy
    apply (recordOrder number S).injective
    apply Fin.ext
    simpa only [recordOrder_val] using hxy
  have htoken : Function.Injective (fun x : A => (number x).val) :=
    fun _ _ h => number.injective (Fin.ext h)
  have hs := List.map_injective_iff.mpr hidx (congrArg TableRecord.scope h)
  have hr := (List.map_injective_iff.mpr (List.map_injective_iff.mpr htoken))
    (congrArg TableRecord.rows h)
  exact tableKey_injective (congrArg toLex (Prod.ext hs hr))

/-- Semantic validation of all listed domains and all raw table records. -/
noncomputable def inspectRecord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) : Option (List TableInspection) :=
  if R.domains.all (fun ds => domainReply number w (writeList unary ds) == [true, true]) then
    R.tables.mapM (inspectTable number w k R.domains)
  else none

/-- Interpret the inspected tables while retaining domain order and the last
occurrence of each identical normalized nonfull table. -/
def normalizeInspections (domains : List (List Nat)) (ts : List TableInspection) :
    Option FrameRecord :=
  if domains.any List.isEmpty then none else do
    let normalized ← ts.mapM TableInspection.normalized
    let tables := normalized.filterMap (fun (full, T, _) => if full then none else some T)
    some ⟨domains, tables.dedup⟩

noncomputable def normalizeRecord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) : Option FrameRecord :=
  (inspectRecord number w k R).bind (normalizeInspections R.domains)

def canonicalInspection (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (S : Frame.{a,0} w) (P : ExplicitTable S.D) : TableInspection :=
  let Q := ExplicitCSPTablesSpec.normalize P
  ⟨P.rows.card, ExplicitCSPTablesSpec.rank (Fintype.card A) k P,
    if (∀ i : P.scope, (S.domains i.val).Nonempty) ∧ P.rows.Nonempty then
      some (decide (isFull Q), tableRecord number S Q,
        ExplicitCSPTablesSpec.rank (Fintype.card A) k Q)
    else none⟩

theorem inspectRecord_recordOf (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (S : Frame.{a,0} w) (hS : arityBounded k S) :
    inspectRecord number w k (recordOf number S) =
      some (S.tables.map (canonicalInspection number k S)) := by
  unfold inspectRecord
  have hdomains : (recordOf number S).domains.all
      (fun ds => domainReply number w (writeList unary ds) == [true, true]) := by
    rw [List.all_eq_true]
    intro ds hds
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hds
    rw [domainReply_written]
    rfl
  rw [ite_eq_left hdomains]
  change (S.tables.map (tableRecord number S)).mapM _ = _
  rw [List.mapM_map]
  have h : ∀ P ∈ S.tables, (inspectTable number w k (recordOf number S).domains ∘
      tableRecord number S) P = pure (f := Option) (canonicalInspection number k S P) :=
    fun P hP => inspectTable_recordOf number S P k (hS P hP)
  suffices aux : ∀ ts : List (ExplicitTable S.D), (∀ T ∈ ts, T ∈ S.tables) →
      (ts.mapM (inspectTable number w k (recordOf number S).domains ∘ tableRecord number S)) =
        some (ts.map (canonicalInspection number k S)) from aux _ fun _ ht => ht
  intro ts hsub
  induction ts with
  | nil => rfl
  | cons P ps ih =>
    rw [List.mapM_cons, h _ (hsub _ List.mem_cons_self),
      ih (fun T hT => hsub T (List.mem_cons_of_mem _ hT))]
    rfl

private theorem domains_any_empty (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w) :
    (recordOf number S).domains.any List.isEmpty = false ↔
      ∀ x, Fintype.card (S.D x) ≠ 0 := by
  change List.any ((S.vars.map fun x => (S.values x).map fun a => (number a.val).val))
    List.isEmpty = false ↔ _
  rw [List.any_eq_false]
  simp only [List.forall_mem_map, Frame.vars, Finset.mem_sort,
    Finset.mem_univ, true_implies, List.isEmpty_iff_length_eq_zero,
    List.length_map, Frame.values, Finset.length_sort, Finset.card_univ]

theorem normalizeRecord_recordOf (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (S : Frame.{a,0} w) (hS : arityBounded k S) :
    normalizeRecord number w k (recordOf number S) = S.normalize.map (recordOf number) := by
  unfold normalizeRecord
  rw [inspectRecord_recordOf number k S hS, Option.bind_some]
  unfold normalizeInspections Frame.normalize ExplicitCSPTablesSpec.normalizeInput
  let P := fun Q : ExplicitTable S.D =>
    (decide (isFull (ExplicitCSPTablesSpec.normalize Q)),
      tableRecord number S (ExplicitCSPTablesSpec.normalize Q),
        ExplicitCSPTablesSpec.rank (Fintype.card A) k (ExplicitCSPTablesSpec.normalize Q))
  by_cases hdomains : ∀ x, Fintype.card (S.D x) ≠ 0
  · rw [(domains_any_empty number S).mpr hdomains]
    simp only [Bool.false_eq_true, ite_false, List.mapM_map]
    have hD (x : S.Variable) : (S.domains x).Nonempty := by
      have h : (S.domains x).card ≠ 0 := by simpa only [Fintype.card_coe] using hdomains x
      exact Finset.card_ne_zero.mp h
    have htable (T : ExplicitTable S.D) :
        (canonicalInspection number k S T).normalized =
          if T.rows.Nonempty then some (P T) else none := by
      simp [canonicalInspection, P, hD]
    have tableStep (ts : List (ExplicitTable S.D)) :
        (ts.mapM (TableInspection.normalized ∘ canonicalInspection number k S)) =
          if ∀ T ∈ ts, T.rows.Nonempty then some (ts.map P) else none := by
      induction ts with
      | nil => simp
      | cons T ts ih =>
        simp only [List.mapM_cons, Function.comp_apply, htable, List.forall_mem_cons, ih]
        by_cases hT : T.rows.Nonempty
        · rw [ite_eq_left hT]
          by_cases hts : ∀ T ∈ ts, T.rows.Nonempty
          · rw [ite_eq_left hts, ite_eq_left ⟨hT, hts⟩]
            rfl
          · have hn : ¬(T.rows.Nonempty ∧ ∀ P ∈ ts, P.rows.Nonempty) :=
              fun h => hts h.2
            rw [ite_eq_right hts, ite_eq_right hn]
            rfl
        · have hn : ¬(T.rows.Nonempty ∧ ∀ P ∈ ts, P.rows.Nonempty) :=
            fun h => hT h.1
          rw [ite_eq_right hT, ite_eq_right hn]
          rfl
    rw [tableStep]
    by_cases ht : ∀ T ∈ S.tables, T.rows.Nonempty
    · have hp : (∀ x, Fintype.card (Domains S.domains x) ≠ 0) ∧
          (∀ T ∈ S.tables, T.rows.Nonempty) := ⟨hdomains, ht⟩
      rw [ite_eq_left ht, ite_eq_left hp]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
      congr 1
      simp only [recordOf]
      congr 1
      change _ = (((S.tables.map ExplicitCSPTablesSpec.normalize).filter
        (fun T => decide (¬ isFull T))).dedup).map (tableRecord number S)
      rw [← List.dedup_map_of_injective (tableRecord_injective number S)]
      congr 1
      generalize S.tables = ts
      induction ts with
      | nil => rfl
      | cons T ts ih =>
        by_cases h : isFull (ExplicitCSPTablesSpec.normalize T) <;> simp [P, h, ih]
    · have hp : ¬ ((∀ x, Fintype.card (Domains S.domains x) ≠ 0) ∧
          (∀ T ∈ S.tables, T.rows.Nonempty)) := fun h => ht h.2
      rw [ite_eq_right ht, ite_eq_right hp]
      rfl
  · cases hd : (recordOf number S).domains.any List.isEmpty
    · exact (hdomains ((domains_any_empty number S).mp hd)).elim
    · have hp : ¬ ((∀ x, Fintype.card (Domains S.domains x) ≠ 0) ∧
          (∀ T ∈ S.tables, T.rows.Nonempty)) := fun h => hdomains h.1
      rw [ite_eq_right hp]
      rfl


private theorem domains_restorable (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord)
    (h : R.domains.all (fun ds => domainReply number w (writeList unary ds) == [true, true])) :
    ∀ i : Fin R.domains.length, Frame.operationClosed (w := w) (domainOf number R i) ∧
      R.domains[i] = domainTokens number (domainOf number R i) := by
  intro i
  have hgood := beq_iff_eq.mp (List.all_eq_true.mp h _ (List.getElem_mem i.isLt))
  change domainReply number w (writeList unary R.domains[i]) = [true, true] at hgood
  unfold domainReply at hgood
  cases he : FrameLocalTablesSpec.decodeDomain number (writeList unary R.domains[i]) with
  | none => rw [he] at hgood; contradiction
  | some U =>
    have hu := (FrameLocalTables.localRoundTrips number).2.2.2 _ U he
    have htokens : R.domains[i] = domainTokens number U := by
      have h := (readValues_exact (domainTokens number U) (writeList unary R.domains[i]) []).mpr
        (by simpa [domainWord, FrameLocalTablesSpec.counted, writeList] using hu.symm)
      rw [(readValues_exact R.domains[i] (writeList unary R.domains[i]) []).mpr (by simp)] at h
      exact congrArg Prod.fst (Option.some.inj h)
    have hU : domainOf number R i = U := by
      ext a
      rw [mem_domainOf, htokens]
      simp only [domainTokens, FrameLocalTablesSpec.tokens, List.mem_map, Finset.mem_sort]
      constructor
      · rintro ⟨b, hb, hab⟩
        rw [number.injective (Fin.ext hab)] at hb
        exact hb
      · exact fun ha => ⟨a, ha, rfl⟩
    refine ⟨?_, by rw [hU, htokens]⟩
    rw [he] at hgood
    simpa [hU] using hgood

private theorem mapM_some_iff {X Y : Type*} (f : X → Option Y) (xs : List X) :
    (∃ ys, xs.mapM f = some ys) ↔ ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases h : f x with
    | none => simp [h]
    | some y =>
      simp only [Option.bind_eq_bind, Option.bind_some, List.forall_mem_cons, h,
        Option.some.injEq, exists_eq', true_and]
      rw [← ih]
      cases xs.mapM f <;> simp

private theorem getElem_mapM {X Y : Type*} {f : X → Option Y} {xs : List X} {ys : List Y}
    (h : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ (i : Nat) (hx : i < xs.length), f xs[i] = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst ys
    simp
  | cons x xs ih =>
    have h' : (f x).bind (fun y => (xs.mapM f).bind fun ys => some (y :: ys)) = some ys := by
      simpa only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] using h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨tail, htail, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    obtain ⟨hlen, hget⟩ := ih htail
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro i hi
    cases i with
    | zero => exact hy
    | succ i => exact hget i (by simpa using hi)

private theorem splitRawWord (number : A ≃ Fin (Fintype.card A)) {r : Nat} (P : RawTable A r)
    (ds : List (List Nat)) (T : TableRecord) (h : rawWord number P = rawInput ds T) :
    ds = List.ofFn (fun i => domainTokens number (P.domains i)) ∧
      T.rows = (orderedRows P.table).map (FrameLocalTablesSpec.tokens number) := by
  let domains := List.ofFn fun i => domainTokens number (P.domains i)
  let rows := (orderedRows P.table).map (FrameLocalTablesSpec.tokens number)
  have he : writeList (writeList unary) domains ++ writeList (writeList unary) rows =
      writeList (writeList unary) ds ++ writeList (writeList unary) T.rows := by
    have hword : rawWord number P = writeList (writeList unary) domains ++
        writeList (writeList unary) rows := by
      rw [show domains = (List.ofFn P.domains).map (domainTokens number) by
        rw [List.map_ofFn]; rfl]
      simp only [rows, rawWord, rowsWord, FrameLocalTablesSpec.counted, writeList,
        List.length_map, List.flatMap_map]
      rfl
    exact hword.symm.trans h
  have h1 := (readValueLists_exact domains _ (writeList (writeList unary) rows)).mpr he.symm
  have h2 := (readValueLists_exact ds _ (writeList (writeList unary) T.rows)).mpr rfl
  rw [h2] at h1
  have eq := Option.some.inj h1
  have hr := (readValueLists_exact rows (writeList (writeList unary) T.rows) []).mpr
    (by simpa using congrArg Prod.snd eq)
  rw [(readValueLists_exact T.rows _ []).mpr (by simp)] at hr
  exact ⟨congrArg Prod.fst eq, congrArg Prod.fst (Option.some.inj hr)⟩

private theorem inspection_exists_raw (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (R : FrameRecord) (T : TableRecord) (h : ∃ ans, inspectTable number w k R.domains T = some ans) :
    T.scope.length ≤ k ∧ T.scope.Pairwise (· < ·) ∧
      ∃ (ds : List (List Nat)) (r : Nat) (P : RawTable A r), atScope R.domains T = some ds ∧
        ds = List.ofFn (fun i => domainTokens number (P.domains i)) ∧
        T.rows = (orderedRows P.table).map (FrameLocalTablesSpec.tokens number) := by
  obtain ⟨ans, h⟩ := h
  unfold inspectTable at h
  split at h
  · rename_i hguard
    simp only [Option.bind_eq_bind] at h
    obtain ⟨ds, hds, ha⟩ := Option.bind_eq_some_iff.mp h
    have hnonempty : (tableReply number w k (rawInput ds T)).isEmpty = false := by
      cases ht : tableReply number w k (rawInput ds T) with
      | nil => simp [ht, inspectReply] at ha
      | cons => rfl
    obtain ⟨r, P, _, hx, _⟩ := (FrameLocalTables.localReplyCorrect number w k).2.1 _ |>.mp hnonempty
    obtain ⟨hdom, hrows⟩ := splitRawWord number P ds T hx
    exact ⟨hguard.1, hguard.2, ds, r, P, hds, hdom, hrows⟩
  · contradiction


private theorem tableOf_canonical (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord)
    (closed : ∀ i, Frame.operationClosed (w := w) (domainOf number R i))
    (canonical : ∀ i : Fin R.domains.length,
      R.domains[i] = domainTokens number (domainOf number R i))
    (T : TableRecord) (ht : T.scope.Pairwise (· < ·))
    {r : Nat} (P : RawTable A r)
    (ha : atScope R.domains T = some (List.ofFn (fun i => domainTokens number (P.domains i))))
    (hrows : T.rows = (orderedRows P.table).map (FrameLocalTablesSpec.tokens number)) :
    let S : Frame.{a,0} w := ⟨Fin R.domains.length, inferInstance, inferInstance,
      domainOf number R, fun i => (closed i).subuniverse, R.tables.map (tableOf number R)⟩
    tableRecord number S (tableOf number R T) = T := by
  classical
  let Q := tableOf number R T
  have memQ (i : Fin R.domains.length) : i ∈ Q.scope ↔ i.val ∈ T.scope := by
    simp [Q, tableOf]
  obtain ⟨hlen, hget⟩ := getElem_mapM ha
  have hr : T.scope.length = r := hlen.trans List.length_ofFn
  have hocc (i : Fin r) : ∃ (h : T.scope[i.val]'(hr ▸ i.isLt) < R.domains.length),
      R.domains[T.scope[i.val]'(hr ▸ i.isLt)] = domainTokens number (P.domains i) := by
    have ie : i.val < T.scope.length := hr ▸ i.isLt
    have hh := hget i.val ie
    rw [List.getElem?_eq_getElem (l := List.ofFn (fun i => domainTokens number (P.domains i)))
      (by simp), List.getElem_ofFn] at hh
    exact List.getElem?_eq_some_iff.mp hh
  let f (i : Fin r) : Q.scope :=
    ⟨⟨T.scope[i.val]'(hr ▸ i.isLt), (hocc i).choose⟩,
      (memQ _).mpr (List.getElem_mem (hr ▸ i.isLt))⟩
  have hf : StrictMono f := by
    intro i j hij
    exact ht.rel_getElem_of_lt (hr ▸ i.isLt) (hr ▸ j.isLt) hij
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp ((memQ q.val).mp q.property)
    exact ⟨⟨j, hr ▸ hj⟩, Subtype.ext (Fin.ext eq)⟩
  let e := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hf) surj
  have eApply (i : Fin r) : e i = f i := rfl
  have equalD (i : Fin r) : P.domains i = domainOf number R (e i).val := by
    have eq := (hocc i).choose_spec
    change R.domains[(f i).val] = domainTokens number (P.domains i) at eq
    rw [canonical (f i).val] at eq
    rw [eApply]
    have e' : (P.domains i).sort (· ≤ ·) = (domainOf number R (f i).val).sort (· ≤ ·) :=
      (List.map_injective_iff.mpr (fun x y (h : (number x).val = (number y).val) =>
        number.injective (Fin.ext h))) eq.symm
    simpa using congrArg List.toFinset e'
  let j : P.table.scope ≃o Q.scope :=
    { toFun := fun i => e i.val
      invFun := fun q => ⟨e.symm q, Finset.mem_univ _⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply i.val)
      right_inv := e.apply_symm_apply
      map_rel_iff' := e.le_iff_le }
  have hkey : Q.rows.image rowKey = P.rows.image rowKey := by
    have hmem (q : ScopeTuple (Domains (domainOf number R)) Q.scope) :
        q ∈ Q.rows ↔ (rowKey q).map (fun a => (number a).val) ∈ T.rows := by
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q))
    have inj : Function.Injective (FrameLocalTablesSpec.tokens number) :=
      List.map_injective_iff.mpr fun _ _ h => number.injective (Fin.ext h)
    ext key
    constructor
    · intro hk
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨s, hs, he⟩ := List.mem_map.mp (hrows ▸ (hmem q).mp hq)
      have he' : s = rowKey q := inj he
      rw [← he']
      exact (Finset.mem_sort _).mp hs
    · intro hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      change ScopeTuple (Domains P.domains) P.table.scope at p
      let q : ScopeTuple (Domains (domainOf number R)) Q.scope := fun i =>
        ⟨(p (j.symm i)).val, by
          have hq : e (j.symm i).val = i := j.apply_symm_apply i
          rw [← congrArg Subtype.val hq, ← equalD]
          exact (p (j.symm i)).property⟩
      have hkey : rowKey q = rowKey p := by
        change ((Finset.univ : Finset Q.scope).sort (· ≤ ·)).map
          ((fun l => (p l).val) ∘ j.symm) = _
        rw [← List.map_map, sort_univ_map]
        rfl
      refine Finset.mem_image.mpr ⟨q, (hmem q).mpr ?_, hkey⟩
      rw [hkey, hrows]
      exact List.mem_map.mpr ⟨rowKey p,
        (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hp), rfl⟩
  have hsorted : (Q.scope.sort (· ≤ ·)).map Fin.val = T.scope := by
    apply List.SortedLT.eq_of_mem_iff
    · exact (Q.scope.sortedLT_sort.pairwise.map Fin.val fun _ _ h => h).sortedLT
    · exact ht.sortedLT
    · intro z
      constructor
      · intro hz
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
        exact (memQ q).mp ((Finset.mem_sort _).mp hq)
      · intro hz
        obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hz
        let i' : Fin r := ⟨i, hr ▸ hi⟩
        exact List.mem_map.mpr ⟨(f i').val, (Finset.mem_sort _).mpr (f i').property, eq⟩
  let S : Frame.{a,0} w := ⟨Fin R.domains.length, inferInstance, inferInstance,
    domainOf number R, fun i => (closed i).subuniverse, R.tables.map (tableOf number R)⟩
  change tableRecord number S Q = T
  apply (show ∀ {P Q : TableRecord}, P.scope = Q.scope → P.rows = Q.rows → P = Q from by
    rintro ⟨p, r⟩ ⟨q, s⟩ h₁ h₂; cases h₁; cases h₂; rfl)
  · have hidx (i : Fin R.domains.length) :
        ((Finset.univ : Finset (Fin R.domains.length)).sort (· ≤ ·)).idxOf i = i.val := by
      rw [Fin.sort_univ, List.idxOf_finRange]
    exact (List.map_congr_left fun i _ => hidx i).trans hsorted
  · change ((Q.rows.image rowKey).sort (· ≤ ·)).map (FrameLocalTablesSpec.tokens number) = T.rows
    rw [hkey, hrows]
    rfl


/-- An accepted scan certifies that syntax and ordering survived reconstruction
of the finite frame with ordinal variables. -/
theorem inspectRecord_restorable (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (R : FrameRecord) (h : ∃ ts, inspectRecord number w k R = some ts) :
    ∃ S, restore number w k R = some S := by
  obtain ⟨ts, h⟩ := h
  unfold inspectRecord at h
  split at h
  · rename_i hdomains
    have hc := domains_restorable number R hdomains
    let closed := fun i => (hc i).1
    let S : Frame.{a,0} w := ⟨Fin R.domains.length, inferInstance, inferInstance,
      domainOf number R, fun i => (closed i).subuniverse, R.tables.map (tableOf number R)⟩
    have ht := (mapM_some_iff (inspectTable number w k R.domains) R.tables).mp ⟨ts, h⟩
    have hexact : recordOf number S = R := by
      apply (show ∀ {P Q : FrameRecord}, P.domains = Q.domains → P.tables = Q.tables → P = Q from by
        rintro ⟨p, r⟩ ⟨q, s⟩ h₁ h₂; cases h₁; cases h₂; rfl)
      · change (S.vars.map (fun x => (S.values x).map (fun a => (number a.val).val))) = R.domains
        have hs : S.vars = List.finRange R.domains.length := Fin.sort_univ _
        rw [hs, ← List.ofFn_eq_map]
        apply List.ext_getElem
        · simp
        · intro i h₁ hi
          rw [List.getElem_ofFn]
          have hv := (values_sorted S ⟨i, hi⟩)
          change ((S.values ⟨i, hi⟩).map (fun a => (number a.val).val)) = R.domains[i]
          have hdi : R.domains[i] = domainTokens number (domainOf number R ⟨i, hi⟩) :=
            (hc ⟨i, hi⟩).2
          rw [hdi]
          change (S.values ⟨i, hi⟩).map (fun a => (number a.val).val) =
            domainTokens number (S.domains ⟨i, hi⟩)
          unfold domainTokens FrameLocalTablesSpec.tokens
          rw [← hv, List.map_map]
          rfl
      · change (R.tables.map (tableOf number R)).map (tableRecord number S) = R.tables
        rw [List.map_map]
        conv_rhs => rw [← List.map_id R.tables]
        apply List.map_congr_left
        intro T hT
        obtain ⟨_, hs, ds, r, P, hscope, hd, hrows⟩ :=
          inspection_exists_raw number k R T (ht T hT)
        rw [hd] at hscope
        exact tableOf_canonical number R closed (fun i => (hc i).2) T hs P hscope hrows
    unfold restore
    have hArity : ∀ T ∈ R.tables, T.scope.length ≤ k := fun T hT =>
      (inspection_exists_raw number k R T (ht T hT)).1
    rw [ite_eq_left hArity, dite_eq_left closed]
    refine ⟨S, ?_⟩
    change (if recordOf number S = R then some S else none) = some S
    rw [ite_eq_left hexact]
  · contradiction

/-- The bounded local lookups and ordinal scans recognize exactly the syntax
parser's canonical raw frames, including closed empty domains and empty tables. -/
theorem inspectRecord_valid (number : A ≃ Fin (Fintype.card A)) (k : Nat) (R : FrameRecord) :
    (inspectRecord number w k R).isSome ↔ (restore number w k R).isSome := by
  simp only [Option.isSome_iff_exists]
  constructor
  · exact inspectRecord_restorable number k R
  · rintro ⟨S, hS⟩
    obtain ⟨he, hk⟩ := restore_shape number k R S hS
    rw [← he, inspectRecord_recordOf number k S hk]
    exact ⟨_, rfl⟩

/-- The normalization obtained by inspecting the explicitly coded records, then
discarding full tables and deduplicating, agrees on every input word. -/
theorem normalizeRecord_word (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) :
    frameReply (((readRecord input).bind (normalizeRecord number w k)).map writeRecord) =
      normalizeFrame number w k input := by
  change frameReply (((FrameEncodingSpec.readRecord input).bind
    (normalizeRecord number w k)).map FrameEncodingSpec.writeRecord) =
      FrameEncodingSpec.normalizeFrame number w k input
  unfold FrameEncodingSpec.normalizeFrame FrameEncodingSpec.parseFrame
  cases hr : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    simp only [Option.bind_some]
    cases hs : restore number w k R with
    | none =>
      have hnone : inspectRecord number w k R = none := by
        cases hi : inspectRecord number w k R with
        | none => rfl
        | some _ =>
          have h := (inspectRecord_valid (w := w) number k R).mp (by simp [hi])
          simp [hs] at h
      simp [normalizeRecord, hnone, frameReply]
    | some S =>
      obtain ⟨he, hk⟩ := restore_shape number k R S hs
      rw [← he, normalizeRecord_recordOf number k S hk]
      simp only [Option.map_map]
      rfl

end RecordNormalization


section ControlInspection

open FrameEncodingSpec (FrameRecord recordOf restore)
open FiniteDecisionSpec
open TimeModelSpec (Word unary)

namespace ControlSummary

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The two table extrema used by the control subroutines can be accumulated
while the validated stream is traversed. -/
def inspectionSummary (R : FrameRecord) (tables : List RecordNormalization.TableInspection) : Word :=
  tables.isEmpty :: tables.all (fun T => decide (0 < T.rowCount)) ::
    RankSummary.encode (RecordStatistics.domainMaximum R,
      tables.foldr (fun T acc => max T.rank acc) 0)

theorem inspectionSummary_recordOf (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (S : Frame.{u,0} w) :
    inspectionSummary (recordOf number S) (S.tables.map (RecordNormalization.canonicalInspection number k S)) =
      S.tables.isEmpty :: S.tables.all (fun T => decide T.rows.Nonempty) ::
        RankSummary.encode (S.rank k) := by
  simp only [inspectionSummary, List.isEmpty_map, List.all_map, List.foldr_map, Function.comp_def,
    RecordNormalization.canonicalInspection, RecordStatistics.domainMaximum_recordOf,
    Frame.rank, Frame.tableRank, Finset.card_pos]

/-- Read an exact record and collect its raw control fields using checked
local inspections. The semantic rejection covers every malformed record. -/
noncomputable def inspectWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) : Word :=
  ((readRecord input).bind fun R =>
    (RecordNormalization.inspectRecord number w k R).map (inspectionSummary R)).getD []

theorem inspectWord_eq (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (input : Word) : inspectWord number w k input = frame number w k input := by
  unfold inspectWord frame FrameEncoding.parseFrame FrameEncodingSpec.parseFrame FrameEncoding.readRecord
  cases hr : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    simp only [Option.bind_some]
    cases hs : restore number w k R with
    | none =>
      suffices hn : RecordNormalization.inspectRecord number w k R = none by simp [hn]
      cases hi : RecordNormalization.inspectRecord number w k R with
      | none => rfl
      | some _ =>
        have h := (RecordNormalization.inspectRecord_valid (w := w) number k R).mp (by simp [hi])
        simp [hs] at h
    | some S =>
      obtain ⟨he, hS⟩ := restore_shape number k R S hs
      rw [← he, RecordNormalization.inspectRecord_recordOf number k S hS]
      exact inspectionSummary_recordOf number k S

end ControlSummary

end ControlInspection


section BoundedPrefix

noncomputable section

open TimeModelSpec (Word polyTime)
open FrameWordScansSpec
open Turing
open Function (update)
open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

namespace BoundedPrefix

set_option backward.isDefEq.respectTransparency false

/-- Select the first accepted prefix, reading at most the stated number of bits. -/
def readFrom (lookup : Word → Option Word) : Nat → Word → Word → Option (Word × Word)
  | 0, seen, tail => (lookup seen).map fun answer => (answer, tail)
  | fuel + 1, seen, tail =>
    match lookup seen with
    | some answer => some (answer, tail)
    | none =>
      match tail with
      | [] => none
      | bit :: rest => readFrom lookup fuel (seen ++ [bit]) rest

def read (bound : Nat) (lookup : Word → Option Word) (input : Word) :
    Option (Word × Word) := readFrom lookup bound [] input

def reply (bound : Nat) (lookup : Word → Option Word) (input : Word) : Word :=
  ((read bound lookup input).map fun (answer, tail) => true :: answer ++ tail).getD []

private theorem readFrom_sound {lookup : Word → Option Word} (fuel : Nat) (seen input : Word)
    {answer tail : Word} (h : readFrom lookup fuel seen input = some (answer, tail)) :
    ∃ used : Word, used.length ≤ fuel ∧ input = used ++ tail ∧
      lookup (seen ++ used) = some answer := by
  cases fuel with
  | zero =>
    obtain ⟨value, hfound, heq⟩ := Option.map_eq_some_iff.mp h
    cases heq
    exact ⟨[], by simp, by simp, by simpa using hfound⟩
  | succ fuel =>
    cases hfind : lookup seen with
    | some value =>
      simp only [readFrom, hfind, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp, by simp, by simpa using hfind⟩
    | none =>
      cases input with
      | nil => simp [readFrom, hfind] at h
      | cons bit rest =>
        simp only [readFrom, hfind] at h
        rcases readFrom_sound fuel (seen ++ [bit]) rest h with ⟨used, hsize, rfl, hfound⟩
        exact ⟨bit :: used, by simpa using hsize, rfl, by
          simpa only [List.append_assoc, List.singleton_append] using hfound⟩
termination_by fuel

theorem read_sound {bound : Nat} {lookup : Word → Option Word} {input answer tail : Word}
    (h : read bound lookup input = some (answer, tail)) :
    ∃ used : Word, used.length ≤ bound ∧ input = used ++ tail ∧ lookup used = some answer := by
  simpa [read] using readFrom_sound bound [] input h

private theorem readFrom_complete {lookup : Word → Option Word} (used : Word)
    (fuel : Nat) (seen tail answer : Word) (hsize : used.length ≤ fuel)
    (hfound : lookup (seen ++ used) = some answer)
    (first : ∀ p : Word, p <+: used → p ≠ used → lookup (seen ++ p) = none) :
    readFrom lookup fuel seen (used ++ tail) = some (answer, tail) := by
  induction used generalizing fuel seen with
  | nil =>
    have hf : lookup seen = some answer := by simpa using hfound
    cases fuel <;> simp [readFrom, hf]
  | cons b used ih =>
    have hnone : lookup seen = none := by
      simpa using first [] (by simp) (by simp)
    cases fuel with
    | zero => simp at hsize
    | succ fuel =>
      simp only [List.cons_append, readFrom, hnone]
      apply ih fuel (seen ++ [b])
      · simpa using hsize
      · simpa only [List.append_assoc, List.singleton_append] using hfound
      · intro p hp hne
        have h := first (b :: p) (by simpa using hp) (by simpa using hne)
        simpa only [List.append_assoc, List.singleton_append] using h

theorem read_complete {bound : Nat} {lookup : Word → Option Word} {used tail answer : Word}
    (hsize : used.length ≤ bound) (hfound : lookup used = some answer)
    (first : ∀ p : Word, p <+: used → p ≠ used → lookup p = none) :
    read bound lookup (used ++ tail) = some (answer, tail) :=
  readFrom_complete used bound [] tail answer hsize hfound first


private inductive Port
  | input | buffer | output
  deriving DecidableEq, Fintype

private noncomputable instance (bound : Nat) : Fintype (ShortWord bound) :=
  let : Finite (ShortWord bound) := shortWord_finite bound
  Fintype.ofFinite _

private inductive Label (bound replyBound : Nat)
  | inspect (seen : ShortWord bound)
  | reverse (answer : ShortWord replyBound)
  | restore (answer : ShortWord replyBound)
  | emit (answer : ShortWord replyBound) (remaining : Fin (replyBound + 2))
  | reject | finish
  deriving Fintype

private def answerCode (answer : Word) : Word := true :: answer

private def code (lookup : Word → Option Word) {bound replyBound : Nat} :
    Label bound replyBound → Instruction Port (Label bound replyBound)
  | .inspect seen =>
    match lookup seen.val with
    | some answer =>
      if h : answer.length ≤ replyBound then .go (.reverse ⟨answer, h⟩)
      else .go .reject
    | none =>
      if h : seen.val.length < bound then
        .pop .input fun
          | none => .finish
          | some bit => .inspect ⟨seen.val ++ [bit], by simpa using h⟩
      else .go .reject
  | .reverse answer => .transfer .input .buffer (by decide) (.restore answer)
  | .restore answer => .transfer .buffer .output (by decide)
    (.emit answer ⟨(answerCode answer.val).length, by
      simpa [answerCode, Nat.succ_lt_succ_iff] using Nat.lt_succ_of_le answer.property⟩)
  | .emit _ ⟨0, _⟩ => .go .finish
  | .emit answer ⟨i + 1, hi⟩ =>
    .push .output ((answerCode answer.val)[i]?.getD false) (.emit answer ⟨i, Nat.lt_of_succ_lt hi⟩)
  | .reject => .discard .input .finish
  | .finish => .stop

private def stock (input buffer output : Word) : Port → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[simp] private theorem updateInput (input buffer output next : Word) :
    update (stock input buffer output) .input next = stock next buffer output := by
  funext port
  cases port <;> rfl

@[simp] private theorem updateBuffer (input buffer output next : Word) :
    update (stock input buffer output) .buffer next = stock input next output := by
  funext port
  cases port <;> rfl

@[simp] private theorem updateOutput (input buffer output next : Word) :
    update (stock input buffer output) .output next = stock input buffer next := by
  funext port
  cases port <;> rfl

private theorem emit_runs {bound replyBound : Nat} (lookup : Word → Option Word)
    (answer : ShortWord replyBound) (i : Nat) (hi : i ≤ (answerCode answer.val).length)
    (output : Word) :
    let program : Label bound replyBound → Instruction Port (Label bound replyBound) := code lookup
    Runs program
      ⟨some (.emit answer ⟨i, Nat.lt_of_le_of_lt hi (by
          simpa [answerCode, Nat.succ_lt_succ_iff] using Nat.lt_succ_of_le answer.property)⟩),
        none, stock [] [] output⟩
      ⟨none, none, stock [] [] ((answerCode answer.val).take i ++ output)⟩ (i + 2) := by
  intro program
  induction i generalizing output with
  | zero =>
    have hfirst : Runs program
        ⟨some (.emit answer ⟨0, by omega⟩), none, stock [] [] output⟩
        ⟨some .finish, none, stock [] [] output⟩ 1 := Runs.one rfl
    have hlast : Runs program
        ⟨some .finish, none, stock [] [] output⟩
        ⟨none, none, stock [] [] output⟩ 1 := Runs.one rfl
    simpa using hfirst.append hlast
  | succ i ih =>
    have hi' : i < (answerCode answer.val).length := Nat.lt_of_succ_le hi
    have hfin : i + 1 < replyBound + 2 := by
      have ha := answer.property
      simp [answerCode] at hi
      omega
    let bit := (answerCode answer.val)[i]
    have hfirst : Runs program
        ⟨some (.emit answer ⟨i + 1, hfin⟩), none, stock [] [] output⟩
        ⟨some (.emit answer ⟨i, by omega⟩), none, stock [] [] (bit :: output)⟩ 1 := by
      apply Runs.one
      change some (⟨some (.emit answer ⟨i, _⟩), none,
        update (stock [] [] output) .output (((answerCode answer.val)[i]?.getD false) :: output)⟩ :
          Config Port (Label bound replyBound)) = _
      rw [List.getElem?_eq_getElem hi']
      simp [bit]
    rw [List.take_succ_eq_append_getElem hi', List.append_assoc, List.singleton_append]
    exact (hfirst.append (ih hi'.le (bit :: output))).mono (by omega)

private theorem accepted_runs {bound replyBound : Nat} (lookup : Word → Option Word)
    (seen : ShortWord bound) (answer : ShortWord replyBound) (tail : Word) (reg : Option Bool)
    (found : lookup seen.val = some answer.val) :
    let program : Label bound replyBound → Instruction Port (Label bound replyBound) := code lookup
    Runs program ⟨some (.inspect seen), reg, stock tail [] []⟩
      ⟨none, none, stock [] [] (true :: answer.val ++ tail)⟩
      (2 * tail.length + answer.val.length + 6) := by
  intro program
  have hfirst : Runs program ⟨some (.inspect seen), reg, stock tail [] []⟩
      ⟨some (.reverse answer), reg, stock tail [] []⟩ 1 := by
    cases answer with
    | mk w hw =>
      apply Runs.one
      simp [program, compile, code, found, hw]
  have hreverse : ExactRuns program ⟨some (.reverse answer), reg, stock tail [] []⟩
      ⟨some (.restore answer), none, stock [] tail.reverse []⟩ (tail.length + 1) := by
    simpa only [stock, List.append_nil, updateInput, updateBuffer] using
      transfer_runs program (Label.reverse answer) (Label.restore answer)
        Port.input Port.buffer (by decide) rfl (stock tail [] []) reg
  let last : Fin (replyBound + 2) := ⟨(answerCode answer.val).length, by
    simpa [answerCode, Nat.succ_lt_succ_iff] using Nat.lt_succ_of_le answer.property⟩
  have hrestore : ExactRuns program ⟨some (.restore answer), none, stock [] tail.reverse []⟩
      ⟨some (.emit answer last), none, stock [] [] tail⟩ (tail.length + 1) := by
    simpa only [stock, List.append_nil, List.length_reverse, List.reverse_reverse,
      updateBuffer, updateOutput] using
      transfer_runs program (Label.restore answer) (Label.emit answer last) Port.buffer Port.output
        (by decide) rfl (stock [] tail.reverse []) none
  have hemit := emit_runs (bound := bound) lookup answer (answerCode answer.val).length le_rfl tail
  simp only [List.take_length] at hemit
  change Runs program ⟨some (.emit answer last), none, stock [] [] tail⟩
    ⟨none, none, stock [] [] (true :: answer.val ++ tail)⟩ (answer.val.length + 3) at hemit
  exact (((hfirst.append (hreverse.bounded le_rfl)).append (hrestore.bounded le_rfl)).append
    hemit).mono (by omega)

private def encodeReply : Option (Word × Word) → Word
  | none => []
  | some (answer, tail) => true :: answer ++ tail

private theorem inspect_runs {bound replyBound : Nat} (lookup : Word → Option Word)
    (hout : ∀ seen answer, seen.length ≤ bound → lookup seen = some answer → answer.length ≤ replyBound)
    (fuel : Nat) (seen : ShortWord bound) (tail : Word) (reg : Option Bool)
    (hsize : seen.val.length + fuel = bound) :
    let program : Label bound replyBound → Instruction Port (Label bound replyBound) := code lookup
    Runs program ⟨some (.inspect seen), reg, stock tail [] []⟩
      ⟨none, none, stock [] [] (encodeReply (readFrom lookup fuel seen.val tail))⟩
      (2 * tail.length + replyBound + 6) := by
  intro program
  cases hfind : lookup seen.val with
  | some answer =>
    have ha := hout seen.val answer seen.property hfind
    have result : readFrom lookup fuel seen.val tail = some (answer, tail) := by
      cases fuel <;> simp [readFrom, hfind]
    rw [result]
    apply (accepted_runs lookup seen ⟨answer, ha⟩ tail reg hfind).mono
    change 2 * tail.length + answer.length + 6 ≤ 2 * tail.length + replyBound + 6
    omega
  | none =>
    cases fuel with
    | zero =>
      have hfull : ¬seen.val.length < bound := by omega
      have hfirst : Runs program ⟨some (.inspect seen), reg, stock tail [] []⟩
          ⟨some .reject, reg, stock tail [] []⟩ 1 := by
        apply Runs.one
        simp [program, code, compile, hfind, hfull]
      have hreject : ExactRuns program ⟨some .reject, reg, stock tail [] []⟩
          ⟨some .finish, none, stock [] [] []⟩ (tail.length + 1) := by
        simpa only [stock, updateInput] using
          discard_runs program Label.reject Label.finish Port.input rfl (stock tail [] []) reg
      have hlast : Runs program ⟨some .finish, none, stock [] [] []⟩
          ⟨none, none, stock [] [] []⟩ 1 := Runs.one rfl
      simp only [readFrom, hfind, Option.map_none, encodeReply]
      exact ((hfirst.append (hreject.bounded le_rfl)).append hlast).mono (by omega)
    | succ fuel =>
      have hroom : seen.val.length < bound := by omega
      cases tail with
      | nil =>
        have hfirst : Runs program ⟨some (.inspect seen), reg, stock [] [] []⟩
            ⟨some .finish, none, stock [] [] []⟩ 1 := by
          apply Runs.one
          simp [program, code, compile, hfind, hroom, TM2.step, TM2.stepAux, stock]
        have hlast : Runs program ⟨some .finish, none, stock [] [] []⟩
            ⟨none, none, stock [] [] []⟩ 1 := Runs.one rfl
        simp only [readFrom, hfind, encodeReply, List.length_nil, Nat.mul_zero, Nat.zero_add]
        exact (hfirst.append hlast).mono (by omega)
      | cons bit tail =>
        let next : ShortWord bound := ⟨seen.val ++ [bit], by simpa using hroom⟩
        have hfirst : Runs program ⟨some (.inspect seen), reg, stock (bit :: tail) [] []⟩
            ⟨some (.inspect next), some bit, stock tail [] []⟩ 1 := by
          apply Runs.one
          simp [program, code, compile, hfind, hroom, TM2.step, TM2.stepAux, stock, next]
        have hn : next.val.length + fuel = bound := by
          simp only [next, List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          omega
        have hrest := inspect_runs lookup hout fuel next tail (some bit) hn
        simp only [readFrom, hfind]
        exact (hfirst.append hrest).mono (by simp only [List.length_cons]; omega)
termination_by fuel

/-- Read a bounded prefix and preserve its unconsumed suffix. Oversized or
unrecognized prefixes yield an empty reply after the input stack is cleared. -/
theorem time (bound replyBound : Nat) (lookup : Word → Option Word)
    (hout : ∀ seen answer, seen.length ≤ bound → lookup seen = some answer → answer.length ≤ replyBound) :
    polyTime id id (reply bound lookup) := by
  let program : Label bound replyBound → Instruction Port (Label bound replyBound) := code lookup
  let start : Label bound replyBound := .inspect ⟨[], by simp⟩
  let tm := machine program Port.input Port.output start
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool)
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (replyBound + 6))
  intro input
  change Runs program (initList tm (input.map id))
    (haltList tm ((reply bound lookup input).map id)) _
  have hi : initList tm input = ⟨some start, none, stock input [] []⟩ := by
    unfold initList
    congr 1
    funext port
    change Port at port
    cases port <;> rfl
  have hf (out : Word) : haltList tm out = ⟨none, none, stock [] [] out⟩ := by
    unfold haltList
    congr 1
    funext port
    change Port at port
    cases port <;> rfl
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  change Runs program (initList tm input) (haltList tm (reply bound lookup input)) _
  rw [hi, hf]
  have eq : reply bound lookup input = encodeReply (read bound lookup input) := by
    unfold reply
    cases read bound lookup input with
    | none => rfl
    | some p => cases p; rfl
  rw [eq]
  exact (inspect_runs lookup hout bound (⟨[], by simp⟩ : ShortWord bound) input none (by simp)).mono
    (by omega)

section Domains

open TimeModelSpec (unary readUnary)
open FrameEncodingSpec (writeList readCounted)

variable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}

/-- A domain block has a constant size bound for the fixed carrier. -/
def domainWidth (d : Nat) : Nat := d + 1 + d * d

/-- A complete closed-domain block yields its cardinality and its own
unaltered encoding. The canonical order is checked by the finite dictionary. -/
def domainLookup (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (block : Word) : Option Word := do
  let (xs, []) ← readCounted readUnary block | none
  if FrameLocalTablesSpec.domainReply number w block = [true, true] then
    some (unary xs.length ++ block)
  else none

def readDomain (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) : Option (Word × Word) := do
  let (xs, rest) ← readCounted readUnary input
  let block := writeList unary xs
  if FrameLocalTablesSpec.domainReply number w block = [true, true] then
    some (unary xs.length ++ block, rest)
  else none

private theorem domainLookup_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    {block answer : Word} :
    domainLookup number w block = some answer ↔
      ∃ xs : List Nat, block = writeList unary xs ∧
        FrameLocalTablesSpec.domainReply number w block = [true, true] ∧
        answer = unary xs.length ++ block := by
  unfold domainLookup
  constructor
  · intro h
    obtain ⟨⟨xs, rest⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil =>
      change (if FrameLocalTablesSpec.domainReply number w block = [true, true] then
        some (unary xs.length ++ block) else none) = some answer at hf
      split at hf
      · rename_i hdom
        exact ⟨xs, by simpa using (readValues_exact xs block []).mp hr, hdom,
          (Option.some.inj hf).symm⟩
      · contradiction
    | cons b rest => contradiction
  · rintro ⟨xs, hblock, hdom, rfl⟩
    have hr := (readValues_exact xs block []).mpr (by simpa using hblock)
    simp [hr, hdom]

private theorem domainReply_bound
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) {block : Word}
    (hdom : FrameLocalTablesSpec.domainReply number w block = [true, true]) :
    block.length ≤ domainWidth (Fintype.card A) := by
  have hs : (FrameLocalTablesSpec.domainReply number w block).isEmpty = false := by simp [hdom]
  obtain ⟨U, hU⟩ := ((FrameLocalTables.localReplyCorrect number w 0).2.2.2 block).mp hs
  rw [← hU]
  exact (FrameLocalTables.localWordBounds number).1 U

private theorem domainLookup_first
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (xs : List Nat) (p : Word) (hp : p <+: writeList unary xs)
    (hne : p ≠ writeList unary xs) : domainLookup number w p = none := by
  cases hfound : domainLookup number w p with
  | none => rfl
  | some o =>
    obtain ⟨ys, he, _, _⟩ := (domainLookup_exact number w).mp hfound
    obtain ⟨tail, ht⟩ := hp
    have h₁ : readCounted readUnary (writeList unary xs) = some (xs, ([] : Word)) :=
      (readValues_exact xs _ []).mpr (by simp)
    have h₂ : readCounted readUnary (writeList unary xs) = some (ys, tail) :=
      (readValues_exact ys _ tail).mpr (by rw [← he, ht])
    have ht' : tail = [] := by
      rw [h₁] at h₂
      exact (congrArg Prod.snd (Option.some.inj h₂)).symm
    exact False.elim (hne (by rw [ht', List.append_nil] at ht; exact ht))

theorem readDomain_eq (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (input : Word) :
    read (domainWidth (Fintype.card A)) (domainLookup number w) input = readDomain number w input := by
  apply Option.ext
  intro p
  rcases p with ⟨answer, tail⟩
  constructor
  · intro h
    obtain ⟨block, _, hinput, hlookup⟩ := read_sound h
    obtain ⟨xs, he, hdom, rfl⟩ := (domainLookup_exact number w).mp hlookup
    have hparse := (readValues_exact xs input tail).mpr (hinput.trans (by rw [he]))
    subst block
    simp [readDomain, hparse, hdom]
  · intro h
    obtain ⟨⟨xs, rest⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp h
    let block := writeList unary xs
    change (if FrameLocalTablesSpec.domainReply number w block = [true, true] then
      some (unary xs.length ++ block, rest) else none) = some (answer, tail) at hf
    split at hf
    · rename_i hdom
      injection hf with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have he := (readValues_exact xs input rest).mp hr
      rw [he]
      exact read_complete (domainReply_bound number w hdom)
        ((domainLookup_exact number w).mpr ⟨xs, rfl, hdom, rfl⟩)
        (domainLookup_first number w xs)
    · contradiction

/-- Read one canonical closed domain. The emitted count is unary, followed
by a copy of the domain block and the unconsumed suffix. -/
theorem readDomainTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id
      (fun input => ((readDomain number w input).map
        (fun (answer, tail) => true :: answer ++ tail)).getD []) := by
  let bound := domainWidth (Fintype.card A)
  have h := time bound (2 * bound + 1) (domainLookup number w) ?_
  · convert h using 1
    funext input
    simp only [reply, bound, readDomain_eq]
  · intro block answer hlen hlookup
    obtain ⟨xs, hblock, _, rfl⟩ := (domainLookup_exact number w).mp hlookup
    have hc : xs.length + 1 ≤ block.length := by
      rw [hblock]
      simp [writeList, unary]
    simp only [List.length_append, unary, List.length_replicate, List.length_cons,
      List.length_nil, Nat.zero_add]
    omega

end Domains

end BoundedPrefix

end

end BoundedPrefix


section OccurrenceScopeParsing

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary readUnary readList)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)

set_option backward.isDefEq.respectTransparency false

variable {K Label : Type} [DecidableEq K] {r : Nat}

/-- Before the countdown every occurrence is unclassified. -/
def emptyCountdown (r : Nat) : CountdownState r :=
  ⟨∅, ∅, fun _ => ∅⟩

private def slotSignal (i : Fin r) (bit : Option Bool) : CountdownState r :=
  ⟨if bit.isSome then {i} else ∅, if bit = some true then {i} else ∅, fun _ => ∅⟩

/-- Read one unary identifier into two stacks. The counting pass can consume
one copy while leaving the second copy available to emit the sorted scope. -/
def readScopeSlot (i : Fin r) (source counter saved : K)
    (loop next reject : Label) : CountdownStatement K Label r :=
  .pop source (fun _ bit => slotSignal i bit)
    (.branch (fun s => decide (i ∈ s.emptySlots))
      (.push counter (fun _ => true) (.push saved (fun _ => true) (.goto fun _ => loop)))
      (.branch (fun s => decide (i ∈ s.seen))
        (.load (fun _ => emptyCountdown r) (.goto fun _ => next))
        (.load (fun _ => emptyCountdown r) (.goto fun _ => reject))))

/-- The reader updates its source and the two selected slot stacks. -/
def scopeSlotStacks (source counter saved : K) (stock : K → Word)
    (input clock copy : Word) : K → Word :=
  update (update (update stock source input) counter clock) saved copy

private theorem scopeSlotStacks_source {src cnt sav : K} (hsc : src ≠ cnt) (hss : src ≠ sav)
    (stock : K → Word) (input a b : Word) : scopeSlotStacks src cnt sav stock input a b src = input := by
  simp [scopeSlotStacks, hsc, hss]

private theorem scopeSlotStacks_counter {src cnt sav : K} (hcs : cnt ≠ sav)
    (stock : K → Word) (input a b : Word) : scopeSlotStacks src cnt sav stock input a b cnt = a := by
  simp [scopeSlotStacks, hcs]

private theorem scopeSlotStacks_saved (src cnt sav : K) (stock : K → Word) (input a b : Word) :
    scopeSlotStacks src cnt sav stock input a b sav = b := by
  simp [scopeSlotStacks]

private theorem scopeSlotStacks_update_source {src cnt sav : K} (hsc : src ≠ cnt) (hss : src ≠ sav)
    (stock : K → Word) (input a b next : Word) :
    update (scopeSlotStacks src cnt sav stock input a b) src next = scopeSlotStacks src cnt sav stock next a b := by
  unfold scopeSlotStacks
  rw [Function.update_comm hss.symm, Function.update_comm hsc.symm, Function.update_idem]

private theorem scopeSlotStacks_update_counter {src cnt sav : K} (hcs : cnt ≠ sav)
    (stock : K → Word) (input a b next : Word) :
    update (scopeSlotStacks src cnt sav stock input a b) cnt next = scopeSlotStacks src cnt sav stock input next b := by
  unfold scopeSlotStacks
  rw [Function.update_comm hcs.symm, Function.update_idem]

private theorem scopeSlotStacks_update_saved (src cnt sav : K) (stock : K → Word) (input a b next : Word) :
    update (scopeSlotStacks src cnt sav stock input a b) sav next = scopeSlotStacks src cnt sav stock input a next := by
  simp [scopeSlotStacks, Function.update_idem]

private theorem readScopeSlot_steps (code : Label → CountdownStatement K Label r)
    (i : Fin r) (src cnt sav : K) (hsc : src ≠ cnt) (hss : src ≠ sav) (hcs : cnt ≠ sav)
    (loop next reject : Label) (hcode : code loop = readScopeSlot i src cnt sav loop next reject)
    (stock : K → Word) (input a b : Word) (reg : CountdownState r) :
    TM2.step code ⟨some loop, reg, scopeSlotStacks src cnt sav stock input a b⟩ =
    some (match input with
      | [] => ⟨some reject, emptyCountdown r, scopeSlotStacks src cnt sav stock [] a b⟩
      | false :: rest => ⟨some next, emptyCountdown r, scopeSlotStacks src cnt sav stock rest a b⟩
      | true :: rest => ⟨some loop, slotSignal i (some true),
          scopeSlotStacks src cnt sav stock rest (true :: a) (true :: b)⟩) := by
  change some (TM2.stepAux (code loop) reg (scopeSlotStacks src cnt sav stock input a b)) = _
  rw [hcode]
  cases input with
  | nil =>
    simp [readScopeSlot, TM2.stepAux, slotSignal, scopeSlotStacks_source hsc hss,
      scopeSlotStacks_update_source hsc hss]
  | cons x rest =>
    cases x <;> simp [readScopeSlot, TM2.stepAux, slotSignal, scopeSlotStacks_source hsc hss,
      scopeSlotStacks_update_source hsc hss, scopeSlotStacks_counter hcs, scopeSlotStacks_saved,
      scopeSlotStacks_update_counter hcs, scopeSlotStacks_update_saved]

/-- Check both exits from one occurrence slot, including an unterminated
identifier. On rejection the two partial words stay in their work stacks
for the enclosing program's cleanup pass. -/
theorem readScopeSlot_runs (code : Label → CountdownStatement K Label r)
    (i : Fin r) (src cnt sav : K) (hsc : src ≠ cnt) (hss : src ≠ sav) (hcs : cnt ≠ sav)
    (loop next reject : Label) (hcode : code loop = readScopeSlot i src cnt sav loop next reject)
    (stock : K → Word) (input : Word) (reg : CountdownState r) :
    let start : TM2.Cfg (fun _ : K => Bool) Label (CountdownState r) :=
      ⟨some loop, reg, scopeSlotStacks src cnt sav stock input [] []⟩
    match readUnary input with
    | none => ProgramRuns code start
        ⟨some reject, emptyCountdown r, scopeSlotStacks src cnt sav stock []
          (List.replicate input.length true) (List.replicate input.length true)⟩
        (input.length + 1)
    | some (n, rest) => ProgramRuns code start
        ⟨some next, emptyCountdown r, scopeSlotStacks src cnt sav stock rest
          (List.replicate n true) (List.replicate n true)⟩ (n + 1) := by
  have general (input a b : Word) (reg : CountdownState r) :
      let start : TM2.Cfg (fun _ : K => Bool) Label (CountdownState r) :=
        ⟨some loop, reg, scopeSlotStacks src cnt sav stock input a b⟩
      match readUnary input with
      | none => ProgramRuns code start
          ⟨some reject, emptyCountdown r, scopeSlotStacks src cnt sav stock []
            (List.replicate input.length true ++ a) (List.replicate input.length true ++ b)⟩
          (input.length + 1)
      | some (n, rest) => ProgramRuns code start
          ⟨some next, emptyCountdown r, scopeSlotStacks src cnt sav stock rest
            (List.replicate n true ++ a) (List.replicate n true ++ b)⟩ (n + 1) := by
    dsimp only
    induction input generalizing a b reg with
    | nil =>
      exact ProgramRuns.one (readScopeSlot_steps code i src cnt sav hsc hss hcs
        loop next reject hcode stock [] a b reg)
    | cons x tail ih =>
      have one := readScopeSlot_steps code i src cnt sav hsc hss hcs
        loop next reject hcode stock (x :: tail) a b reg
      cases x with
      | false => exact ProgramRuns.one one
      | true =>
        have first : ProgramRuns code
            ⟨some loop, reg, scopeSlotStacks src cnt sav stock (true :: tail) a b⟩
            ⟨some loop, slotSignal i (some true),
              scopeSlotStacks src cnt sav stock tail (true :: a) (true :: b)⟩ 1 :=
          ProgramRuns.one one
        have second := ih (true :: a) (true :: b) (slotSignal i (some true))
        cases h : readUnary tail with
        | none =>
          rw [h] at second
          simp only [readUnary, h, Option.map_none, List.length_cons]
          simpa [List.replicate_succ', List.append_assoc, Nat.add_comm 1]
            using first.append second
        | some p =>
          obtain ⟨n, rest⟩ := p
          rw [h] at second
          simp only [readUnary, h, Option.map_some]
          simpa [List.replicate_succ', List.append_assoc, Nat.add_comm 1]
            using first.append second
  have h := general input [] [] reg
  cases hi : readUnary input with
  | none => simpa [hi] using h
  | some p =>
    obtain ⟨n, rest⟩ := p
    simpa [hi] using h


def scopeReadLabel (entry : Fin r → Label) (done : Label) (slots : List (Fin r)) : Label :=
  (slots.head?.map entry).getD done

/-- A fixed order for the occurrence slots supplies the continuations
for their bounded sequence of unary reads. -/
def ScopeReadSchedule (code : Label → CountdownStatement K Label r)
    (src : K) (clock copy : Fin r → K) (entry : Fin r → Label) (done reject : Label) :
    List (Fin r) → Prop
  | [] => True
  | i :: slots =>
    code (entry i) = readScopeSlot i src (clock i) (copy i) (entry i)
      (scopeReadLabel entry done slots) reject ∧
    ScopeReadSchedule code src clock copy entry done reject slots

/-- Fill both work stacks of every listed occurrence slot. -/
def saveScopeValues (clock copy : Fin r → K) (values : Fin r → Nat) :
    List (Fin r) → (K → Word) → K → Word
  | [], stock => stock
  | i :: slots, stock =>
    let word := List.replicate (values i) true
    saveScopeValues clock copy values slots (update (update stock (clock i) word) (copy i) word)

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
/-- The verified sequence consumes precisely the original list of scope
occurrences, including repetitions, and keeps the untouched suffix. -/
theorem readScopeSlots_runs (code : Label → CountdownStatement K Label r)
    (src : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j)
    (entry : Fin r → Label) (done reject : Label)
    (slots : List (Fin r)) (hn : slots.Nodup)
    (hs : ScopeReadSchedule code src clock copy entry done reject slots)
    (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i ∈ slots, stock (clock i) = [])
    (hp : ∀ i ∈ slots, stock (copy i) = []) :
    ProgramRuns code
      ⟨some (scopeReadLabel entry done slots), emptyCountdown r,
        update stock src (slots.flatMap (fun i => unary (values i)) ++ tail)⟩
      ⟨some done, emptyCountdown r,
        update (saveScopeValues clock copy values slots stock) src tail⟩
      ((slots.map fun i => values i + 1).sum) := by
  induction slots generalizing stock with
  | nil =>
    change ProgramRuns code _ _ 0
    exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons i slots ih =>
    rw [ScopeReadSchedule] at hs
    obtain ⟨hstep, hs⟩ := hs
    obtain ⟨hi, htail⟩ := List.nodup_cons.mp hn
    let rem := slots.flatMap (fun j => unary (values j)) ++ tail
    let full := List.replicate (values i) true
    let stock' := update (update stock (clock i) full) (copy i) full
    have read : readUnary (unary (values i) ++ rem) = some (values i, rem) := readUnary_exact.mpr rfl
    have run := readScopeSlot_runs code i src (clock i) (copy i) (hsc i) (hsp i) (hcp i i)
      (entry i) (scopeReadLabel entry done slots) reject hstep stock
      (unary (values i) ++ rem) (emptyCountdown r)
    simp only [read] at run
    have hc' : ∀ j ∈ slots, stock' (clock j) = [] := by
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [stock', Function.update_of_ne (hcp j i), Function.update_of_ne
        (fun h : clock j = clock i => hne (clock.injective h)), hc j (List.mem_cons_of_mem i hj)]
    have hp' : ∀ j ∈ slots, stock' (copy j) = [] := by
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [stock', Function.update_of_ne (hcp i j).symm, Function.update_of_ne
        (fun h : copy j = copy i => hne (copy.injective h)), hp j (List.mem_cons_of_mem i hj)]
    have st : scopeSlotStacks src (clock i) (copy i) stock (unary (values i) ++ rem) [] [] =
        update stock src (unary (values i) ++ rem) := by
      unfold scopeSlotStacks
      rw [Function.update_comm (hsc i), Function.update_comm (hsp i)]
      rw [show update stock (clock i) [] = stock by
        conv_lhs => arg 3; rw [← hc i (List.mem_cons_self ..)]
        exact Function.update_eq_self _ _]
      rw [show update stock (copy i) [] = stock by
        conv_lhs => arg 3; rw [← hp i (List.mem_cons_self ..)]
        exact Function.update_eq_self _ _]
    have mid : scopeSlotStacks src (clock i) (copy i) stock rem full full = update stock' src rem := by
      unfold scopeSlotStacks stock'
      rw [Function.update_comm (hsc i), Function.update_comm (hsp i)]
    change ProgramRuns _ _ ⟨_, _, scopeSlotStacks src (clock i) (copy i) stock rem full full⟩ _ at run
    rw [st, mid] at run
    simpa [scopeReadLabel, rem, stock', full, saveScopeValues, List.flatMap_cons, List.append_assoc]
      using run.append (ih htail hs stock' hc' hp')


private theorem saveScopeValues_other (clock copy : Fin r → K) (values : Fin r → Nat)
    (slots : List (Fin r)) (stock : K → Word) (k : K)
    (h : ∀ i ∈ slots, k ≠ clock i ∧ k ≠ copy i) :
    saveScopeValues clock copy values slots stock k = stock k := by
  induction slots generalizing stock with
  | nil => rfl
  | cons i slots ih =>
    rw [saveScopeValues, ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))]
    obtain ⟨hc, hp⟩ := h i (List.mem_cons_self ..)
    simp [Function.update_of_ne hc, Function.update_of_ne hp]

private theorem saveScopeValues_written (clock copy : Fin r ↪ K) (values : Fin r → Nat)
    (hcp : ∀ i j, clock i ≠ copy j) (slots : List (Fin r)) (hn : slots.Nodup)
    (stock : K → Word) (i : Fin r) (hi : i ∈ slots) :
    saveScopeValues clock copy values slots stock (clock i) =
      List.replicate (values i) true ∧
    saveScopeValues clock copy values slots stock (copy i) =
      List.replicate (values i) true := by
  induction slots generalizing stock with
  | nil => contradiction
  | cons j slots ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with h | hi
    · subst j
      have hc (a : Fin r) (ha : a ∈ slots) : clock i ≠ clock a ∧ clock i ≠ copy a :=
        ⟨fun h => hnot (clock.injective h ▸ ha), hcp i a⟩
      have hp (a : Fin r) (ha : a ∈ slots) : copy i ≠ clock a ∧ copy i ≠ copy a :=
        ⟨(hcp a i).symm, fun h => hnot (copy.injective h ▸ ha)⟩
      simp [saveScopeValues, saveScopeValues_other _ _ _ _ _ _ hc,
        saveScopeValues_other _ _ _ _ _ _ hp, Function.update_of_ne (hcp i i)]
    · exact ih hn _ hi

/-- Connect the occurrence reader to the countdown. The countdown consumes the
clock stacks and keeps all saved identifiers, including duplicate occurrences. -/
theorem readScopeAndCountdown_runs (code : Label → CountdownStatement K Label r)
    (src : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j)
    (entry : Fin r → Label) (loop done reject : Label)
    (hs : ScopeReadSchedule code src clock copy entry loop reject (List.finRange r))
    (hloop : code loop = countdown clock loop done)
    (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = [])
    (bound : Nat) (hb : ∀ i, values i ≤ bound) :
    let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
    let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
    ProgramRuns code
      ⟨some (scopeReadLabel entry loop (List.finRange r)), emptyCountdown r,
        update stock src ((List.ofFn values).flatMap unary ++ tail)⟩
      ⟨some done, ⟨Finset.univ, ∅, precedes values⟩, afterCount⟩
      ((List.ofFn fun i => values i + 1).sum + (bound + 1)) := by
  classical
  dsimp only
  let slots := List.finRange r
  let afterRead := update (saveScopeValues clock copy values slots stock) src tail
  have hread := readScopeSlots_runs code src clock copy hsc hsp hcp entry loop reject slots
    (List.nodup_finRange r) hs values tail stock (fun i _ => hc i) (fun i _ => hp i)
  have hclock (i : Fin r) : afterRead (clock i) = List.replicate (values i) true := by
    simp [afterRead, Function.update_of_ne (hsc i).symm,
      (saveScopeValues_written clock copy values hcp slots (List.nodup_finRange r)
        stock i (List.mem_finRange i)).1]
  have he : scanStack clock afterRead values 0 = afterRead := by
    funext k
    by_cases hk : ∃ i, clock i = k
    · obtain ⟨i, rfl⟩ := hk
      simpa only [scanStack_port, Nat.sub_zero] using (hclock i).symm
    · exact scanStack_nonport _ _ _ _ hk
  have hzero : scanState values 0 = emptyCountdown r := by
    ext i <;> simp [scanState, emptyCountdown, expired]
  have hend : scanStack clock afterRead (fun _ => 0) 0 =
      fun k => if ∃ i, clock i = k then [] else afterRead k := by
    funext k
    by_cases hk : ∃ i, clock i = k
    · obtain ⟨i, rfl⟩ := hk
      simp [scanStack_port]
    · simp [hk]
  have hcount := countdown_runs code clock loop done hloop afterRead values bound hb
  rw [hzero, he, hend] at hcount
  simpa [slots, List.ofFn_eq_map, List.flatMap_map] using hread.append hcount

end ExternalStreamCompilation

end OccurrenceScopeParsing


section OccurrenceScopeEmission

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)

set_option backward.isDefEq.respectTransparency false

variable {K Label : Type} [DecidableEq K] {r : Nat}

private def saveSlotBit (i : Fin r) (s : CountdownState r) (bit : Option Bool) : CountdownState r :=
  {s with emptySlots := if bit.isSome then {i} else ∅}

/-- Consume the saved unary identifier, emitting one true bit per counter bit
and then a delimiter onto the reversed table output. -/
def emitScopeSlot (i : Fin r) (source out : K) (loop next : Label) :
    CountdownStatement K Label r :=
  .pop source (saveSlotBit i)
    (.branch (fun s => decide (i ∈ s.emptySlots))
      (.push out (fun _ => true) (.goto fun _ => loop))
      (.push out (fun _ => false) (.goto fun _ => next)))

/-- Emission restores the countdown register while consuming the saved counter. -/
theorem emitScopeSlot_runs (code : Label → CountdownStatement K Label r)
    (i : Fin r) (src out : K) (hne : src ≠ out) (loop next : Label)
    (hcode : code loop = emitScopeSlot i src out loop next)
    (stock : K → Word) (reg : CountdownState r) (hreg : reg.emptySlots = ∅)
    (n : Nat) (written : Word) :
    ProgramRuns code
      ⟨some loop, reg, update (update stock src (List.replicate n true)) out written⟩
      ⟨some next, reg, update (update stock src []) out ((unary n).reverse ++ written)⟩
      (n + 1) := by
  let st := fun n written => update (update stock src (List.replicate n true)) out written
  have general (cur : CountdownState r) (n : Nat) (written : Word) :
      cur.seen = reg.seen → cur.earlier = reg.earlier →
      ProgramRuns code ⟨some loop, cur, st n written⟩
        ⟨some next, reg, st 0 ((unary n).reverse ++ written)⟩ (n + 1) := by
    induction n generalizing cur written with
    | zero =>
      intro hseen hear
      have h : saveSlotBit i cur none = reg := CountdownState.ext hseen hreg.symm hear
      apply ProgramRuns.one
      change some (TM2.stepAux (code loop) cur (st 0 written)) = _
      rw [hcode]
      simp [emitScopeSlot, TM2.stepAux, st, saveSlotBit, unary,
        Function.update_of_ne hne, Function.update_comm hne.symm, Function.update_idem]
      simpa [saveSlotBit] using h
    | succ n ih =>
      intro hseen hear
      let s := saveSlotBit i cur (some true)
      have one : ProgramRuns code ⟨some loop, cur, st (n + 1) written⟩
          ⟨some loop, s, st n (true :: written)⟩ 1 := by
        apply ProgramRuns.one
        change some (TM2.stepAux (code loop) cur (st (n + 1) written)) = _
        rw [hcode]
        simp [emitScopeSlot, TM2.stepAux, st, s, saveSlotBit, List.replicate_succ,
          Function.update_of_ne hne, Function.update_comm hne.symm, Function.update_idem]
      have rest := ih s (true :: written) hseen hear
      simpa [unary, List.replicate_succ, List.reverse_append, List.reverse_cons,
        List.append_assoc, Nat.add_comm 1] using one.append rest
  exact general reg n written rfl rfl

/-- Route the unary writers in the order of the finite position list. -/
def ScopeEmitSchedule (code : Label → CountdownStatement K Label r)
    (copy : Fin r → K) (out : K) (entry : Fin r → Label) (done : Label) :
    List (Fin r) → Prop
  | [] => True
  | i :: slots =>
    code (entry i) = emitScopeSlot i (copy i) out (entry i)
      (scopeReadLabel entry done slots) ∧
    ScopeEmitSchedule code copy out entry done slots

/-- Clear selected copy stacks after emitting their identifiers. -/
def clearScopeCopies (copy : Fin r → K) :
    List (Fin r) → (K → Word) → K → Word
  | [], stock => stock
  | i :: slots, stock => clearScopeCopies copy slots (update stock (copy i) [])

/-- Emit selected scope identifiers in the prescribed order. The caller adds
the unary scope count beforehand, using the finite selection in its control. -/
theorem emitScopeSlots_runs (code : Label → CountdownStatement K Label r)
    (copy : Fin r ↪ K) (out : K) (hne : ∀ i, copy i ≠ out)
    (entry : Fin r → Label) (done : Label)
    (slots : List (Fin r)) (hn : slots.Nodup)
    (hs : ScopeEmitSchedule code copy out entry done slots)
    (values : Fin r → Nat) (stock : K → Word) (reg : CountdownState r)
    (hreg : reg.emptySlots = ∅)
    (hc : ∀ i ∈ slots, stock (copy i) = List.replicate (values i) true)
    (written : Word) :
    ProgramRuns code
      ⟨some (scopeReadLabel entry done slots), reg, update stock out written⟩
      ⟨some done, reg, update (clearScopeCopies copy slots stock) out
          ((slots.flatMap (fun i => unary (values i))).reverse ++ written)⟩
      ((slots.map fun i => values i + 1).sum) := by
  induction slots generalizing stock written with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons i slots ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hfirst, hs⟩ := hs
    have run := emitScopeSlot_runs code i (copy i) out (hne i) (entry i)
      (scopeReadLabel entry done slots) hfirst stock reg hreg (values i) written
    rw [← hc i (List.mem_cons_self ..), Function.update_eq_self] at run
    have next (j : Fin r) (hj : j ∈ slots) :
        update stock (copy i) [] (copy j) = List.replicate (values j) true := by
      rw [Function.update_of_ne (fun h : copy j = copy i => hi (copy.injective h ▸ hj))]
      exact hc j (List.mem_cons_of_mem i hj)
    simpa [scopeReadLabel, clearScopeCopies, List.flatMap_cons, List.reverse_append,
      List.append_assoc] using
      run.append (ih hn hs (update stock (copy i) []) next ((unary (values i)).reverse ++ written))


open FrameEncodingSpec (writeList)
open FrameLocalTablesSpec (externalReply)
open TimeModelSpec (SymbolEnumeration maxArity)
open ExplicitCSPTablesSpec (RelationData)

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

/-- Compute the row reply from the bounded information in the control
register. Global variable identifiers are used only by the scope writer. -/
noncomputable def occurrenceRows (symbol : Nat) (earlier : Fin r → Finset (Fin r)) : Option Word :=
  let scopeCount := (representativeSlots earlier).length
  let pattern := unary scopeCount ++ unary symbol ++ writeList unary (patternPositions earlier)
  match externalReply B rel number symbols (maxArity L) pattern with
  | true :: rows => some rows
  | _ => none

/-- The finite row lookup and the ordered unary scope writer give the same
table as the mathematical stream conversion. -/
theorem convertOccurrence_countdown (symbol : Nat) (values : Fin r → Nat) :
    let earlier := precedes values
    let scope := (representativeSlots earlier).map values
    convertOccurrence B number rel symbols symbol (List.ofFn values) =
      (occurrenceRows B number rel symbols symbol earlier).map
        (fun rows => writeList unary scope ++ rows) := by
  have ⟨hs, hp⟩ := representativeSlots_correct values
  dsimp only
  rw [hs]
  unfold convertOccurrence occurrenceRows
  dsimp only
  rw [← hp, ← hs, List.length_map]
  cases externalReply B rel number symbols (maxArity L)
    (unary (representativeSlots (precedes values)).length ++ unary symbol ++
      writeList unary (patternPositions (precedes values))) with
  | nil => rfl
  | cons bit tail => cases bit <;> rfl

section FiniteEmission

variable {State : Type}

private def pushAll (port : K) (bits : Word) (next : TM2.Stmt (fun _ : K => Bool) Label State) :
    TM2.Stmt (fun _ : K => Bool) Label State :=
  bits.foldr (fun bit q => .push port (fun _ => bit) q) next

private theorem pushAll_steps (port : K) (bits : Word)
    (next : TM2.Stmt (fun _ : K => Bool) Label State) (reg : State) (stock : K → Word) :
    TM2.stepAux (pushAll port bits next) reg stock =
      TM2.stepAux next reg (update stock port (bits.reverse ++ stock port)) := by
  induction bits generalizing stock with
  | nil => simp [pushAll, Function.update_eq_self]
  | cons bit tail ih =>
    simp only [pushAll, List.foldr_cons, TM2.stepAux]
    change TM2.stepAux (pushAll port tail next) reg (update stock port (bit :: stock port)) = _
    rw [ih]
    simp [Function.update_idem, List.reverse_cons, List.append_assoc]

variable [Fintype State]

/-- Emit the finite dictionary's word selected by the current register.
Each dictionary entry has finite length and the register type is finite,
so this statement is a single fixed finite block in the machine. -/
noncomputable def emitFinite (port : K) (render : State → Word) (next : State → Label) :
    TM2.Stmt (fun _ : K => Bool) Label State := by
  classical
  exact (Finset.univ : Finset State).toList.foldr (fun x q =>
    .branch (fun s => decide (x = s)) (pushAll port (render x) (.goto next)) q) .halt

theorem emitFinite_steps (port : K) (render : State → Word) (next : State → Label)
    (reg : State) (stock : K → Word) :
    TM2.stepAux (emitFinite port render next) reg stock =
      ⟨some (next reg), reg, update stock port ((render reg).reverse ++ stock port)⟩ := by
  classical
  have scan (xs : List State) (hs : reg ∈ xs) :
      TM2.stepAux (xs.foldr (fun x q =>
          .branch (fun s => decide (x = s)) (pushAll port (render x) (.goto next)) q) .halt) reg stock =
        ⟨some (next reg), reg, update stock port ((render reg).reverse ++ stock port)⟩ := by
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases he : x = reg
      · simp [TM2.stepAux, he, pushAll_steps]
      · simpa [TM2.stepAux, he] using ih (by simpa [Ne.symm he] using hs)
  unfold emitFinite
  exact scan _ (by simp)

end FiniteEmission

end ExternalStreamCompilation

end OccurrenceScopeEmission


section QueryDispatch

open TimeModelSpec (Word polyTime separatePair optionalPair unpairWords)

namespace QueryDispatch

private def rejection : Word := [false, false]

/-- The two validated summaries are bounded by the carrier and arity.
The success tag asks the caller to use the saved normalized frame. -/
def control (d k : Nat) (input : Word) : Word :=
  if input.length ≤ 3 * ControlSummary.width d k + 1 then
    match FrameWordScansSpec.readSeparatePair input with
    | none => rejection
    | some (q, e) =>
      match RankSummary.decode (ControlSummary.rankOf d k q),
          RankSummary.decode (ControlSummary.rankOf d k e) with
      | some a, some b =>
        let base := ControlSummary.baseCaseOf d k q
        if base = [true] then
          if RankLess a b then [true] else rejection
        else base
      | _, _ => rejection
  else rejection

private theorem control_nonempty (d k : Nat) (input : Word) : control d k input ≠ [] := by
  have base_nonempty (q : Word) : ControlSummary.baseCaseOf d k q ≠ [] := by
    unfold ControlSummary.baseCaseOf
    split
    · split
      · split
        · decide
        · split
          · decide
          · split <;> simp
      · decide
    · decide
  unfold control
  split
  · split
    · decide
    · split
      · dsimp only
        split
        · split <;> decide
        · exact base_nonempty _
      · decide
  · decide

theorem controlTime (d k : Nat) : polyTime id id (control d k) := by
  refine ControlSummary.boundedLookup (3 * ControlSummary.width d k + 1) _ rejection
    (fun input h => ?_) (fun input => Or.inl (control_nonempty d k input))
  simp [control, Nat.not_le_of_gt h]

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

def strip (input : Word) : Word := (RetainedPair.nextArgument true input).getD []

theorem stripTime : polyTime id id strip := by
  have idTime : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have h := FrameWordScans.polyTime_comp RetainedPair.duplicateTime
    (FrameWordScans.polyTime_comp (RetainedPair.mapRight true idTime) RetainedPair.secondTime)
  change polyTime (id : Word → Word) id (fun input =>
    (RetainedPair.nextArgument true input).getD [])
  simpa only [Function.comp_def, Option.map_id, id_eq] using h

def summaries (p : Word × Word) : Word × Word :=
  (ControlSummary.frame number w k (strip p.1), ControlSummary.frame number w k p.2)

def dispatch (p : Word × Word) : Word :=
  RetainedPair.selectPayload (p.1,
    control (Fintype.card A) k (separatePair (summaries number w k p)))

theorem dispatchTime (h : polyTime id id (ControlSummary.frame number w k)) :
    polyTime separatePair id (dispatch number w k) := by
  have hsummary : polyTime separatePair separatePair (summaries number w k) :=
    RetainedPair.mapPair (FrameWordScans.polyTime_comp stripTime h) h
  have hfst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have hbounded : polyTime separatePair id
      (fun p => control (Fintype.card A) k (separatePair p)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (controlTime (Fintype.card A) k)
  have hcontrol := FrameWordScans.polyTime_comp hsummary hbounded
  have both : polyTime separatePair separatePair
      (fun p => (p.1, control (Fintype.card A) k (separatePair (summaries number w k p)))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hfst hcontrol
  exact FrameWordScans.polyTime_comp (g := RetainedPair.selectPayload) both RetainedPair.selectPayloadTime

theorem control_agrees (q e : Word) :
    control (Fintype.card A) k
        (separatePair (ControlSummary.frame number w k q, ControlSummary.frame number w k e)) =
      match parseFrame number w k q, parseFrame number w k e with
      | some T, some S =>
        match T.baseCase with
        | some b => [false, b]
        | none => if RankLess (T.rank k) (S.rank k) then [true] else rejection
      | _, _ => rejection := by
  let u := ControlSummary.frame number w k q
  let v := ControlSummary.frame number w k e
  have hwidth : (separatePair (u, v)).length ≤ 3 * ControlSummary.width (Fintype.card A) k + 1 := by
    rw [TopicsUA.CSP.separatePair_length]
    exact by have hq := ControlSummary.frame_length number w k q
             have he := ControlSummary.frame_length number w k e
             change u.length ≤ _ at hq
             change v.length ≤ _ at he
             omega
  have hparse : FrameWordScansSpec.readSeparatePair (separatePair (u, v)) = some (u, v) :=
    (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  have hbase := ControlSummary.baseCaseOf_frame number w k q
  change ControlSummary.baseCaseOf _ _ u = _ at hbase
  have hqrank := ControlSummary.rankOf_frame number w k q
  change ControlSummary.rankOf _ _ u = _ at hqrank
  have herank := ControlSummary.rankOf_frame number w k e
  change ControlSummary.rankOf _ _ v = _ at herank
  change control _ _ (separatePair (u, v)) = _
  unfold control
  rw [ite_eq_left hwidth, hparse]
  change (match RankSummary.decode (ControlSummary.rankOf _ _ u),
      RankSummary.decode (ControlSummary.rankOf _ _ v) with
    | some a, some b =>
      if ControlSummary.baseCaseOf (Fintype.card A) k u = [true] then
        if RankLess a b then [true] else rejection
      else ControlSummary.baseCaseOf (Fintype.card A) k u
    | _, _ => rejection) = _
  rw [hqrank, herank]
  cases hq : parseFrame number w k q <;> cases he : parseFrame number w k e <;>
    simp only [RankSummary.frame, hq, he, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, RankSummary.decode_empty, RankSummary.decode_encode]
  simp only [baseCaseFrame, FrameEncodingSpec.baseCaseFrame, hq] at hbase
  rw [hbase]
  rename_i T S
  cases hT : T.baseCase <;> simp only [hT] <;> split <;> simp_all [rejection]

theorem dispatch_normalized (raw entry : Word) :
    dispatch number w k (normalizeFrame number w k raw, entry) =
      queryFrame number w k (TimeModelSpec.pairWords raw entry) := by
  have hEmpty : parseFrame number w k [] = none := rfl
  unfold dispatch summaries
  simp only [control_agrees, queryFrame, FrameEncodingSpec.queryFrame,
    TopicsUA.CSP.unpairWords_pair]
  cases hp : parseFrame number w k raw with
  | none =>
    cases he : parseFrame number w k entry <;>
      simp [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, he, strip,
        RetainedPair.nextArgument, FrameEncodingSpec.frameReply, hEmpty,
        RetainedPair.selectPayload, rejection]
  | some R =>
    cases hn : R.normalize with
    | none =>
      cases he : parseFrame number w k entry <;>
        simp [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, hn, he, strip,
          RetainedPair.nextArgument, FrameEncodingSpec.frameReply, hEmpty,
          RetainedPair.selectPayload, rejection]
    | some T =>
      have hT : arityBounded k T :=
        ((normalizeShape (w := w) R T k hn ((parseExact (w := w) number k raw R hp).2))).1
      obtain ⟨T', hT', _, hm⟩ := frameRoundTrip (w := w) number k T hT
      obtain ⟨hb, hr, _⟩ := sameFrame_control k hm
      cases he : parseFrame number w k entry with
      | none =>
        simp [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, hn, he, strip,
          RetainedPair.nextArgument, FrameEncodingSpec.frameReply,
          RetainedPair.selectPayload, rejection]
      | some S =>
        simp only [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, hn, he,
          Option.bind_some, Option.map_some, FrameEncodingSpec.frameReply, strip,
          RetainedPair.nextArgument, ite_true, Option.getD_some, hT', ← hb, ← hr]
        cases hcase : T.baseCase
        · by_cases hlt : RankLess (T.rank k) (S.rank k) <;>
            simp [hlt, RetainedPair.selectPayload, rejection]
        · simp [RetainedPair.selectPayload]

/-- The query protocol only needs a validated summary scan and an ordinary
normalization scan. Each subroutine is called on words supplied by the
previous machine. -/
theorem queryTime
    (hs : polyTime id id (ControlSummary.frame number w k))
    (hn : polyTime id id (normalizeFrame number w k)) :
    FrameEncodingSpec.RetainingTime (queryFrame number w k) := by
  apply RetainedPair.retain
  have hpair := FrameWordScans.polyTime_comp (RetainedPair.mapLeft hn) (dispatchTime number w k hs)
  have hopt : polyTime optionalPair id
      (fun p : Option (Word × Word) =>
        (p.map (fun q => dispatch number w k (normalizeFrame number w k q.1, q.2))).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hpair)
  have hc := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime hopt)
    (ControlSummary.replyOr_polyTime rejection)
  convert hc using 1
  funext input
  cases hpair : unpairWords input with
  | none => simp [FrameEncodingSpec.queryFrame, hpair, ControlSummary.replyOr, rejection]
  | some pair =>
    rcases pair with ⟨raw, entry⟩
    have he := (TopicsUA.CSP.unpairWords_exact input raw entry).mp hpair
    subst input
    simp only [Function.comp_def, TopicsUA.CSP.unpairWords_pair, Option.map_some, Option.getD_some,
      id_eq, dispatch_normalized]
    have hnonempty : queryFrame number w k (TimeModelSpec.pairWords raw entry) ≠ [] := by
      simp only [queryFrame, FrameEncodingSpec.queryFrame, TopicsUA.CSP.unpairWords_pair]
      cases he : FrameEncodingSpec.parseFrame number w k entry <;>
        cases ht : (FrameEncodingSpec.parseFrame number w k raw).bind Frame.normalize <;>
        simp only
      all_goals try decide
      rename_i S T
      cases T.baseCase with
      | none => by_cases hlt : RankLess (T.rank k) (S.rank k) <;> simp [hlt]
      | some b => simp
    simp [ControlSummary.replyOr, hnonempty]

end QueryDispatch
end QueryDispatch


section RestartDispatch

open TimeModelSpec (Word polyTime separatePair optionalPair unpairWords)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace RestartDispatch

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- The total size is unbounded as the variable count grows. Its unary
representation is empty precisely on a malformed frame. -/
def totalWord (input : Word) : Word :=
  ((parseFrame number w k input).map (fun S => unary S.totalSize)).getD []

def compareTotals (p : Word × Word) : Word :=
  FrameWordScansSpec.compareIdentifiers
    (totalWord number w k (QueryDispatch.strip p.1) ++ totalWord number w k p.2)

def compareBackwards (p : Word × Word) : Word :=
  rankFrame number w k (TimeModelSpec.pairWords p.2 (QueryDispatch.strip p.1))

/-- Accept when the total strictly decreases and the older rank is not
strictly smaller. The total comparison rejects malformed input. -/
def control (input : Word) : Word :=
  if input = separatePair ([false], [true, false, false]) then [true] else []

theorem controlTime : polyTime id id control := by
  have h : FrameLocalTablesSpec.RetainingTime control :=
    FrameLocalTables.finiteLookupTime 6 _ (fun input h => by
      have hne : input ≠ separatePair ([false], [true, false, false]) := by
        intro he
        rw [he] at h
        exact (by decide : ¬6 < (separatePair ([false], [true, false, false])).length) h
      exact ite_eq_right (by exact hne))
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

def dispatch (p : Word × Word) : Word :=
  RetainedPair.selectPayload (p.1,
    control (separatePair (compareBackwards number w k p, compareTotals number w k p)))

theorem dispatchTime (ht : polyTime id id (totalWord number w k))
    (hr : polyTime id id (rankFrame number w k)) :
    polyTime separatePair id (dispatch number w k) := by
  have ht' : polyTime separatePair separatePair
      (fun p : Word × Word =>
        (totalWord number w k (QueryDispatch.strip p.1), totalWord number w k p.2)) :=
    RetainedPair.mapPair (FrameWordScans.polyTime_comp QueryDispatch.stripTime ht) ht
  have hids := RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have htotal : polyTime separatePair id (compareTotals number w k) :=
    FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp ht' RetainedPair.concatTime) hids
  have hstrip : polyTime separatePair separatePair
      (fun p : Word × Word => (QueryDispatch.strip p.1, p.2)) :=
    RetainedPair.mapLeft QueryDispatch.stripTime
  have hpack := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hstrip RetainedPair.swapTime) TopicsUA.CSP.pairWords_polyTime
  have hrank : polyTime separatePair id (compareBackwards number w k) :=
    FrameWordScans.polyTime_comp hpack hr
  have hpair : polyTime separatePair separatePair
      (fun p => (compareBackwards number w k p, compareTotals number w k p)) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hrank htotal
  have hchecked : polyTime separatePair id
      (fun p => control (separatePair (compareBackwards number w k p, compareTotals number w k p))) :=
    FrameWordScans.polyTime_comp hpair
      (RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) controlTime)
  have hfst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have hboth : polyTime separatePair separatePair
      (fun p => (p.1, control (separatePair (compareBackwards number w k p,
        compareTotals number w k p)))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hfst hchecked
  exact FrameWordScans.polyTime_comp (g := RetainedPair.selectPayload) hboth
    RetainedPair.selectPayloadTime

private theorem identifierCompare_lt (x y : Nat) :
    FrameWordScansSpec.compareIdentifiers (unary x ++ unary y) = [true, false, false] ↔ x < y := by
  have hleft : readUnary (unary x ++ unary y) = some (x, unary y) := readUnary_exact.mpr rfl
  have hright : readUnary (unary y) = some (y, []) := readUnary_exact.mpr (by simp)
  simp [FrameWordScansSpec.compareIdentifiers, hleft, hright, FrameWordScansSpec.reply]
  cases h : compare x y with
  | lt => simp [FrameWordScansSpec.orderCode, Nat.compare_eq_lt.mp h]
  | eq => simp [FrameWordScansSpec.orderCode, Nat.compare_eq_eq.mp h]
  | gt => simp [FrameWordScansSpec.orderCode, Nat.le_of_lt (Nat.compare_eq_gt.mp h)]

private theorem badTotal_left (y : Nat) :
    FrameWordScansSpec.compareIdentifiers (unary y) = [] := by
  have h : readUnary (unary y) = some (y, []) := readUnary_exact.mpr (by simp)
  simp [FrameWordScansSpec.compareIdentifiers, h, readUnary, FrameWordScansSpec.reply]

private theorem rankLE_iff (a b : Nat × Nat) : RankLE a b ↔ ¬ RankLess b a := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨z, t⟩
  simp only [RankLE, RankLess]
  omega

theorem dispatch_normalized (raw current : Word) :
    dispatch number w k (normalizeFrame number w k raw, current) =
      restartFrame number w k (TimeModelSpec.pairWords raw current) := by
  have hEmpty : parseFrame number w k [] = none := rfl
  unfold dispatch compareBackwards compareTotals
  simp only [restartFrame, FrameEncodingSpec.restartFrame, rankFrame,
    FrameEncodingSpec.rankFrame, TopicsUA.CSP.unpairWords_pair]
  have reject (q e : Word) (h : e ≠ [true, false, false]) :
      control (separatePair (q, e)) = [] := by
    unfold control
    apply ite_eq_right
    intro he
    exact h (congrArg Prod.snd (TopicsUA.CSP.separatePair_injective he))
  have invalid (x y : Word)
      (hx : parseFrame number w k x = none ∨ parseFrame number w k y = none) :
      FrameWordScansSpec.compareIdentifiers (totalWord number w k x ++ totalWord number w k y) =
        [] := by
    cases h₁ : parseFrame number w k x <;> cases h₂ : parseFrame number w k y <;>
      simp_all [totalWord, badTotal_left]
    rfl
  cases hp : FrameEncodingSpec.parseFrame number w k raw with
  | none =>
    have hnorm : normalizeFrame number w k raw = [] := by
      simp only [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, Option.bind_none,
        Option.map_none, FrameEncodingSpec.frameReply]
    rw [hnorm]
    have hstrip : QueryDispatch.strip [] = [] := rfl
    rw [hstrip, invalid [] current (Or.inl hEmpty), reject _ [] (by decide)]
    cases he : FrameEncodingSpec.parseFrame number w k current <;>
      simp [hp, he, *, RetainedPair.selectPayload]
  | some R =>
    cases hn : R.normalize with
    | none =>
      have hnorm : normalizeFrame number w k raw = [] := by
        simp only [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, Option.bind_some, hn,
          Option.map_none, FrameEncodingSpec.frameReply]
      rw [hnorm]
      have hstrip : QueryDispatch.strip [] = [] := rfl
      rw [hstrip, invalid [] current (Or.inl hEmpty), reject _ [] (by decide)]
      cases he : FrameEncodingSpec.parseFrame number w k current <;>
      simp [hp, he, *, RetainedPair.selectPayload]
    | some T =>
      have hT : arityBounded k T :=
        (normalizeShape (w := w) R T k hn (parseExact (w := w) number k raw R hp).2).1
      obtain ⟨T', hT', _, hm⟩ := frameRoundTrip (w := w) number k T hT
      obtain ⟨_, hr, hs⟩ := sameFrame_control k hm
      have hnorm : normalizeFrame number w k raw = true :: frameWord number T := by
        simp only [normalizeFrame, FrameEncodingSpec.normalizeFrame, hp, Option.bind_some, hn,
          Option.map_some, FrameEncodingSpec.frameReply]
      rw [hnorm]
      have hstrip : QueryDispatch.strip (true :: frameWord number T) = frameWord number T := rfl
      rw [hstrip]
      cases hc : FrameEncodingSpec.parseFrame number w k current with
      | none =>
        rw [invalid _ _ (Or.inr hc), reject _ [] (by decide)]
        simp [RetainedPair.selectPayload, hc]
      | some S =>
        simp only [totalWord, hT', hc, hp, Option.map_some, Option.getD_some, Option.bind_some,
          hn, ← hs, ← hr, control]
        by_cases ht : T.totalSize < S.totalSize <;>
          by_cases hle : RankLE (T.rank k) (S.rank k)
        · have hlt := (rankLE_iff _ _).mp hle
          simp [ht, hle, hlt, TimeModelSpec.decisionBit, (identifierCompare_lt _ _).mpr ht,
            RetainedPair.selectPayload]
        · have hlt : RankLess (S.rank k) (T.rank k) := by
            simpa [rankLE_iff] using hle
          have bad :
              separatePair ([true], FrameWordScansSpec.compareIdentifiers
                (unary T.totalSize ++ unary S.totalSize)) ≠
                separatePair ([false], [true, false, false]) := by
            intro h
            have hbad := congrArg Prod.fst (TopicsUA.CSP.separatePair_injective h)
            exact Bool.noConfusion (List.cons.inj hbad).1
          simp [ht, hle, hlt, TimeModelSpec.decisionBit, bad, RetainedPair.selectPayload]
        · have hlt := (rankLE_iff _ _).mp hle
          have hfail : FrameWordScansSpec.compareIdentifiers
              (unary T.totalSize ++ unary S.totalSize) ≠ [true, false, false] :=
            fun h => ht ((identifierCompare_lt _ _).mp h)
          simp [ht, hle, hlt, TimeModelSpec.decisionBit, hfail, RetainedPair.selectPayload]
        · have hlt : RankLess (S.rank k) (T.rank k) := by
            simpa [rankLE_iff] using hle
          have bad :
              separatePair ([true], FrameWordScansSpec.compareIdentifiers
                (unary T.totalSize ++ unary S.totalSize)) ≠
                separatePair ([false], [true, false, false]) := by
            intro h
            have hbad := congrArg Prod.fst (TopicsUA.CSP.separatePair_injective h)
            exact Bool.noConfusion (List.cons.inj hbad).1
          simp [ht, hle, hlt, TimeModelSpec.decisionBit, bad, RetainedPair.selectPayload]

theorem restartTime (ht : polyTime id id (totalWord number w k))
    (hr : polyTime id id (rankFrame number w k))
    (hn : polyTime id id (normalizeFrame number w k)) :
    FrameEncodingSpec.RetainingTime (restartFrame number w k) := by
  apply RetainedPair.retain
  have hpair := FrameWordScans.polyTime_comp (RetainedPair.mapLeft hn)
    (dispatchTime number w k ht hr)
  have hopt : polyTime optionalPair id
      (fun p : Option (Word × Word) =>
        (p.map (fun q => dispatch number w k (normalizeFrame number w k q.1, q.2))).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional hpair)
  have hc := FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime hopt
  convert hc using 1
  funext input
  cases hpair : unpairWords input with
  | none => simp [FrameEncodingSpec.restartFrame, hpair]
  | some pair =>
    rcases pair with ⟨raw, current⟩
    have he := (TopicsUA.CSP.unpairWords_exact input raw current).mp hpair
    subst input
    simp only [Function.comp_def, TopicsUA.CSP.unpairWords_pair, Option.map_some,
      Option.getD_some, dispatch_normalized]

end RestartDispatch
end RestartDispatch


namespace DomainHeader

noncomputable section

open TimeModelSpec (Word unary readUnary readList separatePair polyTime)
open FrameEncodingSpec (readCounted writeList)
open FrameWordScansSpec (ProgramRuns)
open Turing TM2
open Function (update)
open private readUnary_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

set_option backward.isDefEq.respectTransparency false

/-- The raw domain header summary consists of its maximum, total, and a
length-delimited copy of each canonical domain in ordinal order. -/
def encode (ds : List (List Nat)) : Word :=
  unary (ds.foldr (fun d k => max d.length k) 0) ++ unary (ds.map List.length).sum ++
    FrameWordScansSpec.writeCounted (ds.map (writeList unary))

private def readBlock (p : Word → Bool) (input : Word) : Option (List Nat × Word) := do
  let (d, tail) ← readCounted readUnary input
  if p (writeList unary d) then some (d, tail) else none

def read (p : Word → Bool) (input : Word) : Option (List (List Nat) × Word) :=
  readCounted (readBlock p) input

def reply (p : Word → Bool) (input : Word) : Word :=
  match read p input with
  | none => []
  | some (ds, tail) => true :: separatePair (encode ds, tail)

private def lookup (p : Word → Bool) (block : Word) : Option Word := do
  let (d, []) ← readCounted readUnary block | none
  if p block then some (unary d.length) else none

private theorem lookup_exact (p : Word → Bool) {block answer : Word} :
    lookup p block = some answer ↔
      ∃ d : List Nat, block = writeList unary d ∧ p block ∧ answer = unary d.length := by
  unfold lookup
  constructor
  · intro h
    obtain ⟨⟨d, rest⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil =>
      change (if p block then some (unary d.length) else none) = some answer at h
      split at h
      · rename_i hp
        exact ⟨d, by simpa using (readValues_exact d block []).mp hd, hp, (Option.some.inj h).symm⟩
      · contradiction
    | cons => contradiction
  · rintro ⟨d, he, hp, rfl⟩
    have h : readCounted readUnary block = some (d, []) :=
      (readValues_exact d block []).mpr (by simpa using he)
    simp [Option.bind_eq_bind, h, hp]

private theorem readBlock_correct (p : Word → Bool) {bound : Nat}
    (pbound : ∀ block, p block → block.length ≤ bound) (input : Word) :
    BoundedPrefix.read bound (lookup p) input =
      (readBlock p input).map (fun (d, tail) => (unary d.length, tail)) := by
  apply Option.ext
  intro x
  rcases x with ⟨answer, tail⟩
  constructor
  · intro h
    obtain ⟨block, _, he, hl⟩ := BoundedPrefix.read_sound h
    obtain ⟨d, hd, hp, rfl⟩ := (lookup_exact p).mp hl
    rw [hd] at he hp
    simp [readBlock, (readValues_exact d input tail).mpr he, hp, Option.bind_eq_bind]
  · intro h
    obtain ⟨⟨d, rest⟩, hread, he⟩ := Option.map_eq_some_iff.mp h
    injection he with eq₁ eq₂
    subst answer rest
    have hparse : readCounted readUnary input = some (d, tail) := by
      unfold readBlock at hread
      obtain ⟨⟨d', tail'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp hread
      change (if p (writeList unary d') then some (d', tail') else none) =
        some (d, tail) at h
      by_cases he : p (writeList unary d')
      · rw [ite_eq_left he] at h
        cases h
        exact hp
      · rw [ite_eq_right he] at h
        contradiction
    have hp : p (writeList unary d) := by
      simpa [readBlock, hparse, Option.bind_eq_bind] using hread
    have hexact := (readValues_exact d input tail).mp hparse
    rw [hexact]
    apply BoundedPrefix.read_complete (pbound _ hp) ((lookup_exact p).mpr ⟨d, rfl, hp, rfl⟩)
    intro q hq hne
    cases htry : lookup p q with
    | none => rfl
    | some out =>
      obtain ⟨seen, he, _, _⟩ := (lookup_exact p).mp htry
      obtain ⟨left, hleft⟩ := hq
      have h₁ := (readValues_exact d (writeList unary d) []).mpr (List.append_nil _).symm
      have h₂ := (readValues_exact seen (writeList unary d) left).mpr (hleft.symm.trans (by rw [he]))
      rw [h₁] at h₂
      have hnil : left = [] := (congrArg Prod.snd (Option.some.inj h₂)).symm
      exact (hne (by simpa [hnil] using hleft)).elim

private inductive Port
  | source | remaining | count | total | domains | buffer | output
  deriving DecidableEq, Fintype

private noncomputable instance (b : Nat) : Fintype (ShortWord b) :=
  @Fintype.ofFinite _ (shortWord_finite b)

private inductive Stage (b d : Nat)
  | count | loop (maximum : Fin (d + 1)) | inspect (maximum : Fin (d + 1)) (seen : ShortWord b)
  | reject (key : Port) | reverse (maximum : Fin (d + 1)) | restore (maximum : Fin (d + 1))
  | tagDomains (maximum : Fin (d + 1)) | tagCount (maximum : Fin (d + 1))
  | tagTotal (maximum : Fin (d + 1)) | finish (maximum : Fin (d + 1)) | halt
  deriving Fintype

private abbrev Stmt (b d : Nat) := TM2.Stmt (fun _ : Port => Bool) (Stage b d) (Option Bool)
private abbrev Cfg (b d : Nat) := TM2.Cfg (fun _ : Port => Bool) (Stage b d) (Option Bool)

private def pushReverse {b d : Nat} (dst : Port) : Word → Stmt b d → Stmt b d
  | [], next => next
  | bit :: xs, next => TM2.Stmt.push dst (fun _ => bit) (pushReverse dst xs next)

private theorem pushReverse_step {b d : Nat} (dst : Port) (bits : Word) (next : Stmt b d)
    (reg : Option Bool) (stk : Port → Word) :
    TM2.stepAux (pushReverse dst bits next) reg stk =
      TM2.stepAux next reg (update stk dst (bits.reverse ++ stk dst)) := by
  induction bits generalizing stk with
  | nil => simp [pushReverse]
  | cons bit xs ih =>
    simp [pushReverse, ih, List.reverse_cons, List.append_assoc, Function.update_idem]

private def adjust {d : Nat} (answer : Word) : Fin (d + 1) :=
  ⟨min d (((readUnary answer).map Prod.fst).getD 0), by omega⟩

private def marker (block : Word) : Word := TimeModelSpec.pairWords block []

private def Tag (xs : Word) : Word := xs.flatMap fun bit => [true, bit]

private def moveCode {b d : Nat} (src dst : Port) (here next : Stage b d)
    (render : Bool → Word) (finish : Word) : Stmt b d :=
  .pop src (fun _ bit => bit) (.branch Option.isSome
    (.branch (· == some true)
      (pushReverse dst (render true).reverse (.goto fun _ => here))
      (pushReverse dst (render false).reverse (.goto fun _ => here)))
    (pushReverse dst finish.reverse (.goto fun _ => next)))

private def rejectNext {b d : Nat} : Port → Stage b d
  | .source => .reject .remaining
  | .remaining => .reject .count
  | .count => .reject .total
  | .total => .reject .domains
  | _ => .halt

private def code (b d : Nat) (p : Word → Bool) : Stage b d → Stmt b d
  | .count => .pop .source (fun _ bit => bit) (TM2.Stmt.branch (fun x => x == some true)
      (.push .remaining (fun _ => true) (.push .count (fun _ => true) (.goto fun _ => .count)))
      (.branch Option.isSome (.goto fun _ => .loop 0) (.goto fun _ => .reject .source)))
  | .loop maximum => .pop .remaining (fun _ bit => bit) (.branch Option.isSome
      (.goto fun _ => .inspect maximum ⟨[], by simp⟩)
      (.goto fun _ => .reverse maximum))
  | .inspect maximum seen =>
    match lookup p seen.val with
    | some answer =>
      let l := adjust (d := d) answer
      pushReverse .domains (marker seen.val)
        (pushReverse .total (List.replicate l.val true)
          (.load (fun _ => none) (.goto fun _ => .loop (max l maximum))))
    | none => .pop .source (fun _ bit => bit) (.goto fun o =>
      match o with
      | none => .reject .source
      | some bit =>
        if h : (seen.val ++ [bit]).length ≤ b then
          .inspect maximum ⟨seen.val ++ [bit], h⟩
        else .reject .source)
  | .reject key => moveCode key .output (.reject key) (rejectNext key) (fun _ => []) []
  | .reverse maximum => moveCode .source .buffer (.reverse maximum) (.restore maximum)
      (fun b => [b]) []
  | .restore maximum => moveCode .buffer .output (.restore maximum) (.tagDomains maximum)
      (fun b => [b]) [false]
  | .tagDomains maximum => moveCode .domains .output (.tagDomains maximum) (.tagCount maximum)
      (fun b => [true, b]) [true, false]
  | .tagCount maximum => moveCode .count .output (.tagCount maximum) (.tagTotal maximum)
      (fun b => [true, b]) [true, false]
  | .tagTotal maximum => moveCode .total .output (.tagTotal maximum) (.finish maximum)
      (fun b => [true, b]) []
  | .finish maximum => pushReverse .output ((true :: Tag (unary maximum.val)).reverse)
      (.load (fun _ => none) .halt)
  | .halt => .load (fun _ => none) .halt

private def stk (inword : Word) (remaining count total : Nat)
    (domains buffer output : Word) : Port → Word
  | .source => inword
  | .remaining => List.replicate remaining true
  | .count => List.replicate count true
  | .total => List.replicate total true
  | .domains => domains
  | .buffer => buffer
  | .output => output

private def config {b d : Nat} (atLabel : Stage b d) (r : Option Bool)
    (inword : Word) (remaining count total : Nat)
    (domains buffer output : Word) : Cfg b d :=
  ⟨some atLabel, r, stk inword remaining count total domains buffer output⟩

private def done {b d : Nat} (count total : Nat) (domains output : Word) : Cfg b d :=
  ⟨none, none, stk [] 0 count total domains [] output⟩

private theorem update_source (s x : Word) (r c t : Nat) (h b o : Word) :
    update (stk s r c t h b o) Port.source x = stk x r c t h b o := by
  funext k; cases k <;> rfl

private theorem update_remaining (s : Word) (r c t : Nat) (h b o : Word) (x : Nat) :
    update (stk s r c t h b o) Port.remaining (List.replicate x true) = stk s x c t h b o := by
  funext k; cases k <;> rfl

private theorem update_count (s : Word) (r c t : Nat) (h b o : Word) (x : Nat) :
    update (stk s r c t h b o) Port.count (List.replicate x true) = stk s r x t h b o := by
  funext k; cases k <;> rfl

private theorem update_total (s : Word) (r c t : Nat) (h b o : Word) (x : Nat) :
    update (stk s r c t h b o) Port.total (List.replicate x true) = stk s r c x h b o := by
  funext k; cases k <;> rfl

private theorem update_domains (s : Word) (r c t : Nat) (h b o x : Word) :
    update (stk s r c t h b o) Port.domains x = stk s r c t x b o := by
  funext k; cases k <;> rfl

private theorem update_buffer (s : Word) (r c t : Nat) (h b o x : Word) :
    update (stk s r c t h b o) Port.buffer x = stk s r c t h x o := by
  funext k; cases k <;> rfl

private theorem update_output (s : Word) (r c t : Nat) (h b o x : Word) :
    update (stk s r c t h b o) Port.output x = stk s r c t h b x := by
  funext k; cases k <;> rfl

@[local simp] private theorem update_remaining_nil (s : Word) (r c t : Nat) (h b o : Word) :
    update (stk s r c t h b o) Port.remaining [] = stk s 0 c t h b o :=
  update_remaining s r c t h b o 0

@[local simp] private theorem update_count_nil (s : Word) (r c t : Nat) (h b o : Word) :
    update (stk s r c t h b o) Port.count [] = stk s r 0 t h b o :=
  update_count s r c t h b o 0

@[local simp] private theorem update_total_nil (s : Word) (r c t : Nat) (h b o : Word) :
    update (stk s r c t h b o) Port.total [] = stk s r c 0 h b o :=
  update_total s r c t h b o 0

@[local simp] private theorem flatMap_empty (xs : Word) : xs.flatMap (fun _ => ([] : Word)) = [] := by
  induction xs <;> simp_all

attribute [local simp] config done stk update_source update_remaining update_count update_total
  update_domains update_buffer update_output


open FrameWordScansSpec.ProgramRuns in
private theorem move_runs {b d : Nat} (p : Word → Bool) (src dst : Port)
    (hne : src ≠ dst) (here next : Stage b d) (render : Bool → Word) (ending : Word)
    (hcode : code b d p here = moveCode src dst here next render ending)
    (memory : Port → Word) (r : Option Bool) :
    ProgramRuns (code b d p) ⟨some here, r, memory⟩
      ⟨some next, none, update (update memory src []) dst
        (ending ++ (memory src).reverse.flatMap render ++ memory dst)⟩
      ((memory src).length + 1) := by
  generalize hlen : (memory src).length = n
  induction n generalizing memory r with
  | zero =>
    have hnil : memory src = [] := List.length_eq_zero_iff.mp hlen
    have hself : update memory src [] = memory := by rw [← hnil, Function.update_eq_self]
    apply ProgramRuns.one
    simp [TM2.step, hcode, moveCode, hnil, hself, pushReverse_step]
  | succ n ih =>
    cases he : memory src with
    | nil => simp [he] at hlen
    | cons bit tail =>
      let mem := update (update memory src tail) dst (render bit ++ memory dst)
      have hsrc : mem src = tail := by simp [mem, Function.update_of_ne hne]
      have hdst : mem dst = render bit ++ memory dst := by simp [mem]
      have first : ProgramRuns (code b d p) ⟨some here, r, memory⟩
          ⟨some here, some bit, mem⟩ 1 := by
        apply ProgramRuns.one
        cases bit <;> simp [TM2.step, hcode, moveCode, he, pushReverse_step, mem,
          Function.update_of_ne hne.symm]
      have hlen' : (mem src).length = n := by simpa [he, hsrc] using hlen
      have run := first.append (ih mem (some bit) hlen')
      have eq : update (update mem src []) dst (ending ++ (mem src).reverse.flatMap render ++ mem dst) =
          update (update memory src []) dst
            (ending ++ (memory src).reverse.flatMap render ++ memory dst) := by
        rw [hsrc, hdst, he, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc]
        simp [mem, Function.update_comm hne, Function.update_idem, List.append_assoc]
      rw [eq] at run
      simpa only [hlen', he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using run

private theorem count_runs {b d : Nat} (p : Word → Bool) (input : Word)
    (n cnt : Nat) (r : Option Bool) :
    match readUnary input with
    | none => ∃ reg, ProgramRuns (code b d p)
        (config .count r input n cnt 0 [] [] [])
        (config (.reject .source) reg [] (n + input.length) (cnt + input.length) 0 [] [] [])
        (input.length + 1)
    | some (v, tail) => ProgramRuns (code b d p)
        (config .count r input n cnt 0 [] [] [])
        (config (.loop 0) (some false) tail (n + v) (cnt + v) 0 [] [] []) 
        (input.length - tail.length) := by
  induction input generalizing n cnt r with
  | nil =>
    refine ⟨none, ?_⟩
    apply ProgramRuns.one
    simp [TM2.step, code]
  | cons bit xs ih =>
    cases bit
    · simp only [readUnary, Nat.add_zero, List.length_cons, Nat.add_sub_cancel_left]
      apply ProgramRuns.one
      simp [TM2.step, code]
    · have step : ProgramRuns (code b d p)
          (config .count r (true :: xs) n cnt 0 [] [] [])
          (config .count (some true) xs (n + 1) (cnt + 1) 0 [] [] []) 1 := by
        apply ProgramRuns.one
        simp [TM2.step, code, ← List.replicate_succ]
      have hnext := ih (n + 1) (cnt + 1) (some true)
      cases hr : readUnary xs with
      | none =>
        rw [hr] at hnext
        obtain ⟨reg, hn⟩ := hnext
        simp only [readUnary, hr, Option.map_none, List.length_cons]
        refine ⟨reg, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step.append hn
      | some q =>
        obtain ⟨v, tail⟩ := q
        rw [hr] at hnext
        have hlen : tail.length ≤ xs.length := by simp [readUnary_exact.mp hr]
        simp only [readUnary, hr, Option.map_some, List.length_cons]
        have eq : 1 + (xs.length - tail.length) = xs.length + 1 - tail.length := by omega
        simpa [eq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step.append hnext

private theorem inspect_runs {b d : Nat} (p : Word → Bool) (maxVal : Fin (d + 1))
    (seen : ShortWord b) (fuel : Nat) (hf : seen.val.length + fuel = b)
    (input : Word) (r : Option Bool) (n cnt total : Nat) (rev : Word) :
    match BoundedPrefix.readFrom (lookup p) fuel seen.val input with
    | none => ∃ rest reg, ProgramRuns (code b d p)
        (config (.inspect maxVal seen) r input n cnt total rev [] [])
        (config (.reject .source) reg rest n cnt total rev [] []) (fuel + 2)
    | some (answer, tail) => ∃ used : Word, input = used ++ tail ∧
        ProgramRuns (code b d p)
          (config (.inspect maxVal seen) r input n cnt total rev [] [])
          (config (.loop (max (adjust answer) maxVal)) none tail n cnt
            ((adjust (d := d) answer).val + total)
            ((marker (seen.val ++ used)).reverse ++ rev) [] []) (fuel + 2) := by
  have accept (seen : ShortWord b) (input : Word) (r : Option Bool) {a} (ha : lookup p seen.val = some a) :
      ProgramRuns (code b d p)
        (config (.inspect maxVal seen) r input n cnt total rev [] [])
        (config (.loop (max (adjust a) maxVal)) none input n cnt ((adjust (d := d) a).val + total)
          ((marker seen.val).reverse ++ rev) [] []) 1 := by
    apply ProgramRuns.one
    simp [TM2.step, code, ha, pushReverse_step]
  induction fuel generalizing seen input r with
  | zero =>
    cases ht : lookup p seen.val with
    | some a =>
      simp only [BoundedPrefix.readFrom, ht, Option.map_some]
      exact ⟨[], rfl, by simpa using (accept seen input r ht).mono (by omega : 1 ≤ 0 + 2)⟩
    | none =>
      simp only [BoundedPrefix.readFrom, ht, Option.map_none]
      cases input with
      | nil =>
        refine ⟨[], none, (ProgramRuns.one ?_).mono (by omega)⟩
        simp [TM2.step, code, ht]
      | cons bit tail =>
        refine ⟨tail, some bit, (ProgramRuns.one ?_).mono (by omega)⟩
        have hb : ¬seen.val.length < b := by omega
        simp [TM2.step, code, ht, hb]
  | succ fuel ih =>
    cases ht : lookup p seen.val with
    | some a =>
      simp only [BoundedPrefix.readFrom, ht]
      exact ⟨[], rfl, by simpa using (accept seen input r ht).mono (by omega : 1 ≤ fuel + 1 + 2)⟩
    | none =>
      simp only [BoundedPrefix.readFrom, ht]
      cases input with
      | nil =>
        refine ⟨[], none, (ProgramRuns.one ?_).mono (by omega)⟩
        simp [TM2.step, code, ht]
      | cons bit tail =>
        have hlen : (seen.val ++ [bit]).length ≤ b := by simp only [List.length_append, List.length_singleton]; omega
        let more : ShortWord b := ⟨seen.val ++ [bit], hlen⟩
        have hfuel : more.val.length + fuel = b := by
          simp only [more, List.length_append, List.length_singleton]; omega
        have step : ProgramRuns (code b d p)
            (config (.inspect maxVal seen) r (bit :: tail) n cnt total rev [] [])
            (config (.inspect maxVal more) (some bit) tail n cnt total rev [] []) 1 := by
          apply ProgramRuns.one
          simp [TM2.step, code, ht, more, (show seen.val.length < b by omega)]
        have hn := ih more hfuel tail (some bit)
        dsimp only
        cases he : BoundedPrefix.readFrom (lookup p) fuel (seen.val ++ [bit]) tail with
        | none =>
          have he' : BoundedPrefix.readFrom (lookup p) fuel more.val tail = none := he
          rw [he'] at hn
          obtain ⟨rest, reg, run⟩ := hn
          exact ⟨rest, reg, (step.append run).mono (by omega)⟩
        | some q =>
          obtain ⟨ans, rest⟩ := q
          have he' : BoundedPrefix.readFrom (lookup p) fuel more.val tail = some (ans, rest) := he
          rw [he'] at hn
          obtain ⟨used, hu, run⟩ := hn
          refine ⟨bit :: used, congrArg (List.cons bit) hu, ?_⟩
          simpa [more, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            step.append run


private def largest (ds : List (List Nat)) : Nat := ds.foldr (fun d k => max d.length k) 0
private def totalSize (ds : List (List Nat)) : Nat := (ds.map List.length).sum
private def domainStream (ds : List (List Nat)) : Word :=
  ds.flatMap (fun x => marker (writeList unary x))

private theorem block_exact (p : Word → Bool) {input : Word} {ds : List Nat} {tail : Word}
    (h : readBlock p input = some (ds, tail)) :
    p (writeList unary ds) ∧ input = writeList unary ds ++ tail := by
  unfold readBlock at h
  obtain ⟨⟨ps, rest⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  change (if p (writeList unary ps) then some (ps, rest) else none) = some (ds, tail) at h
  split at h
  · rename_i hp
    injection h with eq
    rcases Prod.mk.inj eq with ⟨rfl, rfl⟩
    exact ⟨hp, (readValues_exact _ _ _).mp hr⟩
  · contradiction

private theorem adjust_unary {d n : Nat} (hlen : n ≤ d) : (adjust (d := d) (unary n)).val = n := by
  have hr := readUnary_exact.mpr (List.append_nil (unary n)).symm
  simp [adjust, hr, Nat.min_eq_right hlen]

private theorem loop_runs {b d : Nat} (p : Word → Bool)
    (pbound : ∀ word, p word → word.length ≤ b)
    (pwidth : ∀ xs : List Nat, p (writeList unary xs) → xs.length ≤ d)
    (n cnt total : Nat) (rev input : Word) (r : Option Bool) (maximum : Fin (d + 1)) :
    match readList (readBlock p) n input with
    | none => ∃ rem : Nat, ∃ total' rest rev' r',
        ProgramRuns (code b d p)
          (config (.loop maximum) r input n cnt total rev [] [])
          (config (.reject .source) r' rest rem cnt total' rev' [] [])
          ((b + 3) * n + 1)
    | some (ds, tail) => ∃ max' : Fin (d + 1),
        max'.val = max (largest ds) maximum.val ∧
        ProgramRuns (code b d p)
          (config (.loop maximum) r input n cnt total rev [] [])
          (config (.reverse max') none tail 0 cnt (totalSize ds + total)
            ((domainStream ds).reverse ++ rev) [] []) ((b + 3) * n + 1) := by
  induction n generalizing input r maximum total rev with
  | zero =>
    refine ⟨maximum, by simp [largest], ?_⟩
    apply ProgramRuns.one
    simp [TM2.step, code, totalSize, domainStream]
  | succ n ih =>
    let seen : ShortWord b := ⟨[], by simp⟩
    have first : ProgramRuns (code b d p)
        (config (.loop maximum) r input (n + 1) cnt total rev [] [])
        (config (.inspect maximum seen) (some true) input n cnt total rev [] []) 1 := by
      apply ProgramRuns.one
      simp [TM2.step, code, seen, List.replicate_succ]
    have inspect := inspect_runs p maximum seen b (by simp [seen]) input (some true) n cnt total rev
    change match BoundedPrefix.read b (lookup p) input with
      | none => _
      | some (answer, tail) => _ at inspect
    rw [readBlock_correct p pbound] at inspect
    cases hr : readBlock p input with
    | none =>
      rw [hr] at inspect
      obtain ⟨rest, reg, run⟩ := inspect
      simp only [readList, hr]
      exact ⟨n, total, rest, rev, reg, (first.append run).mono
        (by rw [Nat.mul_succ]; omega)⟩
    | some pair =>
      obtain ⟨block, tail⟩ := pair
      rw [hr] at inspect
      obtain ⟨used, hused, run⟩ := inspect
      obtain ⟨hp, hinput⟩ := block_exact p hr
      have hu : used = writeList unary block := List.append_cancel_right (hused.symm.trans hinput)
      subst used
      let newMax := max (adjust (d := d) (unary block.length)) maximum
      have hMax : newMax.val = max block.length maximum.val := by
        simp [newMax, Fin.val_max, adjust_unary (pwidth _ hp)]
      have run' : ProgramRuns (code b d p)
          (config (.inspect maximum seen) (some true) input n cnt total rev [] [])
          (config (.loop newMax) none tail n cnt (block.length + total)
            ((marker (writeList unary block)).reverse ++ rev) [] []) (b + 2) := by
        simpa only [seen, List.nil_append, adjust_unary (pwidth _ hp), newMax] using run
      have next := ih (block.length + total) ((marker (writeList unary block)).reverse ++ rev)
        tail none newMax
      rw [readList, hr]
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hn : readList (readBlock p) n tail with
      | none =>
        rw [hn] at next
        obtain ⟨rem, tt, rest, rev', reg, next⟩ := next
        exact ⟨rem, tt, rest, rev', reg, ((first.append run').append next).mono
          (by rw [Nat.mul_succ]; omega)⟩
      | some q =>
        obtain ⟨ds, rest⟩ := q
        rw [hn] at next
        obtain ⟨fin, hf, next⟩ := next
        refine ⟨fin, ?_, ?_⟩
        · rw [hf, hMax]
          simp [largest, max_assoc, max_comm]
        · have eqT : totalSize ds + (block.length + total) = totalSize (block :: ds) + total := by
            simp [totalSize, Nat.add_assoc, Nat.add_comm]
          rw [eqT] at next
          have eqD : (domainStream ds).reverse ++ (marker (writeList unary block)).reverse ++ rev =
              (domainStream (block :: ds)).reverse ++ rev := by
            simp [domainStream, List.reverse_append]
          rw [← List.append_assoc, eqD] at next
          exact ((first.append run').append next).mono
            (by rw [Nat.mul_succ]; omega)


private theorem finish_runs {b d : Nat} (p : Word → Bool) (maximum : Fin (d + 1))
    (tail rev : Word) (cnt total : Nat) :
    ProgramRuns (code b d p) (config (.reverse maximum) none tail 0 cnt total rev [] [])
      (done 0 0 [] (true :: separatePair
        (unary maximum.val ++ unary total ++ unary cnt ++ rev.reverse, tail)))
      (2 * tail.length + rev.length + cnt + total + 6) := by
  have reverse := move_runs (b := b) (d := d) p .source .buffer (by decide) (.reverse maximum) (.restore maximum)
    (fun b => [b]) [] rfl (stk tail 0 cnt total rev [] []) none
  have reverse' : ProgramRuns (code b d p) (config (.reverse maximum) none tail 0 cnt total rev [] [])
      (config (.restore maximum) none [] 0 cnt total rev tail.reverse []) (tail.length + 1) := by
    simpa using reverse
  have restore := move_runs (b := b) (d := d) p .buffer .output (by decide) (.restore maximum) (.tagDomains maximum)
    (fun b => [b]) [false] rfl (stk [] 0 cnt total rev tail.reverse []) none
  have restore' : ProgramRuns (code b d p) (config (.restore maximum) none [] 0 cnt total rev tail.reverse [])
      (config (.tagDomains maximum) none [] 0 cnt total rev [] (false :: tail)) (tail.length + 1) := by
    simpa using restore
  let mark : Bool → Word := fun b => [true, b]
  let out := Tag rev.reverse ++ false :: tail
  have domains := move_runs (b := b) (d := d) p .domains .output (by decide) (.tagDomains maximum) (.tagCount maximum)
    mark [true, false] rfl (stk [] 0 cnt total rev [] (false :: tail)) none
  have domains' : ProgramRuns (code b d p) (config (.tagDomains maximum) none [] 0 cnt total rev [] (false :: tail))
      (config (.tagCount maximum) none [] 0 cnt total [] [] ([true, false] ++ out)) (rev.length + 1) := by
    simpa [mark, out, Tag, List.append_assoc] using domains
  let outCnt := Tag (unary cnt) ++ out
  have count := move_runs (b := b) (d := d) p .count .output (by decide) (.tagCount maximum) (.tagTotal maximum)
    mark [true, false] rfl (stk [] 0 cnt total [] [] ([true, false] ++ out)) none
  have count' : ProgramRuns (code b d p)
      (config (.tagCount maximum) none [] 0 cnt total [] [] ([true, false] ++ out))
      (config (.tagTotal maximum) none [] 0 0 total [] [] ([true, false] ++ outCnt)) (cnt + 1) := by
    simpa [mark, outCnt, Tag, unary, List.append_assoc] using count
  let outTotal := Tag (unary total) ++ outCnt
  have finish := move_runs (b := b) (d := d) p .total .output (by decide) (.tagTotal maximum) (.finish maximum)
    mark [] rfl (stk [] 0 0 total [] [] ([true, false] ++ outCnt)) none
  have finish' : ProgramRuns (code b d p)
      (config (.tagTotal maximum) none [] 0 0 total [] [] ([true, false] ++ outCnt))
      (config (.finish maximum) none [] 0 0 0 [] [] outTotal) (total + 1) := by
    simpa [mark, outTotal, Tag, unary, List.append_assoc] using finish
  have halt : ProgramRuns (code b d p)
      (config (.finish maximum) none [] 0 0 0 [] [] outTotal)
      (done 0 0 [] (true :: separatePair
        (unary maximum.val ++ unary total ++ unary cnt ++ rev.reverse, tail))) 1 := by
    apply ProgramRuns.one
    simp [TM2.step, code, pushReverse_step, TimeModelSpec.separatePair, Tag, outTotal, outCnt, out, List.append_assoc]
  exact (((((reverse'.append restore').append domains').append count').append finish').append halt).mono
    (by omega)

private theorem reject_runs {b d : Nat} (p : Word → Bool) (source rev : Word)
    (rem cnt total : Nat) (r : Option Bool) :
    ProgramRuns (code b d p) (config (.reject .source) r source rem cnt total rev [] [])
      (done 0 0 [] []) (source.length + rem + cnt + total + rev.length + 6) := by
  let remove : Bool → Word := fun _ => []
  have clear₁ := move_runs (b := b) (d := d) p .source .output (by decide) (.reject .source) (.reject .remaining)
    remove [] rfl (stk source rem cnt total rev [] []) r
  have h₁ : ProgramRuns (code b d p) (config (.reject .source) r source rem cnt total rev [] [])
      (config (.reject .remaining) none [] rem cnt total rev [] []) (source.length + 1) := by
    simpa [remove] using clear₁
  have clear₂ := move_runs (b := b) (d := d) p .remaining .output (by decide) (.reject .remaining) (.reject .count)
    remove [] rfl (stk [] rem cnt total rev [] []) none
  have h₂ : ProgramRuns (code b d p)
      (config (.reject .remaining) none [] rem cnt total rev [] [])
      (config (.reject .count) none [] 0 cnt total rev [] []) (rem + 1) := by
    simpa [remove] using clear₂
  have clear₃ := move_runs (b := b) (d := d) p .count .output (by decide) (.reject .count) (.reject .total)
    remove [] rfl (stk [] 0 cnt total rev [] []) none
  have h₃ : ProgramRuns (code b d p)
      (config (.reject .count) none [] 0 cnt total rev [] [])
      (config (.reject .total) none [] 0 0 total rev [] []) (cnt + 1) := by
    simpa [remove] using clear₃
  have clear₄ := move_runs (b := b) (d := d) p .total .output (by decide) (.reject .total) (.reject .domains)
    remove [] rfl (stk [] 0 0 total rev [] []) none
  have h₄ : ProgramRuns (code b d p)
      (config (.reject .total) none [] 0 0 total rev [] [])
      (config (.reject .domains) none [] 0 0 0 rev [] []) (total + 1) := by
    simpa [remove] using clear₄
  have clear₅ := move_runs (b := b) (d := d) p .domains .output (by decide) (.reject .domains) .halt
    remove [] rfl (stk [] 0 0 0 rev [] []) none
  have h₅ : ProgramRuns (code b d p)
      (config (.reject .domains) none [] 0 0 0 rev [] [])
      (config .halt none [] 0 0 0 [] [] []) (rev.length + 1) := by
    simpa [remove] using clear₅
  have hhalt : ProgramRuns (code b d p) (config .halt none [] 0 0 0 [] [] [])
      (done 0 0 [] []) 1 := by
    apply ProgramRuns.one
    simp [TM2.step, code]
  exact (((((h₁.append h₂).append h₃).append h₄).append h₅).append hhalt).mono (by omega)


open Polynomial (C X)

theorem time (p : Word → Bool) (bound : Nat)
    (pbound : ∀ word, p word → word.length ≤ bound) :
    polyTime id id (reply p) := by
  classical
  let tm : FinTM2 := {
    K := Port
    k₀ := .source
    k₁ := .output
    Γ := fun _ => Bool
    Λ := Stage bound bound
    main := .count
    σ := Option Bool
    initialState := none
    m := code bound bound p }
  have pwidth (xs : List Nat) (h : p (writeList unary xs)) : xs.length ≤ bound := by
    have hlen := pbound _ h
    simp only [writeList, unary, List.length_append, List.length_replicate,
      List.length_singleton] at hlen
    omega
  obtain ⟨writes, hstock⟩ := FrameWordScans.programStackSize tm
  let budget : Polynomial Nat := C (bound + 5) * (X + 1)
  let stack : Polynomial Nat := X + C writes * budget
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (budget + C 5 * stack + C 6)
  intro input
  let start := config (b := bound) (d := bound) .count none input 0 0 0 [] [] []
  change ProgramRuns (code bound bound p) (initList tm (input.map id))
    (haltList tm ((reply p input).map id)) _
  simp only [List.map_id_fun, id_eq, budget, stack, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hstart : initList tm input = start := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext i
    cases i <;> rfl
  have hdone (result : Word) : haltList tm result = done (b := bound) (d := bound) 0 0 [] result := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext i
    cases i <;> rfl
  rw [hstart, hdone]
  let limit := (bound + 5) * (input.length + 1)
  let width := input.length + writes * limit
  change ProgramRuns _ start (done 0 0 [] (reply p input)) (limit + 5 * width + 6)
  have hstock' {q : Cfg bound bound} (h : ProgramRuns (code bound bound p) start q limit)
      (i : Port) : (q.stk i).length ≤ width := by
    have hh := hstock (start := start) (finish := q) h i
    have hi : (start.stk i).length ≤ input.length := by
      cases i <;> simp [start]
    exact (hh.trans (Nat.add_le_add_right hi _))
  have handleReject (rest rev : Word) (rem cnt total : Nat) (reg : Option Bool)
      (h : ProgramRuns (code bound bound p) start
        (config (.reject .source) reg rest rem cnt total rev [] []) limit) :
      ProgramRuns (code bound bound p) start (done 0 0 [] []) (limit + 5 * width + 6) := by
    have hSource : rest.length ≤ width := by simpa using hstock' h .source
    have hRem : rem ≤ width := by simpa using hstock' h .remaining
    have hCnt : cnt ≤ width := by simpa using hstock' h .count
    have hTotal : total ≤ width := by simpa using hstock' h .total
    have hRev : rev.length ≤ width := by simpa using hstock' h .domains
    exact (h.append (reject_runs p rest rev rem cnt total reg)).mono (by omega)
  have first := count_runs (b := bound) (d := bound) p input 0 0 none
  unfold reply read FrameEncodingSpec.readCounted
  cases hc : readUnary input with
  | none =>
    rw [hc] at first
    obtain ⟨reg, run⟩ := first
    have hsmall : input.length + 1 ≤ limit := by
      dsimp [limit]
      rw [Nat.add_mul]
      omega
    have run' : ProgramRuns (code bound bound p) start
        (config (.reject .source) reg [] input.length input.length 0 [] [] [])
        (input.length + 1) := by
      simpa only [start, Nat.zero_add] using run
    exact handleReject [] [] input.length input.length 0 reg (run'.mono hsmall)
  | some result =>
    obtain ⟨n, tail⟩ := result
    rw [hc] at first
    simp only [Nat.zero_add] at first
    have hn : n ≤ input.length := by
      rw [readUnary_exact.mp hc]
      simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have hmul := Nat.mul_le_mul_left (bound + 3) hn
    have hsmall : input.length - tail.length + ((bound + 3) * n + 1) ≤ limit := by
      dsimp [limit]
      simp only [Nat.add_mul, Nat.mul_add] at hmul ⊢
      omega
    have next := loop_runs (d := bound) p pbound pwidth n n 0 [] tail
      (some false) ⟨0, by omega⟩
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hr : readList (readBlock p) n tail with
    | none =>
      rw [hr] at next
      obtain ⟨rem, total, rest, rev, reg, run⟩ := next
      exact handleReject rest rev rem n total reg ((first.append run).mono hsmall)
    | some result =>
      obtain ⟨ds, rest⟩ := result
      rw [hr] at next
      obtain ⟨m, hm, run⟩ := next
      simp only [Nat.add_zero, List.append_nil] at run
      have hrun := (first.append run).mono hsmall
      have hTail : rest.length ≤ width := by simpa using hstock' hrun .source
      have hRev : (domainStream ds).length ≤ width := by simpa using hstock' hrun .domains
      have hCnt : n ≤ width := by simpa using hstock' hrun .count
      have hTotal : totalSize ds ≤ width := by simpa using hstock' hrun .total
      have hmax : m.val = largest ds := by simpa using hm
      have hlen : ds.length = n := readList_length (readBlock p) hr
      have finish := finish_runs (b := bound) p m rest (domainStream ds).reverse n (totalSize ds)
      have hform : encode ds =
          unary m.val ++ unary (totalSize ds) ++ unary n ++ (domainStream ds).reverse.reverse := by
        simp [encode, FrameWordScansSpec.writeCounted, hmax, largest, totalSize, hlen, domainStream,
          marker, List.flatMap_map]
      rw [← hform] at finish
      exact (hrun.append finish).mono (by simpa only [List.length_reverse] using
        (show limit + (2 * rest.length + (domainStream ds).length + n + totalSize ds + 6)
          ≤ limit + 5 * width + 6 by omega))

/-- The canonical dictionary validates closure and the order of every domain,
including empty closed domains. -/
noncomputable def closedTest {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Bool :=
  FrameLocalTablesSpec.domainReply number w input == [true, true]

theorem closedTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (reply (closedTest number w)) := by
  apply time (closedTest number w) (BoundedPrefix.domainWidth (Fintype.card A))
  intro word h
  have h' : FrameLocalTablesSpec.domainReply number w word = [true, true] := beq_iff_eq.mp h
  have ne : (FrameLocalTablesSpec.domainReply number w word).isEmpty = false := by simp [h']
  obtain ⟨U, hU⟩ := ((FrameLocalTables.localReplyCorrect number w 0).2.2.2 word).mp ne
  rw [← hU]
  exact (FrameLocalTables.localWordBounds number).1 U

private theorem readList_test (p : Word → Bool) (n : Nat) (input : Word) :
    readList (readBlock p) n input =
      ((readList (readCounted readUnary) n input).filter fun (ds, _) =>
        ds.all (fun d => p (writeList unary d))) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases hd : readCounted readUnary input with
    | none => simp [readList, readBlock, hd, Option.bind_eq_bind]
    | some q =>
      obtain ⟨d, tail⟩ := q
      cases hp : p (writeList unary d) <;>
        cases htail : readList (readCounted readUnary) n tail <;>
        simp [readList, readBlock, hd, hp, Option.bind_eq_bind, ih, htail, Option.filter]
      rename_i answer
      rcases answer with ⟨ds, rest⟩
      split <;> simp_all

/-- Successful scanning of the header has the same suffix and ordinal domain
lists as the mathematical parser followed by the individual domain tests. -/
theorem read_eq (p : Word → Bool) (input : Word) :
    read p input = ((readCounted (readCounted readUnary) input).filter fun (ds, _) =>
      ds.all (fun d => p (writeList unary d))) := by
  unfold read FrameEncodingSpec.readCounted
  cases h : readUnary input with
  | none => rfl
  | some q =>
    obtain ⟨n, tail⟩ := q
    simp only [Option.bind_eq_bind, Option.bind_some]
    change readList (readBlock p) n tail = _
    exact readList_test p n tail

/-- For normalization, reject each empty domain even when the domain is closed.
The first bit of a canonical unary cardinality says whether it is positive. -/
def positiveTest {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Bool :=
  closedTest number w input && input.head? == some true

theorem positiveTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (reply (positiveTest number w)) := by
  apply time (positiveTest number w) (BoundedPrefix.domainWidth (Fintype.card A))
  intro word h
  have hc : closedTest number w word := (Bool.and_eq_true_iff.mp h).1
  have h' : FrameLocalTablesSpec.domainReply number w word = [true, true] := beq_iff_eq.mp hc
  have ne : (FrameLocalTablesSpec.domainReply number w word).isEmpty = false := by simp [h']
  obtain ⟨U, hU⟩ := ((FrameLocalTables.localReplyCorrect number w 0).2.2.2 word).mp ne
  rw [← hU]
  exact (FrameLocalTables.localWordBounds number).1 U

theorem positiveTest_written {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (ds : List Nat) :
    positiveTest number w (writeList unary ds) =
      (closedTest number w (writeList unary ds) && !ds.isEmpty) := by
  cases ds <;> rfl

theorem readPositive_eq {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) :
    read (positiveTest number w) input =
      ((read (closedTest number w) input).filter fun (ds, _) => !(ds.any List.isEmpty)) := by
  rw [read_eq, read_eq]
  cases readCounted (readCounted readUnary) input with
  | none => rfl
  | some q =>
    obtain ⟨domains, tail⟩ := q
    have h : domains.all (fun d => closedTest number w (writeList unary d) && !d.isEmpty) =
        ((domains.all fun d => closedTest number w (writeList unary d)) && !(domains.any List.isEmpty)) := by
      induction domains with
      | nil => rfl
      | cons d ds ih =>
        simp only [List.all_cons, List.any_cons, ih]
        cases closedTest number w (writeList unary d) <;> cases d.isEmpty <;>
          cases ds.any List.isEmpty <;> cases ds.all (fun d => closedTest number w (writeList unary d)) <;> rfl
    simp only [positiveTest_written, h, Option.filter]
    by_cases hclosed : domains.all (fun d => closedTest number w (writeList unary d))
    · simp [hclosed]
    · have he : domains.all (fun d => closedTest number w (writeList unary d)) = false :=
        Bool.eq_false_iff.mpr hclosed
      simp [he]

end

end DomainHeader


section TablePrefix

open TimeModelSpec (Word polyTime unary readUnary readList optionalPair separatePair)
open FrameEncodingSpec (readTable writeTable readCounted writeList TableRecord)
open FrameWordScansSpec
open private duplicate_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open Function (update)
open Turing

namespace TablePrefix

set_option backward.isDefEq.respectTransparency false

private inductive Field
  | scope | rows | row
  deriving DecidableEq, Fintype

private inductive Port
  | input | cursor | full | suffix | buffer | output
  | counter (field : Field)
  deriving DecidableEq, Fintype

private inductive Label
  | count (field : Field) | increment (field : Field)
  | scan (field : Field) | token (field : Field)
  | copy | start | copyTail | emitTail | align | drop
  | delimiter | emitPrefix | tag | finish
  | reject (port : Port)
  deriving DecidableEq, Fintype

private def item : Field → Label
  | .rows => .count .row
  | f => .token f

private def after (scopeOnly : Bool) : Field → Label
  | .scope => if scopeOnly then .copyTail else .count .rows
  | .rows => .copyTail
  | .row => .scan .rows

private def nextReject : Port → Label
  | .cursor => .reject .full
  | .full => .reject (.counter .scope)
  | .counter .scope => .reject (.counter .rows)
  | .counter .rows => .reject (.counter .row)
  | _ => .finish

private def code (scopeOnly : Bool) : Label → Instruction Port Label
  | .count f => .pop .cursor (unaryNext (.increment f) (.scan f) (.reject .cursor))
  | .increment f => .push (.counter f) true (.count f)
  | .scan f => .pop (.counter f) (fun b => if b.isSome then item f else after scopeOnly f)
  | .token f => .pop .cursor (unaryNext (.token f) (.scan f) (.reject .cursor))
  | .copy => .duplicate .input .full .buffer (by decide) (by decide) (by decide) .start
  | .start => .transfer .buffer .cursor (by decide) (.count .scope)
  | .copyTail => .duplicate .cursor .suffix .buffer (by decide) (by decide) (by decide) .emitTail
  | .emitTail => .transfer .buffer .output (by decide) .align
  | .align => .pop .suffix (fun b => if b.isSome then .drop else .delimiter)
  | .drop => .pop .full (fun _ => .align)
  | .delimiter => .push .output false .emitPrefix
  | .emitPrefix => .tagTransfer .full .output (by decide) .tag
  | .tag => .push .output true .finish
  | .reject p => .discard p (nextReject p)
  | .finish => .stop

variable (scopeOnly : Bool)

private def stock (input cursor full suffix buffer output : Word) : Port → Word
  | .input => input
  | .cursor => cursor
  | .full => full
  | .suffix => suffix
  | .buffer => buffer
  | .output => output
  | .counter _ => []

@[simp] private theorem stock_input (i c f s b o next : Word) :
    update (stock i c f s b o) .input next = stock next c f s b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_cursor (i c f s b o next : Word) :
    update (stock i c f s b o) .cursor next = stock i next f s b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_full (i c f s b o next : Word) :
    update (stock i c f s b o) .full next = stock i c next s b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_suffix (i c f s b o next : Word) :
    update (stock i c f s b o) .suffix next = stock i c f next b o := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_buffer (i c f s b o next : Word) :
    update (stock i c f s b o) .buffer next = stock i c f s next o := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_output (i c f s b o next : Word) :
    update (stock i c f s b o) .output next = stock i c f s b next := by
  funext p
  cases p <;> rfl

private theorem scans_tokens (f : Field) (hitem : item f = .token f) :
    Scans (code scopeOnly) .cursor {.counter f} (.count f) (after scopeOnly f) (.reject .cursor)
      (readCounted readUnary) 4 := by
  have hs := scans_unary (code scopeOnly) Port.cursor (Label.token f) (Label.scan f)
    (Label.reject .cursor) rfl
  simpa only [show (readCountedWith readUnary) = readCounted readUnary from rfl, Finset.insert_empty] using
    (scans_counted (code scopeOnly) Port.cursor (Port.counter f) (by intro h; cases h) ∅ (by simp)
      (Label.count f) (Label.increment f) (Label.scan f) (Label.token f) (after scopeOnly f)
      (Label.reject .cursor) readUnary 1 rfl rfl (by simp [code, hitem]) hs)

private theorem scans_rows :
    Scans (code scopeOnly) .cursor {.counter .rows, .counter .row}
      (.count .rows) .copyTail (.reject .cursor) (readCounted (readCounted readUnary)) 7 :=
  scans_counted (code scopeOnly) .cursor (.counter .rows) (by decide)
    {.counter .row} (by decide) (.count .rows) (.increment .rows) (.scan .rows)
    (.count .row) .copyTail (.reject .cursor) (readCounted readUnary) 4 rfl rfl rfl
    (scans_tokens scopeOnly .row rfl)

private theorem scans_table :
    Scans (code false) .cursor ({.counter .scope} ∪ {.counter .rows, .counter .row})
      (.count .scope) .copyTail (.reject .cursor) readTable 11 :=
  scans_then (code false) .cursor _ _ (.count .scope) (.count .rows) .copyTail (.reject .cursor)
    TableRecord.mk _ _ 4 7 (scans_tokens false .scope rfl) (scans_rows false)

private def grammar (scopeOnly : Bool) (input : Word) : Option (Word × Word) :=
  if scopeOnly then (readCounted readUnary input).map (fun (scope, tail) => (writeList unary scope, tail))
  else (readTable input).map fun (T, tail) => (writeTable T, tail)

private theorem grammar_exact (scopeOnly : Bool) {input front tail : Word}
    (h : grammar scopeOnly input = some (front, tail)) : input = front ++ tail := by
  cases scopeOnly
  · obtain ⟨⟨T, rest⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
    change (writeTable T, rest) = (front, tail) at hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact readTable_exact.mp hr
  · obtain ⟨⟨scope, rest⟩, hr, hp⟩ := Option.map_eq_some_iff.mp h
    change (writeList unary scope, rest) = (front, tail) at hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact (readValues_exact scope input rest).mp hr

private theorem scans_grammar :
    Scans (code scopeOnly) .cursor ({.counter .scope} ∪ {.counter .rows, .counter .row})
      (.count .scope) .copyTail (.reject .cursor) (grammar scopeOnly) 11 := by
  cases scopeOnly
  · intro stk reg input hc
    have scan := scans_table stk reg input hc
    cases h : readTable input with
    | none => simpa [grammar, h] using scan
    | some val => cases val; simpa [grammar, h] using scan
  · intro stk reg input hc
    have scan := scans_tokens true .scope rfl stk reg input (fun p hp => hc p (Finset.mem_union_left _ hp))
    cases h : readCounted readUnary input with
    | none =>
      simp only [h] at scan
      obtain ⟨out, hlabel, hkeep, hrun⟩ := scan
      simp only [grammar, ite_true, h, Option.map_none]
      refine ⟨out, hlabel, fun p hp hs => hkeep p hp (fun hm => hs (Finset.mem_union_left _ hm)), ?_⟩
      exact hrun.mono (by omega)
    | some p =>
      obtain ⟨scope, tail⟩ := p
      simp only [h] at scan
      obtain ⟨hsize, r, hrun⟩ := scan
      simp only [grammar, ite_true, h, Option.map_some]
      exact ⟨hsize, r, hrun.mono (by omega)⟩

private theorem begin_runs (input : Word) :
    ExactRuns (code scopeOnly) ⟨some .copy, none, stock input [] [] [] [] []⟩
      ⟨some (.count .scope), none, stock [] input input.reverse [] [] []⟩
      (2 * (input.length + 1)) := by
  have hcopy : ExactRuns (code scopeOnly) ⟨some .copy, none, stock input [] [] [] [] []⟩
      ⟨some .start, none, stock [] [] input.reverse [] input.reverse []⟩ (input.length + 1) := by
    simpa only [stock, List.append_nil, stock_input, stock_full, stock_buffer] using
      duplicate_runs (code scopeOnly) Label.copy Label.start Port.input Port.full Port.buffer
        (by decide) (by decide) (by decide) rfl (stock input [] [] [] [] []) none
  have hstart : ExactRuns (code scopeOnly) ⟨some .start, none, stock [] [] input.reverse [] input.reverse []⟩
      ⟨some (.count .scope), none, stock [] input input.reverse [] [] []⟩ (input.length + 1) := by
    simpa only [stock, List.append_nil, List.reverse_reverse, List.length_reverse,
      stock_buffer, stock_cursor] using
      transfer_runs (code scopeOnly) Label.start (Label.count .scope) Port.buffer Port.cursor
        (by decide) rfl (stock [] [] input.reverse [] input.reverse []) none
  have ht : input.length + 1 + (input.length + 1) = 2 * (input.length + 1) := by omega
  rw [← ht]
  exact hcopy.append hstart

private theorem align_runs (suffix front output : Word) (reg : Option Bool) :
    Runs (code scopeOnly) ⟨some .align, reg, stock [] [] (suffix ++ front) suffix [] output⟩
      ⟨some .delimiter, none, stock [] [] front [] [] output⟩ (2 * suffix.length + 1) := by
  induction suffix generalizing reg with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    apply Runs.one
    simp [compile, code, TM2.step, TM2.stepAux, stock]
  | cons bit suffix ih =>
    have hs : Runs (code scopeOnly) ⟨some .align, reg, stock [] [] (bit :: (suffix ++ front))
        (bit :: suffix) [] output⟩
        ⟨some .drop, some bit, stock [] [] (bit :: (suffix ++ front)) suffix [] output⟩ 1 := by
      apply Runs.one
      simp [compile, code, TM2.step, TM2.stepAux, stock]
    have hd : Runs (code scopeOnly) ⟨some .drop, some bit, stock [] [] (bit :: (suffix ++ front))
        suffix [] output⟩
        ⟨some .align, some bit, stock [] [] (suffix ++ front) suffix [] output⟩ 1 := by
      apply Runs.one
      simp [compile, code, TM2.step, TM2.stepAux, stock]
    exact ((hs.append hd).append (ih (some bit))).mono (by simp only [List.length_cons]; omega)

private theorem emit_runs (front tail : Word) :
    Runs (code scopeOnly) ⟨some .delimiter, none, stock [] [] front.reverse [] [] tail⟩
      ⟨none, none, stock [] [] [] [] [] (true :: separatePair (front, tail))⟩ (front.length + 4) := by
  have hdelim : Runs (code scopeOnly) ⟨some .delimiter, none, stock [] [] front.reverse [] [] tail⟩
      ⟨some .emitPrefix, none, stock [] [] front.reverse [] [] (false :: tail)⟩ 1 := by
    apply Runs.one
    simp [compile, code, TM2.step, TM2.stepAux, stock]
  have hemit : ExactRuns (code scopeOnly) ⟨some .emitPrefix, none, stock [] [] front.reverse [] [] (false :: tail)⟩
      ⟨some .tag, none, stock [] [] [] [] [] (separatePair (front, tail))⟩ (front.length + 1) := by
    simpa only [TimeModelSpec.separatePair, stock, List.length_reverse, List.reverse_reverse,
      stock_full, stock_output] using
      tagTransfer_runs (code scopeOnly) Label.emitPrefix Label.tag Port.full Port.output
        (by decide) rfl (stock [] [] front.reverse [] [] (false :: tail)) none
  have htag : Runs (code scopeOnly) ⟨some .tag, none, stock [] [] [] [] [] (separatePair (front, tail))⟩
      ⟨some .finish, none, stock [] [] [] [] [] (true :: separatePair (front, tail))⟩ 1 := by
    apply Runs.one
    simp [compile, code, TM2.step, TM2.stepAux, stock]
  have halt : Runs (code scopeOnly) ⟨some .finish, none, stock [] [] [] [] [] (true :: separatePair (front, tail))⟩
      ⟨none, none, stock [] [] [] [] [] (true :: separatePair (front, tail))⟩ 1 := Runs.one rfl
  exact (((hdelim.append (hemit.bounded le_rfl)).append htag).append halt).mono (by omega)

private theorem finish_runs (front tail : Word) (reg : Option Bool) :
    Runs (code scopeOnly) ⟨some .copyTail, reg, stock [] tail (front ++ tail).reverse [] [] []⟩
      ⟨none, none, stock [] [] [] [] [] (true :: separatePair (front, tail))⟩
      (4 * tail.length + front.length + 7) := by
  let full := (front ++ tail).reverse
  have hcopy : ExactRuns (code scopeOnly) ⟨some .copyTail, reg, stock [] tail full [] [] []⟩
      ⟨some .emitTail, none, stock [] [] full tail.reverse tail.reverse []⟩ (tail.length + 1) := by
    simpa only [stock, List.append_nil, stock_cursor, stock_suffix, stock_buffer] using
      duplicate_runs (code scopeOnly) Label.copyTail Label.emitTail Port.cursor Port.suffix Port.buffer
        (by decide) (by decide) (by decide) rfl (stock [] tail full [] [] []) reg
  have htail : ExactRuns (code scopeOnly) ⟨some .emitTail, none, stock [] [] full tail.reverse tail.reverse []⟩
      ⟨some .align, none, stock [] [] full tail.reverse [] tail⟩ (tail.length + 1) := by
    simpa only [stock, List.append_nil, List.reverse_reverse, List.length_reverse,
      stock_buffer, stock_output] using
      transfer_runs (code scopeOnly) Label.emitTail Label.align Port.buffer Port.output
        (by decide) rfl (stock [] [] full tail.reverse tail.reverse []) none
  have halign  := align_runs scopeOnly tail.reverse front.reverse tail none
  rw [List.length_reverse, ← List.reverse_append] at halign
  have hout := emit_runs scopeOnly front tail
  exact ((((hcopy.bounded le_rfl).append (htail.bounded le_rfl)).append halign).append
    hout).mono (by omega)

private def cleanup : List (Label × Port) :=
  [(.reject .cursor, .cursor), (.reject .full, .full),
    (.reject (.counter .scope), .counter .scope),
    (.reject (.counter .rows), .counter .rows), (.reject (.counter .row), .counter .row)]

private theorem reject_runs (q : Config Port Label) (hl : q.l = some (.reject .cursor))
    (hk : ∀ p : Port, p ≠ .cursor →
      p ∉ ({.counter .scope} ∪ {.counter .rows, .counter .row} : Finset Port) →
      q.stk p = stock [] [] [] [] [] [] p ∨ p = .full)
    (bound : Nat) (hbound : ∀ p, (q.stk p).length ≤ bound) :
    Runs (code scopeOnly) q ⟨none, none, stock [] [] [] [] [] []⟩ (5 * (bound + 1) + 1) := by
  have hc : clears (code scopeOnly) .finish cleanup := by
    simp [clears, clearEntry, cleanup, code, nextReject]
  have hclear := FrameWordScans.clearTime (code scopeOnly) Label.finish cleanup hc q.stk q.var bound hbound
  obtain ⟨r, hclear⟩ := hclear
  have hs : (⟨some (clearEntry .finish cleanup), q.var, q.stk⟩ : Config Port Label) = q := by
    cases q
    simp_all [cleanup, clearEntry]
  have hout : (fun p : Port => if p ∈ cleanup.map Prod.snd then [] else q.stk p) =
      stock [] [] [] [] [] [] := by
    funext p
    cases p <;> simp [cleanup, stock]
    case input => exact (hk .input (by decide) (by decide)).resolve_right (by decide)
    case suffix => exact (hk .suffix (by decide) (by decide)).resolve_right (by decide)
    case buffer => exact (hk .buffer (by decide) (by decide)).resolve_right (by decide)
    case output => exact (hk .output (by decide) (by decide)).resolve_right (by decide)
    case counter f => cases f <;> simp
  rw [hs, hout] at hclear
  have hh : Runs (code scopeOnly) ⟨some .finish, r, stock [] [] [] [] [] []⟩
      ⟨none, none, stock [] [] [] [] [] []⟩ 1 := Runs.one rfl
  exact (hclear.append hh).mono (by simp [cleanup])

private theorem grammar_time : polyTime id optionalPair (grammar scopeOnly) := by
  let tm := machine (code scopeOnly) Port.input Port.output Label.copy
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (Polynomial.C 134 * (Polynomial.X + 1))
  intro input
  change Runs (code scopeOnly) (initList tm (input.map id)) (haltList tm ((optionalPair (grammar scopeOnly input)).map id)) _
  have hi : initList tm input = ⟨some .copy, none, stock input [] [] [] [] []⟩ := by
    unfold initList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  have hf (out : Word) : haltList tm out = ⟨none, none, stock [] [] [] [] [] out⟩ := by
    unfold haltList
    congr 1
    funext p
    change Port at p
    cases p <;> rfl
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  change Runs (code scopeOnly) (initList tm input) (haltList tm (optionalPair (grammar scopeOnly input))) _
  rw [hi, hf]
  let initial := stock [] [] input.reverse [] [] []
  have hscan := scans_grammar scopeOnly initial none input (by
    intro p hp
    cases p <;> simp_all [initial, stock])
  simp only [stock_cursor, initial] at hscan
  have hbegin := (begin_runs scopeOnly input).bounded le_rfl
  cases hp : grammar scopeOnly input with
  | none =>
    rw [hp] at hscan
    obtain ⟨q, hlabel, hkeep, hrun⟩ := hscan
    have hbound (p : Port) : (q.stk p).length ≤ 23 * (input.length + 1) := by
      have hs := FrameWordScans.stackSizeBound (code scopeOnly) hrun p
      change (q.stk p).length ≤ (stock [] input input.reverse [] [] [] p).length +
        2 * (11 * (input.length + 1)) at hs
      have hs' : (stock [] input input.reverse [] [] [] p).length ≤ input.length := by
        cases p <;> simp [stock]
      omega
    have hfinish := reject_runs scopeOnly q hlabel (fun p hp hm => by
      by_cases he : p = .full
      · exact Or.inr he
      · refine Or.inl ((hkeep p hp hm).trans ?_)
        cases p <;> simp_all [stock]) _ hbound
    simp only [optionalPair]
    exact ((hbegin.append hrun).append hfinish).mono (by omega)
  | some output =>
    obtain ⟨front, tail⟩ := output
    rw [hp] at hscan
    obtain ⟨hlen, reg, hscan⟩ := hscan
    have he : input = front ++ tail := grammar_exact scopeOnly hp
    have hfinish := finish_runs scopeOnly front tail reg
    have hsize : input.length = front.length + tail.length := by
      rw [he, List.length_append]
    simp only [optionalPair]
    rw [← he] at hfinish
    exact ((hbegin.append hscan).append hfinish).mono (by omega)

/-- Isolate the first syntactically complete table and keep the tail verbatim. -/
def split (input : Word) : Option (Word × Word) :=
  (readTable input).map fun (T, tail) => (writeTable T, tail)

theorem splitTime : polyTime id optionalPair split := grammar_time false

/-- Isolate the counted unary-identifier scope preceding a table's row data. -/
def splitScope (input : Word) : Option (Word × Word) :=
  (readCounted readUnary input).map fun (scope, tail) => (writeList unary scope, tail)

theorem splitScopeTime : polyTime id optionalPair splitScope := grammar_time true

end TablePrefix

end TablePrefix


section IndexedDomains

open TimeModelSpec (Word polyTime unary separatePair)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec (access readWhole writeCounted)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace IndexedDomains

/-- Stable index access in the validated counted domain store. The ordinal
is supplied in its existing unary encoding. -/
def lookup (p : Word × Word) : Word := access (p.1 ++ p.2)

theorem lookupTime : polyTime separatePair id lookup := by
  have h : polyTime id id access := RetainedPair.forget FrameWordScans.accessTime
  exact FrameWordScans.polyTime_comp RetainedPair.concatTime h

theorem lookup_exact (i : Nat) (domains : List Word) :
    lookup (unary i, writeCounted domains) =
      FrameWordScansSpec.reply domains[i]? := by
  have hcount : FrameWordScansSpec.readCounted (writeCounted domains) = some (domains, []) := by
    simpa only [List.append_nil] using FrameWordScans.codec.1 domains []
  have hread : readWhole (writeCounted domains) = some domains := by
    simp [readWhole, hcount]
  have hind : TimeModelSpec.readUnary (unary i ++ writeCounted domains) =
      some (i, writeCounted domains) := readUnary_exact.mpr rfl
  simp [lookup, access, hind, hread]

def readReply : Word → Option Word
  | true :: tail => some tail
  | _ => none

@[simp] theorem readReply_reply (o : Option Word) :
    readReply (FrameWordScansSpec.reply o) = o := by
  cases o <;> rfl

/-- The local table dictionary receives the selected canonical domain
blocks in scope order, followed by the table's rows. -/
def tableInput (encodedDomains : Word) (scope : List Nat) (rows : Word) : Option Word := do
  let selected ← scope.mapM (fun i => readReply (lookup (unary i, encodedDomains)))
  some (unary scope.length ++ selected.flatten ++ rows)

theorem tableInput_exact (domains : List (List Nat)) (scope : List Nat) (rows : List (List Nat)) :
    tableInput (writeCounted (domains.map (writeList unary))) scope (writeList (writeList unary) rows) =
      (scope.mapM fun i => domains[i]?).map
        (fun ds => writeList (writeList unary) ds ++ writeList (writeList unary) rows) := by
  unfold tableInput
  have hmap : (scope.mapM
      (fun i => readReply (lookup (unary i, writeCounted (domains.map (writeList unary)))))) =
      (scope.mapM fun i => domains[i]?).map (List.map (writeList unary)) := by
    simp only [lookup_exact, readReply_reply, List.getElem?_map]
    induction scope with
    | nil => rfl
    | cons i scope ih =>
      simp only [List.mapM_cons, ih]
      cases hi : domains[i]? <;> cases hs : scope.mapM (fun i => domains[i]?) <;> rfl
  have hlen {ds : List (List Nat)} (h : (scope.mapM fun i => domains[i]?) = some ds) :
      ds.length = scope.length := by
    clear hmap
    induction scope generalizing ds with
    | nil => cases h; rfl
    | cons i scope ih =>
      simp only [List.mapM_cons] at h
      obtain ⟨a, _, hb⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, heq⟩ := Option.bind_eq_some_iff.mp hb
      have := ih has
      cases heq
      simp [this]
  rw [hmap]
  cases h : scope.mapM (fun i => domains[i]?) with
  | none => rfl
  | some ds =>
    have hlen' := hlen h
    simp [writeList, hlen', List.flatMap, List.append_assoc]

open FrameEncodingSpec (TableRecord)
open FrameLocalTablesSpec (tableReply)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

/-- The checked row lookup can be run directly on the domains and rows
stored as two consecutive fields. -/
theorem tableLookupTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime separatePair id (fun p => tableReply number w k (p.1 ++ p.2)) := by
  have localTime : FrameLocalTablesSpec.RetainingTime (tableReply number w k) :=
    (FrameLocalTables.localTime.{a,0}).1 (A := A) number w k |>.1
  exact FrameWordScans.polyTime_comp RetainedPair.concatTime
    (FrameWordScans.polyTime_comp localTime RetainedPair.secondTime)

/-- Obtain the raw and normalized inspection from the indexed domain store.
The scope-order test compares ordinal identifiers, while each row lookup
retains the original carrier ordering inside each domain. -/
noncomputable def inspect (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (encodedDomains : Word) (T : TableRecord) : Option RecordNormalization.TableInspection := do
  if T.scope.length ≤ k ∧ T.scope.Pairwise (· < ·) then
    let argument ← tableInput encodedDomains T.scope (writeList (writeList unary) T.rows)
    RecordNormalization.inspectReply T.scope (tableReply number w k argument)
  else none

theorem inspect_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (domains : List (List Nat)) (T : TableRecord) :
    inspect number w k (writeCounted (domains.map (writeList unary))) T =
      RecordNormalization.inspectTable number w k domains T := by
  unfold inspect RecordNormalization.inspectTable
  split
  · rw [tableInput_exact]
    change (do
      let arg ← ((T.scope.mapM fun i => domains[i]?).map
        (fun ds => writeList (writeList unary) ds ++ writeList (writeList unary) T.rows))
      RecordNormalization.inspectReply T.scope (tableReply number w k arg)) =
      (do
      let ds ← T.scope.mapM fun i => domains[i]?
      RecordNormalization.inspectReply T.scope
        (tableReply number w k (writeList (writeList unary) ds ++ writeList (writeList unary) T.rows)))
    cases T.scope.mapM (fun i => domains[i]?) <;> rfl
  · rfl


end IndexedDomains
end IndexedDomains


section TableRows

open TimeModelSpec (Word polyTime unary readUnary)
open FrameEncodingSpec (readCounted writeList TableRecord)
open FrameLocalTablesSpec (rawBound tableReply)
open FiniteDecisionSpec

namespace TablePrefix

private def rowsLookup (block : Word) : Option Word := do
  let (_, []) ← readCounted (readCounted readUnary) block | none
  pure block

private theorem rowsLookup_exact {block payload : Word} :
    rowsLookup block = some payload ↔
      ∃ rows : List (List Nat), block = writeList (writeList unary) rows ∧ payload = block := by
  unfold rowsLookup
  constructor
  · intro h
    obtain ⟨⟨rows, tail⟩, hr, hp⟩ := Option.bind_eq_some_iff.mp h
    cases tail with
    | nil =>
      change some block = some payload at hp
      exact ⟨rows, by simpa using (readValueLists_exact rows block []).mp hr,
        (Option.some.inj hp).symm⟩
    | cons b tail => contradiction
  · rintro ⟨rows, he, hpay⟩
    subst payload
    have hr := (readValueLists_exact rows block []).mpr (by simpa using he)
    simp [hr]

private theorem rowsLookup_first (rows : List (List Nat)) (p : Word)
    (hp : p <+: writeList (writeList unary) rows) (hne : p ≠ writeList (writeList unary) rows) :
    rowsLookup p = none := by
  cases h : rowsLookup p with
  | none => rfl
  | some data =>
    obtain ⟨earlier, he, _⟩ := rowsLookup_exact.mp h
    obtain ⟨tail, ht⟩ := hp
    have h₁ := (readValueLists_exact rows (writeList (writeList unary) rows) []).mpr (by simp)
    have h₂ := (readValueLists_exact earlier (writeList (writeList unary) rows) tail).mpr
      (by rw [← he, ht])
    rw [h₁] at h₂
    have he' : tail = [] := (congrArg Prod.snd (Option.some.inj h₂)).symm
    exact False.elim (hne (by rw [he', List.append_nil] at ht; exact ht))

/-- Reject a row block whose length exceeds the fixed bound for a local
table record, keeping its suffix on successful parses. -/
def splitRows (bound : Nat) (input : Word) : Option (Word × Word) := do
  let (rows, tail) ← readCounted (readCounted readUnary) input
  let block := writeList (writeList unary) rows
  if block.length ≤ bound then some (block, tail) else none

theorem splitRows_eq (bound : Nat) (input : Word) :
    BoundedPrefix.read bound rowsLookup input = splitRows bound input := by
  apply Option.ext
  rintro ⟨block, tail⟩
  constructor
  · intro h
    obtain ⟨used, hlen, he, hfound⟩ := BoundedPrefix.read_sound h
    obtain ⟨rows, hused, hpay⟩ := rowsLookup_exact.mp hfound
    subst block
    have hr := (readValueLists_exact rows input tail).mpr (he.trans (by rw [hused]))
    subst used
    simp [splitRows, hr, hlen]
  · intro h
    obtain ⟨⟨rows, rest⟩, hr, hf⟩ := Option.bind_eq_some_iff.mp h
    change (if (writeList (writeList unary) rows).length ≤ bound then
      some (writeList (writeList unary) rows, rest) else none) = some (block, tail) at hf
    split at hf
    · rename_i hlen
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
      rw [(readValueLists_exact rows input rest).mp hr]
      exact BoundedPrefix.read_complete hlen (rowsLookup_exact.mpr ⟨rows, rfl, rfl⟩)
        (rowsLookup_first rows)
    · contradiction

theorem splitRowsTime (bound : Nat) :
    polyTime id id (fun input =>
      ((splitRows bound input).map (fun (block, tail) => true :: block ++ tail)).getD []) := by
  have h := BoundedPrefix.time bound bound rowsLookup fun block payload hlen hp => by
    obtain ⟨_, _, rfl⟩ := rowsLookup_exact.mp hp
    exact hlen
  convert h using 1
  funext input
  simp [BoundedPrefix.reply, splitRows_eq]

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

/-- An accepted raw table inspection always fits the bounded row-block
reader. The bound concerns raw rows before normalization. -/
theorem inspectedRows_bound (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (domains : List (List Nat)) (T : TableRecord)
    (hs : (RecordNormalization.inspectTable number w k domains T).isSome) :
    (writeList (writeList unary) T.rows).length ≤ rawBound (Fintype.card A) k := by
  unfold RecordNormalization.inspectTable at hs
  split at hs
  · rename_i hguard
    rcases Option.isSome_iff_exists.mp hs with ⟨out, hsome⟩
    obtain ⟨ds, _, hreply⟩ := Option.bind_eq_some_iff.mp hsome
    let input := writeList (writeList unary) ds ++ writeList (writeList unary) T.rows
    change RecordNormalization.inspectReply T.scope (tableReply number w k input) =
      some out at hreply
    have hp : (tableReply number w k input).isEmpty = false := by
      cases ht : tableReply number w k input with
      | nil => simp [ht, RecordNormalization.inspectReply] at hreply
      | cons b tail => rfl
    obtain ⟨r, table, hr, he, _⟩ := ((FrameLocalTables.localReplyCorrect number w k).2.1 input).mp hp
    have hBound := (FrameLocalTables.localWordBounds number).2 k r table hr
    rw [he] at hBound
    exact (by simp [input] : (writeList (writeList unary) T.rows).length ≤ input.length).trans hBound
  · contradiction

end TablePrefix
end TableRows


section ExternalOccurrenceBody

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary SymbolEnumeration)
open FrameEncodingSpec (writeList)
open ExplicitCSPTablesSpec (RelationData)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)

set_option backward.isDefEq.respectTransparency false

variable {K Label : Type} [DecidableEq K] {r : Nat}

abbrev ScopeSelection (r : Nat) := {slots : List (Fin r) // slots.Nodup}

private def selectedScope (earlier : Fin r → Finset (Fin r)) : ScopeSelection r :=
  if h : (representativeSlots earlier).Nodup then ⟨representativeSlots earlier, h⟩
  else ⟨[], List.nodup_nil⟩

private theorem selectedScope_values (values : Fin r → Nat) :
    (selectedScope (precedes values)).val = representativeSlots (precedes values) := by
  have h := (representativeSlots_correct values).1
  have hn : ((representativeSlots (precedes values)).map values).Nodup :=
    h.symm ▸ Finset.sort_nodup _ _
  simp [selectedScope, List.Nodup.of_map values hn]

/-- Emit the selected identifiers in increasing global scope order.
Each label contains only a suffix of a duplicate-free slot list. -/
def emitSelectedScope (copy : Fin r → K) (out : K) (route : ScopeSelection r → Label)
    (selected : ScopeSelection r) (empty : CountdownStatement K Label r) :
    CountdownStatement K Label r :=
  match selected with
  | ⟨[], _⟩ => empty
  | ⟨i :: rest, hn⟩ =>
    emitScopeSlot i (copy i) out (route selected) (route ⟨rest, hn.of_cons⟩)

theorem emitSelectedScope_runs (code : Label → CountdownStatement K Label r)
    (copy : Fin r ↪ K) (out : K) (hne : ∀ i, copy i ≠ out)
    (route : ScopeSelection r → Label) (empty : CountdownStatement K Label r)
    (hcode : ∀ selected, code (route selected) = emitSelectedScope copy out route selected empty)
    (selected : ScopeSelection r) (values : Fin r → Nat) (stock : K → Word)
    (reg : CountdownState r) (hreg : reg.emptySlots = ∅)
    (hc : ∀ i ∈ selected.val, stock (copy i) = List.replicate (values i) true)
    (written : Word) :
    ProgramRuns code
      ⟨some (route selected), reg, update stock out written⟩
      ⟨some (route ⟨[], List.nodup_nil⟩), reg, update
        (clearScopeCopies copy selected.val stock) out
        ((selected.val.flatMap fun i => unary (values i)).reverse ++ written)⟩
      ((selected.val.map fun i => values i + 1).sum) := by
  obtain ⟨slots, hn⟩ := selected
  induction slots generalizing stock written with
  | nil => exact ⟨⟨⟨0, rfl⟩, le_rfl⟩⟩
  | cons i slots ih =>
    have hf := hcode ⟨i :: slots, hn⟩
    change code (route ⟨i :: slots, hn⟩) = emitScopeSlot i (copy i) out
      (route ⟨i :: slots, hn⟩) (route ⟨slots, hn.of_cons⟩) at hf
    have run := emitScopeSlot_runs code i (copy i) out (hne i) (route ⟨i :: slots, hn⟩)
      (route ⟨slots, hn.of_cons⟩) hf stock reg hreg (values i) written
    rw [← hc i (List.mem_cons_self ..), Function.update_eq_self] at run
    have next (j : Fin r) (hj : j ∈ slots) :
        update stock (copy i) [] (copy j) = List.replicate (values j) true := by
      rw [Function.update_of_ne (fun h : copy j = copy i =>
        (List.nodup_cons.mp hn).1 (copy.injective h ▸ hj))]
      exact hc j (List.mem_cons_of_mem i hj)
    simpa [clearScopeCopies, List.flatMap_cons, List.reverse_append, List.append_assoc] using
      run.append (ih (update stock (copy i) []) ((unary (values i)).reverse ++ written) hn.of_cons next)

private abbrev Comparisons (r : Nat) := Fin r → Finset (Fin r)

/-- The finite state chooses both the scope count and the first selected slot. -/
noncomputable def beginOccurrenceEmission (out : K) (route : ScopeSelection r → Label)
    (reject : Label) (rows : Comparisons r → Option Word) :
    CountdownStatement K Label r :=
  emitFinite out
    (fun s => if (rows s.earlier).isSome then unary (selectedScope s.earlier).val.length else [])
    (fun s => if (rows s.earlier).isSome then route (selectedScope s.earlier) else reject)

/-- The final selected-slot label emits the bounded table rows. -/
noncomputable def endOccurrenceEmission (out : K) (done : Label)
    (rows : Comparisons r → Option Word) : CountdownStatement K Label r :=
  emitFinite out (fun s => (rows s.earlier).getD []) (fun _ => done)

/-- After countdown, emit the unary count, the selected global identifiers
and the locally computed rows. Only the selected saved copies are consumed
and the exact remaining input is untouched. -/
theorem occurrenceEmission_runs (code : Label → CountdownStatement K Label r)
    (copy : Fin r ↪ K) (out : K) (hne : ∀ i, copy i ≠ out)
    (route : ScopeSelection r → Label) (entry done reject : Label)
    (rows : Comparisons r → Option Word)
    (hentry : code entry = beginOccurrenceEmission out route reject rows)
    (hcode : ∀ selected, code (route selected) =
      emitSelectedScope copy out route selected (endOccurrenceEmission out done rows))
    (values : Fin r → Nat) (stock : K → Word)
    (hc : ∀ i, stock (copy i) = List.replicate (values i) true)
    (output result : Word) (hresult : rows (precedes values) = some result) :
    let reg : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
    let selected := representativeSlots (precedes values)
    let scope := (List.ofFn values).toFinset.sort (· ≤ ·)
    ProgramRuns code
      ⟨some entry, reg, update stock out output⟩
      ⟨some done, reg,
        update (clearScopeCopies copy selected stock) out ((writeList unary scope ++ result).reverse ++ output)⟩
      ((selected.map fun i => values i + 1).sum + 2) := by
  dsimp only
  let reg : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
  let selected := selectedScope (precedes values)
  let first := (unary selected.val.length).reverse ++ output
  have start : ProgramRuns code
      ⟨some entry, reg, update stock out output⟩
      ⟨some (route selected), reg, update stock out first⟩ 1 := by
    apply ProgramRuns.one
    change some (TM2.stepAux (code entry) reg (update stock out output)) = _
    rw [hentry]
    simp [beginOccurrenceEmission, emitFinite_steps, reg, hresult, selected, first, Function.update_idem]
  have middle := emitSelectedScope_runs code copy out hne route (endOccurrenceEmission out done rows)
    hcode selected values stock reg rfl (fun i _ => hc i) first
  let written := (selected.val.flatMap (fun i => unary (values i))).reverse ++ first
  have finish : ProgramRuns code
      ⟨some (route ⟨[], List.nodup_nil⟩), reg,
        update (clearScopeCopies copy selected.val stock) out written⟩
      ⟨some done, reg,
        update (clearScopeCopies copy selected.val stock) out (result.reverse ++ written)⟩ 1 := by
    apply ProgramRuns.one
    change some (TM2.stepAux (code (route ⟨[], List.nodup_nil⟩)) reg
      (update (clearScopeCopies copy selected.val stock) out written)) = _
    rw [hcode]
    simp [emitSelectedScope, endOccurrenceEmission, emitFinite_steps, reg, hresult, Function.update_idem]
  have hslots : selected.val = representativeSlots (precedes values) := selectedScope_values values
  have hscope : selected.val.map values = (List.ofFn values).toFinset.sort (· ≤ ·) := by
    rw [hslots]
    exact (representativeSlots_correct values).1
  have hout : result.reverse ++ written =
      (writeList unary ((List.ofFn values).toFinset.sort (· ≤ ·)) ++ result).reverse ++ output := by
    rw [← hscope]
    simp [written, first, writeList, List.flatMap_map, List.reverse_append, List.append_assoc]
  rw [hout, hslots] at finish
  have tel := (start.append middle).append (by rw [← hslots] at finish; exact finish)
  rw [hslots] at tel
  simpa [hslots, Nat.add_assoc, Nat.add_comm 1] using tel


universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

/-- The occurrence body reads and counts the identifiers then appends the
full table to the reversed accumulator. Each run starts after the bounded
symbol and arity have been read into the control. -/
theorem occurrenceBody_runs (code : Label → CountdownStatement K Label r)
    (src out : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j) (hop : ∀ i, copy i ≠ out)
    (entry : Fin r → Label) (loop emit done reject : Label)
    (route : ScopeSelection r → Label) (symbol : Nat)
    (hs : ScopeReadSchedule code src clock copy entry loop reject (List.finRange r))
    (hloop : code loop = countdown clock loop emit)
    (hem : code emit = beginOccurrenceEmission out route reject
      (occurrenceRows B number rel symbols symbol))
    (hr : ∀ selected, code (route selected) = emitSelectedScope copy out route selected
      (endOccurrenceEmission out done (occurrenceRows B number rel symbols symbol)))
    (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = [])
    (bound : Nat) (hb : ∀ i, values i ≤ bound) (table : Word)
    (ht : convertOccurrence B number rel symbols symbol (List.ofFn values) = some table) :
    let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
    let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
    let selected := representativeSlots (precedes values)
    ProgramRuns code
      ⟨some (scopeReadLabel entry loop (List.finRange r)), emptyCountdown r,
        update stock src ((List.ofFn values).flatMap unary ++ tail)⟩
      ⟨some done, ⟨Finset.univ, ∅, precedes values⟩,
        update (clearScopeCopies copy selected afterCount) out (table.reverse ++ afterCount out)⟩
      ((List.ofFn fun i => values i + 1).sum + (bound + 1) +
        ((selected.map fun i => values i + 1).sum + 2)) := by
  classical
  dsimp only
  let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
  let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
  have hcopy (i : Fin r) : afterCount (copy i) = List.replicate (values i) true := by
    have hnot : ¬ ∃ j, clock j = copy i := fun ⟨j, hj⟩ => hcp j i hj
    simp [afterCount, afterRead, hnot, Function.update_of_ne (hsp i).symm,
      (saveScopeValues_written clock copy values hcp (List.finRange r) (List.nodup_finRange r)
        stock i (List.mem_finRange i)).2]
  have hread := readScopeAndCountdown_runs code src clock copy hsc hsp hcp entry loop emit reject
    hs hloop values tail stock hc hp bound hb
  have hconv := convertOccurrence_countdown B number rel symbols symbol values
  dsimp only at hconv
  rw [ht] at hconv
  cases he : occurrenceRows B number rel symbols symbol (precedes values) with
  | none => simp [he] at hconv
  | some rows =>
    have htable := (Option.some.inj (hconv.trans (by rw [he]; rfl))).symm
    have hs := (representativeSlots_correct values).1
    rw [hs] at htable
    have hemits := occurrenceEmission_runs code copy out hop route emit done reject
      (occurrenceRows B number rel symbols symbol) hem hr values afterCount hcopy (afterCount out) rows he
    dsimp only at hemits htable
    rw [Function.update_eq_self, htable] at hemits
    exact hread.append hemits

end ExternalStreamCompilation

end ExternalOccurrenceBody


section ExternalOccurrenceDispatch

namespace ExternalStreamCompilation

open TimeModelSpec (Word)
open FrameWordScansSpec (ProgramRuns)
open Turing

variable {K Label OuterLabel State OuterState : Type} [DecidableEq K]

/-- Install a fragment's control register inside the outer finite register.
The surrounding program supplies the label routing and a projection back
to the fragment's register. All work tapes are shared. -/
def liftOccurrenceControl (route : Label → OuterLabel) (embed : State → OuterState)
    (view : OuterState → State) :
    TM2.Stmt (fun _ : K => Bool) Label State →
      TM2.Stmt (fun _ : K => Bool) OuterLabel OuterState
  | .push k f q => .push k (fun s => f (view s)) (liftOccurrenceControl route embed view q)
  | .peek k f q => .peek k (fun s a => embed (f (view s) a)) (liftOccurrenceControl route embed view q)
  | .pop k f q => .pop k (fun s a => embed (f (view s) a)) (liftOccurrenceControl route embed view q)
  | .load f q => .load (fun s => embed (f (view s))) (liftOccurrenceControl route embed view q)
  | .branch f q r => .branch (fun s => f (view s)) (liftOccurrenceControl route embed view q)
      (liftOccurrenceControl route embed view r)
  | .goto f => .goto (fun s => route (f (view s)))
  | .halt => .halt

/-- The linked configuration retains exactly the original tape contents. -/
def liftOccurrenceConfig (route : Label → OuterLabel) (embed : State → OuterState)
    (q : TM2.Cfg (fun _ : K => Bool) Label State) : TM2.Cfg (fun _ : K => Bool) OuterLabel OuterState :=
  ⟨q.l.map route, embed q.var, q.stk⟩

private theorem liftOccurrence_steps (route : Label → OuterLabel) (embed : State → OuterState)
    (view : OuterState → State) (hview : Function.LeftInverse view embed)
    (q : TM2.Stmt (fun _ : K => Bool) Label State) (s : State) (stock : K → Word) :
    TM2.stepAux (liftOccurrenceControl route embed view q) (embed s) stock =
      liftOccurrenceConfig route embed (TM2.stepAux q s stock) := by
  change ∀ x, view (embed x) = x at hview
  induction q generalizing s stock with
  | push k f q ih => simpa [liftOccurrenceControl, TM2.stepAux, hview] using ih s _
  | pop k f q ih => simpa [liftOccurrenceControl, TM2.stepAux, hview] using ih _ _
  | peek k f q ih => simpa [liftOccurrenceControl, TM2.stepAux, hview] using ih _ stock
  | load f q ih => simpa [liftOccurrenceControl, TM2.stepAux, hview] using ih (f s) stock
  | branch f q q' ih ih' =>
    cases h : f s
    · simpa [liftOccurrenceControl, TM2.stepAux, hview, h] using ih' s stock
    · simpa [liftOccurrenceControl, TM2.stepAux, hview, h] using ih s stock
  | goto f => simp [liftOccurrenceControl, liftOccurrenceConfig, TM2.stepAux, hview]
  | halt => rfl

private theorem iterateOccurrence_none {Label State : Type}
    (code : Label → TM2.Stmt (fun _ : K => Bool) Label State) (n : Nat) :
    (flip Option.bind (TM2.step code))^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

/-- A successful labeled run can enter any enclosing continuation at the
local halt label. The fragment never executes that label along such a run. -/
theorem liftOccurrence_run
    (code : Label → TM2.Stmt (fun _ : K => Bool) Label State)
    (host : OuterLabel → TM2.Stmt (fun _ : K => Bool) OuterLabel OuterState)
    (route : Label → OuterLabel) (embed : State → OuterState)
    (view : OuterState → State) (hview : Function.LeftInverse view embed)
    (hhost : ∀ l, code l ≠ .halt → host (route l) = liftOccurrenceControl route embed view (code l))
    {start finish : TM2.Cfg (fun _ : K => Bool) Label State} {time : Nat}
    (hf : finish.l.isSome = true) (h : ProgramRuns code start finish time) :
    ProgramRuns host (liftOccurrenceConfig route embed start) (liftOccurrenceConfig route embed finish) time := by
  obtain ⟨h⟩ := h
  refine ⟨⟨⟨h.steps, ?_⟩, h.steps_le_m⟩⟩
  have run := h.evals_in_steps
  let n := h.steps
  change (flip Option.bind (TM2.step host))^[n] (some (liftOccurrenceConfig route embed start)) =
      some (liftOccurrenceConfig route embed finish)
  change (flip Option.bind (TM2.step code))^[n] (some start) = some finish at run
  clear_value n
  clear h
  induction n generalizing start with
  | zero =>
    have he : start = finish := Option.some.inj run
    subst finish
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    obtain ⟨l, reg, stock⟩ := start
    cases l with
    | none =>
      change (flip Option.bind (TM2.step code))^[n] none = some finish at run
      rw [iterateOccurrence_none] at run
      contradiction
    | some l =>
      by_cases hh : code l = .halt
      · let stopped : TM2.Cfg (fun _ : K => Bool) Label State := ⟨none, reg, stock⟩
        change (flip Option.bind (TM2.step code))^[n] (some (TM2.stepAux (code l) reg stock)) =
          some finish at run
        rw [hh, show TM2.stepAux (.halt : TM2.Stmt (fun _ : K => Bool) Label State) reg stock =
          stopped from rfl] at run
        cases n with
        | zero =>
          have he : stopped = finish := Option.some.inj run
          simp [← he, stopped] at hf
        | succ m =>
          rw [Function.iterate_succ_apply] at run
          change (flip Option.bind (TM2.step code))^[m] none = some finish at run
          rw [iterateOccurrence_none] at run
          contradiction
      · let next := TM2.stepAux (code l) reg stock
        change (flip Option.bind (TM2.step code))^[n] (some next) = some finish at run
        have hstep :
            (flip Option.bind (TM2.step host))
              (some (liftOccurrenceConfig route embed ⟨some l, reg, stock⟩)) =
                some (liftOccurrenceConfig route embed next) := by
          change some (TM2.stepAux (host (route l)) (embed reg) stock) = _
          rw [hhost l hh]
          exact congrArg some (liftOccurrence_steps route embed view hview _ _ _)
        rw [hstep]
        exact ih run

end ExternalStreamCompilation

end ExternalOccurrenceDispatch


section FixedOccurrenceProgram

namespace ExternalStreamCompilation

noncomputable section

open TimeModelSpec (Word unary SymbolEnumeration)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)
open ExplicitCSPTablesSpec (RelationData)

set_option backward.isDefEq.respectTransparency false

noncomputable instance scopeSelectionFintype (r : Nat) : Fintype (ScopeSelection r) := by
  let encode (s : ScopeSelection r) (i : Fin r) := s.val[i.val]?
  have hinj : Function.Injective encode := by
    intro s t he
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < r
    · exact congrFun he ⟨i, hi⟩
    · have hs : s.val.length ≤ r := by
        simpa using s.property.length_le_card
      have ht : t.val.length ≤ r := by
        simpa using t.property.length_le_card
      simp [List.getElem?_eq_none (by omega : s.val.length ≤ i),
        List.getElem?_eq_none (by omega : t.val.length ≤ i)]
  exact Fintype.ofInjective encode hinj

/-- The occurrence fragment has a finite block of control labels for one
preselected relation symbol and its arity. -/
inductive OccurrenceLabel (r : Nat)
  | read (slot : Fin r)
  | count | emit
  | ordered (remaining : ScopeSelection r)
  | clean (remaining : ScopeSelection r)
  | proceed | reject
  deriving DecidableEq, Fintype

variable {K : Type} [DecidableEq K] {r : Nat}

def scopeReadEntry (r : Nat) : OccurrenceLabel r :=
  scopeReadLabel .read .count (List.finRange r)

private def scopeNextRead (i : Fin r) : OccurrenceLabel r :=
  scopeReadLabel .read .count ((List.finRange r).drop (i.val + 1))

private def scopeCleanEntry (r : Nat) : OccurrenceLabel r :=
  .clean ⟨List.finRange r, List.nodup_finRange r⟩

private def discardScopeCopy (i : Fin r) (source : K) (loop next : OccurrenceLabel r) :
    CountdownStatement K (OccurrenceLabel r) r :=
  .pop source (saveSlotBit i)
    (.branch (fun s => decide (i ∈ s.emptySlots)) (.goto fun _ => loop) (.goto fun _ => next))

private def cleanScopeCopies (copy : Fin r → K) (s : ScopeSelection r) :
    CountdownStatement K (OccurrenceLabel r) r :=
  match s with
  | ⟨[], _⟩ => .goto fun _ => .proceed
  | ⟨i :: is, hn⟩ => discardScopeCopy i (copy i) (.clean s) (.clean ⟨is, hn.of_cons⟩)

/-- All labels of the scope conversion, for a fixed arity and a fixed
finite lookup on comparison states. The final labels can be linked into
the outer record scan by routing them as continuations. -/
noncomputable def occurrenceCode (src out : K) (clock copy : Fin r ↪ K)
    (rows : Comparisons r → Option Word) :
    OccurrenceLabel r → CountdownStatement K (OccurrenceLabel r) r
  | .read i => readScopeSlot i src (clock i) (copy i) (.read i) (scopeNextRead i) .reject
  | .count => countdown clock .count .emit
  | .emit => beginOccurrenceEmission out .ordered .reject rows
  | .ordered s => emitSelectedScope copy out .ordered s
      (endOccurrenceEmission out (scopeCleanEntry r) rows)
  | .clean s => cleanScopeCopies copy s
  | .proceed => .halt
  | .reject => .halt

omit [DecidableEq K] in
private theorem occurrenceReadSchedule (src out : K) (clock copy : Fin r ↪ K)
    (rows : Comparisons r → Option Word) (n : Nat) :
    ScopeReadSchedule (occurrenceCode src out clock copy rows) src clock copy .read
      .count .reject ((List.finRange r).drop n) := by
  by_cases hn : n < r
  · have hlen : n < (List.finRange r).length := by simpa
    rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange, ScopeReadSchedule]
    refine ⟨rfl, occurrenceReadSchedule src out clock copy rows (n + 1)⟩
  · have hlen : (List.finRange r).length ≤ n := by simpa using Nat.le_of_not_gt hn
    simp [ScopeReadSchedule, List.drop_eq_nil_of_le hlen]
termination_by r - n
decreasing_by omega

private theorem discardScopeCopy_runs (code : OccurrenceLabel r →
    CountdownStatement K (OccurrenceLabel r) r) (i : Fin r) (src : K)
    (loop next : OccurrenceLabel r)
    (hcode : code loop = discardScopeCopy i src loop next)
    (stock : K → Word) (reg : CountdownState r) (hreg : reg.emptySlots = ∅) :
    ProgramRuns code ⟨some loop, reg, stock⟩ ⟨some next, reg, update stock src []⟩
      ((stock src).length + 1) := by
  let st := fun bits => update stock src bits
  have general (bits : Word) (cur : CountdownState r) :
      cur.seen = reg.seen → cur.earlier = reg.earlier →
      ProgramRuns code ⟨some loop, cur, st bits⟩ ⟨some next, reg, st []⟩ (bits.length + 1) := by
    induction bits generalizing cur with
    | nil =>
      intro hseen hear
      have hr : saveSlotBit i cur none = reg := CountdownState.ext hseen hreg.symm hear
      apply ProgramRuns.one
      change some (TM2.stepAux (code loop) cur (st [])) = _
      rw [hcode]
      simp [discardScopeCopy, TM2.stepAux, st, saveSlotBit, Function.update_idem]
      simpa [saveSlotBit] using hr
    | cons bit rest ih =>
      intro hseen hear
      have one : ProgramRuns code ⟨some loop, cur, st (bit :: rest)⟩
          ⟨some loop, saveSlotBit i cur (some bit), st rest⟩ 1 := by
        apply ProgramRuns.one
        change some (TM2.stepAux (code loop) cur (st (bit :: rest))) = _
        rw [hcode]
        simp [discardScopeCopy, TM2.stepAux, st, saveSlotBit, Function.update_idem]
      simpa [Nat.add_comm 1] using one.append
        (ih (saveSlotBit i cur (some bit)) hseen hear)
  simpa [st, Function.update_eq_self] using general (stock src) reg rfl rfl

private theorem cleanScopeCopies_runs (src out : K) (clock copy : Fin r ↪ K)
    (rows : Comparisons r → Option Word)
    (selected : ScopeSelection r) (stock : K → Word)
    (reg : CountdownState r) (hreg : reg.emptySlots = ∅) :
    ProgramRuns (occurrenceCode src out clock copy rows)
      ⟨some (.clean selected), reg, stock⟩
      ⟨some .proceed, reg, clearScopeCopies copy selected.val stock⟩
      ((selected.val.map (fun i => (stock (copy i)).length + 1)).sum + 1) := by
  obtain ⟨xs, hn⟩ := selected
  induction xs generalizing stock with
  | nil =>
    exact ProgramRuns.one rfl
  | cons i xs ih =>
    have first := discardScopeCopy_runs (occurrenceCode src out clock copy rows) i (copy i)
      (.clean ⟨i :: xs, hn⟩) (.clean ⟨xs, hn.of_cons⟩) rfl stock reg hreg
    have rest := ih (update stock (copy i) []) hn.of_cons
    have hm : xs.map (fun j => ((update stock (copy i) []) (copy j)).length + 1) =
        xs.map (fun j => (stock (copy j)).length + 1) := by
      apply List.map_congr_left
      intro j hj
      have ne : copy j ≠ copy i := fun h => (List.nodup_cons.mp hn).1 (copy.injective h ▸ hj)
      simp [Function.update_of_ne ne]
    rw [hm] at rest
    simpa [clearScopeCopies, Nat.add_assoc] using first.append rest

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

theorem occurrenceCode_runs (src out : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j) (hop : ∀ i, copy i ≠ out)
    (symbol : Nat) (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = [])
    (bound : Nat) (hb : ∀ i, values i ≤ bound) (table : Word)
    (ht : convertOccurrence B number rel symbols symbol (List.ofFn values) = some table) :
    let reg : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
    let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
    let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
    let selected := representativeSlots (precedes values)
    let written := update (clearScopeCopies copy selected afterCount) out (table.reverse ++ afterCount out)
    ProgramRuns (occurrenceCode src out clock copy (occurrenceRows B number rel symbols symbol))
      ⟨some (scopeReadEntry r), emptyCountdown r,
        update stock src ((List.ofFn values).flatMap unary ++ tail)⟩
      ⟨some .proceed, reg, clearScopeCopies copy (List.finRange r) written⟩
      ((List.ofFn fun i => values i + 1).sum + (bound + 1) +
        ((selected.map fun i => values i + 1).sum + 2) +
        ((List.ofFn fun i => (written (copy i)).length + 1).sum + 1)) := by
  classical
  let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
  let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
  let selected := representativeSlots (precedes values)
  let written := update (clearScopeCopies copy selected afterCount) out (table.reverse ++ afterCount out)
  let reg : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
  let rows : Comparisons r → Option Word := occurrenceRows B number rel symbols symbol
  let code := occurrenceCode src out clock copy rows
  have schedule : ScopeReadSchedule code src clock copy .read .count .reject (List.finRange r) := by
    simpa [code] using occurrenceReadSchedule src out clock copy rows 0
  have main := occurrenceBody_runs B number rel symbols code src out clock copy hsc hsp hcp hop
    .read .count .emit (scopeCleanEntry r) .reject .ordered symbol schedule rfl rfl
    (fun _ => rfl) values tail stock hc hp bound hb table ht
  have clean := cleanScopeCopies_runs src out clock copy rows
    ⟨List.finRange r, List.nodup_finRange r⟩ written reg rfl
  simpa [scopeReadEntry, List.ofFn_eq_map] using main.append clean


private theorem clearScopeCopies_apply (copy : Fin r → K) (xs : List (Fin r))
    (stock : K → Word) (k : K) :
    clearScopeCopies copy xs stock k =
      if k ∈ xs.map copy then [] else stock k := by
  induction xs generalizing stock with
  | nil => simp [clearScopeCopies]
  | cons i xs ih =>
    rw [clearScopeCopies, ih]
    by_cases he : k = copy i
    · subst k
      simp
    · simp [he]

private theorem mapSum_le {X : Type} (xs : List X) (size : X → Nat) (b : Nat)
    (hb : ∀ x ∈ xs, size x ≤ b) : (xs.map size).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The concrete fixed-arity occurrence program consumes the complete
scope encoding, appends its table to the reversed output, and restores all
clock and copy tapes before returning. -/
theorem occurrenceCode_time (src out : K) (clock copy : Fin r ↪ K)
    (hso : src ≠ out) (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hoc : ∀ i, out ≠ clock i) (hcp : ∀ i j, clock i ≠ copy j) (hop : ∀ i, copy i ≠ out)
    (symbol : Nat) (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = [])
    (bound : Nat) (hb : ∀ i, values i ≤ bound) (table : Word)
    (ht : convertOccurrence B number rel symbols symbol (List.ofFn values) = some table) :
    ProgramRuns (occurrenceCode src out clock copy (occurrenceRows B number rel symbols symbol))
      ⟨some (scopeReadEntry r), emptyCountdown r,
        update stock src ((List.ofFn values).flatMap unary ++ tail)⟩
      ⟨some .proceed, ⟨Finset.univ, ∅, precedes values⟩,
        update (update stock src tail) out (table.reverse ++ stock out)⟩
      ((3 * r + 1) * (bound + 1) + 3) := by
  classical
  let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
  let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
  let selected := representativeSlots (precedes values)
  let written := update (clearScopeCopies copy selected afterCount) out (table.reverse ++ afterCount out)
  have hrun := occurrenceCode_runs B number rel symbols src out clock copy hsc hsp hcp hop
    symbol values tail stock hc hp bound hb table ht
  dsimp only at hrun
  change ProgramRuns _ _ ⟨_, _, clearScopeCopies copy (List.finRange r) written⟩
    ((List.ofFn fun i => values i + 1).sum + (bound + 1) +
      ((selected.map fun i => values i + 1).sum + 2) +
      ((List.ofFn fun i => (written (copy i)).length + 1).sum + 1)) at hrun
  have others (k : K) (hclk : ¬ ∃ i, clock i = k) (hcp : ¬ ∃ i, copy i = k) :
      afterCount k = update stock src tail k := by
    have hs := saveScopeValues_other clock copy values (List.finRange r) stock k
      (fun i _ => ⟨fun h => hclk ⟨i, h.symm⟩, fun h => hcp ⟨i, h.symm⟩⟩)
    by_cases he : k = src
    · subst k
      simp [afterCount, hclk, afterRead]
    · simp [afterCount, hclk, afterRead, Function.update_of_ne he, hs]
  have outsideCopies (k : K) (h : ¬ ∃ i, copy i = k) (xs : List (Fin r)) :
      k ∉ xs.map copy := by
    intro hk
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hk
    exact h ⟨i, hi⟩
  have hcout : ¬ ∃ i, clock i = out := fun ⟨i, hi⟩ => hoc i hi.symm
  have hpout : ¬ ∃ i, copy i = out := fun ⟨i, hi⟩ => hop i hi
  have hout : afterCount out = stock out := by
    rw [others out hcout hpout, Function.update_of_ne hso.symm]
  have hfinal : clearScopeCopies copy (List.finRange r) written =
      update (update stock src tail) out (table.reverse ++ stock out) := by
    funext k
    rw [clearScopeCopies_apply]
    by_cases hcopy : ∃ i, copy i = k
    · obtain ⟨i, rfl⟩ := hcopy
      simp [Function.update_of_ne (hop i), Function.update_of_ne (hsp i).symm, hp i]
    · by_cases hclk : ∃ i, clock i = k
      · obtain ⟨i, rfl⟩ := hclk
        simp [outsideCopies _ hcopy, written, Function.update_of_ne (hoc i).symm,
          clearScopeCopies_apply, afterCount, hc i, Function.update_of_ne (hsc i).symm]
      · by_cases hko : k = out
        · subst k
          simp [outsideCopies _ hcopy, written, hout]
        · simp [outsideCopies _ hcopy, written, Function.update_of_ne hko,
            clearScopeCopies_apply, others _ hclk hcopy]
  rw [hfinal] at hrun
  refine hrun.mono ?_
  have hsum : (List.ofFn fun i => values i + 1).sum ≤ r * (bound + 1) := by
    simpa only [List.ofFn_eq_map, List.length_finRange] using
      mapSum_le (List.finRange r) (fun i => values i + 1) (bound + 1)
        (fun i _ => Nat.add_le_add_right (hb i) 1)
  have nh : selected.length ≤ r := by
    change (representativeSlots (precedes values)).length ≤ r
    rw [← selectedScope_values values]
    simpa using (selectedScope (precedes values)).property.length_le_card
  have hselected := (mapSum_le selected (fun i => values i + 1) (bound + 1)
    (fun i _ => Nat.add_le_add_right (hb i) 1)).trans (Nat.mul_le_mul_right _ nh)
  have hbit (i : Fin r) : (written (copy i)).length ≤ values i := by
    have hn : ¬ ∃ j, clock j = copy i := fun ⟨j, hj⟩ => hcp j i hj
    have hh := (saveScopeValues_written clock copy values hcp (List.finRange r)
      (List.nodup_finRange r) stock i (List.mem_finRange i)).2
    have hcopy : afterCount (copy i) = List.replicate (values i) true := by
      simp [afterCount, hn, afterRead, Function.update_of_ne (hsp i).symm, hh]
    simp only [written, Function.update_of_ne (hop i), clearScopeCopies_apply]
    split <;> simp [hcopy]
  have hclean : (List.ofFn fun i => (written (copy i)).length + 1).sum ≤ r * (bound + 1) := by
    simpa only [List.ofFn_eq_map, List.length_finRange] using
      mapSum_le (List.finRange r) (fun i => (written (copy i)).length + 1) (bound + 1)
        (fun i _ => Nat.add_le_add_right ((hbit i).trans (hb i)) 1)
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] 
  omega

end

end ExternalStreamCompilation

end FixedOccurrenceProgram


section OccurrenceFailureCases

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary readUnary readList SymbolEnumeration)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)
open ExplicitCSPTablesSpec (RelationData)

set_option backward.isDefEq.respectTransparency false

variable {K Label : Type} [DecidableEq K] {r : Nat}

open private readUnary_exact readList_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem scopeReadFails_runs (code : Label → CountdownStatement K Label r)
    (src : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j)
    (entry : Fin r → Label) (done reject : Label)
    (slots : List (Fin r)) (hn : slots.Nodup)
    (hs : ScopeReadSchedule code src clock copy entry done reject slots)
    (input : Word) (stock : K → Word)
    (hc : ∀ i ∈ slots, stock (clock i) = [])
    (hp : ∀ i ∈ slots, stock (copy i) = [])
    (hf : readList readUnary slots.length input = none) :
    ∃ finish : TM2.Cfg (fun _ : K => Bool) Label (CountdownState r),
      finish.l = some reject ∧ ProgramRuns code
        ⟨some (scopeReadLabel entry done slots), emptyCountdown r, update stock src input⟩
        finish (input.length + 1) := by
  induction slots generalizing input stock with
  | nil => simp [readList] at hf
  | cons i slots ih =>
    obtain ⟨hstep, hs⟩ := hs
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have run := readScopeSlot_runs code i src (clock i) (copy i) (hsc i) (hsp i) (hcp i i)
      (entry i) (scopeReadLabel entry done slots) reject hstep stock input (emptyCountdown r)
    have hstart : scopeSlotStacks src (clock i) (copy i) stock input [] [] = update stock src input := by
      unfold scopeSlotStacks
      rw [Function.update_comm (hsc i), Function.update_comm (hsp i)]
      rw [show update stock (clock i) [] = stock by
        conv_lhs => arg 3; rw [← hc i (List.mem_cons_self ..)]
        exact Function.update_eq_self _ _]
      rw [show update stock (copy i) [] = stock by
        conv_lhs => arg 3; rw [← hp i (List.mem_cons_self ..)]
        exact Function.update_eq_self _ _]
    cases hread : readUnary input with
    | none =>
      rw [hread] at run
      rw [hstart] at run
      exact ⟨_, rfl, run⟩
    | some p =>
      obtain ⟨v, tail⟩ := p
      rw [hread] at run
      rw [hstart] at run
      let word := List.replicate v true
      let stock' := update (update stock (clock i) word) (copy i) word
      have hmid : scopeSlotStacks src (clock i) (copy i) stock tail
          (List.replicate v true) (List.replicate v true) = update stock' src tail := by
        unfold scopeSlotStacks stock' word
        rw [Function.update_comm (hsc i), Function.update_comm (hsp i)]
      dsimp only at run
      rw [hmid] at run
      have hc' : ∀ j ∈ slots, stock' (clock j) = [] := by
        intro j hj
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [stock', Function.update_of_ne (hcp j i), Function.update_of_ne
          (fun h : clock j = clock i => hne (clock.injective h)), hc j (List.mem_cons_of_mem i hj)]
      have hp' : ∀ j ∈ slots, stock' (copy j) = [] := by
        intro j hj
        have hne : j ≠ i := fun h => hi (h ▸ hj)
        simp [stock', Function.update_of_ne (hcp i j).symm, Function.update_of_ne
          (fun h : copy j = copy i => hne (copy.injective h)), hp j (List.mem_cons_of_mem i hj)]
      have hre : readList readUnary slots.length tail = none := by
        cases hr : readList readUnary slots.length tail with
        | none => rfl
        | some p =>
          obtain ⟨xs, rest⟩ := p
          simp [readList, hread, hr] at hf
      obtain ⟨finish, hfin, rest⟩ := ih hn hs tail stock' hc' hp' hre
      refine ⟨finish, hfin, (run.append rest).mono ?_⟩
      have hlen := congrArg List.length (readUnary_exact.mp hread)
      simp [unary] at hlen
      omega

private theorem countValues_length (values : Fin r → Nat) (tail : Word) (i : Fin r) :
    values i ≤ ((List.ofFn values).flatMap unary ++ tail).length := by
  have hmem : values i ∈ List.ofFn values := List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨left, right, h⟩ := List.mem_iff_append.mp hmem
  rw [h]
  simp [unary, Nat.add_assoc]
  omega

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

/-- The fixed-arity suffix parser strips no field beyond its own unary
identifier list. The symbol and arity fields have already been consumed. -/
noncomputable def readOccurrenceBody (symbol r : Nat) (input : Word) : Option (Word × Word) := do
  let (ids, tail) ← readList readUnary r input
  let table ← convertOccurrence B number rel symbols symbol ids
  pure (table, tail)

private theorem occurrenceBodyWords {r : Nat} {input tail : Word} {ids : List Nat}
    (h : readList readUnary r input = some (ids, tail)) :
    ∃ values : Fin r → Nat, List.ofFn values = ids ∧
      input = (List.ofFn values).flatMap unary ++ tail := by
  have hn := readList_length readUnary h
  subst r
  exact ⟨fun i => ids[i.val], List.ofFn_getElem, by
    rw [List.ofFn_getElem]
    exact (readList_exact readUnary_exact ids input tail).mp h⟩

/-- The whole fixed-arity code has a uniform bound on all word inputs,
with the precise success tapes and an explicit rejection label on failure. -/
theorem occurrenceCode_checked (src out : K) (clock copy : Fin r ↪ K)
    (hso : src ≠ out) (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hoc : ∀ i, out ≠ clock i) (hcp : ∀ i j, clock i ≠ copy j) (hop : ∀ i, copy i ≠ out)
    (symbol : Nat) (input : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = []) :
    let code := occurrenceCode src out clock copy (occurrenceRows B number rel symbols symbol)
    let start : TM2.Cfg (fun _ : K => Bool) (OccurrenceLabel r) (CountdownState r) :=
      ⟨some (scopeReadEntry r), emptyCountdown r, update stock src input⟩
    let bound := (3 * r + 1) * (input.length + 1) + 3
    match readOccurrenceBody B number rel symbols symbol r input with
    | none => ∃ finish, finish.l = some .reject ∧ ProgramRuns code start finish bound
    | some (table, tail) => ∃ reg : CountdownState r, ProgramRuns code start
        ⟨some .proceed, reg, update (update stock src tail) out (table.reverse ++ stock out)⟩ bound := by
  classical
  let rows : Comparisons r → Option Word := occurrenceRows B number rel symbols symbol
  let code := occurrenceCode src out clock copy rows
  have schedule : ScopeReadSchedule code src clock copy .read .count .reject (List.finRange r) := by
    simpa [code] using occurrenceReadSchedule src out clock copy rows 0
  dsimp only
  cases h : readList readUnary r input with
  | none =>
    simp only [readOccurrenceBody, h]
    have haf : readList readUnary (List.finRange r).length input = none := by simpa
    obtain ⟨q, hq, run⟩ := scopeReadFails_runs code src clock copy hsc hsp hcp .read .count .reject
      (List.finRange r) (List.nodup_finRange r) schedule input stock (fun i _ => hc i) (fun i _ => hp i) haf
    refine ⟨q, hq, run.mono ?_⟩
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  | some p =>
    obtain ⟨ids, tail⟩ := p
    obtain ⟨values, heq, hinput⟩ := occurrenceBodyWords h
    have hbound (i : Fin r) : values i ≤ input.length := hinput.symm ▸ countValues_length values tail i
    cases ht : convertOccurrence B number rel symbols symbol ids with
    | none =>
      simp only [readOccurrenceBody, h, Bind.bind, Option.bind_some, ht, Option.bind_none]
      let reg : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
      let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
      let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
      have read := readScopeAndCountdown_runs code src clock copy hsc hsp hcp .read .count .emit
        .reject schedule rfl values tail stock hc hp input.length hbound
      have hr : rows (precedes values) = none := by
        have hconvert := convertOccurrence_countdown B number rel symbols symbol values
        dsimp only at hconvert
        rw [heq, ht] at hconvert
        cases he : rows (precedes values) with
        | none => rfl
        | some x => simp [rows, he] at hconvert
      have rejected : ProgramRuns code ⟨some .emit, reg, afterCount⟩ ⟨some .reject, reg, afterCount⟩ 1 := by
        apply ProgramRuns.one
        change some (TM2.stepAux (beginOccurrenceEmission out OccurrenceLabel.ordered OccurrenceLabel.reject rows)
          reg afterCount) = _
        simp [beginOccurrenceEmission, emitFinite_steps, reg, hr, Function.update_eq_self]
      have run := read.append rejected
      rw [← hinput] at run
      refine ⟨_, rfl, run.mono ?_⟩
      have hs : (List.ofFn fun i => values i + 1).sum ≤ r * (input.length + 1) := by
        simpa only [List.ofFn_eq_map, List.length_finRange] using
          mapSum_le (List.finRange r) (fun i => values i + 1) (input.length + 1)
            (fun i _ => Nat.add_le_add_right (hbound i) 1)
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    | some table =>
      simp only [readOccurrenceBody, h, Bind.bind, Option.bind_some, ht, Pure.pure]
      rw [← heq] at ht
      have run := occurrenceCode_time B number rel symbols src out clock copy hso hsc hsp hoc hcp hop
        symbol values tail stock hc hp input.length hbound table ht
      rw [← hinput] at run
      exact ⟨_, run⟩

end ExternalStreamCompilation

end OccurrenceFailureCases


section ExternalStreamLoop

namespace ExternalStreamCompilation

open TimeModelSpec (Word polyTime SymbolEnumeration maxArity separatePair optionalPair)
open FrameLocalTablesSpec (externalReply patternBound)
open Polynomial (C X)
open ExplicitCSPTablesSpec (RelationData)
open private readUnary_exact readList_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

private theorem occurrence_size :
    ∃ c, ∀ input table rest,
      readOccurrence B number rel symbols input = some (table, rest) →
      rest.length ≤ input.length ∧ table.length ≤ c * (input.length + 1) := by
  let bound := patternBound (Fintype.card L.Symbol) (maxArity L)
  letI : Finite (ShortWord bound) := shortWord_finite bound
  letI : Fintype (ShortWord bound) := Fintype.ofFinite _
  let localReply := externalReply B rel number symbols (maxArity L)
  let rowBudget := Finset.univ.sup (fun p : ShortWord bound => (localReply p.val).length)
  refine ⟨2 * maxArity L + rowBudget + 1, ?_⟩
  intro input table rest hsuccess
  unfold readOccurrence at hsuccess
  rcases Option.bind_eq_some_iff.mp hsuccess with ⟨⟨symbol, afterSymbol⟩, hsymbol, hsuccess⟩
  rcases Option.bind_eq_some_iff.mp hsuccess with ⟨⟨r, afterArity⟩, harity, hsuccess⟩
  dsimp only at hsuccess
  split at hsuccess
  next hbound =>
    rcases Option.bind_eq_some_iff.mp hsuccess with ⟨⟨occ, tail⟩, hocc, hsuccess⟩
    rcases Option.bind_eq_some_iff.mp hsuccess with ⟨out, hout, hsuccess⟩
    change some (out, tail) = some (table, rest) at hsuccess
    obtain ⟨ht, hr⟩ := Prod.mk.inj (Option.some.inj hsuccess)
    subst table
    subst tail
    have hlen : occ.length = r := readList_length readUnary hocc
    have hword : afterArity = occ.flatMap unary ++ rest :=
      (readList_exact readUnary_exact occ afterArity rest).mp (by simpa [hlen] using hocc)
    have hl : rest.length ≤ input.length := by
      rw [readUnary_exact.mp hsymbol, readUnary_exact.mp harity, hword]
      simp only [List.length_append, List.length_replicate]
      omega
    refine ⟨hl, ?_⟩
    let scope := occ.toFinset.sort (· ≤ ·)
    let pattern := unary scope.length ++ unary symbol ++ writeList unary (occ.map scope.idxOf)
    have hscope : scope.length ≤ maxArity L := by
      apply le_trans _ hbound
      rw [← hlen, Finset.length_sort]
      exact List.toFinset_card_le occ
    have htoken : ∀ i ∈ scope, (unary i).length ≤ input.length := by
      intro i hi
      have hoc : i ∈ occ := by simpa [scope] using hi
      have hsub : ∀ (xs : List Nat), i ∈ xs → (unary i).length ≤ (xs.flatMap unary).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons j xs ih =>
          simp only [List.mem_cons, List.flatMap_cons, List.length_append]
          rintro (rfl | hm)
          · omega
          · have := ih hm
            omega
      have hsmall := hsub occ hoc
      rw [readUnary_exact.mp hsymbol, readUnary_exact.mp harity, hword]
      simp only [List.length_append]
      omega
    have hslen : (scope.flatMap unary).length ≤ maxArity L * input.length := by
      apply le_trans _ (Nat.mul_le_mul_right _ hscope)
      have go : ∀ (xs : List Nat), (∀ i ∈ xs, (unary i).length ≤ input.length) →
          (xs.flatMap unary).length ≤ xs.length * input.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons j xs ih =>
          intro h
          have hj := h j (by simp)
          have ht := ih fun i hi => h i (by simp [hi])
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          omega
      exact go scope htoken
    change (match localReply pattern with
      | true :: rows => some (writeList unary scope ++ rows)
      | _ => none) = some out at hout
    cases hr : localReply pattern with
    | nil => simp [hr] at hout
    | cons bit rows =>
      cases bit
      · simp [hr] at hout
      simp only [hr, Option.some.injEq] at hout
      subst out
      have hnot : (localReply pattern).isEmpty = false := by simp [hr]
      obtain ⟨j, p, hj, hp, he⟩ :=
        (FrameLocalTables.externalCorrect B rel number symbols (maxArity L)).2 pattern |>.mp hnot
      have hpat : pattern.length ≤ bound := he ▸ FrameLocalTables.patternBounds
        symbols (maxArity L) j p hj hp
      have hrows : rows.length ≤ rowBudget := by
        have hh := Finset.le_sup (f := fun p : ShortWord bound => (localReply p.val).length)
          (Finset.mem_univ ⟨pattern, hpat⟩)
        change (localReply pattern).length ≤ rowBudget at hh
        rw [hr, List.length_cons] at hh
        omega
      simp only [List.length_append, writeList, TimeModelSpec.unary, List.length_replicate,
        List.length_singleton]
      rw [Nat.mul_add, Nat.mul_one]
      have hmul := Nat.mul_le_mul_right input.length
        (show maxArity L ≤ 2 * maxArity L + rowBudget + 1 by omega)
      omega
  next => contradiction

/-- One stream-loop iteration consumes one occurrence on success.
A rejected state stays rejected. -/
noncomputable def streamStep (input : Word) : Word :=
  optionalPair <| do
    let true :: input := input | none
    let (written, unread) ← FrameWordScansSpec.readSeparatePair input
    let (table, rest) ← readOccurrence B number rel symbols unread
    pure (written ++ table, rest)

@[simp] theorem streamStep_empty : streamStep B number rel symbols [] = [] := rfl

theorem streamStep_pair (written unread : Word) :
    streamStep B number rel symbols (optionalPair (some (written, unread))) =
      optionalPair ((readOccurrence B number rel symbols unread).map fun (table, rest) =>
        (written ++ table, rest)) := by
  have h : FrameWordScansSpec.readSeparatePair (separatePair (written, unread)) =
      some (written, unread) := (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  unfold streamStep
  cases hm : readOccurrence B number rel symbols unread <;>
    simp [TimeModelSpec.optionalPair, h, hm, Bind.bind]

theorem streamStep_iterate (n : Nat) (written unread : Word) :
    (streamStep B number rel symbols)^[n] (optionalPair (some (written, unread))) =
      optionalPair ((readList (readOccurrence B number rel symbols) n unread).map
        fun (tables, rest) => (written ++ tables.flatten, rest)) := by
  induction n generalizing written unread with
  | zero => simp [readList]
  | succ n ih =>
    rw [Function.iterate_succ_apply, streamStep_pair]
    cases hr : readOccurrence B number rel symbols unread with
    | none =>
      have he : (streamStep B number rel symbols)^[n] [] = [] :=
        Function.iterate_fixed (streamStep_empty B number rel symbols) n
      simpa [readList, hr, TimeModelSpec.optionalPair, Bind.bind] using he
    | some result =>
      obtain ⟨table, rest⟩ := result
      simp only [Option.map_some, ih, readList, hr, Option.bind_some]
      cases hs : readList (readOccurrence B number rel symbols) n rest with
      | none => simp [hs]
      | some p =>
        obtain ⟨tables, tail⟩ := p
        simp [hs, List.append_assoc, Bind.bind]

private theorem streamState_size :
    ∃ size : Polynomial Nat, ∀ (n : Nat) (input : Word) (i : Nat), i ≤ n →
      ((streamStep B number rel symbols)^[i] input).length ≤
        size.eval (CountedWordLoop.encode (n, input)).length := by
  obtain ⟨c, hsize⟩ := occurrence_size B number rel symbols
  have loop (n : Nat) (written unread : Word) :
      ((streamStep B number rel symbols)^[n]
        (optionalPair (some (written, unread)))).length ≤
        2 * (written.length + n * (c * (unread.length + 1))) + unread.length + 2 := by
    induction n generalizing written unread with
    | zero =>
      simp [TimeModelSpec.optionalPair, TopicsUA.CSP.separatePair_length]
      omega
    | succ n ih =>
      rw [Function.iterate_succ_apply, streamStep_pair]
      cases h : readOccurrence B number rel symbols unread with
      | none =>
        have hzero := Function.iterate_fixed (streamStep_empty B number rel symbols) n
        simpa [h, TimeModelSpec.optionalPair, hzero] using
          (Nat.zero_le (2 * (written.length + (n + 1) * (c * (unread.length + 1))) + unread.length + 2))
      | some p =>
        obtain ⟨table, rest⟩ := p
        simp only [h, Option.map_some]
        obtain ⟨hrest, htable⟩ := hsize unread table rest h
        have h₁ := ih (written ++ table) rest
        have h₂ := Nat.mul_le_mul_left c (Nat.succ_le_succ hrest)
        have h₃ := Nat.mul_le_mul_left n h₂
        simp only [Nat.succ_eq_add_one] at h₃
        rw [Nat.succ_mul n (c * (unread.length + 1))]
        simp only [List.length_append] at h₁
        omega
  let size : Polynomial Nat := C (2 * c) * X * (X + 1) + C 3 * X + C 2
  refine ⟨size, ?_⟩
  intro n input i hi
  let len := (CountedWordLoop.encode (n, input)).length
  have hlen : len = n + 1 + input.length := by
    simp [len, CountedWordLoop.encode, CountedWordLoop.encodeWith, TimeModelSpec.unary, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm]
  change ((streamStep B number rel symbols)^[i] input).length ≤ size.eval len
  have hin : input.length ≤ len := by omega
  have hn : n ≤ len := by omega
  have base : ∀ j written unread, j ≤ len → written.length ≤ len → unread.length ≤ len →
      ((streamStep B number rel symbols)^[j] (optionalPair (some (written, unread)))).length ≤
        size.eval len := by
    intro j written unread hj hw hu
    have hloop := loop j written unread
    have hc := Nat.mul_le_mul (show j ≤ len from hj)
      (Nat.mul_le_mul_left c (Nat.succ_le_succ hu))
    simp only [Nat.succ_eq_add_one] at hc
    have hc2 := Nat.mul_le_mul_left 2 hc
    simp only [size, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have heq : 2 * (len * (c * (len + 1))) = (2 * c) * len * (len + 1) := by ring
    rw [heq] at hc2
    omega
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, size, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    omega
  | succ i =>
    cases input with
    | nil => simp [Function.iterate_fixed (streamStep_empty B number rel symbols)]
    | cons bit input =>
      cases bit with
      | false =>
        have h : streamStep B number rel symbols (false :: input) = [] := rfl
        rw [Function.iterate_succ_apply, h, Function.iterate_fixed (streamStep_empty B number rel symbols)]
        exact Nat.zero_le _
      | true =>
        cases hp : FrameWordScansSpec.readSeparatePair input with
        | none =>
          have h : streamStep B number rel symbols (true :: input) = [] := by
            unfold streamStep
            simp [hp, TimeModelSpec.optionalPair, Bind.bind]
          rw [Function.iterate_succ_apply, h, Function.iterate_fixed (streamStep_empty B number rel symbols)]
          exact Nat.zero_le _
        | some p =>
          obtain ⟨written, unread⟩ := p
          have he : separatePair (written, unread) = input :=
            ((FrameWordScans.separatePairCodec _ _ _).mp hp).symm
          have hws : 2 * written.length + 1 + unread.length = input.length := by
            rw [← TopicsUA.CSP.separatePair_length, he]
          have hbits : true :: input = optionalPair (some (written, unread)) := by rw [← he]; rfl
          have hj : i + 1 ≤ len := hi.trans hn
          have hw : written.length ≤ len := by simp only [List.length_cons] at hin; omega
          have hu : unread.length ≤ len := by simp only [List.length_cons] at hin; omega
          rw [hbits]
          exact base (i + 1) written unread hj hw hu

/-- A unary table count bounds the number of occurrence conversions.
Both the remaining input and the accumulated table words fit within
a polynomial in the original loop input size. -/
theorem streamLoopTime (h : polyTime id id (streamStep B number rel symbols)) :
    polyTime CountedWordLoop.encode id
      (fun p => (streamStep B number rel symbols)^[p.1] p.2) := by
  obtain ⟨size, hsize⟩ := streamState_size B number rel symbols
  exact CountedWordLoop.iterateTime h size hsize

end ExternalStreamCompilation
end ExternalStreamLoop


section ExternalStreamHeader

namespace ExternalStreamCompilation

open TimeModelSpec (Word polyTime optionalPair separatePair)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile machine clearEntry clears
  clear_runs unaryNext transfer_runs discard_runs tagTransfer_runs)
open Polynomial (C X)
open Function (update)
open Turing

set_option backward.isDefEq.respectTransparency false

open private scanMarkedUnary from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Translate the two external counts to a unary iteration budget and a
success-tagged state containing the original header and the unread tables. -/
def prepareStream (input : Word) : Nat × Word :=
  let result : Option (Nat × Word) := do
    let true :: tail := input | none
    let (n, tail) ← readUnary tail
    let (t, rest) ← readUnary tail
    pure (t, optionalPair (some (true :: (unary n ++ unary t), rest)))
  result.getD (0, [])

private inductive HeaderPort
  | input | vars | tables | reversed | buffer | output
  deriving DecidableEq, Fintype

private inductive HeaderLabel
  | start | initialize
  | read (tables : Bool) | grow (tables : Bool)
  | saveTrue (tables : Bool) | saveFalse (tables : Bool)
  | moveTail | reverseTail | delimiter | tag | success | countEnd | countOut | clearVariables
  | reject (port : HeaderPort) | rejectCount | halt
  deriving DecidableEq, Fintype

private def counterPort : Bool → HeaderPort
  | false => .vars
  | true => .tables

private def cleanupHeader : List (HeaderLabel × HeaderPort) :=
  [(.reject .input, .input), (.reject .vars, .vars),
    (.reject .tables, .tables), (.reject .reversed, .reversed)]

private def nextReject : HeaderPort → HeaderLabel
  | .input => .reject .vars
  | .vars => .reject .tables
  | .tables => .reject .reversed
  | _ => .rejectCount

private def headerCode : HeaderLabel → Instruction HeaderPort HeaderLabel
  | .start => .pop .input (fun b => if b = some true then .initialize else .reject .input)
  | .initialize => .push .reversed true (.read false)
  | .read field => .pop .input (unaryNext (.grow field) (.saveFalse field) (.reject .input))
  | .grow field => .push (counterPort field) true (.saveTrue field)
  | .saveTrue field => .push .reversed true (.read field)
  | .saveFalse field => .push .reversed false (if field then .moveTail else .read true)
  | .moveTail => .transfer .input .buffer (by decide) .reverseTail
  | .reverseTail => .transfer .buffer .output (by decide) .delimiter
  | .delimiter => .push .output false .tag
  | .tag => .tagTransfer .reversed .output (by decide) .success
  | .success => .push .output true .countEnd
  | .countEnd => .push .output false .countOut
  | .countOut => .transfer .tables .output (by decide) .clearVariables
  | .clearVariables => .discard .vars .halt
  | .reject port => .discard port (nextReject port)
  | .rejectCount => .push .output false .halt
  | .halt => .stop

private def headerStock (input vars tables reversed buffer output : Word) :
    HeaderPort → Word
  | .input => input
  | .vars => vars
  | .tables => tables
  | .reversed => reversed
  | .buffer => buffer
  | .output => output

@[simp] private theorem headerStock_update (p : HeaderPort) (i n t r b o x : Word) :
    update (headerStock i n t r b o) p x =
      match p with
      | .input => headerStock x n t r b o
      | .vars => headerStock i x t r b o
      | .tables => headerStock i n x r b o
      | .reversed => headerStock i n t x b o
      | .buffer => headerStock i n t r x o
      | .output => headerStock i n t r b x := by
  funext q
  cases p <;> cases q <;> rfl

private theorem scanHeaderField (field : Bool) (input vars tables reversed : Word)
    (reg : Option Bool) :
    match readUnary input with
    | none => ∃ out : Config HeaderPort HeaderLabel, out.l = some (.reject .input) ∧
        out.stk .buffer = [] ∧ out.stk .output = [] ∧ Runs headerCode
          ⟨some (.read field), reg, headerStock input vars tables reversed [] []⟩
          out (3 * input.length + 2)
    | some (n, rest) =>
      let count := List.replicate n true
      Runs headerCode ⟨some (.read field), reg, headerStock input vars tables reversed [] []⟩
        ⟨some (if field then .moveTail else .read true), some false,
          headerStock rest (if field then vars else count ++ vars)
            (if field then count ++ tables else tables) ((unary n).reverse ++ reversed) [] []⟩
        (3 * n + 2) := by
  have hsource (f : Bool) : HeaderPort.input ≠ counterPort f := by cases f <;> decide
  have hdest (f : Bool) : counterPort f ≠ HeaderPort.reversed := by cases f <;> decide
  have hbuf (f : Bool) : HeaderPort.buffer ≠ counterPort f := by cases f <;> decide
  have hout (f : Bool) : HeaderPort.output ≠ counterPort f := by cases f <;> decide
  have h := scanMarkedUnary headerCode HeaderPort.input (counterPort field) HeaderPort.reversed
    (hsource field) (by decide) (hdest field) (.read field) (.grow field) (.saveTrue field)
    (.saveFalse field) (if field then .moveTail else .read true) (.reject .input) rfl rfl rfl rfl
    (headerStock [] vars tables reversed [] []) reg input
  cases hr : readUnary input with
  | none =>
    rw [hr] at h
    obtain ⟨out, hl, hp, h⟩ := h
    exact ⟨out, hl, hp _ (by decide) (hbuf field) (by decide),
      hp _ (by decide) (hout field) (by decide), by simpa using h⟩
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [hr] at h
    cases field <;> simpa [counterPort, headerStock] using h

private theorem headerFinished (n t : Nat) (rest : Word) :
    Runs headerCode
      ⟨some .moveTail, some false, headerStock rest (List.replicate n true)
        (List.replicate t true) ((true :: (unary n ++ unary t)).reverse) [] []⟩
      ⟨none, none, headerStock [] [] [] [] []
        (CountedWordLoop.encode (t, optionalPair (some (true :: (unary n ++ unary t), rest))))⟩
      (2 * rest.length + (true :: (unary n ++ unary t)).length + t + n + 10) := by
  let ver := List.replicate n true
  let ctr := List.replicate t true
  let written := true :: (unary n ++ unary t)
  let rev := written.reverse
  let packed := separatePair (written, rest)
  have moved : ExactRuns headerCode ⟨some .moveTail, some false, headerStock rest ver ctr rev [] []⟩
      ⟨some .reverseTail, none, headerStock [] ver ctr rev rest.reverse []⟩ (rest.length + 1) := by
    simpa [headerStock] using transfer_runs headerCode HeaderLabel.moveTail HeaderLabel.reverseTail
      HeaderPort.input HeaderPort.buffer (by decide) rfl (headerStock rest ver ctr rev [] []) (some false)
  have reversed : ExactRuns headerCode
      ⟨some .reverseTail, none, headerStock [] ver ctr rev rest.reverse []⟩
      ⟨some .delimiter, none, headerStock [] ver ctr rev [] rest⟩ (rest.length + 1) := by
    simpa [headerStock] using transfer_runs headerCode HeaderLabel.reverseTail HeaderLabel.delimiter
      HeaderPort.buffer HeaderPort.output (by decide) rfl (headerStock [] ver ctr rev rest.reverse []) none
  have delimited : Runs headerCode ⟨some .delimiter, none, headerStock [] ver ctr rev [] rest⟩
      ⟨some .tag, none, headerStock [] ver ctr rev [] (false :: rest)⟩ 1 :=
    Runs.one (by simp [compile, headerCode, headerStock])
  have tagged : ExactRuns headerCode ⟨some .tag, none, headerStock [] ver ctr rev [] (false :: rest)⟩
      ⟨some .success, none, headerStock [] ver ctr [] [] packed⟩ (written.length + 1) := by
    simpa [rev, packed, headerStock, TimeModelSpec.separatePair] using
      tagTransfer_runs headerCode HeaderLabel.tag HeaderLabel.success HeaderPort.reversed
        HeaderPort.output (by decide) rfl (headerStock [] ver ctr rev [] (false :: rest)) none
  have flag : Runs headerCode ⟨some .success, none, headerStock [] ver ctr [] [] packed⟩
      ⟨some .countEnd, none, headerStock [] ver ctr [] [] (true :: packed)⟩ 1 :=
    Runs.one (by simp [compile, headerCode, headerStock])
  have delim : Runs headerCode ⟨some .countEnd, none, headerStock [] ver ctr [] [] (true :: packed)⟩
      ⟨some .countOut, none, headerStock [] ver ctr [] [] (false :: true :: packed)⟩ 1 :=
    Runs.one (by simp [compile, headerCode, headerStock])
  let output := CountedWordLoop.encode
    (t, optionalPair (some (true :: (unary n ++ unary t), rest)))
  have emit : ExactRuns headerCode
      ⟨some .countOut, none, headerStock [] ver ctr [] [] (false :: true :: packed)⟩
      ⟨some .clearVariables, none, headerStock [] ver [] [] [] output⟩ (t + 1) := by
    simpa [ctr, output, CountedWordLoop.encode, CountedWordLoop.encodeWith, TimeModelSpec.optionalPair, packed, written,
      headerStock, TimeModelSpec.unary, List.append_assoc] using
      transfer_runs headerCode HeaderLabel.countOut HeaderLabel.clearVariables HeaderPort.tables
        HeaderPort.output (by decide) rfl (headerStock [] ver ctr [] [] (false :: true :: packed)) none
  have clear : ExactRuns headerCode ⟨some .clearVariables, none, headerStock [] ver [] [] [] output⟩
      ⟨some .halt, none, headerStock [] [] [] [] [] output⟩ (n + 1) := by
    simpa [ver, headerStock] using discard_runs headerCode HeaderLabel.clearVariables
      HeaderLabel.halt HeaderPort.vars rfl (headerStock [] ver [] [] [] output) none
  have halt : Runs headerCode ⟨some .halt, none, headerStock [] [] [] [] [] output⟩
      ⟨none, none, headerStock [] [] [] [] [] output⟩ 1 := Runs.one rfl
  have h := (((((((moved.bounded le_rfl).append (reversed.bounded le_rfl)).append delimited).append
    (tagged.bounded le_rfl)).append flag).append delim).append (emit.bounded le_rfl)).append
      (clear.bounded le_rfl)
  exact (h.append halt).mono (by dsimp only [written]; omega)

private theorem rejectHeader (out : Config HeaderPort HeaderLabel) (hlabel : out.l = some (.reject .input))
    (hbuf : out.stk .buffer = []) (hout : out.stk .output = [])
    (bound : Nat) (hsize : ∀ p, (out.stk p).length ≤ bound) :
    Runs headerCode out ⟨none, none, headerStock [] [] [] [] [] [false]⟩ (4 * (bound + 1) + 2) := by
  have hc : clears headerCode .rejectCount cleanupHeader := by
    simp [clears, clearEntry, cleanupHeader, headerCode, nextReject]
  obtain ⟨reg, hclear⟩ := clear_runs headerCode HeaderLabel.rejectCount cleanupHeader hc
    out.stk out.var bound hsize
  have hm : (fun p => if p ∈ cleanupHeader.map Prod.snd then [] else out.stk p) =
      headerStock [] [] [] [] [] [] := by
    funext p
    cases p <;> simp [cleanupHeader, headerStock, hbuf, hout]
  have he : out = ⟨some (.reject .input), out.var, out.stk⟩ := by cases out; simp_all
  have hrun : Runs headerCode out
      ⟨some .rejectCount, reg, headerStock [] [] [] [] [] []⟩ (4 * (bound + 1)) := by
    rw [he]
    rw [hm] at hclear
    simpa [clearEntry, cleanupHeader] using hclear
  have hbit : Runs headerCode ⟨some .rejectCount, reg, headerStock [] [] [] [] [] []⟩
      ⟨some .halt, reg, headerStock [] [] [] [] [] [false]⟩ 1 :=
    Runs.one (by simp [compile, headerCode, headerStock])
  have hhalt : Runs headerCode ⟨some .halt, reg, headerStock [] [] [] [] [] [false]⟩
      ⟨none, none, headerStock [] [] [] [] [] [false]⟩ 1 := Runs.one rfl
  exact ((hrun.append hbit).append hhalt).mono (by omega)

private theorem headerRuns (input : Word) :
    Runs headerCode ⟨some .start, none, headerStock input [] [] [] [] []⟩
      ⟨none, none, headerStock [] [] [] [] [] (CountedWordLoop.encode (prepareStream input))⟩
      (45 * (input.length + 1)) := by
  have fail (out : Config HeaderPort HeaderLabel)
      (hl : out.l = some (.reject .input)) (hb : out.stk .buffer = []) (ho : out.stk .output = [])
      (hprep : prepareStream input = (0, []))
      (h : Runs headerCode ⟨some .start, none, headerStock input [] [] [] [] []⟩ out
        (3 * input.length + 4)) :
      Runs headerCode ⟨some .start, none, headerStock input [] [] [] [] []⟩
        ⟨none, none, headerStock [] [] [] [] [] (CountedWordLoop.encode (prepareStream input))⟩
        (45 * (input.length + 1)) := by
    have hbnd (p : HeaderPort) : (out.stk p).length ≤ 7 * input.length + 8 := by
      have hlen := h.stackLength_le p
      have hp : (headerStock input [] [] [] [] [] p).length ≤ input.length := by
        cases p <;> simp [headerStock]
      change (out.stk p).length ≤ (headerStock input [] [] [] [] [] p).length +
        2 * (3 * input.length + 4) at hlen
      omega
    rw [hprep]
    have hp := h.append (rejectHeader out hl hb ho _ hbnd)
    exact hp.mono (by omega)
  cases input with
  | nil =>
    have h : Runs headerCode ⟨some .start, none, headerStock [] [] [] [] [] []⟩
        ⟨some (.reject .input), none, headerStock [] [] [] [] [] []⟩ 1 :=
      Runs.one (by simp [compile, headerCode, headerStock])
    exact fail _ rfl rfl rfl rfl (h.mono (by decide))
  | cons bit tail =>
    cases bit with
    | false =>
      have h : Runs headerCode ⟨some .start, none, headerStock (false :: tail) [] [] [] [] []⟩
          ⟨some (.reject .input), some false, headerStock tail [] [] [] [] []⟩ 1 :=
        Runs.one (by simp [compile, headerCode, headerStock])
      exact fail _ rfl rfl rfl rfl (h.mono (by simp))
    | true =>
      have hstart : Runs headerCode ⟨some .start, none, headerStock (true :: tail) [] [] [] [] []⟩
          ⟨some (.read false), some true, headerStock tail [] [] [true] [] []⟩ 2 := by
        have h₁ : Runs headerCode ⟨some .start, none, headerStock (true :: tail) [] [] [] [] []⟩
            ⟨some .initialize, some true, headerStock tail [] [] [] [] []⟩ 1 :=
          Runs.one (by simp [compile, headerCode, headerStock])
        have h₂ : Runs headerCode ⟨some .initialize, some true, headerStock tail [] [] [] [] []⟩
            ⟨some (.read false), some true, headerStock tail [] [] [true] [] []⟩ 1 :=
          Runs.one (by simp [compile, headerCode, headerStock])
        exact h₁.append h₂
      have hfirst := scanHeaderField false tail [] [] [true] (some true)
      cases hn : readUnary tail with
      | none =>
        rw [hn] at hfirst
        obtain ⟨out, hl, hb, ho, hr⟩ := hfirst
        exact fail out hl hb ho (by simp [prepareStream, hn]) ((hstart.append hr).mono (by simp; omega))
      | some p =>
        obtain ⟨n, rest⟩ := p
        rw [hn] at hfirst
        simp only [Bool.false_eq_true, ite_false, List.append_nil] at hfirst
        have hnext := scanHeaderField true rest (List.replicate n true) []
          ((unary n).reverse ++ [true]) (some false)
        have hlen : tail.length = n + 1 + rest.length := by
          rw [readUnary_exact.mp hn]
          simp [TimeModelSpec.unary, Nat.add_left_comm, Nat.add_comm]
        cases ht : readUnary rest with
        | none =>
          rw [ht] at hnext
          obtain ⟨out, hl, hb, ho, hr⟩ := hnext
          exact fail out hl hb ho (by simp [prepareStream, hn, ht])
            (((hstart.append hfirst).append hr).mono (by simp; omega))
        | some p =>
          obtain ⟨t, rest'⟩ := p
          rw [ht] at hnext
          simp only [Bool.true_eq, ite_true, List.append_nil] at hnext
          have hlen' : rest.length = t + 1 + rest'.length := by
            rw [readUnary_exact.mp ht]
            simp [TimeModelSpec.unary, Nat.add_left_comm, Nat.add_comm]
          have hrev : (unary t).reverse ++ ((unary n).reverse ++ [true]) =
              (true :: (unary n ++ unary t)).reverse := by
            simp [List.reverse_append, List.append_assoc]
          rw [hrev] at hnext
          have hfull := ((hstart.append hfirst).append hnext).append (headerFinished n t rest')
          have hprep : prepareStream (true :: tail) =
              (t, optionalPair (some (true :: (unary n ++ unary t), rest'))) := by
            simp [prepareStream, hn, ht]
          rw [hprep]
          refine hfull.mono ?_
          simp only [List.length_cons, List.length_append]
          simp only [TimeModelSpec.unary, List.length_append, List.length_replicate,
            List.length_singleton]
          omega

theorem prepareStreamTime : polyTime id CountedWordLoop.encode prepareStream := by
  let tm := machine headerCode .input .output .start
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 45 * (X + 1))
  intro w
  change Runs headerCode (initList tm (w.map id))
    (haltList tm ((CountedWordLoop.encode (prepareStream w)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
  have hi : initList tm w =
      (⟨some .start, none, headerStock w [] [] [] [] []⟩ : Config HeaderPort HeaderLabel) := by
    unfold initList
    congr 1
    funext p
    change HeaderPort at p
    cases p <;> rfl
  have ho : haltList tm (CountedWordLoop.encode (prepareStream w)) =
      (⟨none, none, headerStock [] [] [] [] [] (CountedWordLoop.encode (prepareStream w))⟩ :
        Config HeaderPort HeaderLabel) := by
    unfold haltList
    congr 1
    funext p
    change HeaderPort at p
    cases p <;> rfl
  rw [hi, ho]
  exact headerRuns w

end ExternalStreamCompilation

end ExternalStreamHeader


section ExternalStreamConversion

namespace ExternalStreamCompilation

open TimeModelSpec (Word polyTime SymbolEnumeration optionalPair separatePair)
open ExplicitCSPTablesSpec (RelationData)

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

private abbrev StreamState := Option (Word × Word)

private noncomputable def advanceStream (state : StreamState) : StreamState :=
  state.bind fun (written, unread) => (readOccurrence B number rel symbols unread).map
    fun (table, tail) => (written ++ table, tail)

private theorem advanceStream_time
    (h : polyTime id optionalPair (readOccurrence B number rel symbols)) :
    polyTime optionalPair optionalPair (advanceStream B number rel symbols) := by
  have hkeep := RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) h
  have hpair : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, readOccurrence B number rel symbols p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) hkeep
  have hstep := RetainedPair.runOptional (FrameWordScans.polyTime_comp hpair RetainedPair.spliceTime)
  apply RetainedPair.reencode (id : StreamState → StreamState)
    (fun p => by cases p <;> rfl) ?_ hstep
  intro p
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨written, unread⟩
    cases readOccurrence B number rel symbols unread <;> rfl

private theorem advanceStream_encode (state : StreamState) :
    optionalPair (advanceStream B number rel symbols state) =
      streamStep B number rel symbols (optionalPair state) := by
  cases state with
  | none => rfl
  | some p =>
    rcases p with ⟨written, unread⟩
    rw [streamStep_pair]
    rfl

private theorem advanceStream_iterate_encode (i : Nat) (state : StreamState) :
    optionalPair ((advanceStream B number rel symbols)^[i] state) =
      (streamStep B number rel symbols)^[i] (optionalPair state) := by
  induction i generalizing state with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, advanceStream_encode]

private def prepareState (input : Word) : Nat × StreamState :=
  let result : Option (Nat × StreamState) := do
    let true :: tail := input | none
    let (n, tail) ← readUnary tail
    let (t, rest) ← readUnary tail
    pure (t, some (true :: (unary n ++ unary t), rest))
  result.getD (0, none)

private theorem prepareState_encode (input : Word) :
    CountedWordLoop.encodeWith optionalPair (prepareState input) =
      CountedWordLoop.encode (prepareStream input) := by
  unfold prepareState prepareStream
  cases input with
  | nil => rfl
  | cons bit tail =>
    cases bit with
    | false => rfl
    | true =>
      cases h₁ : readUnary tail with
      | none => simp [h₁, CountedWordLoop.encode, CountedWordLoop.encodeWith, TimeModelSpec.optionalPair]
      | some p =>
        rcases p with ⟨n, rest⟩
        cases h₂ : readUnary rest <;>
          simp [h₁, h₂, CountedWordLoop.encode, CountedWordLoop.encodeWith, TimeModelSpec.optionalPair]

private theorem prepareState_time :
    polyTime id (CountedWordLoop.encodeWith optionalPair) prepareState :=
  RetainedPair.reencode (id : Word → Word) (fun _ => rfl) prepareState_encode prepareStreamTime

private def finishState (state : StreamState) : Word :=
  match state with
  | some (written, []) => written
  | _ => []

private theorem finishState_time : polyTime optionalPair id finishState := by
  let atEnd (w : Word) := if w.isEmpty then [true] else []
  have hend : polyTime id id atEnd := by
    have h : FrameLocalTablesSpec.RetainingTime atEnd :=
      FrameLocalTables.finiteLookupTime 0 _ (fun w hw => by
        cases w with
        | nil => simp at hw
        | cons _ _ => rfl)
    exact FrameWordScans.polyTime_comp h RetainedPair.secondTime
  have hpair : polyTime separatePair id (fun p : Word × Word =>
      if p.2.isEmpty then p.1 else []) := by
    have h := FrameWordScans.polyTime_comp (RetainedPair.mapRight false hend)
      RetainedPair.selectPayloadTime
    apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
    rintro ⟨written, tail⟩
    cases tail <;> rfl
  apply RetainedPair.reencode (id : StreamState → StreamState)
    (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hpair)
  intro p
  cases p with
  | none => rfl
  | some p =>
    rcases p with ⟨w, tail⟩
    cases tail <;> rfl

private theorem advanceStream_iterate (n : Nat) (written unread : Word) :
    (advanceStream B number rel symbols)^[n] (some (written, unread)) =
      (readList (readOccurrence B number rel symbols) n unread).map
        (fun (tables, rest) => (written ++ tables.flatten, rest)) := by
  apply TopicsUA.CSP.optionalPair_injective
  rw [advanceStream_iterate_encode, streamStep_iterate]

private theorem prepare_agrees (input : Word) :
    finishState ((advanceStream B number rel symbols)^[(prepareState input).1]
      (prepareState input).2) = convertStreamTables B number rel symbols input := by
  unfold prepareState convertStreamTables
  cases input with
  | nil => rfl
  | cons bit tail =>
    cases bit with
    | false => rfl
    | true =>
      cases h₁ : readUnary tail with
      | none => simp [h₁, finishState, frameReply, Bind.bind]
      | some p =>
        rcases p with ⟨n, rest⟩
        cases h₂ : readUnary rest with
        | none => simp [h₁, h₂, finishState, frameReply, Bind.bind]
        | some p =>
          rcases p with ⟨t, unread⟩
          simp only [h₁, h₂, Bind.bind, Option.bind_some, pure, Option.getD_some]
          rw [advanceStream_iterate]
          cases h : readList (readOccurrence B number rel symbols) t unread with
          | none => rfl
          | some p =>
            rcases p with ⟨tables, rest⟩
            cases rest <;> simp [finishState, frameReply, Bind.bind, List.append_assoc]

/-- A checked occurrence reader suffices for the complete external stream
conversion. The iteration budget is the table count from the input. -/
theorem convertStreamTablesTime
    (h : polyTime id optionalPair (readOccurrence B number rel symbols)) :
    polyTime id id (convertStreamTables B number rel symbols) := by
  obtain ⟨size, hsize⟩ := streamState_size B number rel symbols
  have hsize' (n : Nat) (state : StreamState) (i : Nat) (hi : i ≤ n) :
      (optionalPair ((advanceStream B number rel symbols)^[i] state)).length ≤
        size.eval (CountedWordLoop.encodeWith optionalPair (n, state)).length := by
    rw [advanceStream_iterate_encode]
    exact hsize n (optionalPair state) i hi
  have hrun := CountedWordLoop.iterateEncodedTime (advanceStream_time B number rel symbols h) size hsize'
  have hg := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp prepareState_time hrun)
    finishState_time
  exact RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
    (f := fun input => finishState
      ((advanceStream B number rel symbols)^[(prepareState input).1] (prepareState input).2))
    (fun _ => rfl) (fun input => (prepare_agrees B number rel symbols input).symm) hg

end ExternalStreamCompilation
end ExternalStreamConversion


section OccurrenceOutput

namespace ExternalStreamCompilation

open TimeModelSpec (Word optionalPair separatePair)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile clear_runs clears clearEntry
  transfer_runs tagTransfer_runs)
open Function (update)

set_option backward.isDefEq.respectTransparency false

inductive PostLabel (K : Type)
  | success | moveTail | delimiter | tag | reply | clear (k : K) | done
  deriving Fintype

variable {K : Type} [DecidableEq K]

def rejectEntry (cleanup : List K) : PostLabel K :=
  (cleanup.head?.map PostLabel.clear).getD .done

private def nextClear (k : K) : List K → PostLabel K
  | [] => .done
  | j :: js => if k = j then rejectEntry js else nextClear k js

/-- On success, restore the suffix and prepend the already reversed table.
On a rejecting branch, clear all scratch stacks in the designated order. -/
def postCode (ports : Fin 4 ↪ K) (cleanup : List K) : PostLabel K → Instruction K (PostLabel K)
  | .success => .transfer (ports 0) (ports 2) (ports.injective.ne (by decide)) .moveTail
  | .moveTail => .transfer (ports 2) (ports 3) (ports.injective.ne (by decide)) .delimiter
  | .delimiter => .push (ports 3) false .tag
  | .tag => .tagTransfer (ports 1) (ports 3) (ports.injective.ne (by decide)) .reply
  | .reply => .push (ports 3) true .done
  | .clear k => .discard k (nextClear k cleanup)
  | .done => .stop

/-- The temporary stack between source and output is used twice to retain
the order of the residual input. -/
def postStock (port : Fin 4 ↪ K) (source reversed buffer output : Word) : K → Word :=
  fun k => if k = port 0 then source else if k = port 1 then reversed
    else if k = port 2 then buffer else if k = port 3 then output else []

private theorem post_ne (port : Fin 4 ↪ K) {i j : Fin 4} (h : i ≠ j) :
    port i ≠ port j := port.injective.ne h

@[simp] private theorem post_at0 (p : Fin 4 ↪ K) (s r b o : Word) :
    postStock p s r b o (p 0) = s := by simp [postStock]
@[simp] private theorem post_at1 (p : Fin 4 ↪ K) (s r b o : Word) :
    postStock p s r b o (p 1) = r := by simp [postStock, post_ne p (by decide : (1 : Fin 4) ≠ 0)]
@[simp] private theorem post_at2 (p : Fin 4 ↪ K) (s r b o : Word) :
    postStock p s r b o (p 2) = b := by
  simp [postStock, post_ne p (by decide : (2 : Fin 4) ≠ 0), post_ne p (by decide : (2 : Fin 4) ≠ 1)]
@[simp] private theorem post_at3 (p : Fin 4 ↪ K) (s r b o : Word) :
    postStock p s r b o (p 3) = o := by
  simp [postStock, post_ne p (by decide : (3 : Fin 4) ≠ 0),
    post_ne p (by decide : (3 : Fin 4) ≠ 1), post_ne p (by decide : (3 : Fin 4) ≠ 2)]

@[simp] private theorem post_up0 (p : Fin 4 ↪ K) (s r b o x : Word) :
    update (postStock p s r b o) (p 0) x = postStock p x r b o := by
  funext k
  by_cases h : k = p 0 <;> simp [postStock, h]

@[simp] private theorem post_up1 (p : Fin 4 ↪ K) (s r b o x : Word) :
    update (postStock p s r b o) (p 1) x = postStock p s x b o := by
  funext k
  by_cases h : k = p 1
  · subst k
    simp
  · simp [postStock, Function.update_of_ne h, h]

@[simp] private theorem post_up2 (p : Fin 4 ↪ K) (s r b o x : Word) :
    update (postStock p s r b o) (p 2) x = postStock p s r x o := by
  funext k
  by_cases h : k = p 2
  · subst k
    simp
  · simp [postStock, Function.update_of_ne h, h]

@[simp] private theorem post_up3 (p : Fin 4 ↪ K) (s r b o x : Word) :
    update (postStock p s r b o) (p 3) x = postStock p s r b x := by
  funext k
  by_cases h : k = p 3
  · subst k
    simp
  · simp [postStock, Function.update_of_ne h, h]

theorem postSuccess_runs (port : Fin 4 ↪ K) (cleanup : List K) (table tail : Word) :
    Runs (postCode port cleanup)
      ⟨some .success, none, postStock port tail table.reverse [] []⟩
      ⟨some .done, none, postStock port [] [] [] (optionalPair (some (table, tail)))⟩
      (2 * tail.length + table.length + 5) := by
  let code := postCode port cleanup
  let rev := table.reverse
  have moved : ExactRuns code ⟨some .success, none, postStock port tail rev [] []⟩
      ⟨some .moveTail, none, postStock port [] rev tail.reverse []⟩ (tail.length + 1) := by
    simpa using transfer_runs code PostLabel.success PostLabel.moveTail (port 0) (port 2)
      (port.injective.ne (by decide)) rfl (postStock port tail rev [] []) none
  have restored : ExactRuns code ⟨some .moveTail, none, postStock port [] rev tail.reverse []⟩
      ⟨some .delimiter, none, postStock port [] rev [] tail⟩ (tail.length + 1) := by
    simpa using transfer_runs code PostLabel.moveTail PostLabel.delimiter (port 2) (port 3)
      (port.injective.ne (by decide)) rfl (postStock port [] rev tail.reverse []) none
  have delimited : Runs code ⟨some .delimiter, none, postStock port [] rev [] tail⟩
      ⟨some .tag, none, postStock port [] rev [] (false :: tail)⟩ 1 :=
    Runs.one (by simp [compile, code, postCode])
  have tagged : ExactRuns code ⟨some .tag, none, postStock port [] rev [] (false :: tail)⟩
      ⟨some .reply, none, postStock port [] [] [] (separatePair (table, tail))⟩ (table.length + 1) := by
    simpa [rev, TimeModelSpec.separatePair] using tagTransfer_runs code
      PostLabel.tag PostLabel.reply (port 1) (port 3) (port.injective.ne (by decide)) rfl
      (postStock port [] rev [] (false :: tail)) none
  have replied : Runs code ⟨some .reply, none, postStock port [] [] [] (separatePair (table, tail))⟩
      ⟨some .done, none, postStock port [] [] [] (optionalPair (some (table, tail)))⟩ 1 :=
    Runs.one (by simp [compile, code, postCode, TimeModelSpec.optionalPair])
  exact (((((moved.append restored).bounded le_rfl).append delimited).append
    (tagged.bounded le_rfl)).append replied).mono (by omega)

private def postCleanup (cleanup : List K) : List (PostLabel K × K) :=
  cleanup.map fun k => (.clear k, k)

private theorem rejectEntry_eq (cleanup : List K) :
    clearEntry .done (postCleanup cleanup) = rejectEntry cleanup := by
  cases cleanup <;> rfl

private theorem nextClear_head (before : List K) (k : K) (tail : List K)
    (h : k ∉ before) : nextClear k (before ++ k :: tail) = rejectEntry tail := by
  induction before with
  | nil => simp [nextClear]
  | cons j before ih =>
    have hkj : k ≠ j := fun he => h (by simp [he])
    have hp : k ∉ before := fun hm => h (List.mem_cons_of_mem j hm)
    simpa [nextClear, hkj] using ih hp

private theorem post_cleanup (port : Fin 4 ↪ K) (cleanup : List K) (hn : cleanup.Nodup) :
    clears (postCode port cleanup) .done (postCleanup cleanup) := by
  have go (left rest : List K) (he : cleanup = left ++ rest) :
      clears (postCode port cleanup) .done (postCleanup rest) := by
    induction rest generalizing left with
    | nil => trivial
    | cons k tail ih =>
      have hk : k ∉ left := by
        rw [he, List.nodup_append] at hn
        exact fun hm => hn.2.2 k hm k (List.mem_cons_self ..) rfl
      change postCode port cleanup (.clear k) =
          .discard k (clearEntry .done (postCleanup tail)) ∧ _
      refine ⟨?_, ih (left ++ [k]) (by simpa [List.append_assoc] using he)⟩
      simp [postCode, rejectEntry_eq, he, nextClear_head left k tail hk]
  exact go [] cleanup rfl

theorem postReject_runs (port : Fin 4 ↪ K) (cleanup : List K)
    (hn : cleanup.Nodup) (hall : ∀ k : K, k ∈ cleanup) (stk : K → Word)
    (reg : Option Bool) (bound : Nat) (hsize : ∀ k, (stk k).length ≤ bound) :
    ∃ last : Option Bool, Runs (postCode port cleanup)
      ⟨some (rejectEntry cleanup), reg, stk⟩
      ⟨some .done, last, fun _ => []⟩ (cleanup.length * (bound + 1)) := by
  have h := clear_runs (postCode port cleanup) PostLabel.done (postCleanup cleanup)
    (post_cleanup port cleanup hn) stk reg bound hsize
  have hmem : (postCleanup cleanup).map Prod.snd = cleanup := by
    simp [postCleanup, List.map_map, Function.comp_def]
  rw [rejectEntry_eq, hmem] at h
  simpa only [hall, ite_true, postCleanup, List.length_map] using h

end ExternalStreamCompilation
end OccurrenceOutput


section DomainTotal

open TimeModelSpec (Word polyTime unary readUnary separatePair optionalPair)
open FrameEncodingSpec (recordOf writeRecord writeList readCounted)
open FiniteDecisionSpec
open FrameWordScansSpec (Instruction Config Runs ExactRuns compile machine unaryNext
  transfer_runs discard_runs skipUnary_runs readUnary_runs)
open Function (update)
open Turing
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace DomainHeader

set_option backward.isDefEq.respectTransparency false

private inductive TotalPort
  | source | counter | output
  deriving DecidableEq, Fintype

private inductive TotalLabel
  | ignoreMax | readTotal | increment | delimiter | emit | clear | reject | finish
  deriving DecidableEq, Fintype

private def totalCode : TotalLabel → Instruction TotalPort TotalLabel
  | .ignoreMax => .pop .source (unaryNext .ignoreMax .readTotal .finish)
  | .readTotal => .pop .source (unaryNext .increment .delimiter .reject)
  | .increment => .push .counter true .readTotal
  | .delimiter => .push .output false .emit
  | .emit => .transfer .counter .output (by decide) .clear
  | .clear => .discard .source .finish
  | .reject => .discard .counter .finish
  | .finish => .stop

private def totalStock (source : Word) (n : Nat) (output : Word) : TotalPort → Word
  | .source => source
  | .counter => List.replicate n true
  | .output => output

@[simp] private theorem stock_source (source : Word) (n : Nat) (out tail : Word) :
    update (totalStock source n out) .source tail = totalStock tail n out := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_output (source : Word) (n : Nat) (out value : Word) :
    update (totalStock source n out) .output value = totalStock source n value := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_counter (source : Word) (n m : Nat) (out : Word) :
    update (totalStock source n out) .counter (List.replicate m true) = totalStock source m out := by
  funext p
  cases p <;> rfl

@[simp] private theorem stock_counter_empty (source : Word) (n : Nat) (out : Word) :
    update (totalStock source n out) .counter [] = totalStock source 0 out := by
  exact stock_counter source n 0 out

private theorem total_accept (tail : Word) (n : Nat) :
    Runs totalCode ⟨some .delimiter, some false, totalStock tail n []⟩
      ⟨none, none, totalStock [] 0 (unary n)⟩ (n + tail.length + 4) := by
  have hdelim : ExactRuns totalCode ⟨some .delimiter, some false, totalStock tail n []⟩
      ⟨some .emit, some false, totalStock tail n [false]⟩ 1 := by
    apply ExactRuns.one
    simp [compile, totalCode, TM2.step, TM2.stepAux, totalStock]
  have hemit : ExactRuns totalCode ⟨some .emit, some false, totalStock tail n [false]⟩
      ⟨some .clear, none, totalStock tail 0 (unary n)⟩ (n + 1) := by
    simpa only [totalStock, List.length_replicate, List.reverse_replicate, unary,
      stock_counter_empty, stock_output] using
      transfer_runs totalCode TotalLabel.emit TotalLabel.clear TotalPort.counter TotalPort.output
        (by decide) rfl (totalStock tail n [false]) (some false)
  have hclear : ExactRuns totalCode ⟨some .clear, none, totalStock tail 0 (unary n)⟩
      ⟨some .finish, none, totalStock [] 0 (unary n)⟩ (tail.length + 1) := by
    simpa only [totalStock, stock_source] using
      discard_runs totalCode TotalLabel.clear TotalLabel.finish TotalPort.source
        rfl (totalStock tail 0 (unary n)) none
  have hstop : ExactRuns totalCode ⟨some .finish, none, totalStock [] 0 (unary n)⟩
      ⟨none, none, totalStock [] 0 (unary n)⟩ 1 := ExactRuns.one rfl
  exact (((hdelim.append hemit).append hclear).append hstop).bounded (by omega)

private theorem total_reject (n : Nat) :
    Runs totalCode ⟨some .reject, none, totalStock [] n []⟩
      ⟨none, none, totalStock [] 0 []⟩ (n + 2) := by
  have hclear : ExactRuns totalCode ⟨some .reject, none, totalStock [] n []⟩
      ⟨some .finish, none, totalStock [] 0 []⟩ (n + 1) := by
    simpa only [totalStock, List.length_replicate, stock_counter_empty] using
      discard_runs totalCode TotalLabel.reject TotalLabel.finish TotalPort.counter
        rfl (totalStock [] n []) none
  have hstop : ExactRuns totalCode ⟨some .finish, none, totalStock [] 0 []⟩
      ⟨none, none, totalStock [] 0 []⟩ 1 := ExactRuns.one rfl
  exact (hclear.append hstop).bounded (by omega)

def extractTotal (input : Word) : Word :=
  (((readUnary input).bind (fun (_, tail) => readUnary tail)).map fun p => unary p.1).getD []

theorem extractTotalTime : polyTime id id extractTotal := by
  let tm := machine totalCode TotalPort.source TotalPort.output TotalLabel.ignoreMax
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (Polynomial.C 3 * Polynomial.X + Polynomial.C 7)
  intro input
  change Runs totalCode (initList tm (input.map id)) (haltList tm ((extractTotal input).map id)) _
  have hi : initList tm input = ⟨some .ignoreMax, none, totalStock input 0 []⟩ := by
    unfold initList
    congr 1
    funext p
    change TotalPort at p
    cases p <;> rfl
  have hf (out : Word) : haltList tm out = ⟨none, none, totalStock [] 0 out⟩ := by
    unfold haltList
    congr 1
    funext p
    change TotalPort at p
    cases p <;> rfl
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  change Runs totalCode (initList tm input) (haltList tm (extractTotal input)) _
  rw [hi, hf]
  have hskip := skipUnary_runs totalCode TotalPort.source TotalLabel.ignoreMax TotalLabel.readTotal
    TotalLabel.finish rfl (totalStock [] 0 []) none input
  cases hfirst : readUnary input with
  | none =>
    simp only [hfirst, stock_source] at hskip
    have hstop : ExactRuns totalCode ⟨some .finish, none, totalStock [] 0 []⟩
        ⟨none, none, totalStock [] 0 []⟩ 1 := ExactRuns.one rfl
    simp only [extractTotal, hfirst, Option.bind_none, Option.map_none, Option.getD_none]
    exact (hskip.append hstop).bounded (by omega)
  | some p =>
    obtain ⟨m, rest⟩ := p
    simp only [hfirst, stock_source] at hskip
    have hflen : input.length = m + 1 + rest.length := by
      rw [readUnary_exact.mp hfirst]
      simp only [unary, List.length_replicate, List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add]
    have hread := readUnary_runs totalCode TotalPort.source TotalPort.counter (by decide)
      TotalLabel.readTotal TotalLabel.increment TotalLabel.delimiter TotalLabel.reject rfl rfl
      (totalStock [] 0 []) (some false) rest
    simp only [totalStock, List.replicate_zero, List.append_nil, stock_source, stock_counter] at hread
    cases hsecond : readUnary rest with
    | none =>
      rw [hsecond] at hread
      simp only [extractTotal, hfirst, hsecond, Option.bind_some, Option.map_none, Option.getD_none]
      exact (((hskip.bounded le_rfl).append hread).append (total_reject rest.length)).mono (by omega)
    | some p =>
      obtain ⟨n, tail⟩ := p
      rw [hsecond] at hread
      have hslen : rest.length = n + 1 + tail.length := by
        rw [readUnary_exact.mp hsecond]
        simp only [unary, List.length_replicate, List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add]
      simp only [extractTotal, hfirst, hsecond, Option.bind_some, Option.map_some, Option.getD_some]
      exact (((hskip.bounded le_rfl).append hread).append (total_accept tail n)).mono (by omega)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)

noncomputable def candidateTotal (input : Word) : Word :=
  (((read (closedTest number w) input).map fun (ds, _) => extractTotal (encode ds))).getD []

theorem candidateTotalTime : polyTime id id (candidateTotal number w) := by
  let result (input : Word) := (read (closedTest number w) input).map fun (ds, tail) => (encode ds, tail)
  have hread : polyTime id optionalPair result :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
      (fun input => by
        unfold result reply
        simp only [id_eq]
        cases read (closedTest number w) input with
        | none => rfl
        | some p => cases p; rfl) (closedTime number w)
  have fstTime : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have project : polyTime separatePair id (fun p : Word × Word => extractTotal p.1) :=
    FrameWordScans.polyTime_comp fstTime extractTotalTime
  have optional := RetainedPair.runOptional project
  have projectOptional : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map fun q => extractTotal q.1).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) optional
  have done := FrameWordScans.polyTime_comp hread projectOptional
  convert done using 1
  funext input
  unfold candidateTotal result
  simp only [Function.comp_apply]
  cases read (closedTest number w) input with
  | none => rfl
  | some p => cases p; rfl

theorem parsedTotal (k : Nat) (input : Word) (S : Frame.{a,0} w)
    (hp : parseFrame number w k input = some S) :
    candidateTotal number w input = unary S.totalSize := by
  let R := recordOf number S
  have he : input = writeRecord R := (parseExact number k input S hp).1.symm
  have hd : readCounted (readCounted readUnary) input =
      some (R.domains, writeList FrameEncodingSpec.writeTable R.tables) :=
    (readValueLists_exact _ _ _).mpr he
  have hclosed : R.domains.all (fun d => closedTest number w (writeList unary d)) = true := by
    rw [List.all_eq_true]
    change ∀ d ∈ (recordOf number S).domains, closedTest number w (writeList unary d) = true
    intro d hmem
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hmem
    unfold closedTest
    change (FrameLocalTablesSpec.domainReply number w
      (writeList unary ((S.values x).map (fun a => (number a.val).val))) == [true, true]) = true
    rw [RecordNormalization.domainReply_written number S x]
    rfl
  have hread : read (closedTest number w) input =
      some (R.domains, writeList FrameEncodingSpec.writeTable R.tables) := by
    rw [read_eq, hd]
    simp [Option.filter, hclosed]
  unfold candidateTotal
  simp only [hread, Option.map_some, Option.getD_some, encode, extractTotal, List.append_assoc]
  rw [readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  have htotal := RecordStatistics.domainTotal_recordOf number S
  simpa [R, RecordStatistics.domainTotal] using congrArg unary htotal

end DomainHeader

namespace RestartDispatch

open DomainHeader

private def validTag (width : Nat) (summary : Word) : Word :=
  if summary.length ≤ width ∧ summary ≠ [] then [true] else []

private theorem validTagTime (width : Nat) : polyTime id id (validTag width) := by
  have h := FrameLocalTables.finiteLookupTime width (validTag width) fun input h => by
    simp [validTag, Nat.not_le_of_gt h]
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

theorem totalTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (hcontrol : polyTime id id (ControlSummary.frame number w k)) :
    polyTime id id (totalWord number w k) := by
  let width := ControlSummary.width (Fintype.card A) k
  have htag : polyTime id id (validTag width ∘ ControlSummary.frame number w k) :=
    FrameWordScans.polyTime_comp hcontrol (validTagTime width)
  have hpair : polyTime id separatePair
      (fun input => (candidateTotal number w input, validTag width (ControlSummary.frame number w k input))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (candidateTotalTime number w) htag
  have h := FrameWordScans.polyTime_comp hpair RetainedPair.selectPayloadTime
  convert h using 1
  funext input
  simp only [Function.comp_apply, RetainedPair.selectPayload]
  have hbound : (ControlSummary.frame number w k input).length ≤ width :=
    ControlSummary.frame_length number w k input
  simp only [validTag, hbound, true_and]
  cases hp : parseFrame number w k input with
  | none => simp [ControlSummary.frame, hp, totalWord]
  | some S =>
    simp only [ControlSummary.frame, hp, totalWord, Option.map_some, Option.getD_some]
    exact (parsedTotal number w k input S hp).symm

end RestartDispatch

/-- Normalization and the validating control scan supply all internal
word subroutines. The total-size check comes from the closed-domain header. -/
theorem internalTime_of_scans
    (hnormalize : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      (w : (Fin m → A) → A) (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime id id (normalizeFrame number w k))
    (hsummary : ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
      (w : (Fin m → A) → A) (number : A ≃ Fin (Fintype.card A)) (k : Nat),
      polyTime id id (ControlSummary.inspectWord number w k)) :
    FrameEncodingSpec.InternalTime.{u} := by
  intro A _ _ m w number k
  have hs : polyTime id id (ControlSummary.frame number w k) := by
    rw [← show ControlSummary.inspectWord number w k = ControlSummary.frame number w k from
      funext (ControlSummary.inspectWord_eq number w k)]
    exact hsummary w number k
  obtain ⟨hRank, hbase⟩ := ControlSummary.rankAndBaseTime number w k hs
  have hrank := ControlSummary.rankTime number w k hRank
  have hnorm := hnormalize w number k
  exact ⟨RetainedPair.retain hnorm, hbase, hrank,
    QueryDispatch.queryTime number w k hs hnorm,
    RestartDispatch.restartTime number w k (RestartDispatch.totalTime number w k hs)
      (RetainedPair.forget hrank) hnorm⟩

end DomainTotal


namespace CountedRecords

open TimeModelSpec (Word unary readUnary readList splitPrefix unpairWords polyTime)
open FrameWordScansSpec (Config Instruction Runs ExactRuns unaryNext compile)
open Turing
open Function (update)
open private readUnary_exact splitPrefix_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private scanMarkedUnary from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readUnary_token_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

/-- Remove the length markers in a checked counted list, keeping the count and
all payloads in order. An invalid list produces an empty reply. -/
def flatten (input : Word) : Word :=
  frameReply ((FrameWordScansSpec.readWhole input).map (fun xs => unary xs.length ++ xs.flatten))

private inductive Port
  | source | remaining | length | reverse | output
  deriving DecidableEq, Fintype

private inductive Label
  | read | inc | markTrue | markFalse | count | size | sizeInc | item | bit
  | putFalse | putTrue | check | emit | flag | stop
  | rejectSource | rejectRemaining | rejectLength | rejectReverse
  deriving Fintype

private def code : Label → Instruction Port Label
  | .read => .pop .source (unaryNext .inc .markFalse .rejectSource)
  | .inc => .push .remaining true .markTrue
  | .markTrue => .push .reverse true .read
  | .markFalse => .push .reverse false .count
  | .count => .pop .remaining (fun p => if p.isSome then .size else .check)
  | .size => .pop .source (unaryNext .sizeInc .item .rejectSource)
  | .sizeInc => .push .length true .size
  | .item => .pop .length (fun p => if p.isSome then .bit else .count)
  | .bit => .pop .source (unaryNext .putTrue .putFalse .rejectSource)
  | .putFalse => .push .reverse false .item
  | .putTrue => .push .reverse true .item
  | .check => .pop .source (fun p => if p.isSome then .rejectSource else .emit)
  | .emit => .transfer .reverse .output (by decide) .flag
  | .flag => .push .output true .stop
  | .stop => .stop
  | .rejectSource => .discard .source .rejectRemaining
  | .rejectRemaining => .discard .remaining .rejectLength
  | .rejectLength => .discard .length .rejectReverse
  | .rejectReverse => .discard .reverse .stop

private def stock (input : Word) (count len : Nat) (rev out : Word) : Port → Word
  | .source => input
  | .remaining => List.replicate count true
  | .length => List.replicate len true
  | .reverse => rev
  | .output => out

private def cfg (atLabel : Option Label) (r : Option Bool) (input : Word)
    (count len : Nat) (rev out : Word) : Config Port Label :=
  ⟨atLabel, r, stock input count len rev out⟩

@[local simp] private theorem source_update (s : Word) (c l : Nat) (r o x : Word) :
    update (stock s c l r o) Port.source x = stock x c l r o := by funext p; cases p <;> rfl

@[local simp] private theorem remaining_update (s : Word) (c l : Nat) (r o : Word) (x : Nat) :
    update (stock s c l r o) Port.remaining (List.replicate x true) = stock s x l r o := by
  funext p; cases p <;> rfl

@[local simp] private theorem length_update (s : Word) (c l : Nat) (r o : Word) (x : Nat) :
    update (stock s c l r o) Port.length (List.replicate x true) = stock s c x r o := by
  funext p; cases p <;> rfl

@[local simp] private theorem reverse_update (s : Word) (c l : Nat) (r o x : Word) :
    update (stock s c l r o) Port.reverse x = stock s c l x o := by funext p; cases p <;> rfl

@[local simp] private theorem output_update (s : Word) (c l : Nat) (r o x : Word) :
    update (stock s c l r o) Port.output x = stock s c l r x := by funext p; cases p <;> rfl

attribute [local simp] cfg stock

private theorem readRecord_runs (input rev out : Word) (n : Nat) (reg : Option Bool) :
    match unpairWords input with
    | none => ∃ q : Config Port Label, q.l = some .rejectSource ∧ q.stk .output = out ∧
        Runs code (cfg (some .size) reg input n 0 rev out) q (6 * (input.length + 1))
    | some (x, tail) => tail.length ≤ input.length ∧
        Runs code (cfg (some .size) reg input n 0 rev out)
          (cfg (some .count) none tail n 0 (x.reverse ++ rev) out)
          (6 * (input.length - tail.length)) := by
  cases hr : readUnary input with
  | none =>
    have h := FrameWordScansSpec.readUnary_runs code .source .length (by decide)
      .size .sizeInc .item .rejectSource rfl rfl (stock [] n 0 rev out) reg input
    simp only [hr, stock, List.replicate_zero, List.append_nil, source_update, length_update] at h
    simp only [TimeModelSpec.unpairWords, hr, Option.bind_eq_bind, Option.bind_none]
    refine ⟨_, rfl, rfl, h.mono (by omega)⟩
  | some pair =>
    obtain ⟨k, body⟩ := pair
    have hlen : input.length = k + 1 + body.length := by
      rw [readUnary_exact.mp hr]
      simp [unary]
      omega
    have pre := readUnary_token_runs code .source .length (by decide)
      .size .sizeInc .item .rejectSource rfl rfl (stock [] n 0 rev out) reg hr
    simp only [stock, List.replicate_zero, List.append_nil, source_update, length_update] at pre
    have h := FrameWordScans.splitPrefix_runs code .source .length .reverse (by decide)
      (by decide) (by decide) .item .bit .putFalse .putTrue .count .rejectSource
      rfl rfl rfl rfl (stock [] n 0 rev out) (some false) k body
    simp only [TimeModelSpec.unpairWords, hr, Option.bind_eq_bind, Option.bind_some]
    cases hp : splitPrefix k body with
    | none =>
      simp only [hp, stock, source_update, reverse_update, length_update] at h
      refine ⟨_, rfl, rfl, (pre.append h).mono (by omega)⟩
    | some q =>
      obtain ⟨x, tail⟩ := q
      simp only [hp, stock, source_update, reverse_update, length_update] at h
      obtain ⟨hx, hb⟩ := splitPrefix_exact.mp hp
      have he : body.length = k + tail.length := by rw [hb, List.length_append, hx]
      exact ⟨by omega, (pre.append h).mono (by omega)⟩

private theorem readRecords_runs (n : Nat) (input rev out : Word) (reg : Option Bool) :
    match readList unpairWords n input with
    | none => ∃ q : Config Port Label, q.l = some .rejectSource ∧ q.stk .output = out ∧
        Runs code (cfg (some .count) reg input n 0 rev out) q (6 * (input.length + 1) + n + 1)
    | some (xs, tail) => tail.length ≤ input.length ∧
        Runs code (cfg (some .count) reg input n 0 rev out)
          (cfg (some .check) none tail 0 0 (xs.flatten.reverse ++ rev) out)
          (6 * (input.length - tail.length) + n + 1) := by
  induction n generalizing input rev reg with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    simp only [List.flatten_nil, List.reverse_nil, List.nil_append, Nat.sub_self,
      Nat.mul_zero, Nat.add_zero]
    apply Runs.one
    simp [compile, code]
  | succ n ih =>
    have first : Runs code (cfg (some .count) reg input (n + 1) 0 rev out)
        (cfg (some .size) (some true) input n 0 rev out) 1 := by
      apply Runs.one
      simp [compile, code, List.replicate_succ]
    have record := readRecord_runs input rev out n (some true)
    cases he : unpairWords input with
    | none =>
      rw [he] at record
      obtain ⟨q, hq, ho, hr⟩ := record
      simp only [readList, he, Option.bind_eq_bind, Option.bind_none]
      exact ⟨q, hq, ho, (first.append hr).mono (by omega)⟩
    | some value =>
      obtain ⟨x, tail⟩ := value
      rw [he] at record
      obtain ⟨hlen, hrecord⟩ := record
      have next := ih tail (x.reverse ++ rev) none
      simp only [readList, he, Option.bind_eq_bind, Option.bind_some]
      cases hnext : readList unpairWords n tail with
      | none =>
        rw [hnext] at next
        obtain ⟨q, hq, ho, hr⟩ := next
        exact ⟨q, hq, ho, ((first.append hrecord).append hr).mono (by omega)⟩
      | some value =>
        obtain ⟨xs, rest⟩ := value
        rw [hnext] at next
        obtain ⟨hl, hs⟩ := next
        refine ⟨hl.trans hlen, ?_⟩
        have hf : (x :: xs).flatten.reverse ++ rev = xs.flatten.reverse ++ (x.reverse ++ rev) := by
          simp [List.reverse_append, List.append_assoc]
        rw [hf]
        exact ((first.append hrecord).append hs).mono (by dsimp; omega)


private def cleanup : List (Label × Port) :=
  [(.rejectSource, .source), (.rejectRemaining, .remaining), (.rejectLength, .length), (.rejectReverse, .reverse)]

private theorem reject_runs (q : Config Port Label) (hlabel : q.l = some .rejectSource)
    (hout : q.stk .output = []) (bound : Nat) (hsize : ∀ k, (q.stk k).length ≤ bound) :
    Runs code q (cfg none none [] 0 0 [] []) (4 * (bound + 1) + 1) := by
  obtain ⟨r, h⟩ := FrameWordScansSpec.clear_runs code .stop cleanup
    ⟨rfl, rfl, rfl, rfl, trivial⟩ q.stk q.var bound hsize
  have hstock : (fun p => if p ∈ cleanup.map Prod.snd then [] else q.stk p) = stock [] 0 0 [] [] := by
    funext p
    cases p <;> simp [cleanup, hout]
  rw [hstock] at h
  have hq : (⟨some (FrameWordScansSpec.clearEntry .stop cleanup), q.var, q.stk⟩ :
      Config Port Label) = q := by
    rcases q with ⟨l, reg, stk⟩
    simp only [FrameWordScansSpec.clearEntry, cleanup, List.head?_cons, Option.map_some, Option.getD_some]
    change l = some .rejectSource at hlabel
    rw [hlabel]
  rw [hq] at h
  have stop : Runs code (cfg (some .stop) r [] 0 0 [] []) (cfg none none [] 0 0 [] []) 1 := by
    apply Runs.one
    simp [compile, code]
  exact h.append stop

private theorem accept_runs (rev : Word) (r : Option Bool) :
    Runs code (cfg (some .check) r [] 0 0 rev []) (cfg none none [] 0 0 [] (true :: rev.reverse))
      (rev.length + 4) := by
  have check : Runs code (cfg (some .check) r [] 0 0 rev [])
      (cfg (some .emit) none [] 0 0 rev []) 1 := by
    apply Runs.one
    simp [compile, code]
  have emit := FrameWordScansSpec.transfer_runs code .emit .flag .reverse .output (by decide) rfl
    (stock [] 0 0 rev []) none
  have emit' : Runs code (cfg (some .emit) none [] 0 0 rev [])
      (cfg (some .flag) none [] 0 0 [] rev.reverse) (rev.length + 1) := by
    simpa only [cfg, stock, List.append_nil, reverse_update, output_update] using emit.bounded le_rfl
  have flag : Runs code (cfg (some .flag) none [] 0 0 [] rev.reverse)
      (cfg (some .stop) none [] 0 0 [] (true :: rev.reverse)) 1 := by
    apply Runs.one
    simp [compile, code]
  have stop : Runs code (cfg (some .stop) none [] 0 0 [] (true :: rev.reverse))
      (cfg none none [] 0 0 [] (true :: rev.reverse)) 1 := by
    apply Runs.one
    simp [compile, code]
  exact (((check.append emit').append flag).append stop).mono (by omega)

private theorem runs (input : Word) :
    Runs code (cfg (some .read) none input 0 0 [] [])
      (cfg none none [] 0 0 [] (flatten input)) (160 * (input.length + 1)) := by
  let start := cfg (some .read) none input 0 0 [] []
  let budget := 13 * (input.length + 1)
  let size := input.length + 2 * budget
  have hsize {q} (h : Runs code start q budget) (p : Port) : (q.stk p).length ≤ size := by
    have hh := h.stackLength_le p
    have hp : (start.stk p).length ≤ input.length := by cases p <;> simp [start]
    exact hh.trans (Nat.add_le_add_right hp _)
  have reject {q} (h : Runs code start q budget) (hlabel : q.l = some .rejectSource)
      (hout : q.stk .output = []) :
      Runs code start (cfg none none [] 0 0 [] []) (160 * (input.length + 1)) :=
    (h.append (reject_runs q hlabel hout size (hsize h))).mono (by dsimp [budget, size]; omega)
  have read := scanMarkedUnary code .source .remaining .reverse (by decide) (by decide)
    (by decide) .read .inc .markTrue .markFalse .count .rejectSource
    rfl rfl rfl rfl (stock [] 0 0 [] []) none input
  unfold flatten FrameWordScansSpec.readWhole FrameWordScansSpec.readCounted FrameWordScansSpec.readCountedWith
  cases hr : readUnary input with
  | none =>
    rw [hr] at read
    obtain ⟨q, hq, keep, h⟩ := read
    have h' : Runs code start q budget := by
      simpa only [start, cfg, source_update] using h.mono (by dsimp [budget]; omega)
    exact reject h' hq (keep .output (by decide) (by decide) (by decide))
  | some info =>
    obtain ⟨n, tail⟩ := info
    rw [hr] at read
    have hn : input.length = n + 1 + tail.length := by
      rw [readUnary_exact.mp hr]
      simp [unary]; omega
    have read' : Runs code start
        (cfg (some .count) (some false) tail n 0 ((unary n).reverse) []) (3 * n + 2) := by
      simpa only [start, cfg, stock, List.replicate_zero, List.append_nil, source_update, remaining_update,
        reverse_update] using read
    have h := readRecords_runs n tail (unary n).reverse [] (some false)
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hs : readList unpairWords n tail with
    | none =>
      rw [hs] at h
      obtain ⟨q, hq, ho, hh⟩ := h
      exact reject ((read'.append hh).mono (by dsimp [budget]; omega)) hq ho
    | some result =>
      obtain ⟨xs, rest⟩ := result
      rw [hs] at h
      obtain ⟨hlen, h⟩ := h
      have hn' : xs.length = n := readList_length _ hs
      cases rest with
      | nil =>
        let rev := xs.flatten.reverse ++ (unary n).reverse
        have hscan : Runs code start (cfg (some .check) none [] 0 0 rev []) budget :=
          (read'.append h).mono (by simp only [List.length_nil, Nat.sub_zero]; dsimp [budget]; omega)
        have hrev : rev.length ≤ size := hsize hscan .reverse
        have accept := accept_runs rev none
        have hword : rev.reverse = unary xs.length ++ xs.flatten := by simp [rev, hn', List.reverse_append]
        rw [hword] at accept
        exact (hscan.append accept).mono (by dsimp [budget, size] at *; omega)
      | cons bit bits =>
        let rev := xs.flatten.reverse ++ (unary n).reverse
        have check : Runs code (cfg (some .check) none (bit :: bits) 0 0 rev [])
            (cfg (some .rejectSource) (some bit) bits 0 0 rev []) 1 := by
          apply Runs.one
          simp [compile, code]
        exact reject (((read'.append h).append check).mono (by dsimp [budget]; omega)) rfl rfl

/-- The count and each payload are emitted in linear time on a finite TM2
stack machine, with explicit rejection and cleanup for malformed words. -/
theorem flattenTime : polyTime id id flatten := by
  let p : Polynomial Nat := Polynomial.C 160 * (Polynomial.X + 1)
  apply FrameWordScansSpec.words_polyTime_of_runs code .source .output .read p
  intro input
  have hi : initList (FrameWordScansSpec.machine code .source .output .read) input =
      cfg (some .read) none input 0 0 [] [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList (FrameWordScansSpec.machine code .source .output .read) (flatten input) =
      cfg none none [] 0 0 [] (flatten input) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  rw [hi, ho]
  simpa [p] using runs input

theorem flatten_writeCounted (xs : List Word) :
    flatten (FrameWordScansSpec.writeCounted xs) = true :: unary xs.length ++ xs.flatten := by
  have h := FrameWordScans.codec.1 xs []
  rw [List.append_nil] at h
  simp [flatten, FrameWordScansSpec.readWhole, h, frameReply]

end CountedRecords


section ExternalOccurrenceHeader

namespace ExternalStreamCompilation

noncomputable section

open TimeModelSpec (Word unary readUnary SymbolEnumeration maxArity)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)
open ExplicitCSPTablesSpec (RelationData)

set_option backward.isDefEq.respectTransparency false

/-- On a bounded parsed field the index is kept in the label, so the
surrounding program can select one of finitely many local machines. -/
def readBoundedField {K Label State : Type} (src : K) {cap : Nat}
    (entry : Fin (cap + 1) → Label) (fail : Label)
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    (i : Fin (cap + 1)) : TM2.Stmt (fun _ : K => Bool) Label (Option Bool ⊕ State) :=
  let test (bit : Bool) : Option Bool ⊕ State → Bool
    | .inl (some b) => bit == b
    | _ => false
  .pop src (fun _ bit => .inl bit)
    (.branch (test true)
      (if h : i.val + 1 < cap + 1 then .goto (fun _ => entry ⟨i.val + 1, h⟩)
        else .goto fun _ => fail)
      (.branch (test false)
        (match accept i with
          | some (l, reg) => .load (fun _ => reg) (.goto fun _ => l)
          | none => .goto fun _ => fail)
        (.goto fun _ => fail)))

/-- The bounded unary reader achieves exactly this partial decode. -/
def boundedFieldReply {Label State : Type} {cap : Nat}
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    (i : Fin (cap + 1)) (input : Word) :
    Option ((Label × (Option Bool ⊕ State)) × Word) := do
  let (n, tail) ← readUnary input
  if h : i.val + n < cap + 1 then
    let target ← accept ⟨i.val + n, h⟩
    pure (target, tail)
  else none

private theorem boundedFieldReply_true {Label State : Type} {cap : Nat}
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    (i : Fin (cap + 1)) (input : Word) (h : i.val + 1 < cap + 1) :
    boundedFieldReply accept i (true :: input) =
      boundedFieldReply accept ⟨i.val + 1, h⟩ input := by
  cases ht : readUnary input with
  | none => simp [boundedFieldReply, readUnary, ht]
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp only [boundedFieldReply, readUnary, ht, Option.map_some, Bind.bind, Option.bind_some]
    simp only [show i.val + (n + 1) = i.val + 1 + n by omega]

private theorem boundedFieldReply_overflow {Label State : Type} {cap : Nat}
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    (i : Fin (cap + 1)) (input : Word) (h : ¬ i.val + 1 < cap + 1) :
    boundedFieldReply accept i (true :: input) = none := by
  cases ht : readUnary input with
  | none => simp [boundedFieldReply, readUnary, ht]
  | some p =>
    obtain ⟨n, tail⟩ := p
    have hn : ¬ i.val + (n + 1) < cap + 1 := by omega
    simp only [boundedFieldReply, readUnary, ht, Option.map_some, Bind.bind, Option.bind_some, dite_eq_right hn]

/-- A bounded field is scanned linearly. An out-of-range numeral can reject
before its delimiter, leaving the remaining bits for cleanup. -/
theorem readBoundedField_runs {K Label State : Type} [DecidableEq K] (src : K) {cap : Nat}
    (entry : Fin (cap + 1) → Label) (fail : Label)
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    (code : Label → TM2.Stmt (fun _ : K => Bool) Label (Option Bool ⊕ State))
    (hcode : ∀ i, code (entry i) = readBoundedField src entry fail accept i)
    (i : Fin (cap + 1)) (input : Word) (stock : K → Word) (reg : Option Bool ⊕ State) :
    let start : TM2.Cfg (fun _ : K => Bool) Label (Option Bool ⊕ State) :=
      ⟨some (entry i), reg, update stock src input⟩
    match boundedFieldReply accept i input with
    | none => ∃ finish, finish.l = some fail ∧ ProgramRuns code start finish (input.length + 1)
    | some ((l, s), tail) =>
      ProgramRuns code start ⟨some l, s, update stock src tail⟩ (input.length + 1) := by
  dsimp only
  induction input generalizing i reg with
  | nil =>
    refine ⟨⟨some fail, .inl none, update stock src []⟩, rfl, ?_⟩
    apply ProgramRuns.one
    change some (TM2.stepAux (code (entry i)) reg (update stock src [])) = _
    rw [hcode]
    simp [readBoundedField, TM2.stepAux, Function.update_idem]
  | cons bit tail ih =>
    cases bit with
    | false =>
      cases ha : accept i with
      | none =>
        simp only [boundedFieldReply, readUnary, Bind.bind, Option.bind_some, Nat.add_zero,
          i.isLt, dite_eq_left, ha, Option.bind_none]
        refine ⟨⟨some fail, .inl (some false), update stock src tail⟩, rfl, ?_⟩
        apply ProgramRuns.mono (m := 1)
        · apply ProgramRuns.one
          change some (TM2.stepAux (code (entry i)) reg (update stock src (false :: tail))) = _
          rw [hcode]
          simp [readBoundedField, TM2.stepAux, ha, Function.update_idem]
        · simp
      | some p =>
        obtain ⟨next, s⟩ := p
        simp only [boundedFieldReply, readUnary, Bind.bind, Option.bind_some, Nat.add_zero,
          i.isLt, dite_eq_left, ha, Pure.pure]
        apply ProgramRuns.mono (m := 1)
        · apply ProgramRuns.one
          change some (TM2.stepAux (code (entry i)) reg (update stock src (false :: tail))) = _
          rw [hcode]
          simp [readBoundedField, TM2.stepAux, ha, Function.update_idem]
        · simp
    | true =>
      by_cases hn : i.val + 1 < cap + 1
      · rw [boundedFieldReply_true accept i tail hn]
        let j : Fin (cap + 1) := ⟨i.val + 1, hn⟩
        have hstep : ProgramRuns code ⟨some (entry i), reg, update stock src (true :: tail)⟩
            ⟨some (entry j), .inl (some true), update stock src tail⟩ 1 := by
          apply ProgramRuns.one
          change some (TM2.stepAux (code (entry i)) reg (update stock src (true :: tail))) = _
          rw [hcode]
          simp [readBoundedField, TM2.stepAux, hn, j, Function.update_idem]
        have rest := ih j (.inl (some true))
        cases hr : boundedFieldReply accept j tail with
        | none =>
          rw [hr] at rest
          obtain ⟨q, hq, run⟩ := rest
          exact ⟨q, hq, by simpa [Nat.add_comm 1, Nat.add_assoc] using hstep.append run⟩
        | some p =>
          obtain ⟨⟨l, s⟩, restTail⟩ := p
          rw [hr] at rest
          simpa [Nat.add_comm 1, Nat.add_assoc] using hstep.append rest
      · rw [boundedFieldReply_overflow accept i tail hn]
        refine ⟨⟨some fail, .inl (some true), update stock src tail⟩, rfl, ?_⟩
        apply ProgramRuns.mono (m := 1)
        · apply ProgramRuns.one
          change some (TM2.stepAux (code (entry i)) reg (update stock src (true :: tail))) = _
          rw [hcode]
          simp [readBoundedField, TM2.stepAux, hn, Function.update_idem]
        · simp

/-- Work registers for the largest local arity together with the ports
used by the outer input and output framing. -/
inductive OccurrencePort (k : Nat)
  | source | reversed | output | buffer | stage | scratch
  | clock (i : Fin k)
  | copy (i : Fin k)
  deriving DecidableEq, Fintype

abbrev DispatchRegister (k : Nat) := Option Bool ⊕ (Σ r : Fin (k + 1), CountdownState r.val)

/-- The actual finite relation symbol and arity select one local block. -/
inductive DispatchLabel (c k : Nat) (PostLabel : Type)
  | symbol (n : Fin (c + 1))
  | arity (symbol : Fin c) (n : Fin (k + 1))
  | occurrence (which : Fin c × (Σ r : Fin (k + 1), OccurrenceLabel r.val))
  | yield (success : Bool)
  | post (atLabel : PostLabel)
  deriving DecidableEq, Fintype

private def clockPorts {k : Nat} (r : Fin (k + 1)) : Fin r.val ↪ OccurrencePort k :=
  ⟨fun i => .clock ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ r.isLt)⟩,
    fun _ _ he => Fin.val_injective (congrArg (fun x : Fin k => x.val) (OccurrencePort.clock.inj he))⟩

private def copyPorts {k : Nat} (r : Fin (k + 1)) : Fin r.val ↪ OccurrencePort k :=
  ⟨fun i => .copy ⟨i.val, i.isLt.trans_le (Nat.le_of_lt_succ r.isLt)⟩,
    fun _ _ he => Fin.val_injective (congrArg (fun x : Fin k => x.val) (OccurrencePort.copy.inj he))⟩

private def occurrenceRoute {c k : Nat} {PostLabel : Type} (sym : Fin c)
    (r : Fin (k + 1)) : OccurrenceLabel r.val → DispatchLabel c k PostLabel
  | .proceed => .yield true
  | .reject => .yield false
  | q => .occurrence (sym, ⟨r, q⟩)

private def occurrenceEmbed {k : Nat} (r : Fin (k + 1)) (s : CountdownState r.val) :
    DispatchRegister k :=
  .inr ⟨r, s⟩

private def occurrenceView {k : Nat} (r : Fin (k + 1)) :
    DispatchRegister k → CountdownState r.val
  | .inl _ => emptyCountdown r.val
  | .inr ⟨t, s⟩ =>
    if h : t = r then h ▸ s else emptyCountdown r.val

private theorem occurrenceView_embed {k : Nat} (r : Fin (k + 1)) :
    Function.LeftInverse (occurrenceView r) (occurrenceEmbed r) := by
  intro s
  simp [occurrenceView, occurrenceEmbed]

private def symbolTarget {c k : Nat} {PostLabel : Type} (i : Fin (c + 1)) :
    Option (DispatchLabel c k PostLabel × DispatchRegister k) :=
  if hi : i.val < c then some (.arity ⟨i.val, hi⟩ 0, .inl none) else none

private def arityTarget {c k : Nat} {PostLabel : Type} (sym : Fin c) (r : Fin (k + 1)) :
    Option (DispatchLabel c k PostLabel × DispatchRegister k) :=
  some (occurrenceRoute sym r (scopeReadEntry r.val), occurrenceEmbed r (emptyCountdown r.val))

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

abbrev OccurrenceDispatchStatement (c k : Nat) (PostLabel : Type) :=
  TM2.Stmt (fun _ : OccurrencePort k => Bool) (DispatchLabel c k PostLabel) (DispatchRegister k)

private def bitView {k : Nat} : DispatchRegister k → Option Bool
  | .inl bit => bit
  | _ => none

/-- The external header selects the bounded arity branch, and all local
scope machines share the enclosing input and reversed-table stacks. -/
noncomputable def dispatchOccurrenceCode {PostLabel : Type}
    (post : PostLabel → TM2.Stmt (fun _ : OccurrencePort (maxArity L) => Bool) PostLabel (Option Bool))
    (pass fail : PostLabel) (label : DispatchLabel (Fintype.card L.Symbol) (maxArity L) PostLabel) :
    OccurrenceDispatchStatement (Fintype.card L.Symbol) (maxArity L) PostLabel :=
  match label with
  | .symbol i => readBoundedField .source .symbol (.yield false) symbolTarget i
  | .arity sym i => readBoundedField .source (.arity sym) (.yield false) (arityTarget sym) i
  | .occurrence (sym, ⟨r, q⟩) =>
    liftOccurrenceControl (occurrenceRoute sym r) (occurrenceEmbed r) (occurrenceView r)
      (occurrenceCode .source .reversed (clockPorts r) (copyPorts r)
        (occurrenceRows B number rel symbols sym.val) q)
  | .yield ok => .load (fun _ => .inl none) (.goto fun _ => .post (if ok then pass else fail))
  | .post p => liftOccurrenceControl .post .inl bitView (post p)

end

end ExternalStreamCompilation

end ExternalOccurrenceHeader


section ExternalOccurrenceHeaderRuns

namespace ExternalStreamCompilation

open TimeModelSpec (Word unary readUnary readList SymbolEnumeration maxArity)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)
open ExplicitCSPTablesSpec (RelationData)
open FrameEncodingSpec (writeList)
open FrameLocalTablesSpec (externalReply patternWord counted)

set_option backward.isDefEq.respectTransparency false

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem convertOccurrence_badSymbol (i : Nat) (ids : List Nat)
    (hi : Fintype.card L.Symbol ≤ i) :
    convertOccurrence B number rel symbols i ids = none := by
  let n := (ids.toFinset.sort (· ≤ ·)).length
  let positions := ids.map (ids.toFinset.sort (· ≤ ·)).idxOf
  let input := unary n ++ unary i ++ writeList unary positions
  have hsym : ∀ rows, externalReply B rel number symbols (maxArity L) input ≠ true :: rows := by
    intro rows he
    have hn : (externalReply B rel number symbols (maxArity L) input).isEmpty = false := by simp [he]
    obtain ⟨r, p, _, _, hp⟩ := ((FrameLocalTables.externalCorrect B rel number symbols (maxArity L)).2 input).mp hn
    let pp := counted unary (List.ofFn fun j => (p.val.2 j).val)
    have hr : readUnary (patternWord symbols p) = some (r, unary (symbols p.val.1).val ++ pp) :=
      readUnary_exact.mpr (by simp [patternWord, pp, List.append_assoc])
    have hinput : readUnary input = some (n, unary i ++ writeList unary positions) :=
      readUnary_exact.mpr (by simp [input, List.append_assoc])
    have htail := congrArg Prod.snd (Option.some.inj (hr.symm.trans (hp ▸ hinput)))
    have hleft : readUnary (unary (symbols p.val.1).val ++ pp) =
        some ((symbols p.val.1).val, pp) := readUnary_exact.mpr rfl
    have hright : readUnary (unary i ++ writeList unary positions) =
        some (i, writeList unary positions) := readUnary_exact.mpr rfl
    have heq := congrArg Prod.fst (Option.some.inj
      (hleft.symm.trans ((congrArg readUnary htail).trans hright)))
    change (symbols p.val.1).val = i at heq
    exact (Nat.not_lt_of_ge hi) (heq ▸ (symbols p.val.1).isLt)
  unfold convertOccurrence
  change (match externalReply B rel number symbols (maxArity L) input with
    | true :: rows => some (writeList unary (ids.toFinset.sort (· ≤ ·)) ++ rows)
    | _ => none) = none
  split
  · rename_i rows heq
    exact (hsym rows heq).elim
  · rfl

private theorem readOccurrence_badSymbol (i : Nat) (afterSymbol input : Word)
    (h : readUnary input = some (i, afterSymbol)) (hi : Fintype.card L.Symbol ≤ i) :
    readOccurrence B number rel symbols input = none := by
  cases ha : readUnary afterSymbol with
  | none => simp [readOccurrence, h, ha]
  | some p =>
    obtain ⟨r, tail⟩ := p
    by_cases hr : r ≤ maxArity L
    · cases hids : readList readUnary r tail with
      | none => simp [readOccurrence, h, ha, hr, hids]
      | some p =>
        obtain ⟨ids, rest⟩ := p
        simp [readOccurrence, h, ha, convertOccurrence_badSymbol B number rel symbols _ _ hi]
    · simp [readOccurrence, h, ha, hr]

private theorem boundedFieldReply_zero {Label State : Type} {cap n : Nat}
    (accept : Fin (cap + 1) → Option (Label × (Option Bool ⊕ State)))
    {input tail : Word} (h : readUnary input = some (n, tail)) :
    boundedFieldReply accept 0 input =
      if hn : n < cap + 1 then (accept ⟨n, hn⟩).map (fun x => (x, tail)) else none := by
  simp only [boundedFieldReply, h, Bind.bind, Option.bind_some, Fin.val_zero, Nat.zero_add]
  split
  · rename_i hn
    cases accept ⟨n, hn⟩ <;> rfl
  · rfl

/-- Standard source configuration after the invocation word is loaded. -/
def occurrenceInputStock {k : Nat} (input : Word) : OccurrencePort k → Word :=
  update (fun _ => []) .source input

/-- Standard tapes for output framing after a successful occurrence run. -/
def occurrenceOutputStock {k : Nat} (table tail : Word) : OccurrencePort k → Word :=
  update (occurrenceInputStock tail) .reversed table.reverse

private theorem occurrenceLocalDispatch_runs {PostLabel : Type}
    (post : PostLabel → TM2.Stmt (fun _ : OccurrencePort (maxArity L) => Bool) PostLabel (Option Bool))
    (pass fail : PostLabel) (sym : Fin (Fintype.card L.Symbol)) (r : Fin (maxArity L + 1))
    (input : Word) :
    let code := dispatchOccurrenceCode B number rel symbols post pass fail
    let start : TM2.Cfg (fun _ : OccurrencePort (maxArity L) => Bool)
        (DispatchLabel (Fintype.card L.Symbol) (maxArity L) PostLabel) (DispatchRegister (maxArity L)) :=
      ⟨some (occurrenceRoute sym r (scopeReadEntry r.val)),
        occurrenceEmbed r (emptyCountdown r.val), occurrenceInputStock input⟩
    let bound := (3 * r.val + 1) * (input.length + 1) + 3
    match readOccurrenceBody B number rel symbols sym.val r.val input with
    | none => ∃ finish, finish.l = some (.yield false) ∧ ProgramRuns code start finish bound
    | some (table, tail) => ∃ reg : CountdownState r.val, ProgramRuns code start
        ⟨some (.yield true), occurrenceEmbed r reg, occurrenceOutputStock table tail⟩ bound := by
  let localCode := occurrenceCode .source .reversed (clockPorts r) (copyPorts r)
    (occurrenceRows B number rel symbols sym.val)
  let code := dispatchOccurrenceCode B number rel symbols post pass fail
  have link : ∀ label, localCode label ≠ .halt →
      code (occurrenceRoute sym r label) =
        liftOccurrenceControl (occurrenceRoute sym r) (occurrenceEmbed r) (occurrenceView r)
          (localCode label) := by
    intro label h
    cases label <;> first | rfl | exact (h rfl).elim
  have run := occurrenceCode_checked B number rel symbols .source .reversed (clockPorts r) (copyPorts r)
    (by simp) (by simp [clockPorts]) (by simp [copyPorts]) (by simp [clockPorts])
    (by simp [clockPorts, copyPorts]) (by simp [copyPorts])
    sym.val input (fun _ => []) (by simp) (by simp)
  dsimp only at run ⊢
  cases hread : readOccurrenceBody B number rel symbols sym.val r.val input with
  | none =>
    rw [hread] at run
    obtain ⟨finish, hfinish, hrun⟩ := run
    have sim := liftOccurrence_run localCode code (occurrenceRoute sym r) (occurrenceEmbed r)
      (occurrenceView r) (occurrenceView_embed r) link (by simp [hfinish]) hrun
    exact ⟨_, by simp [liftOccurrenceConfig, hfinish, occurrenceRoute], sim⟩
  | some p =>
    obtain ⟨table, tail⟩ := p
    rw [hread] at run
    obtain ⟨reg, run⟩ := run
    refine ⟨reg, ?_⟩
    simpa [liftOccurrenceConfig, occurrenceRoute, occurrenceInputStock, occurrenceOutputStock] using
      liftOccurrence_run localCode code (occurrenceRoute sym r) (occurrenceEmbed r)
        (occurrenceView r) (occurrenceView_embed r) link rfl run

private theorem readOccurrence_sizes {i r : Nat} {input afterSymbol afterArity : Word}
    (hs : readUnary input = some (i, afterSymbol)) (ha : readUnary afterSymbol = some (r, afterArity)) :
    afterSymbol.length ≤ input.length ∧ afterArity.length ≤ input.length := by
  have hl := congrArg List.length (readUnary_exact.mp hs)
  have hr := congrArg List.length (readUnary_exact.mp ha)
  simp only [List.length_append] at hl hr
  omega

/-- Read both bounded fields, run their local occurrence machine, and
enter the correct output continuation. The bound applies also to malformed
headers and unterminated unary fields. -/
theorem dispatchOccurrence_runs {PostLabel : Type}
    (post : PostLabel → TM2.Stmt (fun _ : OccurrencePort (maxArity L) => Bool) PostLabel (Option Bool))
    (pass fail : PostLabel) (input : Word) :
    let code := dispatchOccurrenceCode B number rel symbols post pass fail
    let start : TM2.Cfg (fun _ : OccurrencePort (maxArity L) => Bool)
        (DispatchLabel (Fintype.card L.Symbol) (maxArity L) PostLabel) (DispatchRegister (maxArity L)) :=
      ⟨some (.symbol 0), .inl none, occurrenceInputStock input⟩
    let bound := (3 * maxArity L + 3) * (input.length + 1) + 4
    match readOccurrence B number rel symbols input with
    | none => ∃ stock, ProgramRuns code start ⟨some (.post fail), .inl none, stock⟩ bound
    | some (table, tail) => ProgramRuns code start
        ⟨some (.post pass), .inl none, occurrenceOutputStock table tail⟩ bound := by
  let code := dispatchOccurrenceCode B number rel symbols post pass fail
  let cap := maxArity L
  let C := Fintype.card L.Symbol
  let limit := (3 * cap + 3) * (input.length + 1) + 4
  let start : TM2.Cfg (fun _ : OccurrencePort cap => Bool) (DispatchLabel C cap PostLabel) (DispatchRegister cap) :=
    ⟨some (.symbol 0), .inl none, occurrenceInputStock input⟩
  have hadd (ok : Bool) (reg : DispatchRegister cap) (stock : OccurrencePort cap → Word) :
      ProgramRuns code ⟨some (.yield ok), reg, stock⟩
        ⟨some (.post (if ok then pass else fail)), .inl none, stock⟩ 1 :=
    ProgramRuns.one rfl
  have toReject {finish : TM2.Cfg (fun _ : OccurrencePort cap => Bool) (DispatchLabel C cap PostLabel)
        (DispatchRegister cap)} {t : Nat}
      (hf : finish.l = some (.yield false)) (h : ProgramRuns code start finish t)
      (ht : t + 1 ≤ limit) :
      ∃ stock, ProgramRuns code start ⟨some (.post fail), .inl none, stock⟩ limit := by
    obtain ⟨l, reg, stock⟩ := finish
    change l = _ at hf
    subst l
    exact ⟨stock, (h.append (hadd false reg stock)).mono ht⟩
  have maxBound : 2 * (input.length + 1) + 1 ≤ limit := by
    simp only [limit, Nat.add_mul]
    omega
  have head := readBoundedField_runs (K := OccurrencePort cap) .source (.symbol (c := C) (k := cap))
    (.yield false) symbolTarget code (fun _ => rfl) 0 input (fun _ => []) (.inl none)
  change (match readOccurrence B number rel symbols input with
    | none => ∃ stock, ProgramRuns code start ⟨some (.post fail), .inl none, stock⟩ limit
    | some (table, tail) => ProgramRuns code start
        ⟨some (.post pass), .inl none, occurrenceOutputStock table tail⟩ limit)
  dsimp only at head
  cases hs : readUnary input with
  | none =>
    simp only [readOccurrence, hs, Bind.bind, Option.bind_none]
    simp only [boundedFieldReply, hs, Bind.bind, Option.bind_none] at head
    obtain ⟨finish, hf, run⟩ := head
    exact toReject hf run (by omega)
  | some p =>
    obtain ⟨i, afterSymbol⟩ := p
    have hlenS : afterSymbol.length ≤ input.length := by
      rw [readUnary_exact.mp hs, List.length_append]
      omega
    by_cases hi : i < C
    · let sym : Fin C := ⟨i, hi⟩
      have hs' : boundedFieldReply (symbolTarget (PostLabel := PostLabel) (k := cap) (c := C))
          (0 : Fin (C + 1)) input = some ((.arity sym 0, .inl none), afterSymbol) := by
        rw [boundedFieldReply_zero _ hs]
        simp [symbolTarget, show i ≤ C by omega, hi, sym]
      rw [hs'] at head
      dsimp only at head
      have arity := readBoundedField_runs (K := OccurrencePort cap) .source (.arity sym)
        (.yield false) (arityTarget sym) code (fun _ => rfl) 0 afterSymbol (fun _ => []) (.inl none)
      dsimp only at arity
      cases ha : readUnary afterSymbol with
      | none =>
        simp only [readOccurrence, hs, ha, Bind.bind, Option.bind_some, Option.bind_none]
        simp only [boundedFieldReply, ha, Bind.bind, Option.bind_none] at arity
        obtain ⟨finish, hf, run⟩ := arity
        exact toReject hf (head.append run) (by omega)
      | some p =>
        obtain ⟨n, tail⟩ := p
        have hlen := (readOccurrence_sizes hs ha).2
        by_cases hn : n ≤ cap
        · let r : Fin (cap + 1) := ⟨n, by omega⟩
          have ha' : boundedFieldReply (arityTarget (PostLabel := PostLabel) (k := cap) sym) 0 afterSymbol =
              some ((occurrenceRoute sym r (scopeReadEntry n), occurrenceEmbed r (emptyCountdown n)), tail) := by
            rw [boundedFieldReply_zero _ ha]
            simp [arityTarget, r, hn]
          rw [ha'] at arity
          dsimp only at arity
          have localRun := occurrenceLocalDispatch_runs B number rel symbols post pass fail sym r tail
          dsimp only at localRun
          have heq : readOccurrence B number rel symbols input =
              readOccurrenceBody B number rel symbols i n tail := by
            simp [readOccurrence, readOccurrenceBody, hs, ha, hn, cap, Bind.bind]
          rw [heq]
          have hlocal : (3 * n + 1) * (tail.length + 1) ≤
              (3 * cap + 1) * (input.length + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          have htotal : input.length + 1 + (afterSymbol.length + 1) +
              ((3 * r.val + 1) * (tail.length + 1) + 3) + 1 ≤ limit := by
            simp only [limit, Nat.add_mul, r, Nat.one_mul] at hlocal ⊢
            omega
          cases hb : readOccurrenceBody B number rel symbols i n tail with
          | none =>
            change readOccurrenceBody B number rel symbols sym.val r.val tail = none at hb
            rw [hb] at localRun
            obtain ⟨finish, hf, run⟩ := localRun
            exact toReject hf ((head.append arity).append run) htotal
          | some p =>
            obtain ⟨table, rest⟩ := p
            change readOccurrenceBody B number rel symbols sym.val r.val tail = some (table, rest) at hb
            rw [hb] at localRun
            obtain ⟨reg, run⟩ := localRun
            exact ((((head.append arity).append run).append
              (hadd true (occurrenceEmbed r reg) (occurrenceOutputStock table rest))).mono htotal)
        · have ha' : boundedFieldReply (arityTarget (PostLabel := PostLabel) (k := cap) sym) 0 afterSymbol = none := by
            rw [boundedFieldReply_zero _ ha, dite_eq_right (by omega)]
          rw [ha'] at arity
          obtain ⟨finish, hf, run⟩ := arity
          have hx : readOccurrence B number rel symbols input = none := by
            simp [readOccurrence, hs, ha, cap] at hn ⊢
            simp [hn]
          rw [hx]
          exact toReject hf (head.append run) (by omega)
    · have hs' : boundedFieldReply (symbolTarget (PostLabel := PostLabel) (k := cap) (c := C))
          (0 : Fin (C + 1)) input = none := by
        rw [boundedFieldReply_zero _ hs]
        split
        · simp [symbolTarget, hi]
        · rfl
      rw [hs'] at head
      obtain ⟨finish, hf, run⟩ := head
      rw [readOccurrence_badSymbol B number rel symbols i afterSymbol input hs (by omega)]
      exact toReject hf run (by omega)

end ExternalStreamCompilation

end ExternalOccurrenceHeaderRuns


section OccurrenceRuntime

namespace ExternalStreamCompilation

open TimeModelSpec (Word polyTime optionalPair SymbolEnumeration maxArity)
open FrameWordScansSpec (Config ProgramRuns Runs compile)
open Turing
open ExplicitCSPTablesSpec (RelationData)
open Polynomial (C X)
open Function (update)

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def occurrencePostPorts (k : Nat) : Fin 4 ↪ OccurrencePort k :=
  ⟨fun i =>
    match i.val with
    | 0 => .source
    | 1 => .reversed
    | 2 => .buffer
    | _ => .output,
  fun i j he => by fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def occurrenceCleanup (k : Nat) : List (OccurrencePort k) :=
  (Finset.univ : Finset (OccurrencePort k)).toList

universe a b

variable {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (rel : RelationData B) (symbols : SymbolEnumeration L)

private def occurrenceMachine : FinTM2 where
  K := OccurrencePort (maxArity L)
  k₀ := .source
  k₁ := .output
  Γ := fun _ => Bool
  Λ := DispatchLabel (Fintype.card L.Symbol) (maxArity L) (PostLabel (OccurrencePort (maxArity L)))
  main := .symbol 0
  σ := DispatchRegister (maxArity L)
  initialState := .inl none
  m := dispatchOccurrenceCode B number rel symbols
    (compile (postCode (occurrencePostPorts (maxArity L)) (occurrenceCleanup (maxArity L))))
    .success (rejectEntry (occurrenceCleanup (maxArity L)))

private theorem occurrencePost_initial {k : Nat} (table tail : Word) :
    occurrenceOutputStock table tail =
      postStock (occurrencePostPorts k) tail table.reverse [] [] := by
  funext p
  cases p <;> rfl

private theorem occurrencePost_final {k : Nat} (result : Word) :
    postStock (occurrencePostPorts k) [] [] [] result = update (fun _ => []) .output result := by
  funext p
  cases p <;> rfl

/-- The complete occurrence parser is polytime on raw Boolean words,
including uniform rejection time for every malformed record. -/
theorem readOccurrenceTime :
    polyTime id optionalPair (readOccurrence B number rel symbols) := by
  classical
  let tm := occurrenceMachine B number rel symbols
  let k := maxArity L
  let ports := occurrencePostPorts k
  let cleanup := occurrenceCleanup k
  let post := postCode ports cleanup
  let stageTime : Polynomial Nat := C (3 * k + 3) * (X + 1) + C 4
  obtain ⟨writes, hstack⟩ := FrameWordScans.programStackSize tm
  let stageSpace : Polynomial Nat := X + C writes * stageTime
  refine FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (stageTime + C (cleanup.length + 3) * (stageSpace + 1) + C 6) ?_
  intro input
  let out := optionalPair (readOccurrence B number rel symbols input)
  let p := (3 * k + 3) * (input.length + 1) + 4
  let b := input.length + writes * p
  change ProgramRuns tm.m (initList tm (input.map id)) (haltList tm (out.map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  have heval : stageTime.eval input.length = p := by
    simp [stageTime, p]
  have hspace : stageSpace.eval input.length = b := by
    simp [stageSpace, b, heval]
  rw [heval, hspace]
  have hin : initList tm input =
      ⟨some (.symbol (PostLabel := PostLabel (OccurrencePort k)) 0), .inl none, occurrenceInputStock input⟩ := by
    unfold initList occurrenceInputStock
    congr 1
    funext j
    change OccurrencePort k at j
    cases j <;> rfl
  have hout (bits : Word) :
      haltList tm bits = ⟨none, .inl none, update (fun _ => []) OccurrencePort.output bits⟩ := by
    unfold haltList
    congr 1
    funext j
    change OccurrencePort k at j
    cases j <;> rfl
  have bound (q : tm.Cfg) (hr : ProgramRuns tm.m (initList tm input) q p) (j : tm.K) :
      (q.stk j).length ≤ b := by
    refine (hstack hr j).trans ?_
    have hb : ((initList tm input).stk j).length ≤ input.length := by
      rw [hin]
      change (occurrenceInputStock input j).length ≤ input.length
      change OccurrencePort k at j
      cases j <;> simp [occurrenceInputStock]
    exact Nat.add_le_add_right hb _
  have toDone {s f : Config (OccurrencePort k) (PostLabel (OccurrencePort k))} {n : Nat}
      (hf : f.l.isSome = true) (hr : Runs post s f n) :
      ProgramRuns tm.m (liftOccurrenceConfig .post .inl s) (liftOccurrenceConfig .post .inl f) n := by
    apply liftOccurrence_run (compile post) tm.m .post .inl bitView (fun _ => rfl)
      (fun _ _ => rfl) hf hr
  have last (bits : Word) (reg : Option Bool) :
      ProgramRuns tm.m
        ⟨some (.post .done), .inl reg, update (fun _ => []) OccurrencePort.output bits⟩
        (haltList tm bits) 1 := by
    rw [hout]
    exact ProgramRuns.one rfl
  have prefixRun := dispatchOccurrence_runs B number rel symbols (compile post)
    PostLabel.success (rejectEntry cleanup) input
  dsimp only at prefixRun
  cases hread : readOccurrence B number rel symbols input with
  | none =>
    rw [hread] at prefixRun
    obtain ⟨stock, run⟩ := prefixRun
    have checked : ProgramRuns tm.m (initList tm input)
        ⟨some (.post (rejectEntry cleanup)), .inl none, stock⟩ p := by
      rw [hin]
      exact run
    have hsize (j : OccurrencePort k) : (stock j).length ≤ b := bound _ checked j
    obtain ⟨reg, clean⟩ := postReject_runs ports cleanup (Finset.nodup_toList _)
      (fun j => by simp [cleanup, occurrenceCleanup]) stock none b hsize
    have done := toDone rfl clean
    change ProgramRuns tm.m ⟨some (.post (rejectEntry cleanup)), .inl none, stock⟩
      ⟨some (.post .done), .inl reg, fun _ => []⟩ _ at done
    have stop : ProgramRuns tm.m
        ⟨some (.post .done), .inl reg, fun _ => []⟩ (haltList tm []) 1 := by
      have hnone : haltList tm [] = ⟨none, .inl none, fun _ => []⟩ := by
        unfold haltList
        congr 1
        funext j
        change OccurrencePort k at j
        cases j <;> rfl
      rw [hnone]
      exact ProgramRuns.one rfl
    have hout' : out = [] := by
      change optionalPair (readOccurrence B number rel symbols input) = []
      rw [hread]
      rfl
    rw [hout']
    refine ((checked.append done).append stop).mono ?_
    have time := Nat.mul_le_mul_right (b + 1) (show cleanup.length ≤ cleanup.length + 3 by omega)
    omega
  | some z =>
    obtain ⟨table, tail⟩ := z
    rw [hread] at prefixRun
    have checked : ProgramRuns tm.m (initList tm input)
        ⟨some (.post .success), .inl none, occurrenceOutputStock table tail⟩ p := by
      rw [hin]
      exact prefixRun
    have htable : table.length ≤ b := by
      have h := bound _ checked OccurrencePort.reversed
      simpa [occurrenceOutputStock] using h
    have htail : tail.length ≤ b := by
      have h := bound _ checked OccurrencePort.source
      simpa [occurrenceOutputStock, occurrenceInputStock] using h
    have done := toDone rfl (postSuccess_runs ports cleanup table tail)
    change ProgramRuns tm.m ⟨some (.post .success), .inl none, postStock ports tail table.reverse [] []⟩
      ⟨some (.post .done), .inl none, postStock ports [] [] [] (optionalPair (some (table, tail)))⟩ _ at done
    dsimp only [ports] at done
    rw [← occurrencePost_initial table tail, occurrencePost_final] at done
    have hout' : out = optionalPair (some (table, tail)) := by simp [out, hread]
    rw [hout']
    refine ((checked.append done).append (last _ none)).mono ?_
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

end

end ExternalStreamCompilation

end OccurrenceRuntime


section OrderedScope

open TimeModelSpec (Word unary)
open FrameWordScansSpec (ProgramRuns)
open Turing
open Function (update)

namespace ExternalStreamCompilation

variable {K Label : Type} [DecidableEq K] {r : Nat}

def scopeOrdered (r : Nat) (earlier : Fin r → Finset (Fin r)) : Bool :=
  decide (∀ i j : Fin r, i < j → i ∈ earlier j)

theorem scopeOrdered_correct (values : Fin r → Nat) :
    scopeOrdered r (precedes values) = true ↔ (List.ofFn values).Pairwise (· < ·) := by
  have h (i j : Fin r) : i ∈ precedes values j ↔ values i < values j := by
    change i ∈ Finset.univ.filter (fun v => values v < values j) ↔ _
    simp
  simp [scopeOrdered, h, List.pairwise_ofFn]

def checkScopeOrder (accept reject : Label) : CountdownStatement K Label r :=
  TM2.Stmt.branch (fun state => scopeOrdered r state.earlier)
    (TM2.Stmt.goto fun _ => accept) (TM2.Stmt.goto fun _ => reject)

/-- Test strict increase of the raw global identifiers and preserve the saved
copy of each identifier. In particular a repeated identifier is rejected. -/
theorem readOrderedScope_runs (code : Label → CountdownStatement K Label r)
    (src : K) (clock copy : Fin r ↪ K)
    (hsc : ∀ i, src ≠ clock i) (hsp : ∀ i, src ≠ copy i)
    (hcp : ∀ i j, clock i ≠ copy j)
    (entry : Fin r → Label) (loop decideOrder accept reject : Label)
    (hs : ScopeReadSchedule code src clock copy entry loop reject (List.finRange r))
    (hloop : code loop = countdown clock loop decideOrder)
    (horder : code decideOrder = checkScopeOrder accept reject)
    (values : Fin r → Nat) (tail : Word) (stock : K → Word)
    (hc : ∀ i, stock (clock i) = []) (hp : ∀ i, stock (copy i) = [])
    (bound : Nat) (hb : ∀ i, values i ≤ bound) :
    let afterRead := update (saveScopeValues clock copy values (List.finRange r) stock) src tail
    let afterCount := fun k => if ∃ i, clock i = k then [] else afterRead k
    ProgramRuns code
      ⟨some (scopeReadLabel entry loop (List.finRange r)), emptyCountdown r,
        update stock src ((List.ofFn values).flatMap unary ++ tail)⟩
      ⟨some (if (List.ofFn values).Pairwise (· < ·) then accept else reject),
        ⟨Finset.univ, ∅, precedes values⟩, afterCount⟩
      ((List.ofFn fun i => values i + 1).sum + (bound + 1) + 1) := by
  intro afterRead afterCount
  have hread := readScopeAndCountdown_runs code src clock copy hsc hsp hcp entry loop decideOrder reject
    hs hloop values tail stock hc hp bound hb
  let state : CountdownState r := ⟨Finset.univ, ∅, precedes values⟩
  have htest : ProgramRuns code ⟨some decideOrder, state, afterCount⟩
      ⟨some (if (List.ofFn values).Pairwise (· < ·) then accept else reject), state, afterCount⟩ 1 := by
    apply ProgramRuns.one
    change some (TM2.stepAux (code decideOrder) state afterCount) = _
    rw [horder]
    simp [TM2.stepAux, checkScopeOrder, state, scopeOrdered_correct]
    split <;> simp_all
  exact hread.append htest

end ExternalStreamCompilation
end OrderedScope


section ExternalBoundary

open TimeModelSpec (Word polyTime SymbolEnumeration maxArity)
open ExplicitCSPTablesSpec (RelationData)

theorem externalFrameTime {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) :
    FrameEncodingSpec.RetainingTime (externalFrame B number w rel symbols) :=
  ExternalStreamCompilation.externalTime_of_stream B number rel symbols w
    (ExternalStreamCompilation.convertStreamTablesTime B number rel symbols
      (ExternalStreamCompilation.readOccurrenceTime B number rel symbols))

theorem initialFrameTime_of_normalize {L : Signature.{v}} (B : Template.{v,u} L)
    [LinearOrder B.Carrier] (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (symbols : SymbolEnumeration L) (h : polyTime id id (normalizeFrame number w (maxArity L))) :
    FrameEncodingSpec.RetainingTime (initialFrame B number w rel symbols) :=
  ExternalStreamCompilation.initialTime_of_external B number rel symbols w
    (externalFrameTime B number w rel symbols) (RetainedPair.retain h)

end ExternalBoundary


namespace CountedRecords

open TimeModelSpec (Word unary polyTime separatePair optionalPair)
open FrameEncodingSpec FiniteDecisionSpec
open FrameWordScansSpec (writeCounted readWhole)

private def deduplicated (input : Word) : Option Word :=
  (readWhole input).map (writeCounted ∘ List.dedup)

/-- Keep the last occurrence of each marked record and emit the count
followed by the payloads in the surviving list order. -/
def dedupFlatten (input : Word) : Word :=
  ((deduplicated input).map flatten).getD []

theorem dedupFlattenTime : polyTime id id dedupFlatten := by
  have h : RetainingTime (FrameWordScansSpec.reply ∘ deduplicated) := FrameWordScans.dedupTime
  have h₁ : polyTime id FrameWordScansSpec.reply deduplicated :=
    RetainedPair.reencode (ea := (id : Word → Word)) (eb := (id : Word → Word))
      (f := FrameWordScansSpec.reply ∘ deduplicated) (id : Word → Word)
      (fun _ => rfl) (fun _ => rfl) (RetainedPair.forget h)
  have h₂raw := RetainedPair.runOptional (ea := (id : Word → Word)) (eb := id) flattenTime
  have h₂ : polyTime FrameWordScansSpec.reply id (fun p : Option Word => (p.map flatten).getD []) :=
    RetainedPair.reencode id (fun x => by cases x <;> rfl) (fun _ => rfl) h₂raw
  exact FrameWordScans.polyTime_comp h₁ h₂

theorem dedupFlatten_writeCounted (xs : List Word) :
    dedupFlatten (writeCounted xs) = true :: unary xs.dedup.length ++ xs.dedup.flatten := by
  have h := FrameWordScans.codec.1 xs []
  rw [List.append_nil] at h
  simp [dedupFlatten, deduplicated, readWhole, h, flatten_writeCounted]

end CountedRecords

namespace RecordNormalization

open TimeModelSpec (Word unary polyTime separatePair optionalPair)
open FrameEncodingSpec FiniteDecisionSpec
open FrameWordScansSpec (writeCounted)
open CountedRecords (dedupFlatten dedupFlattenTime dedupFlatten_writeCounted)

set_option backward.isDefEq.respectTransparency false

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

/-- The local scan emits normalized nonfull tables in marked form so they
can be deduplicated by ordinary word comparison. The copied domains remain
in precisely their original order. -/
noncomputable def normalizedInspectionWords (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) : Option (Word × Word) := do
  let R ← FrameEncodingSpec.readRecord input
  if R.domains.any List.isEmpty then none else
    let ts ← inspectRecord number w k R
    let normalized ← ts.mapM TableInspection.normalized
    let tables := normalized.filterMap (fun (full, T, _) => if full then none else some T)
    some (true :: writeList (writeList unary) R.domains, writeCounted (tables.map writeTable))

private theorem writeTable_injective : Function.Injective writeTable := by
  intro P Q h
  have hp : readTable (writeTable P) = some (P, []) := readTable_exact.mpr (List.append_nil _).symm
  have hq : readTable (writeTable Q) = some (Q, []) := readTable_exact.mpr (List.append_nil _).symm
  rw [h, hq] at hp
  exact (congrArg Prod.fst (Option.some.inj hp)).symm

def normalizedBody (p : Word × Word) : Word :=
  p.1 ++ (RetainedPair.nextArgument true (dedupFlatten p.2)).getD []

theorem normalizedBody_agrees (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) :
    ((normalizedInspectionWords number w k input).map normalizedBody).getD [] =
      normalizeFrame number w k input := by
  rw [← normalizeRecord_word (w := w) number k input]
  change _ = frameReply (((FrameEncodingSpec.readRecord input).bind
    (normalizeRecord number w k)).map FrameEncodingSpec.writeRecord)
  unfold normalizedInspectionWords
  cases hr : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold normalizeRecord
    cases hi : inspectRecord number w k R with
    | none =>
      cases R.domains.any List.isEmpty <;> simp [frameReply]
    | some ts =>
      cases hd : R.domains.any List.isEmpty with
      | true => simp [normalizeInspections, hd, frameReply]
      | false =>
        cases hn : ts.mapM TableInspection.normalized with
        | none =>
          simp [normalizeInspections, hd, hn, frameReply, Option.bind_eq_bind]
        | some ns =>
          let tables := ns.filterMap (fun (full, T, _) => if full then none else some T)
          have h := dedupFlatten_writeCounted (tables.map writeTable)
          rw [List.dedup_map_of_injective writeTable_injective] at h
          simp only [normalizeInspections, hd, Bool.false_eq_true, ite_false, Option.bind_some, hn,
            Option.bind_eq_bind, Option.map_some, Option.getD_some, frameReply]
          change normalizedBody (true :: writeList (writeList unary) R.domains,
            writeCounted (tables.map writeTable)) =
              true :: writeRecord ⟨R.domains, tables.dedup⟩
          unfold normalizedBody
          rw [h]
          simp [RetainedPair.nextArgument, FrameEncodingSpec.writeRecord, writeList,
            List.flatMap_def, List.append_assoc]

/-- The timed marked-output scan suffices for normalization once the output
deduplication, flattening, concatenation, and caller copy are charged. -/
theorem normalizeTime_of_inspection (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat)
    (join : polyTime separatePair id (fun p : Word × Word => p.1 ++ p.2))
    (scan : polyTime id optionalPair (normalizedInspectionWords number w k)) :
    RetainingTime (normalizeFrame number w k) := by
  let body := fun x : Word => (RetainedPair.nextArgument true (dedupFlatten x)).getD []
  have hbody : polyTime id id body := by
    have hid : polyTime (id : Word → Word) id id :=
      FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
    have hs := FrameWordScans.polyTime_comp RetainedPair.duplicateTime
      (FrameWordScans.polyTime_comp (RetainedPair.mapRight true hid) RetainedPair.secondTime)
    have ht : polyTime (id : Word → Word) id (fun x => (RetainedPair.nextArgument true x).getD []) := by
      simpa only [Function.comp_def, Option.map_id, id_eq] using hs
    exact FrameWordScans.polyTime_comp dedupFlattenTime ht
  have hpair : polyTime separatePair separatePair
      (fun p : Word × Word => (p.1, body p.2)) := by
    simpa only [RetainedPair.nextArgument, Bool.false_eq_true, ite_false, Option.map_some,
      Option.getD_some] using RetainedPair.mapRight false hbody
  have hfun : polyTime separatePair id normalizedBody :=
    FrameWordScans.polyTime_comp hpair join
  have hx := RetainedPair.runOptional hfun
  have hopt : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map normalizedBody).getD []) :=
    RetainedPair.reencode id (fun x => by cases x <;> rfl) (fun _ => rfl) hx
  have hr := FrameWordScans.polyTime_comp scan hopt
  have hraw : polyTime id id (fun input : Word =>
      ((normalizedInspectionWords number w k input).map normalizedBody).getD []) := hr
  have hfinished : polyTime id id (normalizeFrame number w k) :=
    RetainedPair.reencode (ea := (id : Word → Word)) (eb := (id : Word → Word))
      (f := fun input : Word => ((normalizedInspectionWords number w k input).map normalizedBody).getD [])
      (id : Word → Word) (fun _ => rfl)
      (fun input => (normalizedBody_agrees number w k input).symm) hraw
  exact RetainedPair.retain hfinished

end RecordNormalization


section TableScan

open TimeModelSpec (Word polyTime unary separatePair pairWords readList)
open FrameWordScansSpec (readSeparatePair)
open Polynomial (C X)

namespace TableScan

/-- A loop state stores the unchanged domain dictionary, accumulated
length-delimited inspections, and the unread raw table words. -/
def state (store written remaining : Word) : Word :=
  true :: separatePair (store, separatePair (written, remaining))

def readState : Word → Option (Word × Word × Word)
  | true :: input => do
    let (store, payload) ← readSeparatePair input
    let (written, remaining) ← readSeparatePair payload
    some (store, written, remaining)
  | _ => none

theorem state_decode (store written remaining : Word) :
    readState (state store written remaining) = some (store, written, remaining) := by
  have h₁ := (FrameWordScans.separatePairCodec _ _ _).mpr
    (rfl : separatePair (store, separatePair (written, remaining)) = _)
  have h₂ := (FrameWordScans.separatePairCodec _ _ _).mpr (rfl : separatePair (written, remaining) = _)
  simp only [state, readState, Option.bind_eq_bind, h₁, Option.bind_some, h₂]

theorem state_exact {input store written remaining : Word}
    (h : readState input = some (store, written, remaining)) :
    input = state store written remaining := by
  cases input with
  | nil => contradiction
  | cons bit tail =>
    cases bit
    · contradiction
    · unfold readState at h
      obtain ⟨⟨store', payload⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨written', remaining'⟩, h₂, he⟩ := Option.bind_eq_some_iff.mp h
      change some (store', written', remaining') = some (store, written, remaining) at he
      cases he
      rw [(FrameWordScans.separatePairCodec _ _ _).mp h₁,
        (FrameWordScans.separatePairCodec _ _ _).mp h₂, state]

theorem state_length (store written remaining : Word) :
    (state store written remaining).length = 2 * store.length + 2 * written.length + remaining.length + 3 := by
  simp only [state, List.length_cons, TopicsUA.CSP.separatePair_length]
  omega

/-- The supplied one-table reader inspects the next table using the unchanged
store. Its result is length-delimited before it is appended to the output. -/
def step (readOne : Word → Word → Option (Word × Word)) (input : Word) : Word :=
  (do
    let (store, written, remaining) ← readState input
    let (report, tail) ← readOne store remaining
    some (state store (written ++ pairWords report []) tail)).getD []

@[simp] theorem step_empty (readOne : Word → Word → Option (Word × Word)) :
    step readOne [] = [] := rfl

theorem step_state (readOne : Word → Word → Option (Word × Word)) (store written remaining : Word) :
    step readOne (state store written remaining) =
      ((readOne store remaining).map (fun (report, tail) => state store (written ++ pairWords report []) tail)).getD [] := by
  unfold step
  simp only [state_decode, Option.bind_eq_bind, Option.bind_some]
  cases readOne store remaining with
  | none => rfl
  | some p => cases p; rfl

theorem iterate_state (readOne : Word → Word → Option (Word × Word)) (n : Nat)
    (store written remaining : Word) :
    (step readOne)^[n] (state store written remaining) =
      ((readList (readOne store) n remaining).map (fun (reports, tail) =>
        state store (written ++ reports.flatMap (fun report => pairWords report [])) tail)).getD [] := by
  induction n generalizing written remaining with
  | zero => simp [readList]
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_state]
    cases hp : readOne store remaining with
    | none =>
      simp only [Option.map_none, Option.getD_none, Function.iterate_fixed (step_empty readOne)]
      simp [readList, hp]
    | some p =>
      obtain ⟨report, tail⟩ := p
      simp only [Option.map_some, Option.getD_some]
      rw [ih]
      cases ht : readList (readOne store) n tail with
      | none => simp [readList, hp, ht]
      | some q =>
        obtain ⟨reports, rest⟩ := q
        simp [readList, hp, ht, List.append_assoc]

private theorem output_size (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (store : Word) (n : Nat) (input : Word) (reports : List Word) (tail : Word)
    (h : readList (readOne store) n input = some (reports, tail)) :
    tail.length ≤ input.length ∧
      (reports.flatMap (fun report => pairWords report [])).length ≤
        n * (2 * (c * (store.length + input.length + 1)) + 1) := by
  induction n generalizing input reports tail with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    cases h
    simp
  | succ n ih =>
    change ((readOne store input).bind fun p =>
      (readList (readOne store) n p.2).bind fun q => some (p.1 :: q.1, q.2)) =
      some (reports, tail) at h
    obtain ⟨⟨report, rest⟩, hfirst, hmore⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, ending⟩, hn, he⟩ := Option.bind_eq_some_iff.mp hmore
    have he := Option.some.inj he
    change (report :: out, ending) = (reports, tail) at he
    rcases Prod.mk.inj he with ⟨rfl, rfl⟩
    obtain ⟨hrest, hreport⟩ := hbound store input report rest hfirst
    obtain ⟨htail, hout⟩ := ih rest out ending hn
    refine ⟨htail.trans hrest, ?_⟩
    simp only [List.flatMap_cons, List.length_append, TopicsUA.CSP.pairWords_length,
      List.length_nil, Nat.add_zero]
    rw [Nat.succ_mul n]
    have hm := Nat.mul_le_mul_left c (show store.length + rest.length + 1 ≤
      store.length + input.length + 1 by omega)
    have hmul := Nat.mul_le_mul_left n (show 2 * (c * (store.length + rest.length + 1)) + 1 ≤
      2 * (c * (store.length + input.length + 1)) + 1 by omega)
    omega

/-- Every iteration is charged for the unchanged domain store, the shrinking
raw input and the accumulated inspection records. The scan is polynomial
whenever the checked one-table transducer obeys the stated local size bound. -/
theorem iterateTime (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hstep : polyTime id id (step readOne)) :
    polyTime CountedWordLoop.encode id (fun p => (step readOne)^[p.1] p.2) := by
  let size : Polynomial Nat := C 5 * X + C 3 + C 2 * X * (C (4 * c) * X + C (2 * c + 1))
  apply CountedWordLoop.iterateTime hstep size
  intro n input i hi
  let s := (CountedWordLoop.encode (n, input)).length
  have hn : n ≤ s := by simp [s, CountedWordLoop.encode, CountedWordLoop.encodeWith, unary]
  have hinput : input.length ≤ s := by
    simp [s, CountedWordLoop.encode, CountedWordLoop.encodeWith, unary]
    omega
  have budget : size.eval s = 5 * s + 3 + 2 * s * (4 * c * s + (2 * c + 1)) := by
    simp [size]
  rw [budget]
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ i =>
    cases hs : readState input with
    | none =>
      have h : step readOne input = [] := by simp [step, hs]
      rw [Function.iterate_succ_apply, h, Function.iterate_fixed (step_empty readOne)]
      exact Nat.zero_le _
    | some p =>
      obtain ⟨store, written, remaining⟩ := p
      have he : input = state store written remaining := state_exact hs
      have hlen := hinput
      rw [he, state_length] at hlen
      change ((step readOne)^[i+1] input).length ≤ _
      rw [he, iterate_state]
      cases hl : readList (readOne store) (i + 1) remaining with
      | none => exact Nat.zero_le _
      | some p =>
        obtain ⟨reports, tail⟩ := p
        simp only [Option.map_some, Option.getD_some, state_length]
        obtain ⟨htail, hout⟩ := output_size readOne c hbound store (i + 1) remaining reports tail hl
        have hlocal := Nat.mul_le_mul_left c (show store.length + remaining.length + 1 ≤ s by omega)
        have hper : 2 * (c * (store.length + remaining.length + 1)) + 1 ≤ 4 * c * s + (2 * c + 1) := by
          rw [Nat.mul_assoc 4 c s]
          omega
        have hall := Nat.mul_le_mul_left (i + 1) hper
        have hitems := Nat.mul_le_mul_right (4 * c * s + (2 * c + 1)) (show i + 1 ≤ s by omega)
        have hacc := hout.trans (hall.trans hitems)
        simp only [List.length_append]
        rw [Nat.mul_assoc 2 s]
        omega

end TableScan
end TableScan


namespace DomainHeader

open TimeModelSpec (Word unary readUnary polyTime)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile unaryNext skipUnary_runs transfer_runs)
open Turing
open Function (update)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

/-- Drop the unary maximum and total from the domain summary, leaving the
encoded domain store intact. A missing unary delimiter gives an empty word. -/
def dropCounts (input : Word) : Word :=
  (((readUnary input).bind fun (_, tail) => readUnary tail).map Prod.snd).getD []

private inductive DropPort
  | source | buffer | output
  deriving DecidableEq, Fintype

private inductive DropStage
  | maximum | total | reverse | restore | halt
  deriving Fintype

private def dropCode : DropStage → Instruction DropPort DropStage
  | .maximum => .pop .source (unaryNext .maximum .total .halt)
  | .total => .pop .source (unaryNext .total .reverse .halt)
  | .reverse => .transfer .source .buffer (by decide) .restore
  | .restore => .transfer .buffer .output (by decide) .halt
  | .halt => .stop

private def dropStock (source buffer output : Word) : DropPort → Word
  | .source => source
  | .buffer => buffer
  | .output => output

@[local simp] private theorem updateDropSource (s b o x : Word) :
    update (dropStock s b o) DropPort.source x = dropStock x b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updateDropBuffer (s b o x : Word) :
    update (dropStock s b o) DropPort.buffer x = dropStock s x o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updateDropOutput (s b o x : Word) :
    update (dropStock s b o) DropPort.output x = dropStock s b x := by
  funext p; cases p <;> rfl

private theorem dropEnd (input : Word) :
    Runs dropCode ⟨some .reverse, some false, dropStock input [] []⟩
      ⟨none, none, dropStock [] [] input⟩ (2 * input.length + 3) := by
  have reverse : ExactRuns dropCode ⟨some .reverse, some false, dropStock input [] []⟩
      ⟨some .restore, none, dropStock [] input.reverse []⟩ (input.length + 1) := by
    simpa [dropStock] using transfer_runs dropCode DropStage.reverse DropStage.restore
      DropPort.source DropPort.buffer (by decide) rfl (dropStock input [] []) (some false)
  have restore : ExactRuns dropCode ⟨some .restore, none, dropStock [] input.reverse []⟩
      ⟨some .halt, none, dropStock [] [] input⟩ (input.length + 1) := by
    simpa [dropStock] using transfer_runs dropCode DropStage.restore DropStage.halt
      DropPort.buffer DropPort.output (by decide) rfl (dropStock [] input.reverse []) none
  have halt : ExactRuns dropCode ⟨some .halt, none, dropStock [] [] input⟩
      ⟨none, none, dropStock [] [] input⟩ 1 := ExactRuns.one rfl
  exact ((reverse.append restore).append halt).bounded (by omega)

private theorem dropRuns (input : Word) :
    Runs dropCode ⟨some .maximum, none, dropStock input [] []⟩
      ⟨none, none, dropStock [] [] (dropCounts input)⟩ (3 * input.length + 5) := by
  have halt : ExactRuns dropCode ⟨some .halt, none, dropStock [] [] []⟩
      ⟨none, none, dropStock [] [] []⟩ 1 := ExactRuns.one rfl
  have first := skipUnary_runs dropCode DropPort.source DropStage.maximum DropStage.total
    DropStage.halt rfl (dropStock [] [] []) none input
  cases h : readUnary input with
  | none =>
    simp only [h, updateDropSource] at first
    simp only [dropCounts, h, Option.bind_none, Option.map_none, Option.getD_none]
    exact (first.append halt).bounded (by omega)
  | some q =>
    obtain ⟨a, tail⟩ := q
    simp only [h, updateDropSource] at first
    have hsize : input.length = a + 1 + tail.length := by
      rw [readUnary_exact.mp h]
      simp [unary]
      omega
    have second := skipUnary_runs dropCode DropPort.source DropStage.total DropStage.reverse
      DropStage.halt rfl (dropStock [] [] []) (some false) tail
    simp only [dropCounts, h, Option.bind_some]
    cases ht : readUnary tail with
    | none =>
      simp only [ht, updateDropSource] at second
      exact ((first.append second).append halt).bounded (by omega)
    | some q =>
      obtain ⟨b, rest⟩ := q
      simp only [ht, updateDropSource] at second
      have hsize' : tail.length = b + 1 + rest.length := by
        rw [readUnary_exact.mp ht]
        simp [unary]
        omega
      exact ((first.append second).bounded le_rfl |>.append (dropEnd rest)).mono (by omega)

/-- Preserve the whole encoded domain store while discarding the two
statistics. The finite-state scanner is linear even if a delimiter is absent. -/
theorem dropCountsTime : polyTime id id dropCounts := by
  let p : Polynomial Nat := 3 * Polynomial.X + 5
  apply FrameWordScansSpec.words_polyTime_of_runs dropCode .source .output .maximum p
  intro input
  have hi : initList (FrameWordScansSpec.machine dropCode .source .output .maximum) input =
      (⟨some .maximum, none, dropStock input [] []⟩ : Config DropPort DropStage) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList (FrameWordScansSpec.machine dropCode .source .output .maximum) (dropCounts input) =
      (⟨none, none, dropStock [] [] (dropCounts input)⟩ : Config DropPort DropStage) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  rw [hi, ho]
  simpa [p] using dropRuns input

theorem dropCounts_encode (ds : List (List Nat)) :
    dropCounts (encode ds) = FrameWordScansSpec.writeCounted (ds.map (FrameEncodingSpec.writeList unary)) := by
  unfold encode dropCounts
  rw [List.append_assoc, readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  rfl

end DomainHeader


section ScopeOrderTime

namespace ExternalStreamCompilation

open TimeModelSpec (Word polyTime unary decisionBit)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec (Config Instruction ProgramRuns Runs compile clears clear_runs)
open Polynomial (C X)
open Turing
open Function (update)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

noncomputable section

/-- The bounded counted scope has its global ordinals in strictly increasing order. -/
def validScope (k : Nat) (scope : List Nat) : Bool :=
  decide (scope.length ≤ k ∧ scope.Pairwise (· < ·))

private def orderedCode {k : Nat} (r : Fin (k + 1)) :
    OccurrenceLabel r.val → CountdownStatement (OccurrencePort k) (OccurrenceLabel r.val) r.val
  | .emit => checkScopeOrder .proceed .reject
  | label => occurrenceCode .source .reversed (clockPorts r) (copyPorts r) (fun _ => none) label

private theorem orderedSchedule {k : Nat} (r : Fin (k + 1)) (n : Nat) :
    ScopeReadSchedule (orderedCode r) .source (clockPorts r) (copyPorts r) .read
      .count .reject ((List.finRange r.val).drop n) := by
  by_cases hn : n < r.val
  · have hlen : n < (List.finRange r.val).length := by simpa
    rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange, ScopeReadSchedule]
    refine ⟨rfl, orderedSchedule r (n + 1)⟩
  · have hlen : (List.finRange r.val).length ≤ n := by simpa using Nat.le_of_not_gt hn
    simp [ScopeReadSchedule, List.drop_eq_nil_of_le hlen]
termination_by r.val - n
decreasing_by omega

private inductive OrderLabel (k : Nat)
  | length (r : Fin (k + 1))
  | localRun (q : Σ r : Fin (k + 1), OccurrenceLabel r.val)
  | yield (ok : Bool)
  | clean (ok : Bool) (p : PostLabel (OccurrencePort k))
  deriving Fintype

private def orderRoute {k : Nat} (r : Fin (k + 1)) : OccurrenceLabel r.val → OrderLabel k
  | .proceed => .yield true
  | .reject => .yield false
  | q => .localRun ⟨r, q⟩

private def scopeTarget {k : Nat} (r : Fin (k + 1)) :
    Option (OrderLabel k × DispatchRegister k) :=
  some (orderRoute r (scopeReadEntry r.val), occurrenceEmbed r (emptyCountdown r.val))

private def orderPostCode (k : Nat) (ok : Bool) :
    PostLabel (OccurrencePort k) → Instruction (OccurrencePort k) (PostLabel (OccurrencePort k))
  | .done => .push .output ok .reply
  | .reply => .stop
  | label => postCode (occurrencePostPorts k) (occurrenceCleanup k) label

private def orderCode (k : Nat) : OrderLabel k →
    TM2.Stmt (fun _ : OccurrencePort k => Bool) (OrderLabel k) (DispatchRegister k)
  | .length r => readBoundedField .source .length (.yield false) scopeTarget r
  | .localRun ⟨r, q⟩ =>
      liftOccurrenceControl (orderRoute r) (occurrenceEmbed r) (occurrenceView r)
        (orderedCode r q)
  | .yield ok => .load (fun _ => .inl none) (.goto fun _ => .clean ok (rejectEntry (occurrenceCleanup k)))
  | .clean ok part =>
      liftOccurrenceControl (.clean ok) Sum.inl bitView (compile (orderPostCode k ok) part)

private def orderMachine (k : Nat) : FinTM2 where
  K := OccurrencePort k
  k₀ := .source
  k₁ := .output
  Γ := fun _ => Bool
  Λ := OrderLabel k
  main := .length 0
  σ := DispatchRegister k
  initialState := .inl none
  m := orderCode k

private theorem orderPrefix (k : Nat) (scope : List Nat) :
    ∃ stk, ProgramRuns (orderCode k)
      ⟨some (.length 0), .inl none, occurrenceInputStock (writeList unary scope)⟩
      ⟨some (.clean (validScope k scope) (rejectEntry (occurrenceCleanup k))), .inl none, stk⟩
      ((k + 4) * ((writeList unary scope).length + 1) + 3) := by
  let raw := scope.flatMap unary
  let input := writeList unary scope
  let blank : OccurrencePort k → Word := fun _ => []
  have hu : TimeModelSpec.readUnary input = some (scope.length, raw) := readUnary_exact.mpr rfl
  have hinit : update blank OccurrencePort.source input = occurrenceInputStock input := rfl
  have hread := readBoundedField_runs OccurrencePort.source OrderLabel.length
    (.yield false) scopeTarget (orderCode k) (fun _ => rfl) 0 input blank (Sum.inl none)
  rw [hinit] at hread
  by_cases hk : scope.length ≤ k
  · let r : Fin (k + 1) := ⟨scope.length, Nat.lt_succ_of_le hk⟩
    let values : Fin r.val → Nat := fun i => scope[i.val]
    have hvalues : List.ofFn values = scope := List.ofFn_getElem
    have hread' : ProgramRuns (orderCode k)
        ⟨some (.length 0), .inl none, occurrenceInputStock input⟩
        ⟨some (orderRoute r (scopeReadEntry r.val)), occurrenceEmbed r (emptyCountdown r.val),
          update blank OccurrencePort.source raw⟩ (input.length + 1) := by
      have hread_eq : boundedFieldReply (scopeTarget (k := k)) 0 input =
          some ((orderRoute r (scopeReadEntry r.val), occurrenceEmbed r (emptyCountdown r.val)), raw) := by
        unfold boundedFieldReply
        rw [hu]
        simp only [Bind.bind, Option.bind_some]
        have hval : (0 : Fin (k + 1)).val + scope.length = scope.length := by simp
        rw [hval]
        simp [hk, Nat.lt_succ_iff, scopeTarget, r]
      rw [hread_eq] at hread
      exact hread
    have hsrcClock (i : Fin r.val) : OccurrencePort.source ≠ clockPorts r i := by
      simp [clockPorts]
    have hsrcCopy (i : Fin r.val) : OccurrencePort.source ≠ copyPorts r i := by
      simp [copyPorts]
    have hdistinct (i j : Fin r.val) : clockPorts r i ≠ copyPorts r j := by
      simp [clockPorts, copyPorts]
    have hsize (i : Fin r.val) : values i ≤ input.length := by
      have hmem : values i ∈ scope := List.getElem_mem i.isLt
      have hsmall : (unary (values i)).length ≤ (scope.flatMap unary).length := by
        have hsum : ∀ xs : List Nat, values i ∈ xs →
            (unary (values i)).length ≤ (xs.flatMap unary).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.mem_cons, List.flatMap_cons, List.length_append]
            rintro (he | hm)
            · rw [← he]
              omega
            · have := ih hm
              omega
        exact hsum scope hmem
      simp [input, writeList, TimeModelSpec.unary] at hsmall ⊢
      omega
    have run := readOrderedScope_runs (orderedCode r) OccurrencePort.source
      (clockPorts r) (copyPorts r) hsrcClock hsrcCopy hdistinct
      OccurrenceLabel.read OccurrenceLabel.count OccurrenceLabel.emit
      OccurrenceLabel.proceed OccurrenceLabel.reject (by simpa using orderedSchedule r 0)
      rfl rfl values [] blank (fun _ => rfl) (fun _ => rfl) input.length hsize
    dsimp only at run
    rw [hvalues, List.append_nil] at run
    have hr := liftOccurrence_run (orderedCode r) (orderCode k) (orderRoute r) (occurrenceEmbed r)
      (occurrenceView r) (occurrenceView_embed r) ?_ ?_ run
    · have routed (q : Bool) :
          orderRoute r (if q then OccurrenceLabel.proceed else OccurrenceLabel.reject) =
            OrderLabel.yield q := by cases q <;> rfl
      have hroute :
          orderRoute r (if scope.Pairwise (· < ·) then OccurrenceLabel.proceed else OccurrenceLabel.reject) =
            OrderLabel.yield (validScope k scope) := by
        by_cases hs : scope.Pairwise (· < ·) <;> simp [orderRoute, validScope, hk, hs]
      simp only [liftOccurrenceConfig, Option.map_some, hroute, raw] at hr
      have guard (ok : Bool) (reg : DispatchRegister k) (stk : OccurrencePort k → Word) :
          ProgramRuns (orderCode k) ⟨some (.yield ok), reg, stk⟩
            ⟨some (.clean ok (rejectEntry (occurrenceCleanup k))), .inl none, stk⟩ 1 :=
        ProgramRuns.one rfl
      refine ⟨_, ((hread'.append hr).append (guard _ _ _)).mono ?_⟩
      have hsum : (List.ofFn fun i : Fin r.val => values i + 1).sum ≤
          k * (input.length + 1) := by
        have hmm := mapSum_le (List.finRange r.val) (fun i => values i + 1) (input.length + 1)
          (fun i _ => Nat.add_le_add_right (hsize i) 1)
        simp only [← List.ofFn_eq_map, List.length_finRange] at hmm
        exact hmm.trans (Nat.mul_le_mul_right _ hk)
      rw [Nat.add_mul]
      change input.length + 1 + ((List.ofFn fun i : Fin r.val => values i + 1).sum +
        (input.length + 1) + 1) + 1 ≤ k * (input.length + 1) + 4 * (input.length + 1) + 3
      omega
    · intro q hq
      cases q <;> first | rfl | exact (hq rfl).elim
    · split <;> rfl
  · have hh : boundedFieldReply (scopeTarget (k := k)) 0 input = none := by
      simp [boundedFieldReply, hu, Nat.zero_add, Nat.lt_succ_iff, hk]
    rw [hh] at hread
    obtain ⟨q, hl, hr⟩ := hread
    obtain ⟨lab, reg, stk⟩ := q
    have heq : lab = some (.yield false) := hl
    subst lab
    have step : ProgramRuns (orderCode k) ⟨some (.yield false), reg, stk⟩
        ⟨some (.clean false (rejectEntry (occurrenceCleanup k))), .inl none, stk⟩ 1 :=
      ProgramRuns.one rfl
    have eq : validScope k scope = false := by simp [validScope, hk]
    rw [eq]
    exact ⟨stk, (hr.append step).mono (by
      change input.length + 1 + 1 ≤ (k + 4) * (input.length + 1) + 3
      rw [Nat.add_mul]
      omega)⟩

theorem scopeOrderTime (k : Nat) : polyTime (writeList unary) decisionBit (validScope k) := by
  let tm := orderMachine k
  let p : Polynomial Nat := C (k + 4) * (X + 1) + C 3
  obtain ⟨writes, hstack⟩ := FrameWordScans.programStackSize tm
  let q : Polynomial Nat := X + C writes * p
  let clear := occurrenceCleanup k
  refine FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (p + C clear.length * (q + 1) + C 2) ?_
  intro scope
  let input := writeList unary scope
  let ok := validScope k scope
  let output := decisionBit ok
  let time := (k + 4) * (input.length + 1) + 3
  let size := input.length + writes * time
  change ProgramRuns tm.m (initList tm (input.map id)) (haltList tm (output.map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hp : p.eval input.length = time := by simp [p, time]
  have hq : q.eval input.length = size := by simp [q, size, hp]
  rw [hp, hq]
  have hi : initList tm input = ⟨some (.length 0), .inl none, occurrenceInputStock input⟩ := by
    unfold initList
    congr 1
    funext j
    cases j <;> simp [tm, orderMachine, occurrenceInputStock]
  have ho : haltList tm output = ⟨none, .inl none,
      update (fun _ => []) (.output : OccurrencePort k) output⟩ := by
    unfold haltList
    congr 1
    funext j
    cases j <;> simp [tm, orderMachine]
  obtain ⟨stk, hraw⟩ := orderPrefix k scope
  let stage := (⟨some (.clean ok (rejectEntry clear)), .inl none, stk⟩ : tm.Cfg)
  have hstart : ProgramRuns tm.m (initList tm input) stage time := by rw [hi]; exact hraw
  have hsize (j : OccurrencePort k) : (stk j).length ≤ size := by
    have hbound := hstack hstart j
    cases j <;> simp [stage, size, hi, occurrenceInputStock] at hbound ⊢ <;> omega
  have hnodup : clear.Nodup := Finset.nodup_toList _
  have hall (k' : OccurrencePort k) : k' ∈ clear := by simp [clear, occurrenceCleanup]
  let binary := orderPostCode k ok
  have hcl : clears binary .done (postCleanup clear) := by
    have hbase := post_cleanup (occurrencePostPorts k) clear hnodup
    have hsame (xs : List (OccurrencePort k)) :
        clears (postCode (occurrencePostPorts k) clear) .done (postCleanup xs) ↔
          clears binary .done (postCleanup xs) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        change (_ ∧ _) ↔ (_ ∧ _)
        exact and_congr Iff.rfl ih
    exact (hsame clear).mp hbase
  obtain ⟨reg, hrawClear⟩ := clear_runs binary PostLabel.done (postCleanup clear) hcl
    stk none size hsize
  have hmem : (postCleanup clear).map Prod.snd = clear := by
    simp [postCleanup, List.map_map, Function.comp_def]
  rw [rejectEntry_eq, hmem] at hrawClear
  have hclear : Runs binary ⟨some (rejectEntry clear), none, stk⟩
      ⟨some .done, reg, fun _ => []⟩ (clear.length * (size + 1)) := by
    simpa only [hall, ite_true, postCleanup, List.length_map] using hrawClear
  have hrun := liftOccurrence_run (compile binary) (orderCode k) (.clean ok)
    (Sum.inl : Option Bool → DispatchRegister k) bitView (fun _ => rfl)
    (fun _ _ => rfl) rfl hclear
  have bit : ProgramRuns tm.m ⟨some (.clean ok .done), .inl reg, fun _ => []⟩
      ⟨some (.clean ok .reply), .inl reg, update (fun _ => []) .output output⟩ 1 :=
    ProgramRuns.one rfl
  have halt : ProgramRuns tm.m
      ⟨some (.clean ok .reply), .inl reg, update (fun _ => []) .output output⟩
      (haltList tm output) 1 := by rw [ho]; exact ProgramRuns.one rfl
  exact ((hstart.append hrun).append bit).append halt

end

end ExternalStreamCompilation
end ScopeOrderTime


section ScopeMaskAttachment

namespace ScopeMask

open TimeModelSpec (Word polyTime unary readUnary readList splitPrefix optionalPair)
open FrameEncodingSpec (writeList)
open FrameWordScansSpec (ProgramRuns Config Runs compile)
open ExternalStreamCompilation
open Turing
open Function (update)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

/-- Read one unary identifier per mask bit and retain only the selected
identifiers, in original order. The trailing row block is left intact. -/
def readSelected : Word → Word → Option (List Nat × Word)
  | [], input => some ([], input)
  | keep :: mask, input => do
    let (i, tail) ← readUnary input
    let (ids, rest) ← readSelected mask tail
    pure (if keep then i :: ids else ids, rest)

def selected (ids : List Nat) (mask : Word) : List Nat :=
  (ids.zip mask).filterMap fun (i, keep) => if keep then some i else none

theorem readSelected_eq (mask input : Word) :
    readSelected mask input = (readList readUnary mask.length input).map fun (ids, tail) =>
      (selected ids mask, tail) := by
  induction mask generalizing input with
  | nil => rfl
  | cons keep mask ih =>
    cases h : readUnary input with
    | none => simp [readSelected, readList, h]
    | some p =>
      obtain ⟨i, tail⟩ := p
      cases hn : readList readUnary mask.length tail with
      | none => simp [readSelected, readList, h, ih, hn]
      | some p =>
        obtain ⟨ids, rest⟩ := p
        cases keep <;> simp [readSelected, readList, h, ih, hn, selected]

def attach (k : Nat) (input : Word) : Option (Word × Word) := do
  let (n, tail) ← readUnary input
  if n ≤ k then
    let (mask, ids) ← splitPrefix n tail
    let (kept, rows) ← readSelected mask ids
    pure (writeList unary kept, rows)
  else none

open private readUnary_exact readList_exact readList_length splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- For a valid prefix, the mask filters the sorted scope by coordinate
position, leaving normalized rows already in their local coordinate order. -/
theorem attach_exact (k : Nat) (ids : List Nat) (mask rows : Word)
    (hlen : ids.length = mask.length) (hk : ids.length ≤ k) :
    attach k (unary mask.length ++ mask ++ ids.flatMap unary ++ rows) =
      some (writeList unary (selected ids mask), rows) := by
  have hn : readUnary (unary mask.length ++ (mask ++ (ids.flatMap unary ++ rows))) =
      some (mask.length, mask ++ (ids.flatMap unary ++ rows)) := readUnary_exact.mpr rfl
  have hm : splitPrefix mask.length (mask ++ (ids.flatMap unary ++ rows)) =
      some (mask, ids.flatMap unary ++ rows) := splitPrefix_exact.mpr ⟨rfl, rfl⟩
  have hr : readList readUnary mask.length (ids.flatMap unary ++ rows) = some (ids, rows) :=
    hlen ▸ (readList_exact readUnary_exact ids _ rows).mpr rfl
  have hk' : mask.length ≤ k := hlen ▸ hk
  simp [attach, List.append_assoc, hn, hm, readSelected_eq, hr, hk']

private theorem selLength (ids : List Nat) (mask : Word) (h : ids.length = mask.length) :
    (selected ids mask).length = mask.count true := by
  induction ids generalizing mask with
  | nil => cases mask <;> simp_all [selected]
  | cons x xs ih =>
    cases mask with
    | nil => simp at h
    | cons bit bits =>
      cases bit <;> simp_all [selected]

open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

noncomputable section

local instance maskFintype (k : Nat) : Fintype (ShortWord k) :=
  @Fintype.ofFinite _ (shortWord_finite k)

private abbrev K := OccurrencePort 0

private inductive Label (k : Nat)
  | count (n : Fin (k + 1))
  | mask (n : Fin (k + 1)) (visited : ShortWord k)
  | ids (mask : ShortWord k)
  | dispatch (success : Bool)
  | post (q : PostLabel K)
  deriving Fintype

private abbrev State := Option Bool ⊕ Unit
private abbrev Statement (k : Nat) := TM2.Stmt (fun _ : K => Bool) (Label k) State

private def reg (s : State) : Option Bool :=
  s.elim id (fun _ => none)

private def stock (input written : Word) : K → Word :=
  update (occurrenceInputStock input) .reversed written

@[simp] private theorem stock_source (input written : Word) : stock input written .source = input := by
  simp [stock, occurrenceInputStock]

@[simp] private theorem stock_written (input written : Word) : stock input written .reversed = written := by
  simp [stock]

@[simp] private theorem stock_up_source (input written next : Word) :
    update (stock input written) .source next = stock next written := by
  funext p
  cases p <;> simp [stock, occurrenceInputStock]

@[simp] private theorem stock_up_written (input written next : Word) :
    update (stock input written) .reversed next = stock input next := by
  simp [stock, Function.update_idem]

private def maskInitial {k : Nat} (n : Fin (k + 1)) : Option (Label k × State) :=
  some (.mask n ⟨[], by simp⟩, .inl none)

private def nextMask {k : Nat} (n : Fin (k + 1)) (visited : ShortWord k) (b : Option Bool) :
    Label k :=
  match b with
  | none => .dispatch false
  | some bit =>
    if h : visited.val.length < k then
      .mask ⟨n.val - 1, by omega⟩ ⟨bit :: visited.val, by simpa using h⟩
    else .dispatch false

private def nextIdentifier {k : Nat} (mask : ShortWord k) (keep : Bool) (tail : ShortWord k) : Statement k :=
  let emit (b : Bool) (l : Label k) : Statement k :=
    if keep then .push .reversed (fun _ => b) (.goto fun _ => l) else .goto fun _ => l
  .pop .source (fun _ bit => .inl bit)
    (.branch (fun s => reg s == some true) (emit true (.ids mask))
      (.branch (fun s => reg s == some false) (emit false (.ids tail))
        (.goto fun _ => .dispatch false)))

private def code (k : Nat) : Label k → Statement k
  | .count n => readBoundedField .source .count (.dispatch false) maskInitial n
  | .mask n seen =>
    if n.val = 0 then
      pushAll .reversed (unary (seen.val.count true))
        (.goto fun _ => .ids ⟨seen.val.reverse, by simpa using seen.property⟩)
    else .pop .source (fun _ bit => .inl bit) (.goto fun r => nextMask n seen (reg r))
  | .ids ⟨[], _⟩ => .goto fun _ => .dispatch true
  | .ids ⟨b :: bs, h⟩ => nextIdentifier ⟨b :: bs, h⟩ b ⟨bs, by simp at h; omega⟩
  | .dispatch ok => .load (fun _ => .inl none) (.goto fun _ =>
      .post (if ok then .success else rejectEntry (occurrenceCleanup 0)))
  | .post p => liftOccurrenceControl .post .inl reg (compile
      (postCode (occurrencePostPorts 0) (occurrenceCleanup 0)) p)


private abbrev Cfg (k : Nat) := TM2.Cfg (fun _ : K => Bool) (Label k) State

private def cfg {k : Nat} (l : Label k) (s : State) (input output : Word) : Cfg k :=
  ⟨some l, s, stock input output⟩

private theorem ids_prefix {k : Nat} (keep : Bool) (tail : ShortWord k)
    (h : (keep :: tail.val).length ≤ k) (n : Nat) (rest written : Word) (s : State) :
    ProgramRuns (code k)
      (cfg (.ids ⟨keep :: tail.val, h⟩) s (unary n ++ rest) written)
      (cfg (.ids tail) (.inl (some false)) rest (if keep then (unary n).reverse ++ written else written))
      (n + 1) := by
  let mask : ShortWord k := ⟨keep :: tail.val, h⟩
  induction n generalizing s written with
  | zero =>
    apply ProgramRuns.one
    cases keep <;>
      simp [code, cfg, nextIdentifier, TM2.step, TM2.stepAux, reg, unary]
  | succ n ih =>
    have first : ProgramRuns (code k)
        (cfg (.ids mask) s (unary (n + 1) ++ rest) written)
        (cfg (.ids mask) (.inl (some true)) (unary n ++ rest)
          (if keep then true :: written else written)) 1 := by
      apply ProgramRuns.one
      cases keep <;>
        simp [code, cfg, nextIdentifier, TM2.step, TM2.stepAux, reg, mask, unary, List.replicate_succ]
    have next := ih (if keep then true :: written else written) (.inl (some true))
    cases keep <;> simpa [mask, unary, List.replicate_succ, List.reverse_cons, List.reverse_append,
      List.append_assoc, Nat.add_comm 1] using first.append next

private theorem allTrue_of_readUnary_none (input : Word) (h : readUnary input = none) :
    input = List.replicate input.length true := by
  induction input with
  | nil => rfl
  | cons bit tail ih =>
    cases bit with
    | false => simp [readUnary] at h
    | true =>
      have ht : readUnary tail = none := by simpa [readUnary] using h
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (ih ht)

private theorem ids_incomplete {k : Nat} (keep : Bool) (tail : ShortWord k)
    (h : (keep :: tail.val).length ≤ k) (input written : Word) (s : State)
    (hn : readUnary input = none) :
    ∃ finish : Cfg k, finish.l = some (.dispatch false) ∧
      ProgramRuns (code k) (cfg (.ids ⟨keep :: tail.val, h⟩) s input written) finish (input.length + 1) := by
  let mask : ShortWord k := ⟨keep :: tail.val, h⟩
  have general (n : Nat) (w : Word) (s : State) :
      ∃ finish : Cfg k, finish.l = some (.dispatch false) ∧
       ProgramRuns (code k) (cfg (.ids mask) s (List.replicate n true) w) finish (n + 1) := by
    induction n generalizing w s with
    | zero =>
      refine ⟨cfg (.dispatch false) (.inl none) [] w, rfl, ProgramRuns.one ?_⟩
      cases keep <;> simp [code, cfg, nextIdentifier, TM2.step, TM2.stepAux, reg, mask]
    | succ n ih =>
      let w' := if keep then true :: w else w
      obtain ⟨q, hq, run⟩ := ih w' (.inl (some true))
      have first : ProgramRuns (code k)
          (cfg (.ids mask) s (List.replicate (n + 1) true) w)
          (cfg (.ids mask) (.inl (some true)) (List.replicate n true) w') 1 := by
        apply ProgramRuns.one
        cases keep <;> simp [code, cfg, nextIdentifier, TM2.step, TM2.stepAux, reg, mask, w',
          List.replicate_succ]
      exact ⟨q, hq, by simpa [Nat.add_comm 1] using first.append run⟩
  obtain ⟨q, hq, run⟩ := general input.length written s
  exact ⟨q, hq, by rw [← allTrue_of_readUnary_none input hn] at run; exact run⟩

private theorem ids_run {k : Nat} (mask : ShortWord k) (input written : Word) (s : State) :
    let start := cfg (.ids mask) s input written
    match readSelected mask.val input with
    | none => ∃ finish : Cfg k, finish.l = some (.dispatch false) ∧
        ProgramRuns (code k) start finish (input.length + 1)
    | some (kept, rows) => ∃ reg : State, ProgramRuns (code k) start
        (cfg (.dispatch true) reg rows ((kept.flatMap unary).reverse ++ written)) (input.length + 1) := by
  obtain ⟨bits, size⟩ := mask
  dsimp only
  induction bits generalizing input written s with
  | nil =>
    refine ⟨s, ProgramRuns.mono (m := 1) (ProgramRuns.one rfl) (by omega)⟩
  | cons keep mask ih =>
    let tail : ShortWord k := ⟨mask, by simp at size; omega⟩
    cases hs : readUnary input with
    | none =>
      simp only [readSelected, hs, Bind.bind, Option.bind_none]
      exact ids_incomplete keep tail size input written s hs
    | some p =>
      obtain ⟨n, rest⟩ := p
      let mid := if keep then (unary n).reverse ++ written else written
      have first := ids_prefix keep tail size n rest written s
      have he := readUnary_exact.mp hs
      rw [← he] at first
      have next := ih rest mid (.inl (some false)) tail.property
      have hlen := congrArg List.length he
      simp only [unary, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hlen
      cases hr : readSelected mask rest with
      | none =>
        rw [hr] at next
        obtain ⟨q, hq, run⟩ := next
        simp only [readSelected, hs, hr, Bind.bind, Option.bind_some, Option.bind_none]
        exact ⟨q, hq, (first.append run).mono (by omega)⟩
      | some p =>
        obtain ⟨kept, rows⟩ := p
        rw [hr] at next
        obtain ⟨last, next⟩ := next
        simp only [readSelected, hs, hr, Bind.bind, Option.bind_some, Pure.pure]
        refine ⟨last, ?_⟩
        cases keep <;> simpa [mid, List.flatMap_cons, List.reverse_append, List.append_assoc] using
          (first.append next).mono (by omega : n + 1 + (rest.length + 1) ≤ input.length + 1)

private theorem mask_run {k : Nat} (n : Fin (k + 1)) (seen : ShortWord k)
    (hn : n.val + seen.val.length ≤ k) (input : Word) (s : State) :
    let start := cfg (.mask n seen) s input []
    match splitPrefix n.val input with
    | none => ∃ finish : Cfg k, finish.l = some (.dispatch false) ∧
        ProgramRuns (code k) start finish (n.val + 1)
    | some (bits, rest) => ∃ mask : ShortWord k, ∃ last : State,
        mask.val = seen.val.reverse ++ bits ∧
          ProgramRuns (code k) start (cfg (.ids mask) last rest (unary (mask.val.count true)).reverse)
            (n.val + 1) := by
  obtain ⟨n, hcap⟩ := n
  dsimp only
  induction n generalizing seen input s with
  | zero =>
    let mask : ShortWord k := ⟨seen.val.reverse, by simpa using seen.property⟩
    refine ⟨mask, s, by simp [mask], ProgramRuns.one ?_⟩
    simp [cfg, code, TM2.step, TM2.stepAux, pushAll_steps, stock, Function.update_idem, mask]
  | succ n ih =>
    change n + 1 + seen.val.length ≤ k at hn
    cases input with
    | nil =>
      refine ⟨cfg (.dispatch false) (.inl none) [] [], rfl, ProgramRuns.mono (m := 1) ?_ (by omega)⟩
      apply ProgramRuns.one
      simp [cfg, code, TM2.step, TM2.stepAux, reg, nextMask]
    | cons bit tail =>
      have hsize : seen.val.length < k := by omega
      let acc : ShortWord k := ⟨bit :: seen.val, by simpa using hsize⟩
      have sumBound : n + acc.val.length ≤ k := by
        simp [acc]; omega
      have first : ProgramRuns (code k)
          (cfg (.mask ⟨n + 1, hcap⟩ seen) s (bit :: tail) [])
          (cfg (.mask ⟨n, by omega⟩ acc) (.inl (some bit)) tail []) 1 := by
        apply ProgramRuns.one
        simp [cfg, code, TM2.step, TM2.stepAux, reg, nextMask, hsize, acc]
      have next := ih (seen := acc) (input := tail) (s := .inl (some bit)) (by omega : n < k + 1) sumBound
      cases hm : splitPrefix n tail with
      | none =>
        rw [hm] at next
        obtain ⟨q, hq, next⟩ := next
        simp only [splitPrefix, hm, Option.map_none]
        exact ⟨q, hq, by simpa [Nat.add_comm 1] using first.append next⟩
      | some p =>
        obtain ⟨mask, rest⟩ := p
        rw [hm] at next
        obtain ⟨out, last, hout, next⟩ := next
        simp only [splitPrefix, hm, Option.map_some]
        refine ⟨out, last, ?_, ?_⟩
        · simpa [acc, List.reverse_cons, List.append_assoc] using hout
        · simpa [Nat.add_comm 1] using first.append next


private theorem selected_count {mask input : Word} {ids : List Nat} {rows : Word}
    (h : readSelected mask input = some (ids, rows)) : ids.length = mask.count true := by
  rw [readSelected_eq] at h
  cases hr : readList readUnary mask.length input with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨scope, tail⟩ := p
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact selLength _ _ (readList_length readUnary hr)

private theorem local_run (k : Nat) (input : Word) :
    let start := cfg (.count 0) (.inl none) input []
    let bound := 2 * input.length + k + 4
    match attach k input with
    | none => ∃ q : Cfg k, q.l = some (.post (rejectEntry (occurrenceCleanup 0))) ∧
        q.var = .inl none ∧ ProgramRuns (code k) start q bound
    | some (scope, rows) => ProgramRuns (code k) start
        (cfg (.post .success) (.inl none) rows scope.reverse) bound := by
  let p := 2 * input.length + k + 4
  let start := cfg (.count (0 : Fin (k + 1))) (.inl none) input []
  have hs (w : Word) : stock w [] = update (fun _ : K => []) .source w := by
    funext p
    cases p <;> rfl
  have fail (q : Cfg k) (hq : q.l = some (.dispatch false))
      (t : Nat) (run : ProgramRuns (code k) start q t) (ht : t + 1 ≤ p) :
      ∃ finish : Cfg k, finish.l = some (.post (rejectEntry (occurrenceCleanup 0))) ∧
        finish.var = .inl none ∧ ProgramRuns (code k) start finish p := by
    obtain ⟨l, reg, mem⟩ := q
    change l = _ at hq
    subst l
    refine ⟨⟨some (.post (rejectEntry (occurrenceCleanup 0))), .inl none, mem⟩, rfl, rfl,
      (run.append (ProgramRuns.one rfl)).mono ht⟩
  change (match attach k input with
    | none => ∃ q : Cfg k, q.l = some (.post (rejectEntry (occurrenceCleanup 0))) ∧
        q.var = .inl none ∧ ProgramRuns (code k) start q p
    | some (scope, rows) => ProgramRuns (code k) start
        (cfg (.post .success) (.inl none) rows scope.reverse) p)
  have head := readBoundedField_runs (K := K) (State := Unit) .source (.count (k := k))
    (.dispatch false) maskInitial (code k) (fun _ => rfl) 0 input (fun _ => []) (.inl none)
  dsimp only at head
  cases hc : readUnary input with
  | none =>
    simp only [boundedFieldReply, hc, Bind.bind, Option.bind_none] at head
    obtain ⟨q, hq, run⟩ := head
    rw [show attach k input = none by simp [attach, hc]]
    exact fail q hq _ (by simpa only [start, cfg, hs] using run) (by dsimp [p]; omega)
  | some known =>
    obtain ⟨n, tail⟩ := known
    have hlen : tail.length ≤ input.length := by
      rw [readUnary_exact.mp hc, List.length_append]
      omega
    by_cases hk : n ≤ k
    · let r : Fin (k + 1) := ⟨n, by omega⟩
      let visited : ShortWord k := ⟨[], by simp⟩
      have hcount : boundedFieldReply (maskInitial (k := k)) 0 input =
          some ((.mask r visited, .inl none), tail) := by
        simp [boundedFieldReply, hc, maskInitial, r, visited, hk, Bind.bind]
      rw [hcount] at head
      dsimp only at head
      have count : ProgramRuns (code k) start (cfg (.mask r visited) (.inl none) tail []) (input.length + 1) := by
        change ProgramRuns (code k) (cfg (.count 0) (.inl none) input [])
          (cfg (.mask r visited) (.inl none) tail []) (input.length + 1)
        simpa only [cfg, hs] using head
      have scanned := mask_run r visited (by simpa [r, visited] using hk) tail (.inl none)
      dsimp only at scanned
      cases hm : splitPrefix n tail with
      | none =>
        change splitPrefix r.val tail = none at hm
        rw [hm] at scanned
        obtain ⟨q, hq, run⟩ := scanned
        rw [show attach k input = none by simp [attach, hc, hk, r, hm]]
        exact fail q hq _ (count.append run) (by dsimp [r, p]; omega)
      | some result =>
        obtain ⟨mask, remaining⟩ := result
        change splitPrefix r.val tail = some (mask, remaining) at hm
        have hlen' : remaining.length ≤ input.length := by
          obtain ⟨_, ht⟩ := splitPrefix_exact.mp hm
          rw [ht, List.length_append] at hlen
          omega
        rw [hm] at scanned
        obtain ⟨mask', reg, hmask, scan⟩ := scanned
        have hm' : mask'.val = mask := by simpa [visited] using hmask
        have ids := ids_run mask' remaining (unary (mask'.val.count true)).reverse reg
        dsimp only at ids
        cases hd : readSelected mask remaining with
        | none =>
          have hd' : readSelected mask'.val remaining = none := hm'.symm ▸ hd
          rw [hd'] at ids
          obtain ⟨q, hq, run⟩ := ids
          rw [show attach k input = none by simp [attach, hc, hk, r, hm, hd]]
          exact fail q hq _ ((count.append scan).append run) (by dsimp [r, p]; omega)
        | some result =>
          obtain ⟨kept, rows⟩ := result
          have hd' : readSelected mask'.val remaining = some (kept, rows) := hm'.symm ▸ hd
          rw [hd'] at ids
          obtain ⟨state, run⟩ := ids
          have hend : (kept.flatMap unary).reverse ++ (unary (mask'.val.count true)).reverse =
              (writeList unary kept).reverse := by
            rw [← selected_count hd', writeList, List.reverse_append]
          have stop : ProgramRuns (code k) (cfg (.dispatch true) state rows (writeList unary kept).reverse)
              (cfg (.post .success) (.inl none) rows (writeList unary kept).reverse) 1 :=
            ProgramRuns.one rfl
          rw [hend] at run
          rw [show attach k input = some (writeList unary kept, rows) by
            simp [attach, hc, hk, r, hm, hd]]
          exact ((((count.append scan).append run).append stop)).mono (by dsimp [r, p]; omega)
    · have hc' : boundedFieldReply (maskInitial (k := k)) 0 input = none := by
        simp [boundedFieldReply, hc, hk, Bind.bind]
      rw [hc'] at head
      obtain ⟨q, hq, run⟩ := head
      rw [show attach k input = none by simp [attach, hc, hk]]
      exact fail q hq _ (by simpa only [start, cfg, hs] using run) (by dsimp [p]; omega)


private def machine (k : Nat) : FinTM2 where
  K := K
  k₀ := .source
  k₁ := .output
  Γ := fun _ => Bool
  Λ := Label k
  main := .count 0
  σ := State
  initialState := .inl none
  m := code k

/-- All parts of the mask reader and reattachment are finite-alphabet
word operations, including malformed-input cleanup and preserving the rows. -/
theorem time (k : Nat) : polyTime id optionalPair (attach k) := by
  classical
  let tm := machine k
  let ports := occurrencePostPorts 0
  let cleanup := occurrenceCleanup 0
  let post := postCode ports cleanup
  let P : Polynomial Nat := C 2 * X + C (k + 4)
  obtain ⟨writes, hstack⟩ := FrameWordScans.programStackSize tm
  let B : Polynomial Nat := X + C writes * P
  refine FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (P + C (cleanup.length + 3) * (B + 1) + C 6) ?_
  intro input
  let p := 2 * input.length + k + 4
  let b := input.length + writes * p
  let result := optionalPair (attach k input)
  change ProgramRuns tm.m (initList tm (input.map id)) (haltList tm (result.map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  have hP : P.eval input.length = p := by simp [P, p, Nat.add_assoc]
  have hB : B.eval input.length = b := by simp [B, b, hP]
  rw [hP, hB]
  have hin : initList tm input = cfg (.count 0) (.inl none) input [] := by
    unfold initList cfg
    congr 1
    funext j
    change K at j
    cases j <;> rfl
  have hout (w : Word) : haltList tm w =
      ⟨none, .inl none, postStock ports [] [] [] w⟩ := by
    unfold haltList
    congr 1
    funext j
    change K at j
    cases j <;> rfl
  have hbound (q : tm.Cfg) (run : ProgramRuns tm.m (initList tm input) q p) (j : tm.K) :
      (q.stk j).length ≤ b := by
    refine (hstack run j).trans ?_
    refine Nat.add_le_add_right ?_ _
    rw [hin]
    change (stock input [] j).length ≤ input.length
    change K at j
    cases j <;> simp [stock, occurrenceInputStock]
  have liftPost {x y : Config K (PostLabel K)} {n : Nat}
      (hy : y.l.isSome = true) (h : Runs post x y n) :
      ProgramRuns tm.m (liftOccurrenceConfig .post .inl x) (liftOccurrenceConfig .post .inl y) n := by
    exact liftOccurrence_run (compile post) tm.m .post .inl reg (fun _ => rfl) (fun _ _ => rfl) hy h
  have stop (w : Word) (reg : Option Bool) :
      ProgramRuns tm.m ⟨some (.post .done), .inl reg, postStock ports [] [] [] w⟩
        (haltList tm w) 1 := by
    rw [hout]
    exact ProgramRuns.one rfl
  have run := local_run k input
  dsimp only at run
  cases ha : attach k input with
  | none =>
    rw [ha] at run
    obtain ⟨finish, hl, hr, run⟩ := run
    obtain ⟨l, state, mem⟩ := finish
    change l = _ at hl
    change state = _ at hr
    subst l state
    have enter : ProgramRuns tm.m (initList tm input)
        ⟨some (.post (rejectEntry cleanup)), .inl none, mem⟩ p := by
      rw [hin]
      exact run
    obtain ⟨last, clean⟩ := postReject_runs ports cleanup (Finset.nodup_toList _)
      (fun j => by simp [cleanup, occurrenceCleanup]) mem none b (hbound _ enter)
    have finish := liftPost rfl clean
    change ProgramRuns tm.m ⟨some (.post (rejectEntry cleanup)), .inl none, mem⟩
      ⟨some (.post .done), .inl last, fun _ => []⟩ _ at finish
    have halt : ProgramRuns tm.m ⟨some (.post .done), .inl last, fun _ => []⟩
        (haltList tm []) 1 := by
      have hnone : postStock ports [] [] [] [] = (fun _ : K => []) := by
        funext j
        cases j <;> rfl
      rw [hout, hnone]
      exact ProgramRuns.one rfl
    have hresult : result = [] := by
      change optionalPair (attach k input) = []
      rw [ha]
      rfl
    rw [hresult]
    refine ((enter.append finish).append halt).mono ?_
    have hl := Nat.mul_le_mul_right (b + 1) (show cleanup.length ≤ cleanup.length + 3 by omega)
    omega
  | some pair =>
    obtain ⟨scope, rows⟩ := pair
    rw [ha] at run
    have enter : ProgramRuns tm.m (initList tm input)
        (cfg (.post .success) (.inl none) rows scope.reverse) p := by
      rw [hin]
      exact run
    have hscope : scope.length ≤ b := by
      simpa [cfg] using hbound _ enter OccurrencePort.reversed
    have hrows : rows.length ≤ b := by
      simpa [cfg] using hbound _ enter OccurrencePort.source
    have finish := liftPost rfl (postSuccess_runs ports cleanup scope rows)
    change ProgramRuns tm.m
      ⟨some (.post .success), .inl none, postStock ports rows scope.reverse [] []⟩
      ⟨some (.post .done), .inl none, postStock ports [] [] [] (optionalPair (some (scope, rows)))⟩ _ at finish
    have e : postStock ports rows scope.reverse [] [] = stock rows scope.reverse := by
      funext j
      cases j <;> rfl
    rw [e] at finish
    have hresult : result = optionalPair (some (scope, rows)) := by simp [result, ha]
    rw [hresult]
    refine ((enter.append finish).append (stop _ none)).mono ?_
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

end

end ScopeMask

end ScopeMaskAttachment


section DomainGather

open TimeModelSpec (Word unary readUnary readList separatePair polyTime)
open FrameWordScansSpec
open Turing
open Function (update)

namespace IndexedDomains

/-- Copy the immutable domain store and prepend one saved unary ordinal.
The caller can invoke the checked access machine on the argument stack. -/
theorem stageAccess_runs {K Label : Type} [DecidableEq K]
    (code : Label → Instruction K Label)
    (store ordinal argument free buffer : K)
    (hsa : store ≠ argument) (hsf : store ≠ free) (hsb : store ≠ buffer)
    (haf : argument ≠ free) (hab : argument ≠ buffer) (hfb : free ≠ buffer)
    (hoa : ordinal ≠ argument)
    (entry restore copy delimiter prepend invoke : Label)
    (hentry : code entry = .duplicate store free buffer hsf hsb hfb restore)
    (hrestore : code restore = .transfer free store hsf.symm copy)
    (hcopy : code copy = .transfer buffer argument hab.symm delimiter)
    (hdelim : code delimiter = .push argument false prepend)
    (hprepend : code prepend = .transfer ordinal argument hoa invoke)
    (stock : K → Word) (n : Nat) (hn : stock ordinal = List.replicate n true)
    (he : stock argument = []) (hf : stock free = []) (hb : stock buffer = [])
    (reg : Option Bool) :
    ExactRuns code ⟨some entry, reg, stock⟩
      ⟨some invoke, none,
        update (update stock ordinal []) argument (unary n ++ stock store)⟩
      (3 * ((stock store).length + 1) + n + 2) := by
  let staged := update stock argument (stock store)
  have copyRuns := FrameWordScans.copyTime code store argument free buffer hsa hsf hsb haf hab hfb
    entry restore copy delimiter hentry hrestore hcopy stock hf hb reg
  rw [he, List.append_nil] at copyRuns
  let withMarker := update stock argument (false :: stock store)
  have hmarker : ExactRuns code ⟨some delimiter, none, staged⟩
      ⟨some prepend, none, withMarker⟩ 1 := by
    apply ExactRuns.one
    simp [compile, hdelim, staged, withMarker, Function.update_idem]
  have hp := transfer_runs code prepend invoke ordinal argument hoa hprepend withMarker none
  have hor : withMarker ordinal = List.replicate n true := by simp [withMarker, hoa, hn]
  have ha : withMarker argument = false :: stock store := by simp [withMarker]
  rw [hor, ha, List.reverse_replicate, List.length_replicate] at hp
  have heq :
      update (update withMarker ordinal []) argument (List.replicate n true ++ false :: stock store) =
        update (update stock ordinal []) argument (unary n ++ stock store) := by
    unfold withMarker
    rw [Function.update_comm hoa.symm, Function.update_idem]
    simp [unary]
  rw [heq] at hp
  have ht : 3 * ((stock store).length + 1) + 1 + (n + 1) =
      3 * ((stock store).length + 1) + n + 2 := by omega
  rw [← ht]
  exact (copyRuns.append hmarker).append hp

/-- Append a successful access reply to the reversed accumulator,
or enter the rejecting continuation when the access fails. -/
theorem collectAccess_runs {K Label : Type} [DecidableEq K]
    (code : Label → Instruction K Label) (result accumulated : K) (hne : result ≠ accumulated)
    (entry append next reject : Label)
    (hentry : code entry = .pop result (fun b => if b = some true then append else reject))
    (happend : code append = .transfer result accumulated hne next)
    (stock : K → Word) (reg : Option Bool) (o : Option Word)
    (hout : stock result = FrameWordScansSpec.reply o) :
    match o with
    | none => Runs code ⟨some entry, reg, stock⟩ ⟨some reject, none, stock⟩ 1
    | some block => Runs code ⟨some entry, reg, stock⟩
        ⟨some next, none, update (update stock result []) accumulated
          (block.reverse ++ stock accumulated)⟩ (block.length + 2) := by
  cases o with
  | none =>
    have he : stock result = [] := hout
    have hup : update stock result [] = stock := by simp [he]
    apply Runs.one
    simp [compile, hentry, he, hup]
  | some block =>
    have he : stock result = true :: block := hout
    have hpop : Runs code ⟨some entry, reg, stock⟩
        ⟨some append, some true, update stock result block⟩ 1 := by
      apply Runs.one
      simp [compile, hentry, he]
    have hmove := transfer_runs code append next result accumulated hne happend
      (update stock result block) (some true)
    simp only [Function.update_self, Function.update_of_ne hne.symm, Function.update_idem] at hmove
    exact (hpop.append (hmove.bounded le_rfl)).mono (by omega)

section Machine

open FrameWordScansSpec.Scoped
open Polynomial (C X)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private duplicate_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

/-- Read one unary ordinal and look it up in the fixed store. -/
def gatherOne (store input : Word) : Option (Word × Word) := do
  let (ordinal, remainder) ← readUnary input
  let block ← readReply (access (unary ordinal ++ store))
  some (block, remainder)

def gather (p : Word × Word) : Word := FrameWordScansSpec.reply do
  let (n, tail) ← readUnary p.1
  let (blocks, []) ← readList (gatherOne p.2) n tail | none
  some (unary n ++ blocks.flatten)

private inductive GatherPort
  | store | scope | remaining | total | ordinal | accumulated
  | argument | result | free | buffer
  deriving DecidableEq, Fintype

private inductive GatherLabel
  | decode | readTag | saveFalse | saveTrue | restoreScope
  | count | incrementCount | duplicateCount | restoreCount | loop
  | ordinal | incrementOrdinal
  | stage | restoreStore | copyStore | stageDelimiter | stageOrdinal | invoke
  | collect | appendBlock | clearArgument
  | checkEnd | clearStore | writeBlocks | countDelimiter | writeCount | success
  | reject (p : GatherPort) | finish
  deriving DecidableEq, Fintype

private def rejectAfter : GatherPort → GatherLabel
  | .store => .reject .scope
  | .scope => .reject .remaining
  | .remaining => .reject .total
  | .total => .reject .ordinal
  | .ordinal => .reject .accumulated
  | .accumulated => .reject .argument
  | .argument => .reject .result
  | .result => .reject .free
  | .free => .reject .buffer
  | .buffer => .finish

private def gatherCode : GatherLabel → Instruction GatherPort GatherLabel
  | .decode => .pop .store (unaryNext .readTag .restoreScope (.reject .store))
  | .readTag => .pop .store (unaryNext .saveTrue .saveFalse (.reject .store))
  | .saveFalse => .push .buffer false .decode
  | .saveTrue => .push .buffer true .decode
  | .restoreScope => .transfer .buffer .scope (by decide) .count
  | .count => .pop .scope (unaryNext .incrementCount .duplicateCount (.reject .store))
  | .incrementCount => .push .remaining true .count
  | .duplicateCount => .duplicate .remaining .total .buffer (by decide) (by decide) (by decide) .restoreCount
  | .restoreCount => .transfer .buffer .remaining (by decide) .loop
  | .loop => .pop .remaining (fun b => if b.isSome then .ordinal else .checkEnd)
  | .ordinal => .pop .scope (unaryNext .incrementOrdinal .stage (.reject .store))
  | .incrementOrdinal => .push .ordinal true .ordinal
  | .stage => .duplicate .store .free .buffer (by decide) (by decide) (by decide) .restoreStore
  | .restoreStore => .transfer .free .store (by decide) .copyStore
  | .copyStore => .transfer .buffer .argument (by decide) .stageDelimiter
  | .stageDelimiter => .push .argument false .stageOrdinal
  | .stageOrdinal => .transfer .ordinal .argument (by decide) .invoke
  | .invoke => .stop
  | .collect => .pop .result (fun b => if b = some true then .appendBlock else .reject .store)
  | .appendBlock => .transfer .result .accumulated (by decide) .clearArgument
  | .clearArgument => .discard .argument .loop
  | .checkEnd => .pop .scope (fun b => if b.isNone then .clearStore else .reject .store)
  | .clearStore => .discard .store .writeBlocks
  | .writeBlocks => .transfer .accumulated .result (by decide) .countDelimiter
  | .countDelimiter => .push .result false .writeCount
  | .writeCount => .transfer .total .result (by decide) .success
  | .success => .push .result true .finish
  | .reject p => .discard p (rejectAfter p)
  | .finish => .stop

private def gatherPorts : Ports (fun _ : GatherPort => Bool) :=
  ⟨.argument, .result, .free, .buffer, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Equiv.refl _, by decide, by decide, by decide, by decide, by decide, by decide⟩

private def gatherRoute (tm : FinTM2) : GatherLabel → Phase tm.Λ GatherLabel
  | .invoke => .copy
  | l => .caller l

private def gatherHost (tm : FinTM2) (l : GatherLabel) :
    Statement tm (fun _ : GatherPort => Bool) GatherLabel Unit :=
  match l with
  | .finish => .load (fun _ => (tm.initialState, (), none)) .halt
  | l => liftBoolean tm (gatherRoute tm) (compile gatherCode l)

private def gatherStock (d s : Word) (c t n : Nat) (a arg res f b : Word) : GatherPort → Word
  | .store => d
  | .scope => s
  | .remaining => List.replicate c true
  | .total => List.replicate t true
  | .ordinal => List.replicate n true
  | .accumulated => a
  | .argument => arg
  | .result => res
  | .free => f
  | .buffer => b

@[simp] private theorem update_store (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .store (next) =
      gatherStock next s c t n a arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_scope (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .scope (next) =
      gatherStock d next c t n a arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_remaining (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Nat) :
    update (gatherStock d s c t n a arg res f b) .remaining (List.replicate next true) =
      gatherStock d s next t n a arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem empty_remaining (d s : Word) (c t n : Nat) (a arg res f b : Word) :
    update (gatherStock d s c t n a arg res f b) .remaining [] =
      gatherStock d s 0 t n a arg res f b := update_remaining d s c t n a arg res f b 0

@[simp] private theorem update_total (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Nat) :
    update (gatherStock d s c t n a arg res f b) .total (List.replicate next true) =
      gatherStock d s c next n a arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem empty_total (d s : Word) (c t n : Nat) (a arg res f b : Word) :
    update (gatherStock d s c t n a arg res f b) .total [] =
      gatherStock d s c 0 n a arg res f b := update_total d s c t n a arg res f b 0

@[simp] private theorem update_ordinal (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Nat) :
    update (gatherStock d s c t n a arg res f b) .ordinal (List.replicate next true) =
      gatherStock d s c t next a arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem empty_ordinal (d s : Word) (c t n : Nat) (a arg res f b : Word) :
    update (gatherStock d s c t n a arg res f b) .ordinal [] =
      gatherStock d s c t 0 a arg res f b := update_ordinal d s c t n a arg res f b 0

@[simp] private theorem update_accumulated (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .accumulated (next) =
      gatherStock d s c t n next arg res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_argument (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .argument (next) =
      gatherStock d s c t n a next res f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_result (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .result (next) =
      gatherStock d s c t n a arg next f b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_free (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .free (next) =
      gatherStock d s c t n a arg res next b := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_buffer (d s : Word) (c t n : Nat) (a arg res f b : Word) (next : Word) :
    update (gatherStock d s c t n a arg res f b) .buffer (next) =
      gatherStock d s c t n a arg res f next := by
  funext k
  cases k <;> rfl

private abbrev AccessMachine := TM2ComputableInPolyTime id id access

private def linked (m : AccessMachine) :=
  Scoped.machine m gatherPorts (gatherHost m.tm) .decode .collect () .store .result

private def liftCfg (m : AccessMachine) (q : Config GatherPort GatherLabel) :=
  liftBooleanConfiguration m.tm (gatherRoute m.tm) (fun _ => []) m.tm.initialState () q

private theorem gatherLift (m : AccessMachine) {start finish : Config GatherPort GatherLabel}
    {n : Nat} (hfinish : finish.l.isSome = true) (h : Runs gatherCode start finish n) :
    ProgramRuns (linked m).m (liftCfg m start) (liftCfg m finish) n := by
  apply FrameWordScans.scopedBooleanSimulation m.tm gatherCode _ (gatherRoute m.tm) ?_
    (fun _ => []) m.tm.initialState () hfinish h
  intro l h
  cases l <;> first | rfl | exact (h rfl).elim

private theorem gatherInit (m : AccessMachine) (input : Word) :
    initList (linked m) input =
      liftCfg m ⟨some .decode, none, gatherStock input [] 0 0 0 [] [] [] [] []⟩ := by
  unfold initList liftCfg liftBooleanConfiguration
  congr 1
  funext p
  change m.tm.K ⊕ GatherPort at p
  cases p with
  | inl k => simp [linked, Scoped.machine]
  | inr k => cases k <;> simp [linked, Scoped.machine, gatherStock]

private theorem gatherHalt (m : AccessMachine) (reg : Option Bool) (out : Word) :
    ProgramRuns (linked m).m
      (liftCfg m ⟨some .finish, reg, gatherStock [] [] 0 0 0 [] [] out [] []⟩)
      (haltList (linked m) out) 1 := by
  apply ProgramRuns.one
  change some (⟨none, (m.tm.initialState, (), none),
      stackContents m.tm (fun _ => []) (gatherStock [] [] 0 0 0 [] [] out [] [])⟩ :
      Configuration m.tm (fun _ : GatherPort => Bool) GatherLabel Unit) = _
  congr 1
  unfold haltList
  congr 1
  funext p
  change m.tm.K ⊕ GatherPort at p
  cases p with
  | inl k => simp [linked, Scoped.machine]
  | inr k => cases k <;> simp [linked, Scoped.machine, gatherStock]

private theorem decode (scope store : Word) :
    Runs gatherCode
      ⟨some .decode, none, gatherStock (separatePair (scope, store)) [] 0 0 0 [] [] [] [] []⟩
      ⟨some .count, none, gatherStock store scope 0 0 0 [] [] [] [] []⟩
      (4 * ((separatePair (scope, store)).length + 1)) := by
  have h := FrameWordScans.separatePairDecodeTime gatherCode
    GatherPort.store GatherPort.scope GatherPort.buffer (by decide) (by decide) (by decide)
    GatherLabel.decode GatherLabel.readTag GatherLabel.saveFalse GatherLabel.saveTrue
    GatherLabel.restoreScope GatherLabel.count (.reject .store) rfl rfl rfl rfl rfl
    (gatherStock [] [] 0 0 0 [] [] [] [] []) none (separatePair (scope, store)) rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr rfl] at h
  simpa only [gatherStock, List.append_nil, update_store, update_scope] using h

private theorem repeatCount (store scope : Word) (count : Nat) :
    Runs gatherCode
      ⟨some .duplicateCount, some false, gatherStock store scope count 0 0 [] [] [] [] []⟩
      ⟨some .loop, none, gatherStock store scope count count 0 [] [] [] [] []⟩ (2 * (count + 1)) := by
  have first : ExactRuns gatherCode
      ⟨some .duplicateCount, some false, gatherStock store scope count 0 0 [] [] [] [] []⟩
      ⟨some .restoreCount, none,
        gatherStock store scope 0 count 0 [] [] [] [] (List.replicate count true)⟩ (count + 1) := by
    simpa only [gatherStock, List.length_replicate, List.reverse_replicate, List.replicate_zero,
      List.append_nil, empty_remaining, update_total, update_buffer] using
      duplicate_runs gatherCode GatherLabel.duplicateCount GatherLabel.restoreCount
        GatherPort.remaining GatherPort.total GatherPort.buffer (by decide) (by decide) (by decide)
        rfl (gatherStock store scope count 0 0 [] [] [] [] []) (some false)
  have second : ExactRuns gatherCode
      ⟨some .restoreCount, none, gatherStock store scope 0 count 0 [] [] [] [] (List.replicate count true)⟩
      ⟨some .loop, none, gatherStock store scope count count 0 [] [] [] [] []⟩ (count + 1) := by
    simpa only [gatherStock, List.length_replicate, List.reverse_replicate, List.replicate_zero,
      List.append_nil, update_remaining, update_buffer] using
      transfer_runs gatherCode GatherLabel.restoreCount GatherLabel.loop GatherPort.buffer
        GatherPort.remaining (by decide) rfl
        (gatherStock store scope 0 count 0 [] [] [] [] (List.replicate count true)) none
  exact (first.append second).bounded (by omega)

private def CallBound (m : AccessMachine) (p : Polynomial Nat) : Prop :=
  ∀ (arg : Word) (stock : GatherPort → Word), stock .argument = arg →
    stock .free = [] → stock .buffer = [] →
    ProgramRuns (linked m).m (liftCfg m ⟨some .invoke, none, stock⟩)
      (liftCfg m ⟨some .collect, none,
        update stock .result (access arg ++ stock .result)⟩) (p.eval arg.length)

private theorem access_form (arg : Word) :
    access arg = FrameWordScansSpec.reply (readReply (access arg)) := by
  unfold access
  rw [readReply_reply]

private def stepBudget (p s : Polynomial Nat) (n : Nat) :=
  10 * (n + 1) + p.eval n + s.eval n

private theorem gatherStep (m : AccessMachine) (p s : Polynomial Nat) (hcall : CallBound m p)
    (hsize : ∀ arg : Word, (access arg).length ≤ s.eval arg.length)
    (store scope acc : Word) (remaining total bound : Nat) (reg : Option Bool)
    (hbound : store.length + scope.length ≤ bound) :
    ∃ finish : Config GatherPort GatherLabel,
      ProgramRuns (linked m).m
        (liftCfg m ⟨some .loop, reg, gatherStock store scope (remaining + 1) total 0 acc [] [] [] []⟩)
        (liftCfg m finish) (stepBudget p s bound) ∧
      match gatherOne store scope with
      | none => finish.l = some (.reject .store)
      | some (block, tail) =>
        finish = ⟨some .loop, none,
          gatherStock store tail remaining total 0 (block.reverse ++ acc) [] [] [] []⟩ ∧
        tail.length ≤ scope.length := by
  have enter : Runs gatherCode
      ⟨some .loop, reg, gatherStock store scope (remaining + 1) total 0 acc [] [] [] []⟩
      ⟨some .ordinal, some true, gatherStock store scope remaining total 0 acc [] [] [] []⟩ 1 := by
    have he : update (gatherStock store scope (remaining + 1) total 0 acc [] [] [] []) .remaining
        (List.replicate remaining true) = gatherStock store scope remaining total 0 acc [] [] [] [] :=
      update_remaining store scope (remaining + 1) total 0 acc [] [] [] [] remaining
    apply Runs.one
    simp only [compile, gatherCode, TM2.step, TM2.stepAux, gatherStock, List.replicate_succ,
      List.head?_cons, List.tail_cons, Option.isSome_some, ite_true, he]
  have hread := readUnary_runs gatherCode GatherPort.scope GatherPort.ordinal (by decide)
    GatherLabel.ordinal GatherLabel.incrementOrdinal GatherLabel.stage (.reject .store) rfl rfl
    (gatherStock store [] remaining total 0 acc [] [] [] []) (some true) scope
  simp only [gatherStock, List.replicate_zero, List.append_nil, update_scope, update_ordinal] at hread
  have en := gatherLift m rfl enter
  cases hu : readUnary scope with
  | none =>
    rw [hu] at hread
    refine ⟨⟨some (.reject .store), none,
      gatherStock store [] remaining total scope.length acc [] [] [] []⟩, ?_, ?_⟩
    swap
    · simp [gatherOne, hu, Option.bind_eq_bind]
    exact (en.append (gatherLift m rfl hread)).mono (by simp [stepBudget]; omega)
  | some ud =>
    obtain ⟨ordinal, tail⟩ := ud
    rw [hu] at hread
    let stock := gatherStock store tail remaining total ordinal acc [] [] [] []
    have hstage := stageAccess_runs gatherCode GatherPort.store GatherPort.ordinal GatherPort.argument
      GatherPort.free GatherPort.buffer (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) GatherLabel.stage GatherLabel.restoreStore GatherLabel.copyStore
      GatherLabel.stageDelimiter GatherLabel.stageOrdinal GatherLabel.invoke rfl rfl rfl rfl rfl stock
      ordinal rfl rfl rfl rfl (some false)
    let arg := unary ordinal ++ store
    let ready := gatherStock store tail remaining total 0 acc arg [] [] []
    have hstage' : Runs gatherCode ⟨some .stage, some false, stock⟩ ⟨some .invoke, none, ready⟩
        (3 * (store.length + 1) + ordinal + 2) := by
      exact (by simpa only [stock, ready, arg, gatherStock, empty_ordinal, update_argument] using hstage :
        ExactRuns gatherCode _ _ _).bounded le_rfl
    have hactual := hcall arg ready rfl rfl rfl
    have has : scope.length = ordinal + 1 + tail.length := by
      rw [readUnary_exact.mp hu]
      simp [unary]
      omega
    have hal : arg.length ≤ bound := by
      simp [arg, unary]
      omega
    have hp : p.eval arg.length ≤ p.eval bound := FrameWordScans.polynomial_eval_mono p hal
    have houts : s.eval arg.length ≤ s.eval bound := FrameWordScans.polynomial_eval_mono s hal
    let got := gatherStock store tail remaining total 0 acc arg (access arg) [] []
    have accessRun : ProgramRuns (linked m).m (liftCfg m ⟨some .invoke, none, ready⟩)
        (liftCfg m ⟨some .collect, none, got⟩) (p.eval arg.length) := by
      simpa only [ready, got, gatherStock, List.append_nil, update_result] using hactual
    have prefixRuns := ((en.append (gatherLift m rfl hread)).append
      (gatherLift m rfl hstage')).append accessRun
    change ProgramRuns (linked m).m _ (liftCfg m ⟨some .collect, none, got⟩)
      (1 + (2 * scope.length + 1) + (3 * (store.length + 1) + ordinal + 2) + p.eval arg.length) at prefixRuns
    have hcollect (o : Option Word) (ho : readReply (access arg) = o) :=
      collectAccess_runs gatherCode GatherPort.result GatherPort.accumulated
      (by decide) GatherLabel.collect GatherLabel.appendBlock GatherLabel.clearArgument
      (.reject .store) rfl rfl got none o ((access_form arg).trans (congrArg FrameWordScansSpec.reply ho))
    have hg : gatherOne store scope = (readReply (access arg)).map (fun b => (b, tail)) := by
      unfold gatherOne
      simp only [hu, Option.bind_eq_bind, Option.bind_some, arg]
      cases readReply (access (unary ordinal ++ store)) <;> rfl
    rw [hg]
    cases ha : readReply (access arg) with
    | none =>
      have hr := hcollect none ha
      refine ⟨⟨some (.reject .store), none, got⟩, ?_, rfl⟩
      exact (prefixRuns.append (gatherLift m rfl hr)).mono (by
        unfold stepBudget
        omega)
    | some block =>
      have hr := hcollect (some block) ha
      let prev := gatherStock store tail remaining total 0 (block.reverse ++ acc) arg [] [] []
      have coll : Runs gatherCode ⟨some .collect, none, got⟩
          ⟨some .clearArgument, none, prev⟩ (block.length + 2) := by
        simpa only [prev, got, gatherStock, update_result, update_accumulated] using hr
      have clear : ExactRuns gatherCode ⟨some .clearArgument, none, prev⟩
          ⟨some .loop, none,
            gatherStock store tail remaining total 0 (block.reverse ++ acc) [] [] [] []⟩
          (arg.length + 1) := by
        simpa only [prev, gatherStock, update_argument] using
          discard_runs gatherCode GatherLabel.clearArgument GatherLabel.loop GatherPort.argument
            rfl prev none
      have hb : block.length ≤ s.eval bound := by
        have hf : access arg = true :: block := by simpa [ha, FrameWordScansSpec.reply] using access_form arg
        have h := hsize arg
        rw [hf, List.length_cons] at h
        omega
      refine ⟨_, ?_, rfl, by omega⟩
      exact ((prefixRuns.append (gatherLift m rfl coll)).append
        (gatherLift m rfl (clear.bounded le_rfl))).mono (by unfold stepBudget; omega)


private theorem gatherLoop (m : AccessMachine) (p s : Polynomial Nat) (hcall : CallBound m p)
    (hsize : ∀ arg : Word, (access arg).length ≤ s.eval arg.length)
    (store scope acc : Word) (remaining total bound : Nat) (reg : Option Bool)
    (hbound : store.length + scope.length ≤ bound) :
    ∃ finish : Config GatherPort GatherLabel,
      ProgramRuns (linked m).m
        (liftCfg m ⟨some .loop, reg, gatherStock store scope remaining total 0 acc [] [] [] []⟩)
        (liftCfg m finish) (remaining * stepBudget p s bound + 1) ∧
      match readList (gatherOne store) remaining scope with
      | none => finish.l = some (.reject .store)
      | some (blocks, tail) =>
        finish = ⟨some .checkEnd, none,
          gatherStock store tail 0 total 0 (blocks.flatten.reverse ++ acc) [] [] [] []⟩ := by
  induction remaining generalizing scope acc reg with
  | zero =>
    let fin : Config GatherPort GatherLabel :=
      ⟨some .checkEnd, none, gatherStock store scope 0 total 0 acc [] [] [] []⟩
    have one : Runs gatherCode
        ⟨some .loop, reg, gatherStock store scope 0 total 0 acc [] [] [] []⟩ fin 1 := by
      apply Runs.one
      change some (⟨some .checkEnd, none,
        update (gatherStock store scope 0 total 0 acc [] [] [] []) .remaining []⟩ :
          Config GatherPort GatherLabel) = some fin
      rw [empty_remaining]
    exact ⟨fin, by simpa using gatherLift m rfl one, rfl⟩
  | succ remaining ih =>
    obtain ⟨middle, first, hm⟩ := gatherStep m p s hcall hsize store scope acc remaining total bound reg hbound
    cases h₁ : gatherOne store scope with
    | none =>
      refine ⟨middle, first.mono ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · simpa [h₁, readList, Option.bind_eq_bind] using hm
    | some q =>
      obtain ⟨block, tail⟩ := q
      rw [h₁] at hm
      obtain ⟨rfl, htail⟩ := hm
      obtain ⟨finish, next, hs⟩ := ih tail (block.reverse ++ acc) none (by omega)
      refine ⟨finish, (first.append next).mono ?_, ?_⟩
      · rw [Nat.succ_mul]
        omega
      · cases h₂ : readList (gatherOne store) remaining tail with
        | none => simpa [readList, h₁, h₂, Option.bind_eq_bind] using hs
        | some vals =>
          obtain ⟨blocks, last⟩ := vals
          simpa [readList, h₁, h₂, Option.bind_eq_bind, List.reverse_append,
            List.append_assoc] using hs

private def cleanup : List (GatherLabel × GatherPort) :=
  [(.reject .store, .store), (.reject .scope, .scope),
    (.reject .remaining, .remaining), (.reject .total, .total),
    (.reject .ordinal, .ordinal), (.reject .accumulated, .accumulated),
    (.reject .argument, .argument), (.reject .result, .result),
    (.reject .free, .free), (.reject .buffer, .buffer)]

private theorem rejectRuns (m : AccessMachine) (q : Config GatherPort GatherLabel)
    (hlabel : q.l = some (.reject .store)) (bound : Nat) (hbound : ∀ k, (q.stk k).length ≤ bound) :
    ProgramRuns (linked m).m (liftCfg m q) (haltList (linked m) []) (10 * (bound + 1) + 1) := by
  have hc : clears gatherCode .finish cleanup := by
    simp [clears, clearEntry, cleanup, gatherCode, rejectAfter]
  obtain ⟨reg, hclear⟩ := FrameWordScans.clearTime gatherCode GatherLabel.finish cleanup hc q.stk q.var bound hbound
  have hi : (⟨some (clearEntry .finish cleanup), q.var, q.stk⟩ :
      Config GatherPort GatherLabel) = q := by
    cases q
    simp_all [cleanup, clearEntry]
  have ho : (fun k : GatherPort => if k ∈ cleanup.map Prod.snd then [] else q.stk k) =
      gatherStock [] [] 0 0 0 [] [] [] [] [] := by
    funext k
    cases k <;> rfl
  rw [hi, ho] at hclear
  exact ((gatherLift m rfl hclear).append (gatherHalt m reg [])).mono (by simp [cleanup])

private theorem acceptRuns (m : AccessMachine) (store acc : Word) (total : Nat) :
    ProgramRuns (linked m).m
      (liftCfg m ⟨some .checkEnd, none, gatherStock store [] 0 total 0 acc [] [] [] []⟩)
      (haltList (linked m) (true :: unary total ++ acc.reverse))
      (store.length + acc.length + total + 7) := by
  have heof : Runs gatherCode ⟨some .checkEnd, none, gatherStock store [] 0 total 0 acc [] [] [] []⟩
      ⟨some .clearStore, none, gatherStock store [] 0 total 0 acc [] [] [] []⟩ 1 := by
    apply Runs.one
    simp [compile, gatherCode, TM2.step, TM2.stepAux, gatherStock]
  have hclear : ExactRuns gatherCode ⟨some .clearStore, none, gatherStock store [] 0 total 0 acc [] [] [] []⟩
      ⟨some .writeBlocks, none, gatherStock [] [] 0 total 0 acc [] [] [] []⟩ (store.length + 1) := by
    simpa only [gatherStock, update_store] using
      discard_runs gatherCode GatherLabel.clearStore GatherLabel.writeBlocks GatherPort.store
        rfl (gatherStock store [] 0 total 0 acc [] [] [] [] ) none
  have hblocks : ExactRuns gatherCode ⟨some .writeBlocks, none, gatherStock [] [] 0 total 0 acc [] [] [] []⟩
      ⟨some .countDelimiter, none, gatherStock [] [] 0 total 0 [] [] acc.reverse [] []⟩ (acc.length + 1) := by
    simpa only [gatherStock, List.append_nil, update_accumulated, update_result] using
      transfer_runs gatherCode GatherLabel.writeBlocks GatherLabel.countDelimiter GatherPort.accumulated
        GatherPort.result (by decide) rfl (gatherStock [] [] 0 total 0 acc [] [] [] []) none
  have hdelim : Runs gatherCode ⟨some .countDelimiter, none, gatherStock [] [] 0 total 0 [] [] acc.reverse [] []⟩
      ⟨some .writeCount, none, gatherStock [] [] 0 total 0 [] [] (false :: acc.reverse) [] []⟩ 1 := by
    apply Runs.one
    simp [compile, gatherCode, TM2.step, TM2.stepAux, gatherStock]
  have hcount : ExactRuns gatherCode
      ⟨some .writeCount, none, gatherStock [] [] 0 total 0 [] [] (false :: acc.reverse) [] []⟩
      ⟨some .success, none, gatherStock [] [] 0 0 0 [] [] (unary total ++ acc.reverse) [] []⟩ (total + 1) := by
    simpa only [gatherStock, List.length_replicate, List.reverse_replicate, unary, List.append_assoc,
      List.singleton_append, empty_total, update_result] using
      transfer_runs gatherCode GatherLabel.writeCount GatherLabel.success GatherPort.total GatherPort.result
        (by decide) rfl (gatherStock [] [] 0 total 0 [] [] (false :: acc.reverse) [] []) none
  let out := true :: unary total ++ acc.reverse
  have htag : Runs gatherCode
      ⟨some .success, none, gatherStock [] [] 0 0 0 [] [] (unary total ++ acc.reverse) [] []⟩
      ⟨some .finish, none, gatherStock [] [] 0 0 0 [] [] out [] []⟩ 1 := by
    apply Runs.one
    simp [compile, gatherCode, TM2.step, TM2.stepAux, gatherStock, out]
  have h := (((((gatherLift m rfl heof).append (gatherLift m rfl (hclear.bounded le_rfl))).append
      (gatherLift m rfl (hblocks.bounded le_rfl))).append (gatherLift m rfl hdelim)).append
        (gatherLift m rfl (hcount.bounded le_rfl))).append (gatherLift m rfl htag)
  exact (h.append (gatherHalt m none out)).mono (by omega)


/-- Gather the scope's domain blocks in ordinal order. The counted scope
and the marked dictionary remain distinct inputs and every dictionary
scan is charged, including on malformed and out-of-range identifiers. -/
theorem gatherTime : polyTime separatePair id gather := by
  let timed := RetainedPair.forget FrameWordScans.accessTime
  obtain ⟨s, hsize⟩ := FrameWordScans.encodedOutputSize timed
  obtain ⟨m, ⟨finite⟩⟩ := timed
  let tm := linked m
  obtain ⟨p, rawCall⟩ := FrameWordScans.scopedCallTime m finite gatherPorts (gatherHost m.tm) .collect
  have call : CallBound m p := by
    intro arg stock ha hf hb
    simpa [linked, Scoped.machine, ProgramRuns, liftCfg, liftBooleanConfiguration, gatherPorts, gatherRoute] using
      rawCall arg stock () (by simpa [gatherPorts] using ha) hf hb
  obtain ⟨writes, growth⟩ := FrameWordScans.programStackSize tm
  have alph (k : tm.K) : Fintype (tm.Γ k) := by
    cases k with
    | inl k => exact finite k
    | inr k => exact Bool.fintype
  let scan : Polynomial Nat := C 8 * (X + 1) + X * (C 10 * (X + 1) + p + s) + C 2
  let width := X + C writes * scan
  apply FrameWordScans.programMachineTime tm alph (Equiv.refl Bool) (Equiv.refl Bool)
    (scan + C 10 * (width + 1) + C 1)
  rintro ⟨scope, store⟩
  let input := separatePair (scope, store)
  let W := input.length
  let time := scan.eval W
  let B := width.eval W
  change ProgramRuns tm.m (initList tm (input.map id)) (haltList tm ((gather (scope, store)).map id))
    ((scan + C 10 * (width + 1) + C 1).eval W)
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  change ProgramRuns tm.m (initList tm input) (haltList tm (gather (scope, store)))
    (time + 10 * (B + 1) + 1)
  have hwords : store.length + scope.length ≤ W := by
    rw [show W = (separatePair (scope, store)).length from rfl, TopicsUA.CSP.separatePair_length]
    omega
  have htime : time = 8 * (W + 1) + W * stepBudget p s W + 2 := by
    simp [time, scan, stepBudget]
  have hwidth : B = W + writes * time := by simp [B, width, time]
  have initBound (k : GatherPort) : ((initList tm input).stk (.inr k)).length ≤ W := by
    rw [gatherInit]
    cases k <;> simp [liftCfg, liftBooleanConfiguration, gatherStock, stackContents, W]
  have stockBound (q : Config GatherPort GatherLabel)
      (hs : ProgramRuns tm.m (initList tm input) (liftCfg m q) time)
      (k : GatherPort) : (q.stk k).length ≤ B := by
    have hw := growth hs (.inr k)
    change (q.stk k).length ≤ ((initList tm input).stk (.inr k)).length + writes * time at hw
    exact hw.trans (by rw [hwidth]; exact Nat.add_le_add_right (initBound k) _)
  have finishReject (q : Config GatherPort GatherLabel)
      (hs : ProgramRuns tm.m (initList tm input) (liftCfg m q) time)
      (hq : q.l = some (.reject .store)) :
      ProgramRuns tm.m (initList tm input) (haltList tm []) (time + 10 * (B + 1) + 1) :=
    hs.append (rejectRuns m q hq B (stockBound q hs)) |>.mono (by omega)
  have first := gatherLift m rfl (decode scope store)
  change ProgramRuns tm.m (liftCfg m ⟨some .decode, none,
      gatherStock input [] 0 0 0 [] [] [] [] []⟩)
    (liftCfg m ⟨some .count, none, gatherStock store scope 0 0 0 [] [] [] [] []⟩)
    (4 * (W + 1)) at first
  rw [← gatherInit] at first
  have hcount := readUnary_runs gatherCode GatherPort.scope GatherPort.remaining (by decide)
    GatherLabel.count GatherLabel.incrementCount GatherLabel.duplicateCount (.reject .store)
    rfl rfl (gatherStock store [] 0 0 0 [] [] [] [] []) none scope
  simp only [gatherStock, List.replicate_zero, List.append_nil, update_scope, update_remaining] at hcount
  cases hp : readUnary scope with
  | none =>
    rw [hp] at hcount
    have hrun := first.append (gatherLift m rfl hcount)
    have hf : 4 * (W + 1) + (2 * scope.length + 1) ≤ time := by rw [htime]; omega
    have h := finishReject _ (hrun.mono hf) rfl
    simpa [gather, hp, Option.bind_eq_bind, FrameWordScansSpec.reply] using h
  | some v =>
    obtain ⟨n, rest⟩ := v
    rw [hp] at hcount
    have hsc : scope.length = n + 1 + rest.length := by
      rw [readUnary_exact.mp hp]
      simp [unary]
      omega
    obtain ⟨final, body, hfinal⟩ := gatherLoop m p s call hsize store rest [] n n W none (by omega)
    have hrun := ((first.append (gatherLift m rfl hcount)).append
      (gatherLift m rfl (repeatCount store rest n))).append body
    have hmul := Nat.mul_le_mul_right (stepBudget p s W) (show n ≤ W by omega)
    have htime' : 4 * (W + 1) + (2 * scope.length + 1) + 2 * (n + 1) +
          (n * stepBudget p s W + 1) + 1 ≤ time := by
      rw [htime]
      omega
    cases hh : readList (gatherOne store) n rest with
    | none =>
      rw [hh] at hfinal
      have h := finishReject _ (hrun.mono (by omega)) hfinal
      simpa [gather, hp, hh, Option.bind_eq_bind, FrameWordScansSpec.reply] using h
    | some v =>
      obtain ⟨blocks, tail⟩ := v
      rw [hh] at hfinal
      change final = ⟨some .checkEnd, none,
        gatherStock store tail 0 n 0 (blocks.flatten.reverse ++ []) [] [] [] []⟩ at hfinal
      subst final
      simp only [List.append_nil] at hrun
      cases tail with
      | nil =>
        have ha := acceptRuns m store blocks.flatten.reverse n
        have hh := stockBound _ (hrun.mono (by omega)) .accumulated
        change blocks.flatten.reverse.length ≤ B at hh
        have hs : store.length + blocks.flatten.reverse.length + n + 7 ≤ 10 * (B + 1) + 1 := by
          rw [hwidth] at hh ⊢
          omega
        have h := (hrun.mono (show _ ≤ time by omega)).append (ha.mono hs)
        simpa [gather, hp, ‹readList (gatherOne store) n rest = some (blocks, [])›,
          List.reverse_reverse, Nat.add_assoc, Option.bind_eq_bind, FrameWordScansSpec.reply] using h
      | cons bit tail =>
        let q : Config GatherPort GatherLabel :=
          ⟨some (.reject .store), some bit, gatherStock store tail 0 n 0 blocks.flatten.reverse [] [] [] []⟩
        have htail : Runs gatherCode ⟨some .checkEnd, none,
            gatherStock store (bit :: tail) 0 n 0 blocks.flatten.reverse [] [] [] []⟩ q 1 := by
          apply Runs.one
          simp [compile, gatherCode, TM2.step, TM2.stepAux, gatherStock, q]
        have h := finishReject q ((hrun.append (gatherLift m rfl htail)).mono htime') rfl
        simpa [gather, hp, hh, Option.bind_eq_bind, FrameWordScansSpec.reply] using h


open FrameEncodingSpec (writeList)

private theorem gatherList_exact (store : Word) (scope : List Nat) (tail : Word) :
    readList (gatherOne store) scope.length (scope.flatMap unary ++ tail) =
      (scope.mapM (fun i => readReply (lookup (unary i, store)))).map (fun blocks => (blocks, tail)) := by
  induction scope with
  | nil => rfl
  | cons i scope ih =>
    have hp : readUnary (unary i ++ (scope.flatMap unary ++ tail)) =
        some (i, scope.flatMap unary ++ tail) := readUnary_exact.mpr rfl
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList, List.mapM_cons,
      gatherOne, lookup, hp, Option.bind_eq_bind, Option.bind_some]
    have he := ih
    change readList (gatherOne store) scope.length (scope.flatMap unary ++ tail) =
      (scope.mapM (fun i => readReply (access (unary i ++ store)))).map (fun blocks => (blocks, tail)) at he
    cases hblock : readReply (access (unary i ++ store)) with
    | none => rfl
    | some block =>
      simp only [Option.bind_some]
      rw [he]
      cases scope.mapM (fun i => readReply (access (unary i ++ store))) <;> rfl

theorem gather_scope (store : Word) (scope : List Nat) :
    gather (writeList unary scope, store) = FrameWordScansSpec.reply (tableInput store scope []) := by
  have hp : readUnary (writeList unary scope) = some (scope.length, scope.flatMap unary) :=
    readUnary_exact.mpr rfl
  have h := gatherList_exact store scope []
  simp only [List.append_nil] at h
  unfold gather tableInput
  simp only [hp, Option.bind_eq_bind, Option.bind_some, h]
  cases scope.mapM (fun i => readReply (lookup (unary i, store))) <;> simp


end Machine
end IndexedDomains
end DomainGather


namespace DomainHeader

open TimeModelSpec (Word polyTime optionalPair unary)
open FrameEncodingSpec (writeList)

set_option backward.isDefEq.respectTransparency false

/-- Keep the encoded domain summary and the unread table suffix as a typed
optional pair. The same machine computes this view. -/
def paired (test : Word → Bool) (input : Word) : Option (Word × Word) :=
  (read test input).map fun (domains, tail) => (encode domains, tail)

private theorem paired_reply (test : Word → Bool) (input : Word) :
    optionalPair (paired test input) = reply test input := by
  unfold paired reply
  cases read test input with
  | none => rfl
  | some p => cases p; rfl

theorem closedPairTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id optionalPair (paired (closedTest number w)) :=
  RetainedPair.reencode (ea := (id : Word → Word)) (eb := (id : Word → Word))
    (f := reply (closedTest number w)) (id : Word → Word)
    (fun _ => rfl) (paired_reply (closedTest number w)) (closedTime number w)

theorem positivePairTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id optionalPair (paired (positiveTest number w)) :=
  RetainedPair.reencode (ea := (id : Word → Word)) (eb := (id : Word → Word))
    (f := reply (positiveTest number w)) (id : Word → Word)
    (fun _ => rfl) (paired_reply (positiveTest number w)) (positiveTime number w)

/-- Recover the original ordered raw domain prefix from the domain summary. -/
def rawDomains (summary : Word) : Word := CountedRecords.flatten (dropCounts summary)

theorem rawDomainsTime : polyTime id id rawDomains :=
  FrameWordScans.polyTime_comp dropCountsTime CountedRecords.flattenTime

theorem rawDomains_encode (ds : List (List Nat)) :
    rawDomains (encode ds) = true :: writeList (writeList unary) ds := by
  simp [rawDomains, dropCounts_encode, CountedRecords.flatten_writeCounted, writeList, List.flatMap_def]

end DomainHeader


namespace TableScan

open TimeModelSpec (Word unary readUnary separatePair optionalPair polyTime)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile unaryNext transfer_runs tagTransfer_runs
  discard_runs)
open Turing
open Function (update)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readUnary_token_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

/-- Use the declared table count as the iteration budget and start with no
accumulated reports. The supplied domain store remains unchanged. -/
def prepare (input : Option (Word × Word)) : Nat × Word :=
  ((do
    let (store, tables) ← input
    let (n, rest) ← readUnary tables
    some (n, state store [] rest)) : Option (Nat × Word)).getD (0, [])

private inductive PrepPort
  | source | store | counter | buffer | output
  deriving DecidableEq, Fintype

private inductive PrepLabel
  | start | decode | bit | putFalse | putTrue | align | count | increment
  | reverseTail | writeTail | innerTag | outerTag | reverseStore | writeStore | success
  | budgetEnd | writeBudget | rejectStore | rejectCount | rejectBit | stop
  deriving Fintype

private def prepareCode : PrepLabel → Instruction PrepPort PrepLabel
  | .start => .pop .source (fun b => if b == some true then .decode else .rejectBit)
  | .decode => .pop .source (unaryNext .bit .align .rejectStore)
  | .bit => .pop .source (unaryNext .putTrue .putFalse .rejectStore)
  | .putFalse => .push .buffer false .decode
  | .putTrue => .push .buffer true .decode
  | .align => .transfer .buffer .store (by decide) .count
  | .count => .pop .source (unaryNext .increment .reverseTail .rejectStore)
  | .increment => .push .counter true .count
  | .reverseTail => .transfer .source .buffer (by decide) .writeTail
  | .writeTail => .transfer .buffer .output (by decide) .innerTag
  | .innerTag => .push .output false .outerTag
  | .outerTag => .push .output false .reverseStore
  | .reverseStore => .transfer .store .buffer (by decide) .writeStore
  | .writeStore => .tagTransfer .buffer .output (by decide) .success
  | .success => .push .output true .budgetEnd
  | .budgetEnd => .push .output false .writeBudget
  | .writeBudget => .transfer .counter .output (by decide) .stop
  | .rejectStore => .discard .store .rejectCount
  | .rejectCount => .discard .counter .rejectBit
  | .rejectBit => .push .output false .stop
  | .stop => .stop

private def prepStock (source store : Word) (count : Nat) (buffer output : Word) : PrepPort → Word
  | .source => source
  | .store => store
  | .counter => List.replicate count true
  | .buffer => buffer
  | .output => output

private def prepCfg (label : Option PrepLabel) (reg : Option Bool)
    (src store : Word) (count : Nat) (buf out : Word) : Config PrepPort PrepLabel :=
  ⟨label, reg, prepStock src store count buf out⟩

@[local simp] private theorem updatePrepSource (s t : Word) (n : Nat) (b o x : Word) :
    update (prepStock s t n b o) PrepPort.source x = prepStock x t n b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updatePrepStore (s t : Word) (n : Nat) (b o x : Word) :
    update (prepStock s t n b o) PrepPort.store x = prepStock s x n b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updatePrepCount (s t : Word) (n : Nat) (b o : Word) (m : Nat) :
    update (prepStock s t n b o) PrepPort.counter (List.replicate m true) = prepStock s t m b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updatePrepCountEmpty (s t : Word) (n : Nat) (b o : Word) :
    update (prepStock s t n b o) PrepPort.counter [] = prepStock s t 0 b o :=
  updatePrepCount s t n b o 0

@[local simp] private theorem updatePrepBuffer (s t : Word) (n : Nat) (b o x : Word) :
    update (prepStock s t n b o) PrepPort.buffer x = prepStock s t n x o := by
  funext p; cases p <;> rfl

@[local simp] private theorem updatePrepOutput (s t : Word) (n : Nat) (b o x : Word) :
    update (prepStock s t n b o) PrepPort.output x = prepStock s t n b x := by
  funext p; cases p <;> rfl

attribute [local simp] prepStock prepCfg

private theorem prepareAccept (n : Nat) (store tail : Word) :
    Runs prepareCode (prepCfg (some .reverseTail) (some false) tail store n [] [])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (n, state store [] tail)))
      (2 * tail.length + 2 * store.length + n + 10) := by
  have r₁ : ExactRuns prepareCode (prepCfg (some .reverseTail) (some false) tail store n [] [])
      (prepCfg (some .writeTail) none [] store n tail.reverse []) (tail.length + 1) := by
    simpa using transfer_runs prepareCode PrepLabel.reverseTail PrepLabel.writeTail PrepPort.source
      PrepPort.buffer (by decide) rfl (prepStock tail store n [] []) (some false)
  have r₂ : ExactRuns prepareCode (prepCfg (some .writeTail) none [] store n tail.reverse [])
      (prepCfg (some .innerTag) none [] store n [] tail) (tail.length + 1) := by
    simpa using transfer_runs prepareCode PrepLabel.writeTail PrepLabel.innerTag PrepPort.buffer
      PrepPort.output (by decide) rfl (prepStock [] store n tail.reverse []) none
  have r₃ : Runs prepareCode (prepCfg (some .innerTag) none [] store n [] tail)
      (prepCfg (some .outerTag) none [] store n [] (false :: tail)) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  have r₄ : Runs prepareCode (prepCfg (some .outerTag) none [] store n [] (false :: tail))
      (prepCfg (some .reverseStore) none [] store n [] (false :: false :: tail)) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  have r₅ : ExactRuns prepareCode (prepCfg (some .reverseStore) none [] store n [] (false :: false :: tail))
      (prepCfg (some .writeStore) none [] [] n store.reverse (false :: false :: tail)) (store.length + 1) := by
    simpa using transfer_runs prepareCode PrepLabel.reverseStore PrepLabel.writeStore PrepPort.store
      PrepPort.buffer (by decide) rfl (prepStock [] store n [] (false :: false :: tail)) none
  let stateTail := separatePair (store, false :: tail)
  have r₆ : ExactRuns prepareCode (prepCfg (some .writeStore) none [] [] n store.reverse (false :: false :: tail))
      (prepCfg (some .success) none [] [] n [] stateTail) (store.length + 1) := by
    simpa [stateTail, TimeModelSpec.separatePair] using tagTransfer_runs prepareCode PrepLabel.writeStore
      PrepLabel.success PrepPort.buffer PrepPort.output (by decide) rfl
      (prepStock [] [] n store.reverse (false :: false :: tail)) none
  have r₇ : Runs prepareCode (prepCfg (some .success) none [] [] n [] stateTail)
      (prepCfg (some .budgetEnd) none [] [] n [] (true :: stateTail)) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  have r₈ : Runs prepareCode (prepCfg (some .budgetEnd) none [] [] n [] (true :: stateTail))
      (prepCfg (some .writeBudget) none [] [] n [] (false :: true :: stateTail)) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  let result := CountedWordLoop.encode (n, state store [] tail)
  have r₉ : ExactRuns prepareCode (prepCfg (some .writeBudget) none [] [] n [] (false :: true :: stateTail))
      (prepCfg (some .stop) none [] [] 0 [] result) (n + 1) := by
    simpa [result, CountedWordLoop.encode, CountedWordLoop.encodeWith, state, stateTail, unary,
      TimeModelSpec.separatePair] using transfer_runs prepareCode PrepLabel.writeBudget PrepLabel.stop
      PrepPort.counter PrepPort.output (by decide) rfl (prepStock [] [] n [] (false :: true :: stateTail)) none
  have r₁₀ : Runs prepareCode (prepCfg (some .stop) none [] [] 0 [] result)
      (prepCfg none none [] [] 0 [] result) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  exact (((((((((r₁.bounded le_rfl).append (r₂.bounded le_rfl)).append r₃).append r₄).append
    (r₅.bounded le_rfl)).append (r₆.bounded le_rfl)).append r₇).append r₈).append
    (r₉.bounded le_rfl)).append r₁₀ |>.mono (by omega)

private theorem prepareRejectBit (reg : Option Bool) :
    Runs prepareCode (prepCfg (some .rejectBit) reg [] [] 0 [] [])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (0, []))) 2 := by
  have flag : Runs prepareCode (prepCfg (some .rejectBit) reg [] [] 0 [] [])
      (prepCfg (some .stop) reg [] [] 0 [] [false]) 1 := by
    apply Runs.one
    simp [compile, prepareCode]
  have halt : Runs prepareCode (prepCfg (some .stop) reg [] [] 0 [] [false])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (0, []))) 1 := Runs.one rfl
  exact flag.append halt

private theorem prepareReject (n : Nat) (store : Word) :
    Runs prepareCode (prepCfg (some .rejectStore) none [] store n [] [])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (0, []))) (store.length + n + 4) := by
  have d₁ : ExactRuns prepareCode (prepCfg (some .rejectStore) none [] store n [] [])
      (prepCfg (some .rejectCount) none [] [] n [] []) (store.length + 1) := by
    simpa using discard_runs prepareCode PrepLabel.rejectStore PrepLabel.rejectCount PrepPort.store
      rfl (prepStock [] store n [] []) none
  have d₂ : ExactRuns prepareCode (prepCfg (some .rejectCount) none [] [] n [] [])
      (prepCfg (some .rejectBit) none [] [] 0 [] []) (n + 1) := by
    simpa using discard_runs prepareCode PrepLabel.rejectCount PrepLabel.rejectBit PrepPort.counter
      rfl (prepStock [] [] n [] []) none
  exact (((d₁.append d₂).bounded le_rfl).append (prepareRejectBit none)).mono (by omega)

private theorem prepareCountRuns (store tables : Word) :
    Runs prepareCode (prepCfg (some .count) none tables store 0 [] [])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (prepare (some (store, tables)))))
      (2 * store.length + 4 * tables.length + 12) := by
  cases hr : readUnary tables with
  | none =>
    have run := FrameWordScansSpec.readUnary_runs prepareCode .source .counter (by decide)
      .count .increment .reverseTail .rejectStore rfl rfl (prepStock [] store 0 [] []) none tables
    simp only [hr, prepStock, List.replicate_zero, List.append_nil, updatePrepSource, updatePrepCount] at run
    simpa [prepare, hr, Option.bind_eq_bind] using
      (run.append (prepareReject tables.length store)).mono (by omega :
        2 * tables.length + 1 + (store.length + tables.length + 4) ≤ 2 * store.length + 4 * tables.length + 12)
  | some q =>
    obtain ⟨n, tail⟩ := q
    have hlen : tables.length = n + 1 + tail.length := by
      rw [readUnary_exact.mp hr]
      simp [unary]
      omega
    have run := readUnary_token_runs prepareCode .source .counter (by decide)
      .count .increment .reverseTail .rejectStore rfl rfl (prepStock [] store 0 [] []) none hr
    simp only [prepStock, List.replicate_zero, List.append_nil, updatePrepSource, updatePrepCount] at run
    simpa [prepare, hr, Option.bind_eq_bind] using
      (run.append (prepareAccept n store tail)).mono (by omega :
        2 * n + 1 + (2 * tail.length + 2 * store.length + n + 10) ≤ 2 * store.length + 4 * tables.length + 12)

private theorem prepareRuns (input : Option (Word × Word)) :
    Runs prepareCode (prepCfg (some .start) none (optionalPair input) [] 0 [] [])
      (prepCfg none none [] [] 0 [] (CountedWordLoop.encode (prepare input)))
      (8 * (optionalPair input).length + 18) := by
  cases input with
  | none =>
    have start : Runs prepareCode (prepCfg (some .start) none [] [] 0 [] [])
        (prepCfg (some .rejectBit) none [] [] 0 [] []) 1 := by
      apply Runs.one
      simp [compile, prepareCode]
    exact (start.append (prepareRejectBit none)).mono (by simp [TimeModelSpec.optionalPair])
  | some pair =>
    obtain ⟨store, tables⟩ := pair
    let wire := separatePair (store, tables)
    have start : Runs prepareCode (prepCfg (some .start) none (optionalPair (some (store, tables))) [] 0 [] [])
        (prepCfg (some .decode) (some true) wire [] 0 [] []) 1 := by
      apply Runs.one
      simp [compile, prepareCode, wire, TimeModelSpec.optionalPair]
    have h := FrameWordScans.separatePairDecodeTime prepareCode PrepPort.source PrepPort.store
      PrepPort.buffer (by decide) (by decide) (by decide) PrepLabel.decode PrepLabel.bit PrepLabel.putFalse
      PrepLabel.putTrue PrepLabel.align PrepLabel.count PrepLabel.rejectStore rfl rfl rfl rfl rfl
      (prepStock [] [] 0 [] []) (some true) wire rfl
    have hparse : FrameWordScansSpec.readSeparatePair wire = some (store, tables) :=
      (FrameWordScans.separatePairCodec _ _ _).mpr rfl
    rw [hparse] at h
    have decode : Runs prepareCode (prepCfg (some .decode) (some true) wire [] 0 [] [])
        (prepCfg (some .count) none tables store 0 [] []) (4 * (wire.length + 1)) := by
      simpa using h
    refine ((start.append decode).append (prepareCountRuns store tables)).mono ?_
    simp only [TimeModelSpec.optionalPair, List.length_cons, wire, TopicsUA.CSP.separatePair_length]
    omega

/-- Read the table count and preserve its encoded domain context for the
bounded loop. The copied words and the unary budget are charged explicitly. -/
theorem prepareTime : polyTime optionalPair CountedWordLoop.encode prepare := by
  let tm := FrameWordScansSpec.machine prepareCode PrepPort.source PrepPort.output PrepLabel.start
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (Polynomial.C 8 * Polynomial.X + Polynomial.C 18)
  intro input
  change Runs prepareCode (initList tm ((optionalPair input).map id))
    (haltList tm ((CountedWordLoop.encode (prepare input)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hi : initList tm (optionalPair input) =
      prepCfg (some .start) none (optionalPair input) [] 0 [] [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : haltList tm (CountedWordLoop.encode (prepare input)) =
      prepCfg none none [] [] 0 [] (CountedWordLoop.encode (prepare input)) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  rw [hi, ho]
  exact prepareRuns input

end TableScan


namespace TableScan

open TimeModelSpec (Word optionalPair separatePair polyTime)
open FrameWordScansSpec (Config Instruction Runs ExactRuns compile unaryNext transfer_runs tagTransfer_runs
  readSeparatePair)
open Turing
open Function (update)

set_option backward.isDefEq.respectTransparency false

/-- Accept a table scan only after all declared occurrences have been read
and the last occurrence ends at the end of the input. -/
def finish (input : Word) : Option (Word × Word) := do
  let (store, reports, tail) ← readState input
  if tail.isEmpty then some (store, reports) else none

private inductive FinishPort
  | source | store | reports | buffer | output
  deriving DecidableEq, Fintype

private inductive FinishLabel
  | start | decode (second : Bool) | bit (second : Bool)
  | putFalse (second : Bool) | putTrue (second : Bool) | align (second : Bool)
  | check | reverseReports | emitReports | separator | reverseStore | emitStore | tag | halt
  | rejectSource | rejectStore | rejectReports | rejectBuffer
  deriving Fintype

private def finishCode : FinishLabel → Instruction FinishPort FinishLabel
  | .start => .pop .source (fun b => if b == some true then .decode false else .rejectSource)
  | .decode p => .pop .source (unaryNext (.bit p) (.align p) .rejectSource)
  | .bit p => .pop .source (unaryNext (.putTrue p) (.putFalse p) .rejectSource)
  | .putFalse p => .push .buffer false (.decode p)
  | .putTrue p => .push .buffer true (.decode p)
  | .align false => .transfer .buffer .store (by decide) (.decode true)
  | .align true => .transfer .buffer .reports (by decide) .check
  | .check => .pop .source (fun b => if b.isSome then .rejectSource else .reverseReports)
  | .reverseReports => .transfer .reports .buffer (by decide) .emitReports
  | .emitReports => .transfer .buffer .output (by decide) .separator
  | .separator => .push .output false .reverseStore
  | .reverseStore => .transfer .store .buffer (by decide) .emitStore
  | .emitStore => .tagTransfer .buffer .output (by decide) .tag
  | .tag => .push .output true .halt
  | .halt => .stop
  | .rejectSource => .discard .source .rejectStore
  | .rejectStore => .discard .store .rejectReports
  | .rejectReports => .discard .reports .rejectBuffer
  | .rejectBuffer => .discard .buffer .halt

private def finishStock (src store reports buffer result : Word) : FinishPort → Word
  | .source => src
  | .store => store
  | .reports => reports
  | .buffer => buffer
  | .output => result

private def finishCfg (label : Option FinishLabel) (reg : Option Bool)
    (src store reports buffer result : Word) : Config FinishPort FinishLabel :=
  ⟨label, reg, finishStock src store reports buffer result⟩

@[local simp] private theorem finishSource (s t r b o x : Word) :
    update (finishStock s t r b o) FinishPort.source x = finishStock x t r b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem finishStore (s t r b o x : Word) :
    update (finishStock s t r b o) FinishPort.store x = finishStock s x r b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem finishReports (s t r b o x : Word) :
    update (finishStock s t r b o) FinishPort.reports x = finishStock s t x b o := by
  funext p; cases p <;> rfl

@[local simp] private theorem finishBuffer (s t r b o x : Word) :
    update (finishStock s t r b o) FinishPort.buffer x = finishStock s t r x o := by
  funext p; cases p <;> rfl

@[local simp] private theorem finishOutput (s t r b o x : Word) :
    update (finishStock s t r b o) FinishPort.output x = finishStock s t r b x := by
  funext p; cases p <;> rfl

attribute [local simp] finishCfg finishStock

private def finishCleanup : List (FinishLabel × FinishPort) :=
  [(.rejectSource, .source), (.rejectStore, .store), (.rejectReports, .reports), (.rejectBuffer, .buffer)]

private theorem finishReject (q : Config FinishPort FinishLabel)
    (hql : q.l = some .rejectSource) (hqo : q.stk .output = []) (size : Nat)
    (hsize : ∀ p, (q.stk p).length ≤ size) :
    Runs finishCode q (finishCfg none none [] [] [] [] []) (4 * (size + 1) + 1) := by
  obtain ⟨reg, h⟩ := FrameWordScansSpec.clear_runs finishCode .halt finishCleanup
    ⟨rfl, rfl, rfl, rfl, trivial⟩ q.stk q.var size hsize
  have hs : (fun p => if p ∈ finishCleanup.map Prod.snd then [] else q.stk p) =
      finishStock [] [] [] [] [] := by
    funext p
    cases p <;> simp [finishCleanup, hqo]
  rw [hs] at h
  have hq : (⟨some (FrameWordScansSpec.clearEntry .halt finishCleanup), q.var, q.stk⟩ :
      Config FinishPort FinishLabel) = q := by
    rcases q with ⟨l, r, stk⟩
    change l = some .rejectSource at hql
    subst l
    rfl
  rw [hq] at h
  have halt : Runs finishCode (finishCfg (some .halt) reg [] [] [] [] [])
      (finishCfg none none [] [] [] [] []) 1 := Runs.one rfl
  exact h.append halt

private theorem finishAccept (store reports : Word) :
    Runs finishCode (finishCfg (some .check) none [] store reports [] [])
      (finishCfg none none [] [] [] [] (optionalPair (some (store, reports))))
      (2 * store.length + 2 * reports.length + 8) := by
  have r₀ : Runs finishCode (finishCfg (some .check) none [] store reports [] [])
      (finishCfg (some .reverseReports) none [] store reports [] []) 1 := Runs.one (by
        simp [compile, finishCode])
  have r₁ : ExactRuns finishCode (finishCfg (some .reverseReports) none [] store reports [] [])
      (finishCfg (some .emitReports) none [] store [] reports.reverse []) (reports.length + 1) := by
    simpa using transfer_runs finishCode FinishLabel.reverseReports FinishLabel.emitReports
      FinishPort.reports FinishPort.buffer (by decide) rfl (finishStock [] store reports [] []) none
  have r₂ : ExactRuns finishCode (finishCfg (some .emitReports) none [] store [] reports.reverse [])
      (finishCfg (some .separator) none [] store [] [] reports) (reports.length + 1) := by
    simpa using transfer_runs finishCode FinishLabel.emitReports FinishLabel.separator
      FinishPort.buffer FinishPort.output (by decide) rfl (finishStock [] store [] reports.reverse []) none
  have r₃ : Runs finishCode (finishCfg (some .separator) none [] store [] [] reports)
      (finishCfg (some .reverseStore) none [] store [] [] (false :: reports)) 1 := Runs.one (by
        simp [compile, finishCode])
  have r₄ : ExactRuns finishCode (finishCfg (some .reverseStore) none [] store [] [] (false :: reports))
      (finishCfg (some .emitStore) none [] [] [] store.reverse (false :: reports)) (store.length + 1) := by
    simpa using transfer_runs finishCode FinishLabel.reverseStore FinishLabel.emitStore
      FinishPort.store FinishPort.buffer (by decide) rfl (finishStock [] store [] [] (false :: reports)) none
  have r₅ : ExactRuns finishCode (finishCfg (some .emitStore) none [] [] [] store.reverse (false :: reports))
      (finishCfg (some .tag) none [] [] [] [] (separatePair (store, reports))) (store.length + 1) := by
    simpa [TimeModelSpec.separatePair] using tagTransfer_runs finishCode FinishLabel.emitStore FinishLabel.tag
      FinishPort.buffer FinishPort.output (by decide) rfl
      (finishStock [] [] [] store.reverse (false :: reports)) none
  have r₆ : Runs finishCode (finishCfg (some .tag) none [] [] [] [] (separatePair (store, reports)))
      (finishCfg (some .halt) none [] [] [] [] (optionalPair (some (store, reports)))) 1 := Runs.one (by
        simp [compile, finishCode, TimeModelSpec.optionalPair])
  have r₇ : Runs finishCode (finishCfg (some .halt) none [] [] [] [] (optionalPair (some (store, reports))))
      (finishCfg none none [] [] [] [] (optionalPair (some (store, reports)))) 1 := Runs.one rfl
  exact (((((((r₀.append (r₁.bounded le_rfl)).append (r₂.bounded le_rfl)).append r₃).append
    (r₄.bounded le_rfl)).append (r₅.bounded le_rfl)).append r₆).append r₇).mono (by omega)

private theorem finishRuns (input : Word) :
    Runs finishCode (finishCfg (some .start) none input [] [] [] [])
      (finishCfg none none [] [] [] [] (optionalPair (finish input))) (100 * (input.length + 1)) := by
  let start := finishCfg (some .start) none input [] [] [] []
  let budget := 10 * (input.length + 1)
  let width := input.length + 2 * budget
  have hsize {q : Config FinishPort FinishLabel} (h : Runs finishCode start q budget) (p : FinishPort) :
      (q.stk p).length ≤ width := by
    have hh := h.stackLength_le p
    have hk : (start.stk p).length ≤ input.length := by cases p <;> simp [start]
    exact hh.trans (Nat.add_le_add_right hk _)
  have reject {q : Config FinishPort FinishLabel} (h : Runs finishCode start q budget)
      (hl : q.l = some .rejectSource) (ho : q.stk .output = []) :
      Runs finishCode start (finishCfg none none [] [] [] [] []) (100 * (input.length + 1)) :=
    (h.append (finishReject q hl ho width (hsize h))).mono (by dsimp [width, budget]; omega)
  cases input with
  | nil =>
    have h : Runs finishCode start (finishCfg (some .rejectSource) none [] [] [] [] []) 1 := by
      apply Runs.one
      simp [start, compile, finishCode]
    exact reject (h.mono (by decide)) rfl rfl
  | cons lead input =>
    cases lead
    · have h : Runs finishCode start (finishCfg (some .rejectSource) (some false) input [] [] [] []) 1 := by
        apply Runs.one
        simp [start, compile, finishCode]
      exact reject (h.mono (by dsimp [budget]; omega)) rfl rfl
    · have h : Runs finishCode start (finishCfg (some (.decode false)) (some true) input [] [] [] []) 1 := by
        apply Runs.one
        simp [start, compile, finishCode]
      have first := FrameWordScans.separatePairDecodeTime finishCode FinishPort.source FinishPort.store
        FinishPort.buffer (by decide) (by decide) (by decide) (.decode false) (.bit false) (.putFalse false)
        (.putTrue false) (.align false) (.decode true) .rejectSource rfl rfl rfl rfl rfl
        (finishStock [] [] [] [] []) (some true) input rfl
      simp only [finishStock, finishSource] at first
      unfold finish readState
      cases hf : readSeparatePair input with
      | none =>
        simp only [hf, Option.bind_eq_bind, Option.bind_none]
        rw [hf] at first
        obtain ⟨q, hq, hkeep, runs⟩ := first
        exact reject ((h.append runs).mono (by dsimp [budget]; omega))
          hq (hkeep .output (by decide) (by decide))
      | some pair =>
        obtain ⟨store, payload⟩ := pair
        rw [hf] at first
        simp only [List.append_nil, finishStore] at first
        have hlen : input.length = 2 * store.length + payload.length + 1 := by
          rw [(FrameWordScans.separatePairCodec _ _ _).mp hf, TopicsUA.CSP.separatePair_length]
          omega
        have second := FrameWordScans.separatePairDecodeTime finishCode FinishPort.source FinishPort.reports
          FinishPort.buffer (by decide) (by decide) (by decide) (.decode true) (.bit true) (.putFalse true)
          (.putTrue true) (.align true) .check .rejectSource rfl rfl rfl rfl rfl
          (finishStock [] store [] [] []) none payload rfl
        simp only [finishStock, finishSource] at second
        simp only [hf, Option.bind_eq_bind, Option.bind_some]
        cases hs : readSeparatePair payload with
        | none =>
          rw [hs] at second
          obtain ⟨q, hq, hkeep, run⟩ := second
          exact reject (((h.append first).append run).mono
            (by dsimp [budget]; omega)) hq
            (hkeep .output (by decide) (by decide))
        | some pair =>
          obtain ⟨reports, tail⟩ := pair
          rw [hs] at second
          simp only [List.append_nil, finishReports] at second
          have hslen : payload.length = 2 * reports.length + tail.length + 1 := by
            rw [(FrameWordScans.separatePairCodec _ _ _).mp hs, TopicsUA.CSP.separatePair_length]
            omega
          cases tail with
          | nil =>
            have accept := finishAccept store reports
            exact (((h.append first).append second).append accept).mono
              (by simp only [List.length_nil, List.length_cons] at *; omega)
          | cons b bs =>
            have rejectStep : Runs finishCode (finishCfg (some .check) none (b :: bs) store reports [] [])
                (finishCfg (some .rejectSource) (some b) bs store reports [] []) 1 :=
              Runs.one (by simp [compile, finishCode])
            exact reject ((((h.append first).append second).append rejectStep).mono
              (by dsimp [budget]; omega)) rfl rfl

/-- Complete the table scan, checking its trailing stack is empty, and
return the copied domain store with the unaltered marked report stream. -/
theorem finishTime : polyTime id optionalPair finish := by
  let tm := FrameWordScansSpec.machine finishCode FinishPort.source FinishPort.output FinishLabel.start
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (Polynomial.C 100 * (Polynomial.X + 1))
  intro input
  change Runs finishCode (initList tm (input.map id))
    (haltList tm ((optionalPair (finish input)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  have hi : initList tm input = finishCfg (some .start) none input [] [] [] [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList tm (optionalPair (finish input)) =
      finishCfg none none [] [] [] [] (optionalPair (finish input)) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  rw [hi, ho]
  exact finishRuns input

@[simp] theorem finish_empty : finish [] = none := rfl

theorem finish_state (store written remaining : Word) :
    finish (state store written remaining) =
      if remaining.isEmpty then some (store, written) else none := by
  simp [finish, state_decode, Option.bind_eq_bind]

end TableScan


namespace TableScan

open TimeModelSpec (Word readUnary readList polyTime optionalPair)
open FrameWordScans (recordStream)

set_option backward.isDefEq.respectTransparency false

/-- Scan precisely the listed tables using the unchanged domain dictionary,
returning each report in the original table order. -/
def collect (readOne : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) : Option (Word × Word) := do
  let (store, tables) ← input
  let (n, unread) ← readUnary tables
  let (reports, []) ← readList (readOne store) n unread | none
  some (store, recordStream reports)

theorem collect_agrees (readOne : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) :
    finish ((step readOne)^[(prepare input).1] (prepare input).2) = collect readOne input := by
  cases input with
  | none => rfl
  | some p =>
    obtain ⟨store, tables⟩ := p
    unfold prepare collect
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases h : readUnary tables with
    | none => rfl
    | some q =>
      obtain ⟨n, unread⟩ := q
      simp only [Option.bind_some, Option.getD_some]
      rw [iterate_state]
      cases hs : readList (readOne store) n unread with
      | none => rfl
      | some p =>
        obtain ⟨reports, tail⟩ := p
        simp only [Option.map_some, Option.getD_some, List.nil_append, finish_state, recordStream]
        cases tail <;> rfl

/-- The one-table transducer supplies the only machine premise. The budget
is the declared table count, every iteration has its checked word limit, and
the final check rejects any unread suffix. -/
theorem collectTime (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hstep : polyTime id id (step readOne)) :
    polyTime optionalPair optionalPair (collect readOne) := by
  have h : polyTime optionalPair optionalPair
      (fun input => finish ((step readOne)^[(prepare input).1] (prepare input).2)) :=
    FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp prepareTime
      (iterateTime readOne c hbound hstep)) finishTime
  have he : (fun input => finish ((step readOne)^[(prepare input).1] (prepare input).2)) =
      collect readOne := funext (collect_agrees readOne)
  rwa [he] at h

end TableScan


section TableInspectionWord

namespace RecordNormalization

open TimeModelSpec (Word optionalPair separatePair unary readUnary readList)
open FrameEncodingSpec (TableRecord FrameRecord writeList readTable writeTable)
open FrameWordScansSpec (writeCounted)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- A report starts with the raw row count and rank. The successful
normalization branch carries the full-table flag, rank, and global table
record, with its retained scope identifiers already restored. -/
def encodeInspection (info : TableInspection) : Word :=
  separatePair (unary info.rowCount ++ unary info.rank,
    optionalPair (info.normalized.map (fun (full, table, rank) =>
      (full :: unary rank, writeTable table))))

private def readNormalizedInspection : Word → Option (Option (Bool × TableRecord × Nat))
  | [] => some none
  | true :: input => do
      let (full :: header, body) ← FrameWordScansSpec.readSeparatePair input | none
      let (rank, []) ← readUnary header | none
      let (table, []) ← readTable body | none
      pure (some (full, table, rank))
  | _ => none

def decodeInspectionWord (input : Word) : Option TableInspection := do
  let (raw, normalized) ← FrameWordScansSpec.readSeparatePair input
  let (count, tail) ← readUnary raw
  let (rank, []) ← readUnary tail | none
  let result ← readNormalizedInspection normalized
  pure ⟨count, rank, result⟩

@[simp] theorem decodeInspectionWord_encode (info : TableInspection) :
    decodeInspectionWord (encodeInspection info) = some info := by
  rcases info with ⟨count, rank, result⟩
  let raw := unary count ++ unary rank
  let normalized := optionalPair (result.map fun (full, table, rank) =>
    (full :: unary rank, writeTable table))
  have hpair : FrameWordScansSpec.readSeparatePair (separatePair (raw, normalized)) =
      some (raw, normalized) := (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  have hc : readUnary raw = some (count, unary rank) := readUnary_exact.mpr rfl
  have hr : readUnary (unary rank) = some (rank, []) := readUnary_exact.mpr (by simp)
  have hn : readNormalizedInspection normalized = some result := by
    cases result with
    | none => rfl
    | some p =>
      rcases p with ⟨full, table, rank⟩
      have hpair : FrameWordScansSpec.readSeparatePair
          (separatePair (full :: unary rank, writeTable table)) =
          some (full :: unary rank, writeTable table) :=
        (FrameWordScans.separatePairCodec _ _ _).mpr rfl
      have hr : readUnary (unary rank) = some (rank, []) := readUnary_exact.mpr (by simp)
      have ht : readTable (writeTable table) = some (table, []) := readTable_exact.mpr (by simp)
      change readNormalizedInspection (true :: separatePair (full :: unary rank, writeTable table)) =
        some (some (full, table, rank))
      simp only [readNormalizedInspection, hpair, hr, ht, Option.bind_some, Bind.bind, Pure.pure]
  change decodeInspectionWord (separatePair (raw, normalized)) = _
  simp [decodeInspectionWord, hpair, hc, hr, hn]

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- Read one table and validate its global scope and local payload against
the immutable counted domain store. The trailing frame stream remains
unconsumed. -/
noncomputable def readInspection (store : Word) (input : Word) : Option (Word × Word) := do
  let (T, tail) ← readTable input
  let info ← IndexedDomains.inspect number w k store T
  pure (encodeInspection info, tail)

theorem readInspection_write (ds : List (List Nat)) (T : TableRecord) (tail : Word) :
    readInspection number w k (writeCounted (ds.map (writeList unary))) (writeTable T ++ tail) =
      (inspectTable number w k ds T).map (fun info => (encodeInspection info, tail)) := by
  have h : readTable (writeTable T ++ tail) = some (T, tail) := readTable_exact.mpr rfl
  unfold readInspection
  rw [h]
  simp only [Bind.bind, Option.bind_some, IndexedDomains.inspect_exact]
  cases inspectTable number w k ds T <;> rfl

theorem readInspection_suffix (store input report tail : Word)
    (h : readInspection number w k store input = some (report, tail)) :
    tail.length ≤ input.length := by
  unfold readInspection at h
  obtain ⟨⟨T, rest⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨info, _, hi⟩ := Option.bind_eq_some_iff.mp h
  have hp : (encodeInspection info, rest) = (report, tail) := Option.some.inj hi
  rw [← (Prod.mk.inj hp).2, readTable_exact.mp ht, List.length_append]
  exact Nat.le_add_left _ _

end RecordNormalization

end TableInspectionWord


section GatherSubmission

open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncodingSpec (writeList)
open FrameLocalTablesSpec (tableReply)

namespace RetainedPair

/-- Run a typed word subroutine on the first payload and copy through the
second payload. The input encoding is kept explicit for nested pairs. -/
theorem mapLeftEncoded {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) :
    polyTime (fun p : α × Word => separatePair (ea p.1, p.2)) separatePair
      (fun p => (eb (f p.1), p.2)) := by
  let ea' (p : α × Word) := separatePair (ea p.1, p.2)
  let em (p : Word × α) := separatePair (p.1, ea p.2)
  have hswap : polyTime ea' em (fun p : α × Word => (p.2, p.1)) :=
    reencode (fun p : α × Word => (ea p.1, p.2)) (fun _ => rfl) (fun _ => rfl) swapTime
  have hmap : polyTime em separatePair (fun p : Word × α => (p.1, eb (f p.2))) :=
    mapRightEncoded false ea some (fun _ => rfl) hf
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hswap hmap) swapTime

end RetainedPair

namespace IndexedDomains

/-- A scope and its unchanged domain store precede the row block. -/
def gatherEncoding (p : (Word × Word) × Word) : Word :=
  separatePair (separatePair p.1, p.2)

private def stagedTable (p : Word × Word) : Word :=
  RetainedPair.selectPayload (QueryDispatch.strip p.1 ++ p.2, p.1)

private theorem stagedTableTime : polyTime separatePair id stagedTable := by
  have hleft : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  have hconcat : polyTime separatePair id (fun p : Word × Word => QueryDispatch.strip p.1 ++ p.2) :=
    FrameWordScans.polyTime_comp (RetainedPair.mapLeft QueryDispatch.stripTime) RetainedPair.concatTime
  have hboth := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hconcat hleft
  exact FrameWordScans.polyTime_comp hboth RetainedPair.selectPayloadTime

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

noncomputable def submitGathered (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : (Word × Word) × Word) : Word :=
  match gather input.1 with
  | true :: selected => tableReply number w k (selected ++ input.2)
  | _ => []

/-- Run the scoped store reads, reconstruct the local input, and submit it
to the bounded table dictionary. Failed gathers never produce a table reply. -/
theorem submitGatheredTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime gatherEncoding id (submitGathered number w k) := by
  have htable : polyTime id id (tableReply number w k) :=
    FrameWordScans.polyTime_comp ((FrameLocalTables.localTime.{a,0}).1 number w k).1
      RetainedPair.secondTime
  have h := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp (RetainedPair.mapLeftEncoded gatherTime) stagedTableTime) htable
  change polyTime (fun p : (Word × Word) × Word => separatePair (separatePair p.1, p.2)) id _
  convert h using 1
  funext input
  unfold submitGathered
  simp only [Function.comp_apply, id_eq]
  have forms : ∃ o, gather input.1 = FrameWordScansSpec.reply o := by
    unfold gather
    exact ⟨_, rfl⟩
  obtain ⟨o, ho⟩ := forms
  rw [ho]
  cases o with
  | none => rfl
  | some payload => rfl

theorem submitGathered_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (scope : List Nat) (store rows : Word) :
    submitGathered number w k ((writeList unary scope, store), rows) =
      ((tableInput store scope rows).map (tableReply number w k)).getD [] := by
  simp only [submitGathered, gather_scope]
  unfold tableInput
  cases scope.mapM (fun i => readReply (lookup (unary i, store))) <;>
    simp [FrameWordScansSpec.reply, List.append_assoc]

end IndexedDomains
end GatherSubmission


section OrderedDomainGather

namespace IndexedDomains

open TimeModelSpec (Word polyTime unary separatePair decisionBit)
open FrameEncodingSpec (writeList)
open ExternalStreamCompilation (validScope scopeOrderTime)

def scopeStore (p : List Nat × Word) : Word :=
  separatePair (writeList unary p.1, p.2)

/-- A typed counted scope is submitted to index access only if it satisfies
the fixed arity bound and has strictly increasing global ordinals. -/
def gatherOrdered (k : Nat) (p : List Nat × Word) : Word :=
  if validScope k p.1 then gather (writeList unary p.1, p.2) else []

theorem gatherOrderedTime (k : Nat) : polyTime scopeStore id (gatherOrdered k) := by
  let selectFlag (input : Word) := if input = [true] then [true] else []
  have hflag : polyTime id id selectFlag := by
    have hf : FrameLocalTablesSpec.RetainingTime selectFlag :=
      FrameLocalTables.finiteLookupTime 1 _ (fun input h => by
        have hn : input ≠ [true] := by
          intro he
          rw [he] at h
          exact (Nat.lt_irrefl 1) h
        exact ite_eq_right hn)
    exact FrameWordScans.polyTime_comp hf RetainedPair.secondTime
  have hchecked : polyTime (writeList unary) id (fun scope : List Nat =>
      if validScope k scope then [true] else []) := by
    have h : polyTime decisionBit id (selectFlag ∘ decisionBit) :=
      RetainedPair.reencode (decisionBit : Bool → Word) (eb := (id : Word → Word))
        (f := selectFlag) (fun _ => rfl) (fun _ => rfl) hflag
    have hc := FrameWordScans.polyTime_comp (scopeOrderTime k) h
    exact RetainedPair.reencode (id : List Nat → List Nat) (eb := (id : Word → Word))
      (f := selectFlag ∘ decisionBit ∘ validScope k) (fun _ => rfl)
      (fun scope => by
        cases hcase : validScope k scope <;>
          simp [Function.comp_def, selectFlag, TimeModelSpec.decisionBit, hcase]) hc
  have hinput : polyTime scopeStore (writeList unary) (Prod.fst : List Nat × Word → List Nat) := by
    have hf : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
      show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2,p.1))) from
        FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
    exact RetainedPair.reencode (fun p : List Nat × Word => (writeList unary p.1, p.2))
      (eb := (id : Word → Word)) (f := Prod.fst) (fun _ => rfl) (fun _ => rfl) hf
  have hg : polyTime scopeStore id (fun p : List Nat × Word => gather (writeList unary p.1, p.2)) :=
    RetainedPair.reencode (fun p : List Nat × Word => (writeList unary p.1, p.2))
      (eb := (id : Word → Word)) (f := gather) (fun _ => rfl) (fun _ => rfl) gatherTime
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    hg (FrameWordScans.polyTime_comp hinput hchecked)
  have hc := FrameWordScans.polyTime_comp h RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : List Nat × Word → List Nat × Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ hc
  rintro ⟨scope, store⟩
  unfold gatherOrdered
  cases hcase : validScope k scope <;> simp [Function.comp_def, RetainedPair.selectPayload, hcase]

theorem gatherOrdered_exact (k : Nat) (scope : List Nat) (store : Word) :
    gatherOrdered k (scope, store) =
      if scope.length ≤ k ∧ scope.Pairwise (· < ·) then
        FrameWordScansSpec.reply (tableInput store scope [])
      else [] := by
  simp [gatherOrdered, validScope, gather_scope]

end IndexedDomains

end OrderedDomainGather


section LocalTableReplyParts

namespace TableReplyParts

open TimeModelSpec (Word unary readUnary polyTime separatePair optionalPair)
open FrameEncodingSpec (readCounted writeList)
open FrameLocalTablesSpec (tableReply rawBound rawSummary normalizeReply rawWord rowsWord
  counted mask RawTable orderedRows tokens)
open FiniteDecisionSpec
open RecordNormalization (TableInspection inspectReply)

set_option backward.isDefEq.respectTransparency false

structure NormalizedParts where
  full : Bool
  mask : Word
  rows : List (List Nat)
  rank : Nat

structure Parts where
  rowCount : Nat
  rank : Nat
  normalized : Option NormalizedParts

private def readBit : Word → Option (Bool × Word)
  | [] => none
  | b :: bs => some (b, bs)

private theorem readBit_exact {input : Word} {b : Bool} {rest : Word} :
    readBit input = some (b, rest) ↔ input = [b] ++ rest := by
  cases input <;> simp [readBit]

/-- The local dictionary's raw summary and optional normalized table
sections parsed without consulting the variable identifiers. -/
def read (input : Word) : Option Parts := do
  let true :: rest := input | none
  let (_, rest) ← readCounted readUnary rest
  let (rowCount, rest) ← readUnary rest
  let (rank, rest) ← readUnary rest
  match rest with
  | [] => some ⟨rowCount, rank, none⟩
  | true :: full :: tail =>
    let (bits, tail) ← readCounted readBit tail
    let (rows, tail) ← readCounted (readCounted readUnary) tail
    let (normalizedRank, []) ← readUnary tail | none
    some ⟨rowCount, rank, some ⟨full, bits, rows, normalizedRank⟩⟩
  | _ => none

def rawFields (p : Parts) : Word :=
  unary p.rowCount ++ unary p.rank

def maskField (p : NormalizedParts) : Word :=
  writeList (fun b => [b]) p.mask

def rowField (p : NormalizedParts) : Word :=
  writeList (writeList unary) p.rows

def normalizedFields (p : NormalizedParts) : Word × Word :=
  (p.full :: unary p.rank, separatePair (maskField p, rowField p))

def encode (p : Option Parts) : Word :=
  optionalPair (p.map fun x => (rawFields x, optionalPair (x.normalized.map normalizedFields)))

def toInspection (scope : List Nat) (p : Parts) : TableInspection :=
  ⟨p.rowCount, p.rank, p.normalized.map fun n =>
    (n.full, ⟨(scope.zip n.mask).filterMap (fun q => if q.2 then some q.1 else none), n.rows⟩,
      n.rank)⟩


theorem read_inspectReply (scope : List Nat) (input : Word) :
    inspectReply scope input = (read input).map (toInspection scope) := by
  have hbit : RecordNormalization.readBit = readBit := by
    funext w
    cases w <;> rfl
  unfold inspectReply read
  rw [hbit]
  cases input with
  | nil => rfl
  | cons b head =>
    cases b with
    | false => rfl
    | true =>
      dsimp only [Bind.bind]
      cases hd : readCounted readUnary head with
      | none => simp only [Option.bind_none, Option.map_none]
      | some q =>
        obtain ⟨domains, afterDomains⟩ := q
        simp only [Option.bind_some]
        cases hc : readUnary afterDomains with
        | none => simp
        | some p =>
          obtain ⟨rowCount, afterCount⟩ := p
          simp only [Option.bind_some]
          cases hr : readUnary afterCount with
          | none => simp
          | some p =>
            obtain ⟨rank, suffix⟩ := p
            simp only [Option.bind_some]
            cases suffix with
            | nil => rfl
            | cons b rest =>
              cases b with
              | false => rfl
              | true =>
                cases rest with
                | nil => rfl
                | cons full tail =>
                  cases hm : readCounted readBit tail with
                  | none => simp [hm]
                  | some q =>
                    obtain ⟨bits, rest⟩ := q
                    simp only [hm, Option.bind_some]
                    cases ht : readCounted (readCounted readUnary) rest with
                    | none => simp
                    | some q =>
                      obtain ⟨rows, rest⟩ := q
                      simp only [Option.bind_some]
                      cases hr : readUnary rest with
                      | none => simp
                      | some q =>
                        obtain ⟨newRank, rest⟩ := q
                        cases rest <;> simp [toInspection]

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem read_written (domainSizes : List Nat) (rowCount rank : Nat)
    (normal : Option NormalizedParts) :
    read (true :: (writeList unary domainSizes ++ unary rowCount ++ unary rank ++
      (match normal with
      | none => []
      | some n => [true, n.full] ++ maskField n ++ rowField n ++ unary n.rank))) =
    some ⟨rowCount, rank, normal⟩ := by
  simp only [read, List.append_assoc]
  rw [(readValues_exact _ _ _).mpr rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  rw [readUnary_exact.mpr rfl]
  simp only [Option.bind_some]
  cases normal with
  | none => rfl
  | some p =>
    simp only [List.cons_append, List.nil_append, maskField, rowField]
    rw [(readCounted_exact readBit_exact p.mask _ _).mpr rfl]
    simp only [Option.bind_some]
    rw [(readValueLists_exact p.rows _ _).mpr rfl]
    simp only [Option.bind_some]
    rw [readUnary_exact.mpr (List.append_nil _).symm]
    rfl

universe a
variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
  (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private def canonicalNormal {r : Nat} (T : RawTable A r) : Option NormalizedParts :=
  if (∀ i, (T.domains i).Nonempty) ∧ T.rows.Nonempty then
    let Q := ExplicitCSPTablesSpec.normalize T.table
    some ⟨decide (ExplicitCSPTablesSpec.isFull Q), mask Q.scope,
      (orderedRows Q).map (tokens number),
      ExplicitCSPTablesSpec.rank (Fintype.card A) k Q⟩
  else none

private theorem read_good {r : Nat} (T : RawTable A r) :
    read (true :: (rawSummary k T ++ normalizeReply number k T)) =
    some ⟨T.rows.card, ExplicitCSPTablesSpec.rank (Fintype.card A) k T.table,
      canonicalNormal number k T⟩ := by
  have h := read_written (List.ofFn fun i => (T.domains i).card) T.rows.card
    (ExplicitCSPTablesSpec.rank (Fintype.card A) k T.table) (canonicalNormal number k T)
  unfold rawSummary normalizeReply canonicalNormal at *
  split <;> simp_all [counted, maskField, rowField, rowsWord, writeList, List.append_assoc]
  exact h

/-- The truth mask is indexed by precisely the arity of the raw lookup
argument, also when some or all positions are subsequently removed. -/
theorem maskLength {r : Nat} {tail input : Word} (harg : readUnary input = some (r, tail))
    {parts : Parts} {norm : NormalizedParts}
    (hparts : read (tableReply number w k input) = some parts)
    (hnorm : parts.normalized = some norm) : norm.mask.length = r := by
  unfold tableReply at hparts
  rw [harg] at hparts
  by_cases hr : r ≤ k
  · simp only [hr, ite_true] at hparts
    cases hT : FrameLocalTablesSpec.decodeRaw number r input with
    | none => simp [hT, read] at hparts
    | some T =>
      by_cases hc : ∀ i, Frame.operationClosed (w := w) (T.domains i)
      · rw [hT] at hparts
        dsimp only at hparts
        rw [ite_eq_left hc, read_good number k T] at hparts
        obtain rfl := Option.some.inj hparts
        unfold canonicalNormal at hnorm
        split at hnorm
        · obtain rfl := Option.some.inj hnorm
          simp [mask]
        · contradiction
      · simp [hT, hc, read] at hparts
  · simp [hr, read] at hparts

/-- A finite lookup decodes the local reply directly from its bounded raw
argument. It charges reading the whole word on oversize rejection. -/
theorem time : polyTime id encode (fun input => read (tableReply number w k input)) := by
  let F := fun input => encode (read (tableReply number w k input))
  have hk : FrameLocalTablesSpec.RetainingTime F := by
    apply FrameLocalTables.finiteLookupTime (rawBound (Fintype.card A) k)
    intro input hsize
    have hempty : tableReply number w k input = [] := by
      by_contra h
      have hp : (tableReply number w k input).isEmpty = false := by
        simpa [List.isEmpty_eq_false_iff] using h
      obtain ⟨r, T, hArity, hArg, _⟩ := ((FrameLocalTables.localReplyCorrect number w k).2.1 input).mp hp
      exact Nat.not_lt_of_ge ((FrameLocalTables.localWordBounds number).2 k r T hArity) (hArg ▸ hsize)
    change encode (read (tableReply number w k input)) = []
    rw [hempty]
    rfl
  change polyTime id separatePair (fun input => (input, F input)) at hk
  have ht := FrameWordScans.polyTime_comp hk RetainedPair.secondTime
  have hF : polyTime id id F := by simpa only [Function.comp_def] using ht
  exact RetainedPair.reencode (id : Word → Word) (eb := id) (f := F) (fun _ => rfl) (fun _ => rfl) hF

end TableReplyParts

end LocalTableReplyParts


namespace TableScan

open TimeModelSpec (Word unary readUnary readList)
open FrameEncodingSpec (TableRecord writeList readCounted readTable FrameRecord)
open FrameWordScans (recordStream)

set_option backward.isDefEq.respectTransparency false

private theorem readList_report (reader : Word → Option (Word × Word))
    (report : TableRecord → Option Word)
    (h : ∀ input, reader input = (readTable input).bind
      (fun (T, tail) => (report T).map fun word => (word, tail))) (n : Nat) (input : Word) :
    readList reader n input = (readList readTable n input).bind
      (fun (ts, tail) => (ts.mapM report).map fun words => (words, tail)) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases ht : readTable input with
    | none => simp [readList, h, ht]
    | some p =>
      obtain ⟨T, tail⟩ := p
      cases hT : report T <;>
        cases htail : readList readTable n tail <;>
        simp [readList, h input, ht, hT, ih, htail, List.mapM_cons]
      rename_i value next
      obtain ⟨ts, finish⟩ := next
      cases ts.mapM report <;> simp

/-- Inspect a full input word by validating the domain header and preserving
the exact table list. The one-table reader may reject an occurrence according
to the finite dictionary and the report required by the caller. -/
def collectRecord (test : Word → Bool) (report : List (List Nat) → TableRecord → Option Word)
    (input : Word) : Option (Word × Word) := do
  let R ← FrameEncodingSpec.readRecord input
  if R.domains.all (fun d => test (writeList unary d)) then
    let rs ← R.tables.mapM (report R.domains)
    some (DomainHeader.encode R.domains, recordStream rs)
  else none

theorem collect_frameRecord (test : Word → Bool)
    (report : List (List Nat) → TableRecord → Option Word)
    (readOne : Word → Word → Option (Word × Word))
    (h : ∀ ds input, readOne (DomainHeader.encode ds) input =
      (readTable input).bind (fun (T, tail) => (report ds T).map fun word => (word, tail)))
    (input : Word) :
    collect readOne (DomainHeader.paired test input) = collectRecord test report input := by
  unfold DomainHeader.paired collect collectRecord FrameEncodingSpec.readRecord
  rw [DomainHeader.read_eq]
  cases hd : readCounted (readCounted readUnary) input with
  | none => rfl
  | some p =>
    obtain ⟨ds, tables⟩ := p
    cases hgood : ds.all (fun d => test (writeList unary d))
    · simp only [hgood, Option.filter, Bool.false_eq_true, ite_false, Option.map_none,
        Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases htables : readCounted readTable tables with
      | none => rfl
      | some p =>
        obtain ⟨ts, tail⟩ := p
        cases tail with
        | nil => simp only [Option.pure_def, Option.bind_some, hgood, Bool.false_eq_true, ite_false]
        | cons => rfl
    · simp only [hgood, Option.filter, ite_true, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      unfold FrameEncodingSpec.readCounted
      cases hn : readUnary tables with
      | none => rfl
      | some p =>
        obtain ⟨n, tail⟩ := p
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [readList_report (readOne (DomainHeader.encode ds)) (report ds) (h ds)]
        cases hparse : readList readTable n tail with
        | none => rfl
        | some p =>
          obtain ⟨ts, suffix⟩ := p
          cases suffix with
          | nil =>
            cases hr : ts.mapM (report ds) <;>
              simp only [hr, hgood, Option.bind_some, Option.bind_none, Option.map_some,
                Option.map_none, ite_true, Option.pure_def]
          | cons =>
            simp only [Option.bind_some, Option.bind_none]
            cases ts.mapM (report ds) <;> rfl

end TableScan


section InspectionCollection

namespace RecordNormalization

open TimeModelSpec (Word optionalPair polyTime unary readList)
open FrameEncodingSpec (TableRecord writeList readTable writeTable)
open FrameWordScansSpec (writeCounted)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

noncomputable def inspectionReport (ds : List (List Nat)) (T : TableRecord) : Option Word :=
  (inspectTable number w k ds T).map encodeInspection

noncomputable def readFrameInspection (store input : Word) : Option (Word × Word) :=
  readInspection number w k (DomainHeader.dropCounts store) input

theorem readFrameInspection_header (ds : List (List Nat)) (input : Word) :
    readFrameInspection number w k (DomainHeader.encode ds) input =
      (readTable input).bind fun (T, tail) =>
        (inspectionReport number w k ds T).map fun report => (report, tail) := by
  unfold readFrameInspection readInspection
  rw [DomainHeader.dropCounts_encode]
  cases h : readTable input with
  | none => rfl
  | some p =>
    rcases p with ⟨T, tail⟩
    have h' := IndexedDomains.inspect_exact number w k ds T
    simp only [h, Bind.bind, Option.bind_some, h', inspectionReport]
    cases inspectTable number w k ds T <;> rfl

/-- The collector validates the complete frame word before exposing the
domain header and marked table reports. The step interface covers the
shared local validation and normalization needed by the control and
normalization consumers. -/
noncomputable def collectInspections (input : Word) : Option (Word × Word) :=
  TableScan.collectRecord (DomainHeader.closedTest number w) (inspectionReport number w k) input

theorem collectInspectionsTime (c : Nat)
    (hsize : ∀ store input report tail,
      readFrameInspection number w k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hstep : polyTime id id (TableScan.step (readFrameInspection number w k))) :
    polyTime id optionalPair (collectInspections number w k) := by
  have hcollect := TableScan.collectTime (readFrameInspection number w k) c hsize hstep
  have h := FrameWordScans.polyTime_comp (DomainHeader.closedPairTime number w) hcollect
  have he : TableScan.collect (readFrameInspection number w k) ∘
      DomainHeader.paired (DomainHeader.closedTest number w) =
      collectInspections number w k := by
    funext input
    exact TableScan.collect_frameRecord (DomainHeader.closedTest number w)
      (inspectionReport number w k) (readFrameInspection number w k)
      (readFrameInspection_header number w k) input
  rwa [← he]

end RecordNormalization

end InspectionCollection


section MaskInputAssembly

namespace ScopeMask

open TimeModelSpec (Word polyTime unary separatePair optionalPair)
open FrameEncodingSpec (writeList)
open Polynomial (X)

set_option backward.isDefEq.respectTransparency false

/-- Project the first of two typed encodings after reading both wire formats. -/
theorem pairFirst {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (fun p : α × β => separatePair (ea p.1, eb p.2)) ea Prod.fst := by
  have h := FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime
  exact RetainedPair.reencode (fun p : α × β => (ea p.1, eb p.2))
    (fun _ => rfl) (fun _ => rfl) h

/-- Project the second of two typed encodings. -/
theorem pairSecond {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (fun p : α × β => separatePair (ea p.1, eb p.2)) eb Prod.snd :=
  RetainedPair.reencode (fun p : α × β => (ea p.1, eb p.2))
    (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime

/-- Extract the unary identifiers from a known parsed counted scope word.
The machine scans the unary count and performs the counted identity loop. -/
theorem scopePayloadTime : polyTime (writeList unary) id (List.flatMap unary) := by
  have hid : polyTime (id : Word → Word) id id := by
    have h := FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
    exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h
  have hsize (n : Nat) (bits : Word) (i : Nat) (_hi : i ≤ n) :
      (id^[i] bits).length ≤ (X : Polynomial Nat).eval (CountedWordLoop.encode (n, bits)).length := by
    simp [CountedWordLoop.encode, CountedWordLoop.encodeWith]
  have h := CountedWordLoop.iterateTime hid X hsize
  exact RetainedPair.reencode (fun xs : List Nat => (xs.length, xs.flatMap unary))
    (fun _ => rfl) (fun _ => by simp) h

/-- The original identifier list precedes the mask and rows as separately
encoded words before reassembly. -/
def encodeFields (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

def joinFields (p : Word × Word × Word) : Word :=
  p.2.1 ++ p.1 ++ p.2.2

/-- Reassemble the mask-first input while preserving all three word fields
until the explicit concatenation steps. -/
theorem joinFieldsTime : polyTime encodeFields id joinFields := by
  have hids := pairFirst (id : Word → Word) separatePair
  have htail := pairSecond (id : Word → Word) separatePair
  have hmask := FrameWordScans.polyTime_comp htail (pairFirst (id : Word → Word) (id : Word → Word))
  have hrows := FrameWordScans.polyTime_comp htail RetainedPair.secondTime
  have hpair := RetainedPair.fanout hids hrows
  have hjoined := FrameWordScans.polyTime_comp hpair RetainedPair.concatTime
  have hfinal := FrameWordScans.polyTime_comp (RetainedPair.fanout hmask hjoined) RetainedPair.concatTime
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => by simp [joinFields, List.append_assoc]) hfinal

theorem attachFieldsTime (k : Nat) :
    polyTime encodeFields optionalPair (fun p => attach k (joinFields p)) :=
  FrameWordScans.polyTime_comp joinFieldsTime (time k)

end ScopeMask

end MaskInputAssembly


section OrderedSubmission

open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncodingSpec (writeList)
open FrameLocalTablesSpec (tableReply)

namespace IndexedDomains

/-- The checked global scope and its immutable domain dictionary are the
first field. The table rows follow as a separate field. -/
def orderedSubmissionEncoding (p : (List Nat × Word) × Word) : Word :=
  separatePair (scopeStore p.1, p.2)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

noncomputable def submitOrdered (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (input : (List Nat × Word) × Word) : Word :=
  match gatherOrdered k input.1 with
  | true :: selected => tableReply number w k (selected ++ input.2)
  | _ => []

theorem submitOrderedTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime orderedSubmissionEncoding id (submitOrdered number w k) := by
  have htable : polyTime id id (tableReply number w k) :=
    FrameWordScans.polyTime_comp ((FrameLocalTables.localTime.{a,0}).1 number w k).1
      RetainedPair.secondTime
  have h := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp (RetainedPair.mapLeftEncoded (gatherOrderedTime k)) stagedTableTime) htable
  change polyTime (fun p : (List Nat × Word) × Word => separatePair (scopeStore p.1, p.2)) id _
  convert h using 1
  funext input
  unfold submitOrdered
  simp only [Function.comp_apply, id_eq]
  have forms : ∃ o, gatherOrdered k input.1 = FrameWordScansSpec.reply o := by
    unfold gatherOrdered gather
    split
    · exact ⟨_, rfl⟩
    · exact ⟨none, rfl⟩
  obtain ⟨o, ho⟩ := forms
  rw [ho]
  cases o <;> rfl

theorem submitOrdered_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (scope : List Nat) (store rows : Word) :
    submitOrdered number w k ((scope, store), rows) =
      if scope.length ≤ k ∧ scope.Pairwise (· < ·) then
        ((tableInput store scope rows).map (tableReply number w k)).getD []
      else [] := by
  simp only [submitOrdered, gatherOrdered_exact]
  by_cases h : scope.length ≤ k ∧ scope.Pairwise (· < ·)
  · simp only [h]
    unfold tableInput
    cases scope.mapM (fun i => readReply (lookup (unary i, store))) <;>
      simp [FrameWordScansSpec.reply, List.append_assoc]
  · simp [h]

end IndexedDomains
end OrderedSubmission


section TypedTableLoop

open TimeModelSpec (Word polyTime pairWords unary optionalPair)
open Polynomial (C X)

namespace TableScan

abbrev ScanState := Option (Word × Word × Word)

/-- Every loop intermediate is either the empty rejecting state or one
canonical triple. The typed step can reuse the existing pair transducers. -/
def encodeState : ScanState → Word
  | none => []
  | some (store, written, remaining) => state store written remaining

def stepState (readOne : Word → Word → Option (Word × Word)) (input : ScanState) : ScanState := do
  let (store, written, remaining) ← input
  let (report, tail) ← readOne store remaining
  some (store, written ++ pairWords report [], tail)

theorem stepState_agrees (readOne : Word → Word → Option (Word × Word)) (input : ScanState) :
    encodeState (stepState readOne input) = step readOne (encodeState input) := by
  cases input with
  | none => rfl
  | some q =>
    obtain ⟨store, written, remaining⟩ := q
    rw [encodeState, step_state]
    unfold stepState
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases readOne store remaining with
    | none => rfl
    | some p => cases p; rfl

theorem iteratedState_agrees (readOne : Word → Word → Option (Word × Word)) (n : Nat)
    (input : ScanState) :
    encodeState ((stepState readOne)^[n] input) = (step readOne)^[n] (encodeState input) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih, stepState_agrees]

private theorem encStateSize
    (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1)) :
    ∃ size : Polynomial Nat, ∀ (n : Nat) (value : ScanState) i, i ≤ n →
      (encodeState ((stepState readOne)^[i] value)).length ≤
        size.eval (CountedWordLoop.encodeWith encodeState (n, value)).length := by
  let size : Polynomial Nat := X + C 2 * X * (C (2 * c) * X + C 1)
  refine ⟨size, ?_⟩
  intro n value i hi
  rw [iteratedState_agrees]
  cases value with
  | none =>
    change ((step readOne)^[i] []).length ≤ _
    rw [Function.iterate_fixed (step_empty readOne)]
    exact Nat.zero_le _
  | some v =>
    obtain ⟨store, written, remaining⟩ := v
    let s := (CountedWordLoop.encodeWith encodeState (n, some (store, written, remaining))).length
    change ((step readOne)^[i] (state store written remaining)).length ≤ size.eval s
    rw [iterate_state]
    have hraw : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ s := by
      simp only [s, CountedWordLoop.encodeWith, encodeState, List.length_append, state_length]
      omega
    have hn : n ≤ s := by
      simp [s, CountedWordLoop.encodeWith, unary]
    have hsize : size.eval s = s + 2 * s * (2 * c * s + 1) := by simp [size]
    rw [hsize]
    cases h : TimeModelSpec.readList (readOne store) i remaining with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨reports, tail⟩ := p
      simp only [Option.map_some, Option.getD_some, state_length, List.length_append]
      obtain ⟨htail, hout⟩ := output_size readOne c hbound store i remaining reports tail h
      have hlocal := Nat.mul_le_mul_left c
        (show store.length + remaining.length + 1 ≤ s by omega)
      have hper : 2 * (c * (store.length + remaining.length + 1)) + 1 ≤ 2 * c * s + 1 := by
        rw [Nat.mul_assoc 2 c s]
        omega
      have hall := Nat.mul_le_mul_left i hper
      have hitems := Nat.mul_le_mul_right (2 * c * s + 1) (hi.trans hn)
      have hacc := hout.trans (hall.trans hitems)
      rw [Nat.mul_assoc 2 s]
      omega

def prepareState (input : Option (Word × Word)) : Nat × ScanState :=
  ((prepare input).1, readState (prepare input).2)

theorem prepareState_enc (input : Option (Word × Word)) :
    encodeState (prepareState input).2 = (prepare input).2 := by
  cases input with
  | none => rfl
  | some p =>
    obtain ⟨store, tables⟩ := p
    unfold prepareState prepare
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases h : TimeModelSpec.readUnary tables with
    | none => rfl
    | some q =>
      obtain ⟨n, remaining⟩ := q
      simp [state_decode, encodeState]

/-- A typed single-table transition suffices because every reachable loop
state uses the checked canonical encoding emitted by prepare. -/
theorem collectTypedTime (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hstep : polyTime encodeState encodeState (stepState readOne)) :
    polyTime optionalPair optionalPair (collect readOne) := by
  obtain ⟨size, hsize⟩ := encStateSize readOne c hbound
  have hprepare : polyTime optionalPair (CountedWordLoop.encodeWith encodeState) prepareState :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold CountedWordLoop.encodeWith CountedWordLoop.encode
        change unary (prepare input).1 ++ encodeState (prepareState input).2 =
          unary (prepare input).1 ++ (prepare input).2
        rw [prepareState_enc]) prepareTime
  have hfinish : polyTime encodeState optionalPair (finish ∘ encodeState) :=
    RetainedPair.reencode encodeState (fun _ => rfl) (fun _ => rfl) finishTime
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprepare
    (CountedWordLoop.iterateEncodedTime hstep size hsize)) hfinish
  convert h using 1
  funext input
  simp only [Function.comp_apply, iteratedState_agrees, prepareState_enc]
  exact (collect_agrees readOne input).symm

end TableScan
end TypedTableLoop


namespace CountedRecords

open TimeModelSpec (Word unary pairWords unpairWords readUnary polyTime)
open FrameWordScansSpec (Instruction Config Runs ExactRuns compile unaryNext transfer_runs)
open FrameWordScans (recordStream)
open FrameEncodingSpec (frameReply)
open Turing
open Function (update)
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

/-- Collect a stream of length-delimited reports into a counted list,
omitting the zero-length reports. -/
def dropEmpty (stream : Word) : Word :=
  frameReply ((readStream stream.length stream).map fun reports =>
    FrameWordScansSpec.writeCounted (reports.filter (fun report => !report.isEmpty)))

private inductive FilterPort
  | source | length | accumulator | kept | output
  deriving DecidableEq, Fintype

private inductive FilterLabel
  | start | restore | size | increment | markTrue | markFalse | item | bit | putFalse | putTrue
  | tick | emit | delimiter | counter | success | halt
  | rejectSource | rejectLength | rejectAccumulator | rejectKept
  deriving Fintype

private def filterCode : FilterLabel → Instruction FilterPort FilterLabel
  | .start => .pop .source (unaryNext .restore .start .emit)
  | .restore => .push .source true .size
  | .size => .pop .source (unaryNext .increment .markFalse .rejectSource)
  | .increment => .push .length true .markTrue
  | .markTrue => .push .accumulator true .size
  | .markFalse => .push .accumulator false .item
  | .item => .pop .length (fun b => if b.isSome then .bit else .tick)
  | .bit => .pop .source (unaryNext .putTrue .putFalse .rejectSource)
  | .putFalse => .push .accumulator false .item
  | .putTrue => .push .accumulator true .item
  | .tick => .push .kept true .start
  | .emit => .transfer .accumulator .output (by decide) .delimiter
  | .delimiter => .push .output false .counter
  | .counter => .transfer .kept .output (by decide) .success
  | .success => .push .output true .halt
  | .halt => .stop
  | .rejectSource => .discard .source .rejectLength
  | .rejectLength => .discard .length .rejectAccumulator
  | .rejectAccumulator => .discard .accumulator .rejectKept
  | .rejectKept => .discard .kept .halt

private def filterStock (source length reversed : Word) (kept : Nat) (output : Word) : FilterPort → Word
  | .source => source
  | .length => length
  | .accumulator => reversed
  | .kept => List.replicate kept true
  | .output => output

private def filterCfg (atLabel : Option FilterLabel) (reg : Option Bool)
    (source length reversed : Word) (kept : Nat) (output : Word) : Config FilterPort FilterLabel :=
  ⟨atLabel, reg, filterStock source length reversed kept output⟩

@[local simp] private theorem filterSource (s l a : Word) (n : Nat) (o x : Word) :
    update (filterStock s l a n o) FilterPort.source x = filterStock x l a n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem filterLength (s l a : Word) (n : Nat) (o x : Word) :
    update (filterStock s l a n o) FilterPort.length x = filterStock s x a n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem filterAcc (s l a : Word) (n : Nat) (o x : Word) :
    update (filterStock s l a n o) FilterPort.accumulator x = filterStock s l x n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem filterKept (s l a : Word) (n : Nat) (o : Word) (m : Nat) :
    update (filterStock s l a n o) FilterPort.kept (List.replicate m true) = filterStock s l a m o := by
  funext p; cases p <;> rfl

@[local simp] private theorem filterKeptEmpty (s l a : Word) (n : Nat) (o : Word) :
    update (filterStock s l a n o) FilterPort.kept [] = filterStock s l a 0 o :=
  filterKept s l a n o 0

@[local simp] private theorem filterOutput (s l a : Word) (n : Nat) (o x : Word) :
    update (filterStock s l a n o) FilterPort.output x = filterStock s l a n x := by
  funext p; cases p <;> rfl

attribute [local simp] filterStock filterCfg

private def active (reports : List Word) : List Word := reports.filter (fun x => !x.isEmpty)

private theorem readStream_runs (fuel : Nat) (input reversed : Word) (kept : Nat) (reg : Option Bool)
    (limit : input.length ≤ fuel) :
    match readStream fuel input with
    | none => ∃ q : Config FilterPort FilterLabel, q.l = some .rejectSource ∧ q.stk .output = [] ∧
        Runs filterCode (filterCfg (some .start) reg input [] reversed kept []) q (8 * (input.length + 1))
    | some records => Runs filterCode (filterCfg (some .start) reg input [] reversed kept [])
        (filterCfg (some .emit) none [] [] ((recordStream (active records)).reverse ++ reversed)
          ((active records).length + kept) []) (8 * (input.length + 1)) := by
  induction fuel generalizing input reversed kept reg with
  | zero =>
    have he : input = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero limit)
    subst input
    exact (Runs.one (by simp [compile, filterCode, unaryNext, active, recordStream])).mono (by decide)
  | succ fuel ih =>
    cases input with
    | nil =>
      have h : Runs filterCode (filterCfg (some .start) reg [] [] reversed kept [])
          (filterCfg (some .emit) none [] [] reversed kept []) 1 :=
        Runs.one (by simp [compile, filterCode, unaryNext])
      simpa [readStream, active, recordStream] using h.mono (by decide : 1 ≤ 8)
    | cons b bits =>
      cases b
      · have first : Runs filterCode (filterCfg (some .start) reg (false :: bits) [] reversed kept [])
            (filterCfg (some .start) (some false) bits [] reversed kept []) 1 := by
          apply Runs.one
          simp [compile, filterCode, unaryNext]
        have next := ih bits reversed kept (some false) (by simp at limit; omega)
        have he : TimeModelSpec.unpairWords (false :: bits) = some ([], bits) := rfl
        simp only [readStream, he, Option.bind_eq_bind, Option.bind_some]
        cases h : readStream fuel bits with
        | none =>
          rw [h] at next
          obtain ⟨q, hq, ho, run⟩ := next
          exact ⟨q, hq, ho, (first.append run).mono (by simp only [List.length_cons]; omega)⟩
        | some xs =>
          rw [h] at next
          simpa [active] using (first.append next).mono
            (by simp only [List.length_cons]; omega :
              1 + 8 * (bits.length + 1) ≤ 8 * ((false :: bits).length + 1))
      · have first₁ : Runs filterCode (filterCfg (some .start) reg (true :: bits) [] reversed kept [])
            (filterCfg (some .restore) (some true) bits [] reversed kept []) 1 := by
          apply Runs.one
          simp [compile, filterCode, unaryNext]
        have first₂ : Runs filterCode (filterCfg (some .restore) (some true) bits [] reversed kept [])
            (filterCfg (some .size) (some true) (true :: bits) [] reversed kept []) 1 := by
          apply Runs.one
          simp [compile, filterCode]
        have pre := first₁.append first₂
        have scan := FrameWordScans.scanMarkedRecord filterCode .source .length .accumulator
          (by decide) (by decide) (by decide) .size .increment .markTrue .markFalse .item .bit
          .putFalse .putTrue .tick .rejectSource rfl rfl rfl rfl rfl rfl rfl rfl
          (filterStock [] [] reversed kept []) (some true) (true :: bits) rfl
        simp only [filterSource] at scan
        cases hpair : TimeModelSpec.unpairWords (true :: bits) with
        | none =>
          rw [hpair] at scan
          obtain ⟨q, hq, hkeep, run⟩ := scan
          simp only [readStream, hpair, Option.bind_eq_bind, Option.bind_none]
          exact ⟨q, hq, hkeep .output (by decide) (by decide) (by decide),
            (pre.append run).mono (by simp only [List.length_cons]; omega)⟩
        | some pair =>
          obtain ⟨x, tail⟩ := pair
          rw [hpair] at scan
          simp only [filterAcc, filterStock] at scan
          have hinput := (TopicsUA.CSP.unpairWords_exact _ _ _).mp hpair
          have hx : x.isEmpty = false := by
            cases x with
            | nil => simp [TimeModelSpec.pairWords] at hinput
            | cons => rfl
          have hlen : tail.length < (true :: bits).length := by
            rw [← hinput, TopicsUA.CSP.pairWords_length]
            omega
          let marked := (pairWords x []).reverse ++ reversed
          have tick : Runs filterCode
              (filterCfg (some .tick) none tail [] marked kept [])
              (filterCfg (some .start) none tail [] marked (kept + 1) []) 1 := by
            apply Runs.one
            simp [compile, filterCode, ← List.replicate_succ]
          have hn := ih tail marked (kept + 1) none (by omega)
          simp only [readStream, hpair, Option.bind_eq_bind, Option.bind_some]
          cases h : readStream fuel tail with
          | none =>
            rw [h] at hn
            obtain ⟨q, hq, ho, run⟩ := hn
            refine ⟨q, hq, ho, (((pre.append scan).append tick).append run).mono ?_⟩
            omega
          | some xs =>
            rw [h] at hn
            simp only [Option.bind_some, Option.pure_def]
            have hactive : active (x :: xs) = x :: active xs := by
              simp [active, hx]
            have hr : (recordStream (active (x :: xs))).reverse ++ reversed =
                (recordStream (active xs)).reverse ++ marked := by
              simp [hactive, recordStream, marked, List.reverse_append, List.append_assoc]
            rw [hr, hactive]
            have hcnt : (active xs).length + (kept + 1) = (x :: active xs).length + kept := by
              simp only [List.length_cons]; omega
            dsimp only at hn
            rw [hcnt] at hn
            exact (((pre.append scan).append tick).append hn).mono (by omega)


private def filterCleanup : List (FilterLabel × FilterPort) :=
  [(.rejectSource, .source), (.rejectLength, .length), (.rejectAccumulator, .accumulator), (.rejectKept, .kept)]

private theorem filterReject (q : Config FilterPort FilterLabel)
    (hql : q.l = some .rejectSource) (hqo : q.stk .output = []) (size : Nat)
    (hsize : ∀ p, (q.stk p).length ≤ size) :
    Runs filterCode q (filterCfg none none [] [] [] 0 []) (4 * (size + 1) + 1) := by
  obtain ⟨reg, h⟩ := FrameWordScansSpec.clear_runs filterCode .halt filterCleanup
    ⟨rfl, rfl, rfl, rfl, trivial⟩ q.stk q.var size hsize
  have hs : (fun p => if p ∈ filterCleanup.map Prod.snd then [] else q.stk p) =
      filterStock [] [] [] 0 [] := by
    funext p
    cases p <;> simp [filterCleanup, hqo]
  rw [hs] at h
  have hq : (⟨some (FrameWordScansSpec.clearEntry .halt filterCleanup), q.var, q.stk⟩ :
      Config FilterPort FilterLabel) = q := by
    rcases q with ⟨l, r, stk⟩
    change l = some .rejectSource at hql
    subst l
    rfl
  rw [hq] at h
  have halt : Runs filterCode (filterCfg (some .halt) reg [] [] [] 0 [])
      (filterCfg none none [] [] [] 0 []) 1 := Runs.one rfl
  exact h.append halt

private theorem filterAccept (reversed : Word) (kept : Nat) :
    Runs filterCode (filterCfg (some .emit) none [] [] reversed kept [])
      (filterCfg none none [] [] [] 0 (true :: (unary kept ++ reversed.reverse)))
      (reversed.length + kept + 5) := by
  have move : ExactRuns filterCode (filterCfg (some .emit) none [] [] reversed kept [])
      (filterCfg (some .delimiter) none [] [] [] kept reversed.reverse) (reversed.length + 1) := by
    simpa using transfer_runs filterCode FilterLabel.emit FilterLabel.delimiter FilterPort.accumulator
      FilterPort.output (by decide) rfl (filterStock [] [] reversed kept []) none
  have delimiter : Runs filterCode (filterCfg (some .delimiter) none [] [] [] kept reversed.reverse)
      (filterCfg (some .counter) none [] [] [] kept (false :: reversed.reverse)) 1 := Runs.one (by
        simp [compile, filterCode])
  have count : ExactRuns filterCode (filterCfg (some .counter) none [] [] [] kept (false :: reversed.reverse))
      (filterCfg (some .success) none [] [] [] 0 (unary kept ++ reversed.reverse)) (kept + 1) := by
    simpa [unary] using transfer_runs filterCode FilterLabel.counter FilterLabel.success FilterPort.kept
      FilterPort.output (by decide) rfl (filterStock [] [] [] kept (false :: reversed.reverse)) none
  have flag : Runs filterCode (filterCfg (some .success) none [] [] [] 0 (unary kept ++ reversed.reverse))
      (filterCfg (some .halt) none [] [] [] 0 (true :: (unary kept ++ reversed.reverse))) 1 :=
    Runs.one (by simp [compile, filterCode])
  have halt : Runs filterCode (filterCfg (some .halt) none [] [] [] 0 (true :: (unary kept ++ reversed.reverse)))
      (filterCfg none none [] [] [] 0 (true :: (unary kept ++ reversed.reverse))) 1 := Runs.one rfl
  exact (((((move.bounded le_rfl).append delimiter).append (count.bounded le_rfl)).append flag).append halt)
    |>.mono (by omega)

private theorem filterRuns (input : Word) :
    Runs filterCode (filterCfg (some .start) none input [] [] 0 [])
      (filterCfg none none [] [] [] 0 (dropEmpty input)) (100 * (input.length + 1)) := by
  let initial := filterCfg (some .start) none input [] [] 0 []
  let budget := 8 * (input.length + 1)
  let width := input.length + 2 * budget
  have hsize {q : Config FilterPort FilterLabel} (h : Runs filterCode initial q budget) (p : FilterPort) :
      (q.stk p).length ≤ width := by
    have hh := h.stackLength_le p
    have hp : (initial.stk p).length ≤ input.length := by cases p <;> simp [initial]
    exact hh.trans (Nat.add_le_add_right hp _)
  have scan := readStream_runs input.length input [] 0 none le_rfl
  unfold dropEmpty
  cases h : readStream input.length input with
  | none =>
    rw [h] at scan
    obtain ⟨q, hq, ho, hr⟩ := scan
    exact (hr.append (filterReject q hq ho width (hsize hr))).mono (by dsimp [width, budget]; omega)
  | some reports =>
    rw [h] at scan
    simp only [List.append_nil, Nat.add_zero] at scan
    let selected := active reports
    let reversed := (recordStream selected).reverse
    have hstream : reversed.length ≤ width := hsize scan .accumulator
    have hcount : (List.replicate selected.length true).length ≤ width := hsize scan .kept
    have accept := filterAccept reversed selected.length
    have he : unary selected.length ++ reversed.reverse = FrameWordScansSpec.writeCounted selected := by
      simp [reversed, recordStream, FrameWordScansSpec.writeCounted]
    rw [he] at accept
    exact (scan.append accept).mono (by
      simp only [List.length_replicate] at hcount
      dsimp [width, budget] at hstream hcount
      omega)

theorem dropEmptyTime : polyTime id id dropEmpty := by
  let p : Polynomial Nat := Polynomial.C 100 * (Polynomial.X + 1)
  apply FrameWordScansSpec.words_polyTime_of_runs filterCode .source .output .start p
  intro input
  have hi : initList (FrameWordScansSpec.machine filterCode .source .output .start) input =
      filterCfg (some .start) none input [] [] 0 [] := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  have ho : haltList (FrameWordScansSpec.machine filterCode .source .output .start) (dropEmpty input) =
      filterCfg none none [] [] [] 0 (dropEmpty input) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext p
    cases p <;> rfl
  rw [hi, ho]
  simpa [p] using filterRuns input

private theorem stream_roundTrip (records : List Word) (fuel : Nat) (h : records.length ≤ fuel) :
    readStream fuel (recordStream records) = some records := by
  induction records generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      have proof : TimeModelSpec.unpairWords (recordStream (x :: xs)) = some (x, recordStream xs) := by
        apply (TopicsUA.CSP.unpairWords_exact _ _ _).mpr
        simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
      have hlen : xs.length ≤ fuel := by simpa using h
      cases hw : recordStream (x :: xs) with
      | nil => simp [hw, TimeModelSpec.unpairWords, readUnary] at proof
      | cons bit rest => simp [readStream, ← hw, proof, ih fuel hlen]

open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans in
theorem dropEmpty_recordStream (records : List Word) :
    dropEmpty (recordStream records) =
      true :: FrameWordScansSpec.writeCounted (records.filter (fun report => !report.isEmpty)) := by
  have h := stream_roundTrip records (recordStream records).length (recordStream_length_ge records)
  simp [dropEmpty, h, frameReply]

end CountedRecords


section InspectionSize

namespace RecordNormalization

open TimeModelSpec (Word unary separatePair optionalPair)
open FrameEncodingSpec (writeList readTable writeTable)
open FrameLocalTablesSpec (rawBound tableReply)
open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

private theorem attachedScope_sublist (scope : List Nat) (mask : List Bool) :
    ((scope.zip mask).filterMap (fun q => if q.2 then some q.1 else none)).Sublist scope := by
  induction scope generalizing mask with
  | nil => simp
  | cons i scope ih =>
    cases mask with
    | nil => simp
    | cons bit mask =>
      cases bit
      · simpa using (ih mask).cons i
      · simpa using (ih mask).cons_cons i

private theorem encodeInspection_attached_le (scope : List Nat) (parts : TableReplyParts.Parts) :
    (encodeInspection (TableReplyParts.toInspection scope parts)).length ≤
      (encodeInspection (TableReplyParts.toInspection [] parts)).length +
        (writeList unary scope).length := by
  rcases parts with ⟨count, rank, norm⟩
  cases norm with
  | none =>
    have h : TableReplyParts.toInspection scope ⟨count, rank, none⟩ =
        TableReplyParts.toInspection [] ⟨count, rank, none⟩ := rfl
    rw [h]
    exact Nat.le_add_right _ _
  | some n =>
    let selected := (scope.zip n.mask).filterMap (fun q => if q.2 then some q.1 else none)
    have hsub : selected.Sublist scope := attachedScope_sublist scope n.mask
    have hlen := hsub.length_le
    have hbits := (hsub.flatMap unary).length_le
    have he : (writeList unary selected).length ≤ (writeList unary scope).length := by
      simp only [writeList, unary, List.length_append, List.length_replicate, List.length_singleton]
      omega
    change
      (separatePair (unary count ++ unary rank, optionalPair
        (some (n.full :: unary n.rank, writeTable ⟨selected, n.rows⟩)))).length ≤
      (separatePair (unary count ++ unary rank, optionalPair
        (some (n.full :: unary n.rank, writeTable ⟨[], n.rows⟩)))).length +
        (writeList unary scope).length
    simp only [TimeModelSpec.optionalPair, TopicsUA.CSP.separatePair_length, List.length_cons,
      writeTable, List.length_append]
    omega

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- A valid table word contributes the bounded lookup data and at most the
length of its original global scope. Scope reconstruction only removes
identifiers. This bound applies to every successful raw scan. -/
theorem readFrameInspection_bound :
    ∃ c, ∀ store input report tail,
      readFrameInspection number w k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1) := by
  let lookupBound := rawBound (Fintype.card A) k
  letI : Finite (ShortWord lookupBound) := shortWord_finite _
  letI : Fintype (ShortWord lookupBound) := Fintype.ofFinite _
  let core := fun arg : ShortWord lookupBound =>
    ((TableReplyParts.read (tableReply number w k arg.val)).map
      (encodeInspection ∘ TableReplyParts.toInspection [])).getD []
  let width := Finset.univ.sup fun a : ShortWord lookupBound => (core a).length
  refine ⟨width + 1, ?_⟩
  intro store input report tail h
  have htail : tail.length ≤ input.length :=
    readInspection_suffix number w k _ _ _ _ h
  refine ⟨htail, ?_⟩
  change readInspection number w k (DomainHeader.dropCounts store) input = _ at h
  unfold readInspection at h
  obtain ⟨⟨T, rest⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨info, hi, he⟩ := Option.bind_eq_some_iff.mp h
  have hreport : encodeInspection info = report := (Prod.mk.inj (Option.some.inj he)).1
  unfold IndexedDomains.inspect at hi
  split at hi
  next hs =>
    obtain ⟨arg, _, hi⟩ := Option.bind_eq_some_iff.mp hi
    rw [TableReplyParts.read_inspectReply] at hi
    obtain ⟨parts, hparts, he⟩ := Option.map_eq_some_iff.mp hi
    subst info
    have hnon : (tableReply number w k arg).isEmpty = false := by
      cases hw : tableReply number w k arg with
      | nil => simp [TableReplyParts.read, hw] at hparts
      | cons bit tail => rfl
    obtain ⟨r, rawTable, hr, harg, _⟩ :=
      (FrameLocalTables.localReplyCorrect number w k).2.1 arg |>.mp hnon
    have hlen : arg.length ≤ lookupBound := by
      rw [← harg]
      exact (FrameLocalTables.localWordBounds number).2 k r rawTable hr
    have hcore : (encodeInspection (TableReplyParts.toInspection [] parts)).length ≤ width := by
      have hsup := Finset.le_sup (f := fun a : ShortWord lookupBound => (core a).length)
        (Finset.mem_univ (⟨arg, hlen⟩ : ShortWord lookupBound))
      simpa [core, hparts] using hsup
    have hscope : (writeList unary T.scope).length ≤ input.length := by
      rw [readTable_exact.mp ht]
      simp only [writeTable, List.length_append]
      omega
    have hreportlen := encodeInspection_attached_le T.scope parts
    rw [hreport] at hreportlen
    rw [Nat.mul_add, Nat.mul_one]
    have hmul := Nat.mul_le_mul (show 1 ≤ width + 1 by omega)
      (show input.length ≤ store.length + input.length by omega)
    simp only [Nat.one_mul] at hmul
    omega
  next => contradiction

end RecordNormalization

end InspectionSize


section InspectedTableLoop

namespace RecordNormalization

open TimeModelSpec (Word polyTime separatePair optionalPair)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- The counted store's statistics occupy two tokens before its ordinal
dictionary. Strip those tokens before submitting the next table. -/
theorem readFrameInspectionTime
    (htable : polyTime separatePair optionalPair
      (fun p : Word × Word => readInspection number w k p.1 p.2)) :
    polyTime separatePair optionalPair
      (fun p : Word × Word => readFrameInspection number w k p.1 p.2) :=
  FrameWordScans.polyTime_comp (RetainedPair.mapLeft DomainHeader.dropCountsTime) htable

/-- Once a checked table step is supplied, the whole validated scan is
polynomial with no separate input-size assumption. -/
theorem collectInspectionsTypedTime
    (hstep : polyTime TableScan.encodeState TableScan.encodeState
      (TableScan.stepState (readFrameInspection number w k))) :
    polyTime id optionalPair (collectInspections number w k) := by
  obtain ⟨c, hc⟩ := readFrameInspection_bound number w k
  have hcollect := TableScan.collectTypedTime (readFrameInspection number w k) c hc hstep
  have h := FrameWordScans.polyTime_comp (DomainHeader.closedPairTime number w) hcollect
  have he : TableScan.collect (readFrameInspection number w k) ∘
      DomainHeader.paired (DomainHeader.closedTest number w) =
      collectInspections number w k := by
    funext input
    exact TableScan.collect_frameRecord (DomainHeader.closedTest number w)
      (inspectionReport number w k) (readFrameInspection number w k)
      (readFrameInspection_header number w k) input
  rwa [← he]

end RecordNormalization

end InspectedTableLoop


section OptionalPairPromotion

open TimeModelSpec (Word separatePair optionalPair polyTime)
open FrameWordScansSpec
open Polynomial (C X)
open Turing
open Function (update)

namespace RetainedPair

set_option backward.isDefEq.respectTransparency false

private inductive PromotePort
  | left | right | buffer | output
  deriving DecidableEq, Fintype

private inductive PromoteLabel
  | decode | bit | putFalse | putTrue | restore
  | inspect | reject | reverseRight | placeRight | delimiter
  | reverseLeft | placeLeft | tag | stop
  deriving Fintype

private def promoteCode : PromoteLabel → Instruction PromotePort PromoteLabel
  | .decode => .pop .right (unaryNext .bit .restore .stop)
  | .bit => .pop .right (unaryNext .putTrue .putFalse .stop)
  | .putFalse => .push .buffer false .decode
  | .putTrue => .push .buffer true .decode
  | .restore => .transfer .buffer .left (by decide) .inspect
  | .inspect => .pop .right (fun b => if b = some true then .reverseRight else .reject)
  | .reject => .discard .left .stop
  | .reverseRight => .transfer .right .buffer (by decide) .placeRight
  | .placeRight => .transfer .buffer .output (by decide) .delimiter
  | .delimiter => .push .output false .reverseLeft
  | .reverseLeft => .transfer .left .buffer (by decide) .placeLeft
  | .placeLeft => .tagTransfer .buffer .output (by decide) .tag
  | .tag => .push .output true .stop
  | .stop => .stop

private def promoStock (left right buf out : Word) : PromotePort → Word
  | .left => left
  | .right => right
  | .buffer => buf
  | .output => out

private def promoCfg (label : Option PromoteLabel) (reg : Option Bool)
    (left right buf out : Word) : Config PromotePort PromoteLabel :=
  ⟨label, reg, promoStock left right buf out⟩

attribute [local simp] promoStock promoCfg

@[local simp] private theorem promoLeft (l r b o x : Word) :
    update (promoStock l r b o) .left x = promoStock x r b o := by
  funext p
  cases p <;> rfl

@[local simp] private theorem promoRight (l r b o x : Word) :
    update (promoStock l r b o) .right x = promoStock l x b o := by
  funext p
  cases p <;> rfl

@[local simp] private theorem promoBuffer (l r b o x : Word) :
    update (promoStock l r b o) .buffer x = promoStock l r x o := by
  funext p
  cases p <;> rfl

@[local simp] private theorem promoOutput (l r b o x : Word) :
    update (promoStock l r b o) .output x = promoStock l r b x := by
  funext p
  cases p <;> rfl

private theorem promoteAccept (left right : Word) :
    Runs promoteCode (promoCfg (some .inspect) none left (true :: right) [] [])
      (promoCfg none none [] [] [] (true :: separatePair (left, right)))
      (2 * left.length + 2 * right.length + 8) := by
  have r₀ : Runs promoteCode (promoCfg (some .inspect) none left (true :: right) [] [])
      (promoCfg (some .reverseRight) (some true) left right [] []) 1 :=
    Runs.one (by simp [compile, promoteCode])
  have r₁ : ExactRuns promoteCode (promoCfg (some .reverseRight) (some true) left right [] [])
      (promoCfg (some .placeRight) none left [] right.reverse []) (right.length + 1) := by
    simpa using transfer_runs promoteCode PromoteLabel.reverseRight PromoteLabel.placeRight
      PromotePort.right PromotePort.buffer (by decide) rfl (promoStock left right [] []) (some true)
  have r₂ : ExactRuns promoteCode (promoCfg (some .placeRight) none left [] right.reverse [])
      (promoCfg (some .delimiter) none left [] [] right) (right.length + 1) := by
    simpa using transfer_runs promoteCode PromoteLabel.placeRight PromoteLabel.delimiter
      PromotePort.buffer PromotePort.output (by decide) rfl (promoStock left [] right.reverse []) none
  have r₃ : Runs promoteCode (promoCfg (some .delimiter) none left [] [] right)
      (promoCfg (some .reverseLeft) none left [] [] (false :: right)) 1 :=
    Runs.one (by simp [compile, promoteCode])
  have r₄ : ExactRuns promoteCode (promoCfg (some .reverseLeft) none left [] [] (false :: right))
      (promoCfg (some .placeLeft) none [] [] left.reverse (false :: right)) (left.length + 1) := by
    simpa using transfer_runs promoteCode PromoteLabel.reverseLeft PromoteLabel.placeLeft
      PromotePort.left PromotePort.buffer (by decide) rfl (promoStock left [] [] (false :: right)) none
  have r₅ : ExactRuns promoteCode (promoCfg (some .placeLeft) none [] [] left.reverse (false :: right))
      (promoCfg (some .tag) none [] [] [] (separatePair (left, right))) (left.length + 1) := by
    simpa [TimeModelSpec.separatePair] using tagTransfer_runs promoteCode PromoteLabel.placeLeft
      PromoteLabel.tag PromotePort.buffer PromotePort.output (by decide) rfl
      (promoStock [] [] left.reverse (false :: right)) none
  have r₆ : Runs promoteCode (promoCfg (some .tag) none [] [] [] (separatePair (left, right)))
      (promoCfg (some .stop) none [] [] [] (true :: separatePair (left, right))) 1 :=
    Runs.one (by simp [compile, promoteCode])
  have r₇ : Runs promoteCode (promoCfg (some .stop) none [] [] [] (true :: separatePair (left, right)))
      (promoCfg none none [] [] [] (true :: separatePair (left, right))) 1 := Runs.one rfl
  exact (((((((r₀.append (r₁.bounded le_rfl)).append (r₂.bounded le_rfl)).append r₃).append
    (r₄.bounded le_rfl)).append (r₅.bounded le_rfl)).append r₆).append r₇).mono (by omega)

private theorem promoteReject (left : Word) :
    Runs promoteCode (promoCfg (some .inspect) none left [] [] [])
      (promoCfg none none [] [] [] []) (left.length + 3) := by
  have r₀ : Runs promoteCode (promoCfg (some .inspect) none left [] [] [])
      (promoCfg (some .reject) none left [] [] []) 1 := Runs.one (by simp [compile, promoteCode])
  have r₁ : ExactRuns promoteCode (promoCfg (some .reject) none left [] [] [])
      (promoCfg (some .stop) none [] [] [] []) (left.length + 1) := by
    simpa using discard_runs promoteCode PromoteLabel.reject PromoteLabel.stop PromotePort.left
      rfl (promoStock left [] [] []) none
  have r₂ : Runs promoteCode (promoCfg (some .stop) none [] [] [] [])
      (promoCfg none none [] [] [] []) 1 := Runs.one rfl
  exact ((r₀.append (r₁.bounded le_rfl)).append r₂).mono (by omega)

/-- Move an optional tag from the second field to the pair as a whole,
keeping the second field's payload intact on success. -/
theorem promoteEncodedTime {α : Type} (e : α → Word) :
    polyTime (fun p : Word × Option α => separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map e)))
      optionalPair (fun p => p.2.map fun value => (p.1, e value)) := by
  let tm := machine promoteCode PromotePort.right PromotePort.output PromoteLabel.decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (C 6 * X + C 12)
  rintro ⟨left, value⟩
  let right := FrameEncodingSpec.frameReply (value.map e)
  let input := separatePair (left, right)
  let out := optionalPair (value.map fun v => (left, e v))
  change Runs promoteCode (initList tm (input.map id))
    (haltList tm (out.map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hi : initList tm input = promoCfg (some .decode) none [] input [] [] := by
    unfold initList
    congr 1
    funext p
    change PromotePort at p
    cases p <;> rfl
  have ho : haltList tm out = promoCfg none none [] [] [] out := by
    unfold haltList
    congr 1
    funext p
    change PromotePort at p
    cases p <;> rfl
  rw [hi, ho]
  have hd := FrameWordScans.separatePairDecodeTime promoteCode PromotePort.right PromotePort.left
    PromotePort.buffer (by decide) (by decide) (by decide)
    PromoteLabel.decode PromoteLabel.bit PromoteLabel.putFalse PromoteLabel.putTrue
    PromoteLabel.restore PromoteLabel.inspect PromoteLabel.stop rfl rfl rfl rfl rfl
    (promoStock [] [] [] []) none input rfl
  rw [(FrameWordScans.separatePairCodec _ _ _).mpr (show input = separatePair (left, right) from rfl)] at hd
  have first : Runs promoteCode (promoCfg (some .decode) none [] input [] [])
      (promoCfg (some .inspect) none left right [] []) (4 * (input.length + 1)) := by
    simpa using hd
  have hlen : input.length = 2 * left.length + right.length + 1 := by
    rw [show input = separatePair (left, right) from rfl, TopicsUA.CSP.separatePair_length]
    omega
  change Runs promoteCode _ _ (6 * input.length + 12)
  cases value with
  | none =>
    exact (first.append (promoteReject left)).mono (by omega)
  | some t =>
    have hv : right.length = (e t).length + 1 := by
      simp [right, FrameEncodingSpec.frameReply]
    exact (first.append (promoteAccept left (e t))).mono (by omega)

theorem promoteOptionalTime :
    polyTime spliceEncoding optionalPair
      (fun p => p.2.map fun value => (p.1, separatePair value)) := by
  apply reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word)) ?_
    (fun _ => rfl) (promoteEncodedTime separatePair)
  rintro ⟨left, value⟩
  cases value <;> rfl

end RetainedPair
end OptionalPairPromotion
section TypedTableStep

open TimeModelSpec (Word separatePair optionalPair pairWords polyTime)

namespace RetainedPair

private theorem truePrefixTime : polyTime (id : Word → Word) id (fun input => true :: input) := by
  have h := BoundedPrefix.time 0 0 (fun _ => some ([] : Word)) (fun w ans hlen h => by
    cases h
    simp)
  exact h

/-- Map a checked transducer through a success-tagged optional payload. -/
theorem mapOptionalTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) :
    polyTime (fun p : Option α => (p.map fun a => true :: ea a).getD [])
      (fun p : Option β => (p.map fun b => true :: eb b).getD []) (Option.map f) := by
  have hprefix : polyTime eb (fun b => true :: eb b) (id : β → β) :=
    reencode eb (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have h := runOptional (FrameWordScans.polyTime_comp hf hprefix)
  apply reencode (id : Option α → Option α) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  intro x
  cases x <;> rfl

/-- The unary-length frame around one report is emitted explicitly. -/
theorem frameReportTime : polyTime id id (fun input => pairWords input []) := by
  have zero : FrameLocalTablesSpec.RetainingTime (fun _ : Word => ([] : Word)) :=
    FrameLocalTables.finiteLookupTime 0 _ (fun _ _ => rfl)
  have hzero : polyTime id id (fun _ : Word => ([] : Word)) :=
    FrameWordScans.polyTime_comp zero secondTime
  have hself : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp duplicateTime secondTime
  exact FrameWordScans.polyTime_comp (fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    hself hzero) TopicsUA.CSP.pairWords_polyTime

end RetainedPair

namespace TableScan

private def reportStage (p : (Word × Word) × Option (Word × Word)) : Word :=
  separatePair (separatePair p.1, optionalPair p.2)

private def storeAfter (p : (Word × Word) × Option (Word × Word)) : ScanState :=
  p.2.map fun (report, tail) => (p.1.1, p.1.2 ++ pairWords report [], tail)

private theorem leftProjection : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
  show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
    FrameWordScans.polyTime_comp RetainedPair.swapTime RetainedPair.secondTime

private theorem stagedTime : polyTime reportStage encodeState storeAfter := by
  have hleft : polyTime reportStage separatePair (Prod.fst :
      (Word × Word) × Option (Word × Word) → Word × Word) :=
    RetainedPair.reencode (fun p : (Word × Word) × Option (Word × Word) =>
      (separatePair p.1, optionalPair p.2)) (eb := (id : Word → Word)) (f := Prod.fst)
      (fun _ => rfl) (fun _ => rfl) leftProjection
  have hright : polyTime reportStage optionalPair (Prod.snd :
      (Word × Word) × Option (Word × Word) → Option (Word × Word)) :=
    RetainedPair.reencode (fun p : (Word × Word) × Option (Word × Word) =>
      (separatePair p.1, optionalPair p.2)) (eb := (id : Word → Word)) (f := Prod.snd)
      (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime
  have hframe : polyTime optionalPair optionalPair
      (Option.map (fun p : Word × Word => (pairWords p.1 [], p.2))) := by
    have h := RetainedPair.mapOptionalTime (RetainedPair.mapLeft RetainedPair.frameReportTime)
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) h
  let framed (p : (Word × Word) × Option (Word × Word)) :=
    p.2.map fun (report, tail) => (pairWords report [], tail)
  let stageView (p : (Word × Word) × Option (Word × Word)) := (p.1.2, framed p)
  have hpair : polyTime reportStage separatePair (fun p => (p.1.2, optionalPair (framed p))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := optionalPair)
      (FrameWordScans.polyTime_comp hleft RetainedPair.secondTime)
      (FrameWordScans.polyTime_comp hright hframe)
  have hsplice : polyTime reportStage RetainedPair.spliceEncoding stageView :=
    RetainedPair.reencode (id : (Word × Word) × Option (Word × Word) →
      (Word × Word) × Option (Word × Word)) (eb := separatePair)
      (f := fun p => (p.1.2, optionalPair (framed p))) (fun _ => rfl) (fun _ => rfl) hpair
  let merged (p : (Word × Word) × Option (Word × Word)) :=
    (framed p).map fun (report, tail) => (p.1.2 ++ report, tail)
  let outer (p : (Word × Word) × Option (Word × Word)) := (p.1.1, merged p)
  have hf := RetainedPair.fanout (eb := (id : Word → Word)) (ec := optionalPair)
    (FrameWordScans.polyTime_comp hleft leftProjection)
    (FrameWordScans.polyTime_comp hsplice RetainedPair.spliceTime)
  have hout : polyTime reportStage RetainedPair.spliceEncoding outer :=
    RetainedPair.reencode (id : (Word × Word) × Option (Word × Word) →
      (Word × Word) × Option (Word × Word)) (eb := separatePair)
      (f := fun p => (p.1.1, optionalPair (merged p))) (fun _ => rfl) (fun _ => rfl) hf
  apply RetainedPair.reencode (id : (Word × Word) × Option (Word × Word) →
      (Word × Word) × Option (Word × Word)) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp hout RetainedPair.promoteOptionalTime)
  rintro ⟨⟨store, written⟩, p⟩
  cases p with
  | none => rfl
  | some p => cases p; rfl

/-- Schedule the next exact table read on the preserved domain store, append
the marked inspection, and preserve the unread suffix. -/
theorem stepStateTime (readOne : Word → Word → Option (Word × Word))
    (hOne : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime encodeState encodeState (stepState readOne) := by
  let active (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hkeep : polyTime active separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) leftProjection
  have hsubmit : polyTime active separatePair (fun p : Word × Word × Word => (p.1, p.2.2)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) RetainedPair.secondTime
  have hfan := RetainedPair.fanout (eb := separatePair) (ec := optionalPair) hkeep
    (FrameWordScans.polyTime_comp hsubmit hOne)
  let view (p : Word × Word × Word) := ((p.1, p.2.1), readOne p.1 p.2.2)
  have hview : polyTime active reportStage view :=
    RetainedPair.reencode (id : Word × Word × Word → Word × Word × Word) (eb := separatePair)
      (f := fun p => (separatePair (p.1, p.2.1), optionalPair (readOne p.1 p.2.2)))
      (fun _ => rfl) (fun _ => rfl) hfan
  have h := RetainedPair.runOptional (FrameWordScans.polyTime_comp hview stagedTime)
  apply RetainedPair.reencode (id : ScanState → ScanState) (eb := (id : Word → Word))
    ?_ ?_ h
  · intro p
    cases p with
    | none => rfl
    | some p => obtain ⟨store, written, remaining⟩ := p; rfl
  · intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨store, written, remaining⟩ := p
      simp only [stepState, storeAfter, view, Function.comp_def, Option.bind_eq_bind,
        Option.bind_some, Option.map_some, Option.getD_some, id_eq]
      cases readOne store remaining with
      | none => rfl
      | some p => cases p; rfl

end TableScan
end TypedTableStep


section GlobalTableReport

namespace TableReplyParts

open TimeModelSpec (Word unary optionalPair separatePair polyTime)
open FrameEncodingSpec (writeList writeTable)
open RecordNormalization (encodeInspection)
open Function (comp_def)

set_option backward.isDefEq.respectTransparency false

private theorem constantTime (bits : Word) : polyTime (id : Word → Word) id (fun _ => bits) := by
  apply ControlSummary.boundedLookup 0 _ bits (fun _ _ => rfl)
  intro _
  cases bits <;> simp

private theorem prependTime (bits : Word) : polyTime id id (fun w : Word => bits ++ w) := by
  have hid : polyTime id id (id : Word → Word) := by
    exact FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout (constantTime bits) hid) RetainedPair.concatTime
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h

private def taggedEncoding {α : Type} (ea : α → Word) (p : Option α) : Word :=
  (p.map fun x => true :: ea x).getD []

private theorem mapTaggedTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) :
    polyTime (taggedEncoding ea) (taggedEncoding eb) (fun p : Option α => p.map f) := by
  let out (b : β) := true :: eb b
  have h₁ : polyTime eb id (fun b : β => true :: eb b) :=
    RetainedPair.reencode eb (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have ht := RetainedPair.runOptional (FrameWordScans.polyTime_comp hf h₁)
  exact RetainedPair.reencode id (fun _ => rfl) (fun p => by cases p <;> rfl) ht

private theorem presentTime {α : Type} (ea : α → Word) :
    polyTime (taggedEncoding ea) id (fun p : Option α => (p.map fun _ => [true]).getD []) := by
  have ht : polyTime ea id (fun _ : α => [true]) :=
    RetainedPair.reencode ea (fun _ => rfl) (fun _ => rfl) (constantTime [true])
  exact RetainedPair.runOptional (eb := id) (f := fun _ : α => [true]) ht

private def normalWire (p : NormalizedParts) : Word :=
  separatePair (normalizedFields p)

private def partsWire (p : Parts) : Word :=
  separatePair (rawFields p, taggedEncoding normalWire p.normalized)

private theorem normalTagged (q : Option NormalizedParts) :
    optionalPair (q.map normalizedFields) = taggedEncoding normalWire q := by
  cases q <;> rfl

private theorem partsTagged (q : Option Parts) :
    encode q = taggedEncoding partsWire q := by
  cases q with
  | none => rfl
  | some p =>
    change optionalPair (some (rawFields p, optionalPair (p.normalized.map normalizedFields))) =
      true :: separatePair (rawFields p, taggedEncoding normalWire p.normalized)
    rw [normalTagged]
    rfl

/-- The original canonical scope word is retained while the finite dictionary
computes its report. The wire encoding has one optional report on the right. -/
def formatInput (p : List Nat × Option Parts) : Word :=
  separatePair (writeList unary p.1, encode p.2)

private theorem headTime : polyTime normalWire id (fun q => q.full :: unary q.rank) :=
  RetainedPair.reencode normalizedFields (fun _ => rfl) (fun _ => rfl)
    (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))

private theorem maskRowsTime :
    polyTime normalWire separatePair (fun q => (maskField q, rowField q)) :=
  RetainedPair.reencode (fun q => ((normalizedFields q).1, (maskField q, rowField q)))
    (fun _ => rfl) (fun _ => rfl) (ScopeMask.pairSecond (id : Word → Word) separatePair)

private theorem normalWordParts :
    polyTime (taggedEncoding normalWire) id (fun p => (p.map maskField).getD []) ∧
    polyTime (taggedEncoding normalWire) id (fun p => (p.map rowField).getD []) := by
  have hl := FrameWordScans.polyTime_comp maskRowsTime
    (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hr := FrameWordScans.polyTime_comp maskRowsTime RetainedPair.secondTime
  have hl' : polyTime normalWire id maskField :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hl
  have hr' : polyTime normalWire id rowField :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hr
  exact ⟨RetainedPair.runOptional (eb := id) (f := maskField) hl',
    RetainedPair.runOptional (eb := id) (f := rowField) hr'⟩

private theorem rawOutputTime :
    polyTime formatInput id (fun p => (p.2.map rawFields).getD []) := by
  have hget : polyTime formatInput encode Prod.snd :=
    ScopeMask.pairSecond (writeList unary) encode
  have raw : polyTime partsWire id rawFields :=
    RetainedPair.reencode (fun p : Parts => (rawFields p, taggedEncoding normalWire p.normalized))
      (fun _ => rfl) (fun _ => rfl) (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hr := RetainedPair.runOptional raw
  have hr' : polyTime encode id (fun p => (p.map rawFields).getD []) :=
    RetainedPair.reencode id (fun p => partsTagged p) (fun _ => rfl) hr
  exact FrameWordScans.polyTime_comp hget hr'

private theorem normalOutputTime :
    polyTime formatInput (taggedEncoding normalWire) (fun p => p.2.bind Parts.normalized) := by
  have hget : polyTime formatInput encode Prod.snd :=
    ScopeMask.pairSecond (writeList unary) encode
  have hnormal : polyTime partsWire (taggedEncoding normalWire) Parts.normalized :=
    RetainedPair.reencode (fun p : Parts => (rawFields p, p.normalized))
      (fun _ => rfl) (fun _ => rfl)
      (ScopeMask.pairSecond (id : Word → Word) (taggedEncoding normalWire))
  have hr := RetainedPair.runOptional hnormal
  have hr' : polyTime encode (taggedEncoding normalWire) (fun p => p.bind Parts.normalized) := by
    exact RetainedPair.reencode id (fun p => partsTagged p) (fun p => by cases p <;> rfl) hr
  exact FrameWordScans.polyTime_comp hget hr'


private def normalPart (p : List Nat × Option Parts) : Option NormalizedParts :=
  p.2.bind Parts.normalized

private def scopeMaskInput (p : List Nat × Option Parts) : Word × Word × Word :=
  (p.1.flatMap unary, ((normalPart p).map maskField).getD [], ((normalPart p).map rowField).getD [])

private theorem attachTime (k : Nat) :
    polyTime formatInput optionalPair (fun p => ScopeMask.attach k (ScopeMask.joinFields (scopeMaskInput p))) := by
  have hscope' : polyTime formatInput (writeList unary) Prod.fst :=
    ScopeMask.pairFirst (writeList unary) encode
  have hscope := FrameWordScans.polyTime_comp hscope' ScopeMask.scopePayloadTime
  have hnorm := normalOutputTime
  have hmask := FrameWordScans.polyTime_comp hnorm normalWordParts.1
  have hrows := FrameWordScans.polyTime_comp hnorm normalWordParts.2
  have hfields := RetainedPair.fanout hscope (RetainedPair.fanout hmask hrows)
  have hfields' : polyTime formatInput ScopeMask.encodeFields scopeMaskInput :=
    RetainedPair.reencode (id : List Nat × Option Parts → List Nat × Option Parts)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) hfields
  exact FrameWordScans.polyTime_comp hfields' (ScopeMask.attachFieldsTime k)

private theorem joinOptionalTime :
    polyTime optionalPair optionalPair (fun p : Option (Word × Word) =>
      p.map fun pair => ([], pair.1 ++ pair.2)) := by
  have h := FrameWordScans.polyTime_comp RetainedPair.concatTime (prependTime [false])
  have hp : polyTime separatePair separatePair (fun pair : Word × Word => ([], pair.1 ++ pair.2)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h
  exact RetainedPair.reencode id (fun p => by cases p <;> rfl)
    (fun p => by cases p <;> rfl) (mapTaggedTime hp)

private def normalReport (k : Nat) (p : List Nat × Option Parts) : Option (Word × Word) :=
  (normalPart p).bind fun n =>
    (ScopeMask.attach k (ScopeMask.joinFields (scopeMaskInput p))).map fun (scope, rows) =>
      (n.full :: unary n.rank, scope ++ rows)

private theorem normalReportTime (k : Nat) :
    polyTime formatInput optionalPair (normalReport k) := by
  have hnorm := normalOutputTime
  have hhead := FrameWordScans.polyTime_comp hnorm (RetainedPair.runOptional (eb := id) headTime)
  have hbody := FrameWordScans.polyTime_comp (attachTime k) joinOptionalTime
  have hsplit := RetainedPair.fanout hhead hbody
  have hsplice : polyTime formatInput RetainedPair.spliceEncoding
      (fun p =>
        (((normalPart p).map fun n => n.full :: unary n.rank).getD [],
          (ScopeMask.attach k (ScopeMask.joinFields (scopeMaskInput p))).map fun pair =>
            ([], pair.1 ++ pair.2))) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hsplit
  have hmerge := FrameWordScans.polyTime_comp hsplice RetainedPair.spliceTime
  have gate := FrameWordScans.polyTime_comp hnorm (presentTime normalWire)
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hmerge gate) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : List Nat × Option Parts → List Nat × Option Parts)
    (fun _ => rfl) ?_ h
  rintro ⟨scope, p⟩
  cases p with
  | none => rfl
  | some p =>
    cases hn : p.normalized with
    | none =>
      simp [normalReport, normalPart, comp_def, hn, RetainedPair.selectPayload]
      rfl
    | some n =>
      simp [normalReport, normalPart, comp_def, hn, RetainedPair.selectPayload]

/-- Produce the usual inspection reply, rejecting a missing raw report. A
present normalized report is rebuilt from its local mask and global scope. -/
def format (k : Nat) (p : List Nat × Option Parts) : Word :=
  (p.2.map fun info => true :: separatePair (rawFields info, optionalPair (normalReport k p))).getD []

theorem formatTime (k : Nat) : polyTime formatInput id (format k) := by
  have hpair := RetainedPair.fanout rawOutputTime (normalReportTime k)
  have hp : polyTime formatInput id
      (fun p => separatePair ((p.2.map rawFields).getD [], optionalPair (normalReport k p))) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hpair
  have hbody := FrameWordScans.polyTime_comp hp (prependTime [true])
  have hget : polyTime formatInput encode Prod.snd :=
    ScopeMask.pairSecond (writeList unary) encode
  have hpresence := presentTime partsWire
  have hpresence' : polyTime encode id (fun p : Option Parts => (p.map fun _ => [true]).getD []) :=
    RetainedPair.reencode id partsTagged (fun _ => rfl) hpresence
  have hgate := FrameWordScans.polyTime_comp hget hpresence'
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hbody hgate) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : List Nat × Option Parts → List Nat × Option Parts)
    (fun _ => rfl) ?_ h
  rintro ⟨scope, q⟩
  cases q <;> rfl

theorem format_exact (k : Nat) (scope : List Nat) (reply : Option Parts)
    (hk : scope.length ≤ k)
    (hlen : ∀ p n, reply = some p → p.normalized = some n → n.mask.length = scope.length) :
    format k (scope, reply) =
      FrameWordScansSpec.reply (reply.map fun p => encodeInspection (toInspection scope p)) := by
  cases reply with
  | none => rfl
  | some p =>
    cases hn : p.normalized with
    | none => simp [format, normalReport, normalPart, hn, rawFields, encodeInspection,
        toInspection, FrameWordScansSpec.reply]
    | some n =>
      have hsize := hlen p n rfl hn
      have hattach := ScopeMask.attach_exact k scope n.mask (rowField n) hsize.symm hk
      change ScopeMask.attach k (unary n.mask.length ++ n.mask ++ scope.flatMap unary ++ rowField n) =
        some (writeList unary (ScopeMask.selected scope n.mask), rowField n) at hattach
      simp [format, normalReport, normalPart, hn, scopeMaskInput, ScopeMask.joinFields, rawFields,
        maskField, writeList, List.append_assoc] at hattach ⊢
      rw [hattach]
      simp [encodeInspection, toInspection, hn, ScopeMask.selected, FrameWordScansSpec.reply,
        writeTable, writeList, rowField, List.append_assoc]


open FrameLocalTablesSpec (tableReply)
open RecordNormalization (inspectReply)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

universe a

/-- Inspect the bounded argument while retaining the canonical global scope. -/
def lookupInput (p : List Nat × Word) : Word :=
  separatePair (writeList unary p.1, p.2)

theorem lookupFormatTime {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime lookupInput id (fun p => format k (p.1, read (tableReply number w k p.2))) := by
  have hscope : polyTime lookupInput (writeList unary) Prod.fst :=
    ScopeMask.pairFirst (writeList unary) (id : Word → Word)
  have harg : polyTime lookupInput id Prod.snd :=
    ScopeMask.pairSecond (writeList unary) (id : Word → Word)
  have h := RetainedPair.fanout hscope (FrameWordScans.polyTime_comp harg (time number w k))
  have hparts : polyTime lookupInput formatInput
      (fun p => (p.1, read (tableReply number w k p.2))) :=
    RetainedPair.reencode (id : List Nat × Word → List Nat × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl) h
  exact FrameWordScans.polyTime_comp hparts (formatTime k)

theorem lookupFormat_exact {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) (scope : List Nat)
    (payload : Word) (hk : scope.length ≤ k) :
    let arg := unary scope.length ++ payload
    format k (scope, read (tableReply number w k arg)) =
      FrameWordScansSpec.reply ((inspectReply scope (tableReply number w k arg)).map encodeInspection) := by
  dsimp only
  rw [read_inspectReply, Option.map_map]
  apply format_exact k scope _ hk
  intro p n hp hn
  exact maskLength number w k (readUnary_exact.mpr rfl) hp hn

end TableReplyParts

end GlobalTableReport


namespace RecordNormalization

open TimeModelSpec (Word polyTime unary optionalPair separatePair)
open FrameEncodingSpec (TableRecord writeList writeTable readTable RetainingTime)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream)

set_option backward.isDefEq.respectTransparency false

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}

/-- Encode each completed normalization as a table word, reserving the
empty report for a full table. An absent normalized table is rejection. -/
def normalizedReport (inspection : TableInspection) : Option Word :=
  inspection.normalized.map fun (full, t, _) => if full then [] else writeTable t

private theorem writeTable_ne_nil (T : TableRecord) : writeTable T ≠ [] := by
  unfold writeTable writeList unary
  simp [List.append_assoc]

private theorem normalizeReports_values (ns : List (Bool × TableRecord × Nat)) :
    (ns.map (fun (full, t, _) => if full then [] else writeTable t)).filter (fun w => !w.isEmpty) =
      (ns.filterMap (fun (full, t, _) => if full then none else some t)).map writeTable := by
  induction ns with
  | nil => rfl
  | cons p ns ih =>
    obtain ⟨full, t, r⟩ := p
    cases full
    · have hn : (writeTable t).isEmpty = false := List.isEmpty_eq_false_iff.mpr (writeTable_ne_nil t)
      simp [hn, ih]
    · simp [ih]

private theorem inspectTable_report_list (inspect : TableRecord → Option TableInspection)
    (tables : List TableRecord) :
    (tables.mapM fun T => (inspect T).bind normalizedReport) =
      (tables.mapM inspect).bind (fun inspections => (inspections.mapM TableInspection.normalized).map
        (List.map (fun (full, t, _) => if full then [] else writeTable t))) := by
  induction tables with
  | nil => rfl
  | cons T ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind]
    rw [ih]
    cases inspect T with
    | none => rfl
    | some ans =>
      cases htail : ts.mapM inspect with
      | none =>
        cases hn : ans.normalized <;> simp [normalizedReport, hn]
      | some inspections =>
        simp only [Option.pure_def, Option.bind_some, List.mapM_cons, Option.bind_eq_bind]
        cases hn : ans.normalized <;> cases hm : inspections.mapM TableInspection.normalized <;>
          simp [normalizedReport, hn]

/-- Recover the raw domain header and collect only nonempty normalization
reports into their own counted stream. -/
def normalizedPair (p : Word × Word) : Word × Word :=
  (DomainHeader.rawDomains p.1, QueryDispatch.strip (CountedRecords.dropEmpty p.2))

private theorem normalizedPairTime :
    polyTime optionalPair optionalPair (Option.map normalizedPair) := by
  have hsum : polyTime separatePair separatePair normalizedPair :=
    RetainedPair.mapPair DomainHeader.rawDomainsTime
      (FrameWordScans.polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime)
  have hid : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hconstant : polyTime (id : Word → Word) id (fun _ => [true]) :=
    ControlSummary.boundedLookup 0 (fun _ => [true]) [true] (fun _ _ => rfl) (fun _ => Or.inl (by simp))
  have flagTime : polyTime (id : Word → Word) id (fun word => true :: word) := by
    have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hconstant hid) RetainedPair.concatTime
    exact h
  have hw : polyTime separatePair id (fun p : Word × Word => separatePair (normalizedPair p)) :=
    RetainedPair.reencode (ea := separatePair) (eb := separatePair) (f := normalizedPair) id
      (fun _ => rfl) (fun _ => rfl) hsum
  have hg : polyTime separatePair id (fun p : Word × Word => true :: separatePair (normalizedPair p)) :=
    FrameWordScans.polyTime_comp hw flagTime
  have hf := RetainedPair.runOptional (eb := (id : Word → Word)) hg
  exact RetainedPair.reencode id (fun x => by cases x <;> rfl)
    (fun x => by cases x <;> rfl) hf

private theorem normalizedFold_eq (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) :
    (TableScan.collectRecord (DomainHeader.positiveTest number w)
      (fun ds T => (inspectTable number w k ds T).bind normalizedReport) input).map
        normalizedPair = normalizedInspectionWords number w k input := by
  unfold TableScan.collectRecord normalizedInspectionWords
  cases hr : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    let good := fun d : List Nat => DomainHeader.closedTest number w (writeList unary d)
    have hg : R.domains.all (fun d => DomainHeader.positiveTest number w (writeList unary d)) =
        (R.domains.all good && !(R.domains.any List.isEmpty)) := by
      simp only [DomainHeader.positiveTest_written]
      change R.domains.all (fun d => good d && !d.isEmpty) = _
      induction R.domains with
      | nil => rfl
      | cons d ds ih =>
        simp only [List.all_cons, List.any_cons, ih]
        cases good d <;> cases d.isEmpty <;> cases ds.all good <;> cases ds.any List.isEmpty <;> rfl
    simp only [Option.bind_eq_bind, Option.bind_some, inspectRecord, hg]
    have he :
        (fun (d : List Nat) =>
          FrameLocalTablesSpec.domainReply number w (writeList unary d) == [true, true]) = good :=
      rfl
    rw [he, inspectTable_report_list]
    cases hd : R.domains.any List.isEmpty
    · cases hc : R.domains.all good with
      | false => rfl
      | true =>
        cases hi : R.tables.mapM (inspectTable number w k R.domains) with
        | none => rfl
        | some inspections =>
          cases hs : inspections.mapM TableInspection.normalized with
          | none =>
            simp only [Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false,
              Option.bind_some, hs, Option.map_none, Option.bind_none]
          | some normalized =>
            simp only [Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false,
              Option.bind_some, Option.map_some, hs, normalizedPair, DomainHeader.rawDomains_encode,
              CountedRecords.dropEmpty_recordStream, QueryDispatch.strip, RetainedPair.nextArgument,
              Option.getD_some, normalizeReports_values]
    · cases R.domains.all good <;> rfl

/-- Exact normalized inspection is timed once the specialized one-table
reader is timed. Each rejected occurrence aborts the whole scan. -/
theorem normalizedInspectionTime_of_collect
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (readOne : Word → Word → Option (Word × Word))
    (localEq : ∀ ds input, readOne (DomainHeader.encode ds) input =
      (readTable input).bind fun (T, tail) =>
        (((inspectTable number w k ds T).bind normalizedReport).map fun report => (report, tail)))
    (hcollect : polyTime optionalPair optionalPair (TableScan.collect readOne)) :
    polyTime id optionalPair (normalizedInspectionWords number w k) := by
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp
    (DomainHeader.positivePairTime number w) hcollect) normalizedPairTime
  have he (input : Word) :
      (TableScan.collect readOne (DomainHeader.paired (DomainHeader.positiveTest number w) input)).map
        normalizedPair = normalizedInspectionWords number w k input := by
    rw [TableScan.collect_frameRecord _ (fun ds T =>
      (inspectTable number w k ds T).bind normalizedReport) readOne localEq]
    exact normalizedFold_eq number w k input
  have hf : (fun input =>
      (TableScan.collect readOne (DomainHeader.paired (DomainHeader.positiveTest number w) input)).map
        normalizedPair) = normalizedInspectionWords number w k := funext he
  rwa [show Option.map normalizedPair ∘
    (TableScan.collect readOne ∘ DomainHeader.paired (DomainHeader.positiveTest number w)) =
      normalizedInspectionWords number w k from hf] at h

theorem normalizedInspectionTime_of_step
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (localEq : ∀ ds input, readOne (DomainHeader.encode ds) input =
      (readTable input).bind fun (T, tail) =>
        (((inspectTable number w k ds T).bind normalizedReport).map fun report => (report, tail)))
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hstep : polyTime id id (TableScan.step readOne)) :
    polyTime id optionalPair (normalizedInspectionWords number w k) :=
  normalizedInspectionTime_of_collect number w k readOne localEq
    (TableScan.collectTime readOne c hbound hstep)

end RecordNormalization


section InspectionReader

namespace RecordNormalization

open TimeModelSpec (Word polyTime separatePair optionalPair)
open FrameEncodingSpec (TableRecord frameReply writeTable readTable)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

def inspectArgument (p : Word × TableRecord) : Word :=
  separatePair (p.1, writeTable p.2)

noncomputable def inspectReport (p : Word × TableRecord) : Option Word :=
  (IndexedDomains.inspect number w k p.1 p.2).map encodeInspection

/-- Link syntax splitting to the timed local-table payload. The store stays
available to the local lookup and an unread suffix is copied into the
result only after successful validation. -/
theorem readInspectionTime
    (hlocal : polyTime inspectArgument frameReply (inspectReport number w k))
    (hpromote : polyTime (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      optionalPair (fun p => p.2.map fun word => (p.1, word))) :
    polyTime separatePair optionalPair (fun p : Word × Word => readInspection number w k p.1 p.2) := by
  let tableAndTail (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let splitEncoding (p : Option (TableRecord × Word)) := frameReply (p.map tableAndTail)
  let joined (p : Word × TableRecord × Word) := separatePair (p.1, tableAndTail p.2)
  let joinedOptional (p : Option (Word × TableRecord × Word)) := frameReply (p.map joined)
  have hsplit : polyTime id splitEncoding readTable := by
    refine RetainedPair.reencode (id : Word → Word) (eb := optionalPair)
      (f := TablePrefix.split) (fun _ => rfl) ?_ TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [TablePrefix.split, h, splitEncoding, frameReply, TimeModelSpec.optionalPair]
    | some p =>
      rcases p with ⟨T, tail⟩
      simp [TablePrefix.split, h, splitEncoding, tableAndTail, frameReply, TimeModelSpec.optionalPair]
  have hsplitMap := RetainedPair.mapRightEncoded false (id : Word → Word) some
    (fun _ => rfl) hsplit
  have htyped : polyTime separatePair
      (fun p : Word × Option (TableRecord × Word) => separatePair (p.1, splitEncoding p.2))
      (fun p : Word × Word => (p.1, readTable p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) hsplitMap
  have hpromoteSplit : polyTime
      (fun p : Word × Option (TableRecord × Word) => separatePair (p.1, splitEncoding p.2))
      joinedOptional (fun p => p.2.map fun data => (p.1, data)) := by
    apply RetainedPair.reencode (fun p : Word × Option (TableRecord × Word) =>
      (p.1, p.2.map fun (T, tail) => (writeTable T, tail))) ?_ ?_ RetainedPair.promoteOptionalTime
    · rintro ⟨store, _ | ⟨table, tail⟩⟩ <;> rfl
    · rintro ⟨store, _ | ⟨table, tail⟩⟩ <;> rfl
  have hStore : polyTime joined id (Prod.fst : Word × TableRecord × Word → Word) :=
    ScopeMask.pairFirst id tableAndTail
  have hSnd : polyTime joined tableAndTail (Prod.snd : Word × TableRecord × Word → TableRecord × Word) :=
    ScopeMask.pairSecond id tableAndTail
  have hTable : polyTime joined writeTable (fun p : Word × TableRecord × Word => p.2.1) :=
    FrameWordScans.polyTime_comp hSnd (ScopeMask.pairFirst writeTable id)
  have hTail : polyTime joined id (fun p : Word × TableRecord × Word => p.2.2) :=
    FrameWordScans.polyTime_comp hSnd (ScopeMask.pairSecond writeTable id)
  have hArg : polyTime joined inspectArgument (fun p : Word × TableRecord × Word => (p.1, p.2.1)) :=
    RetainedPair.reencode (id : Word × TableRecord × Word → Word × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hStore hTable)
  have hReport := FrameWordScans.polyTime_comp hArg hlocal
  have hBoth : polyTime joined
      (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      (fun p : Word × TableRecord × Word =>
        (p.2.2, inspectReport number w k (p.1, p.2.1))) :=
    RetainedPair.reencode (id : Word × TableRecord × Word → Word × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (eb := (id : Word → Word)) (ec := frameReply) hTail hReport)
  have hswap : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (p.2, p.1)) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have hOne := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hBoth hpromote) hswap
  have hRun : polyTime joinedOptional optionalPair
      (fun p : Option (Word × TableRecord × Word) => p.bind fun (store, table, tail) =>
        (inspectReport number w k (store, table)).map fun report => (report, tail)) := by
    apply RetainedPair.reencode (id : Option (Word × TableRecord × Word) →
      Option (Word × TableRecord × Word)) (eb := (id : Word → Word))
      (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hOne)
    rintro (_ | ⟨store, table, tail⟩)
    · rfl
    · cases h : inspectReport number w k (store, table) <;> simp [Function.comp_def, h]
  have hAll := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp htyped hpromoteSplit) hRun
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
    (fun _ => rfl) ?_ hAll
  rintro ⟨store, input⟩
  cases ht : readTable input with
  | none => simp [readInspection, ht, Function.comp_def, Bind.bind]
  | some p =>
    rcases p with ⟨table, tail⟩
    cases hi : IndexedDomains.inspect number w k store table <;>
      simp [readInspection, inspectReport, ht, hi, Function.comp_def, Bind.bind]

end RecordNormalization

end InspectionReader


section LocalInspectionMachine

namespace RecordNormalization

open TimeModelSpec (Word polyTime separatePair optionalPair unary readUnary)
open FrameEncodingSpec (TableRecord frameReply writeTable writeList)
open FrameLocalTablesSpec (tableReply)
open IndexedDomains (scopeStore orderedSubmissionEncoding tableInput)
open ExternalStreamCompilation (validScope)
open private readList_exact readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private def fields (T : TableRecord) : Word :=
  separatePair (writeList unary T.scope, writeList (writeList unary) T.rows)

private theorem fieldsTime : polyTime writeTable fields (id : TableRecord → TableRecord) := by
  have hsplit : polyTime writeTable id (fun T => optionalPair (TablePrefix.splitScope (writeTable T))) :=
    RetainedPair.reencode writeTable (fun _ => rfl) (fun _ => rfl) TablePrefix.splitScopeTime
  have h := FrameWordScans.polyTime_comp hsplit QueryDispatch.stripTime
  refine RetainedPair.reencode (id : TableRecord → TableRecord) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  intro table
  have hs : FrameEncodingSpec.readCounted readUnary (writeTable table) =
      some (table.scope, writeList (writeList unary) table.rows) :=
    (readValues_exact _ _ _).mpr rfl
  simp only [fields, Function.comp_apply, id_eq, TablePrefix.splitScope, hs, Option.map_some,
    TimeModelSpec.optionalPair]
  rfl

private theorem lookupArgumentTime :
    polyTime inspectArgument TableReplyParts.lookupInput
      (fun p : Word × TableRecord => (p.2.scope,
        IndexedDomains.stagedTable
          (IndexedDomains.gatherOrdered k (p.2.scope, p.1), writeList (writeList unary) p.2.rows))) := by
  let scopeWord (T : TableRecord) := writeList unary T.scope
  let rowWord (T : TableRecord) := writeList (writeList unary) T.rows
  have hstore : polyTime inspectArgument id (Prod.fst : Word × TableRecord → Word) :=
    ScopeMask.pairFirst (id : Word → Word) writeTable
  have htable : polyTime inspectArgument writeTable (Prod.snd : Word × TableRecord → TableRecord) :=
    ScopeMask.pairSecond (id : Word → Word) writeTable
  have hfields := FrameWordScans.polyTime_comp htable fieldsTime
  have hscope₀ : polyTime fields (writeList unary) TableRecord.scope :=
    RetainedPair.reencode (fun T : TableRecord => (T.scope, rowWord T)) (fun _ => rfl)
      (fun _ => rfl) (ScopeMask.pairFirst (writeList unary) (id : Word → Word))
  have hrow₀ : polyTime fields (id : Word → Word) rowWord :=
    RetainedPair.reencode (fun T : TableRecord => (T.scope, rowWord T)) (fun _ => rfl)
      (fun _ => rfl) (ScopeMask.pairSecond (writeList unary) (id : Word → Word))
  have hscope : polyTime inspectArgument (writeList unary) (fun p : Word × TableRecord => p.2.scope) :=
    FrameWordScans.polyTime_comp hfields hscope₀
  have hrow := FrameWordScans.polyTime_comp hfields hrow₀
  have hpair : polyTime inspectArgument scopeStore (fun p : Word × TableRecord => (p.2.scope, p.1)) :=
    RetainedPair.reencode (id : Word × TableRecord → Word × TableRecord)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hscope hstore)
  have hprep : polyTime inspectArgument orderedSubmissionEncoding
      (fun p : Word × TableRecord => ((p.2.scope, p.1), rowWord p.2)) :=
    RetainedPair.reencode (id : Word × TableRecord → Word × TableRecord)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hpair hrow)
  have hstage : polyTime orderedSubmissionEncoding id
      (fun p : (List Nat × Word) × Word => IndexedDomains.stagedTable
        (IndexedDomains.gatherOrdered k p.1, p.2)) := by
    change polyTime (fun p : (List Nat × Word) × Word => separatePair (scopeStore p.1, p.2)) id _
    exact FrameWordScans.polyTime_comp (g := IndexedDomains.stagedTable)
      (RetainedPair.mapLeftEncoded (IndexedDomains.gatherOrderedTime k))
      IndexedDomains.stagedTableTime
  have hout := RetainedPair.fanout hscope (FrameWordScans.polyTime_comp hprep hstage)
  exact RetainedPair.reencode (id : Word × TableRecord → Word × TableRecord)
    (eb := separatePair) (fun _ => rfl) (fun _ => rfl) hout

private theorem stagedTable_ordered (scope : List Nat) (store rows : Word) :
    IndexedDomains.stagedTable (IndexedDomains.gatherOrdered k (scope, store), rows) =
      if scope.length ≤ k ∧ scope.Pairwise (· < ·) then
        (tableInput store scope rows).getD []
      else [] := by
  rw [IndexedDomains.gatherOrdered_exact]
  by_cases h : scope.length ≤ k ∧ scope.Pairwise (· < ·)
  · simp only [h, ite_true, IndexedDomains.stagedTable]
    unfold tableInput
    cases scope.mapM (fun i => IndexedDomains.readReply (IndexedDomains.lookup (unary i, store))) <;>
      simp [FrameWordScansSpec.reply, QueryDispatch.strip, RetainedPair.nextArgument,
        RetainedPair.selectPayload, List.append_assoc]
  · simp [h, IndexedDomains.stagedTable, RetainedPair.selectPayload]

private theorem lookupArgument_agrees (p : Word × TableRecord) :
    TableReplyParts.format k (p.2.scope, TableReplyParts.read (tableReply number w k
      (IndexedDomains.stagedTable (IndexedDomains.gatherOrdered k (p.2.scope, p.1),
        writeList (writeList unary) p.2.rows)))) =
      frameReply (inspectReport number w k p) := by
  rcases p with ⟨store, table⟩
  unfold inspectReport IndexedDomains.inspect
  rw [stagedTable_ordered]
  by_cases h : table.scope.length ≤ k ∧ table.scope.Pairwise (· < ·)
  · simp only [h, ite_true]
    unfold tableInput
    cases hg : table.scope.mapM (fun i =>
      IndexedDomains.readReply (IndexedDomains.lookup (unary i, store))) with
    | none => rfl
    | some values =>
      have he (result : Option Word) :
          FrameWordScansSpec.reply result = FrameEncodingSpec.frameReply result := by
        cases result <;> rfl
      simpa only [Option.bind_eq_bind, Option.bind_some, Option.getD_some,
        List.append_assoc, he, true_and, ite_true] using
        TableReplyParts.lookupFormat_exact number w k table.scope
          (values.flatten ++ writeList (writeList unary) table.rows) h.1
  · simp only [h, ite_false]
    rfl

set_option maxHeartbeats 600000 in
theorem inspectReportTime :
    polyTime inspectArgument frameReply (inspectReport number w k) := by
  let out (p : Word × TableRecord) : Word :=
    TableReplyParts.format k (p.2.scope, TableReplyParts.read (tableReply number w k
      (IndexedDomains.stagedTable
        (IndexedDomains.gatherOrdered k (p.2.scope, p.1), writeList (writeList unary) p.2.rows))))
  have run : polyTime inspectArgument id out :=
    FrameWordScans.polyTime_comp (lookupArgumentTime k) (TableReplyParts.lookupFormatTime number w k)
  exact RetainedPair.reencode (id : Word × TableRecord → Word × TableRecord)
    (eb := (id : Word → Word)) (f := out) (fun _ => rfl)
    (fun p => (lookupArgument_agrees number w k p).symm) run

theorem readInspectionPolyTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readInspection number w k p.1 p.2) :=
  readInspectionTime number w k (inspectReportTime number w k)
    (by simpa only [Option.map_id, id_eq] using RetainedPair.promoteEncodedTime (id : Word → Word))

theorem collectInspectionsPolyTime : polyTime id optionalPair (collectInspections number w k) :=
  collectInspectionsTypedTime number w k
    (TableScan.stepStateTime (readFrameInspection number w k)
      (readFrameInspectionTime number w k (readInspectionPolyTime number w k)))

end RecordNormalization

end LocalInspectionMachine


namespace RecordNormalization

open TimeModelSpec (Word polyTime unary optionalPair separatePair)
open FrameEncodingSpec (frameReply writeTable TableRecord readTable)
open Function (comp_def)

set_option backward.isDefEq.respectTransparency false

private abbrev NormalizedData := Bool × TableRecord × Nat

private def normalizedWire (q : NormalizedData) : Word :=
  separatePair (q.1 :: unary q.2.2, writeTable q.2.1)

private def normalizedOptWire (q : Option NormalizedData) : Word :=
  (q.map fun p => true :: normalizedWire p).getD []

private def wantTable (head : Word) : Word :=
  BoundedPrefix.reply 1 (fun seen => if seen = [false] then some [] else none) head

private theorem wantTableTime : polyTime id id wantTable := by
  unfold wantTable
  apply BoundedPrefix.time 1 0
  intro input out _ he
  split at he
  · cases he
    decide
  · contradiction

private theorem wantTable_val (full : Bool) (tail : Word) :
    wantTable (full :: tail) = if full then [] else true :: tail := by
  cases full <;> simp [wantTable, BoundedPrefix.reply, BoundedPrefix.read, BoundedPrefix.readFrom]

private theorem normalValueTime :
    polyTime normalizedWire id (fun q : NormalizedData => if q.1 then [] else writeTable q.2.1) := by
  have hh : polyTime normalizedWire id (fun q : NormalizedData => q.1 :: unary q.2.2) :=
    RetainedPair.reencode (fun q : NormalizedData => (q.1 :: unary q.2.2, writeTable q.2.1))
      (fun _ => rfl) (fun _ => rfl) (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hb : polyTime normalizedWire id (fun q : NormalizedData => writeTable q.2.1) :=
    RetainedPair.reencode (fun q : NormalizedData => (q.1 :: unary q.2.2, writeTable q.2.1))
      (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime
  have h := FrameWordScans.polyTime_comp
    (RetainedPair.fanout hb (FrameWordScans.polyTime_comp hh wantTableTime)) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : NormalizedData → NormalizedData)
    (fun _ => rfl) ?_ h
  rintro ⟨b, t, r⟩
  cases b <;> simp [wantTable_val, RetainedPair.selectPayload]

private theorem normalizedReportTime : polyTime encodeInspection frameReply normalizedReport := by
  have hget : polyTime encodeInspection normalizedOptWire TableInspection.normalized := by
    refine RetainedPair.reencode
      (fun i : TableInspection => (unary i.rowCount ++ unary i.rank, i.normalized)) ?_ (fun _ => rfl)
      (ScopeMask.pairSecond (id : Word → Word) normalizedOptWire)
    intro info
    unfold encodeInspection normalizedOptWire normalizedWire
    cases info.normalized with
    | none => rfl
    | some p => cases p; rfl
  have hp : polyTime (id : Word → Word) id (fun input => true :: input) := by
    have h := BoundedPrefix.time 0 0 (fun _ => some ([] : Word)) (fun w ans hlen h => by
      cases h
      simp)
    exact h
  have hfinish := RetainedPair.runOptional (FrameWordScans.polyTime_comp normalValueTime hp)
  have hfinish' : polyTime normalizedOptWire frameReply
      (fun q => q.map (fun p : NormalizedData => if p.1 then [] else writeTable p.2.1)) := by
    apply RetainedPair.reencode (id : Option NormalizedData → Option NormalizedData)
      (eb := (id : Word → Word)) (fun _ => rfl) ?_ hfinish
    intro q
    cases q <;> rfl
  exact FrameWordScans.polyTime_comp hget hfinish'

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private noncomputable def readInspectionTyped (store input : Word) :
    Option (TableInspection × Word) := do
  let (report, tail) ← readFrameInspection number w k store input
  let parsed ← decodeInspectionWord report
  some (parsed, tail)

private def inspectionPairInput (p : TableInspection × Word) : Word :=
  separatePair (encodeInspection p.1, p.2)

private def inspectionOptInput (p : Option (TableInspection × Word)) : Word :=
  frameReply (p.map inspectionPairInput)

private theorem typedInspection_read (store input : Word) :
    readFrameInspection number w k store input =
      (readInspectionTyped number w k store input).map (fun p => (encodeInspection p.1, p.2)) := by
  unfold readInspectionTyped readFrameInspection readInspection
  cases h : readTable input with
  | none => rfl
  | some p =>
    obtain ⟨table, tail⟩ := p
    cases hi : IndexedDomains.inspect number w k (DomainHeader.dropCounts store) table with
    | none => simp [hi, Option.bind_eq_bind]
    | some i => simp [hi, Option.bind_eq_bind]

/-- Reuse the shared validating inspection to produce the specialized
normalization report. The domain store and unread suffix stay in order. -/
noncomputable def readNormalizedReport (store input : Word) : Option (Word × Word) := do
  let (info, tail) ← readInspectionTyped number w k store input
  let report ← normalizedReport info
  some (report, tail)

theorem readNormalizedReport_exact (ds : List (List Nat)) (input : Word) :
    readNormalizedReport number w k (DomainHeader.encode ds) input =
      (readTable input).bind fun (T, tail) =>
        (((inspectTable number w k ds T).bind normalizedReport).map fun report => (report, tail)) := by
  unfold readNormalizedReport readInspectionTyped
  rw [readFrameInspection_header]
  unfold inspectionReport
  cases h : readTable input with
  | none => rfl
  | some p =>
    obtain ⟨table, tail⟩ := p
    cases hi : inspectTable number w k ds table with
    | none => simp only [Option.bind_eq_bind, Option.bind_some, hi, Option.map_none, Option.bind_none]
    | some info =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hi,
        decodeInspectionWord_encode]
      cases normalizedReport info <;> rfl

private theorem normalizationReaderBound {store input report tail : Word}
    (h : readNormalizedReport number w k store input = some (report, tail)) :
    ∃ info, readFrameInspection number w k store input = some (encodeInspection info, tail) ∧
      report.length ≤ (encodeInspection info).length := by
  unfold readNormalizedReport at h
  obtain ⟨⟨info, suffix⟩, htyped, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨word, ht, he⟩ := Option.bind_eq_some_iff.mp h
  have heq : word = report ∧ suffix = tail := Prod.mk.inj (Option.some.inj he)
  rw [← heq.1, ← heq.2]
  refine ⟨info, by rw [typedInspection_read number w k store input, htyped]; rfl, ?_⟩
  unfold normalizedReport at ht
  cases hi : info.normalized with
  | none => simp [hi] at ht
  | some p =>
    obtain ⟨full, table, rank⟩ := p
    cases full
    · have hw : writeTable table = word := by simpa [hi] using ht
      rw [← hw]
      simp [encodeInspection, hi, TimeModelSpec.optionalPair, TopicsUA.CSP.separatePair_length]
      omega
    · have hw : word = [] := by simpa [hi] using ht.symm
      simp [hw]

theorem readNormalizedReport_bound :
    ∃ c : Nat, ∀ store input report tail,
      readNormalizedReport number w k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1) := by
  obtain ⟨c, hc⟩ := readFrameInspection_bound number w k
  refine ⟨c, ?_⟩
  intro store input report tail h
  obtain ⟨info, he, hl⟩ := normalizationReaderBound number w k h
  obtain ⟨ht, hb⟩ := hc store input (encodeInspection info) tail he
  exact ⟨ht, hl.trans hb⟩


private def normalizedReadOutput (q : TableInspection × Word) : Option (Word × Word) :=
  (normalizedReport q.1).map fun report => (report, q.2)

private theorem normalizedReadOutputTime :
    polyTime inspectionPairInput optionalPair normalizedReadOutput := by
  have hhead : polyTime inspectionPairInput encodeInspection Prod.fst :=
    ScopeMask.pairFirst encodeInspection (id : Word → Word)
  have hbody : polyTime inspectionPairInput id Prod.snd :=
    ScopeMask.pairSecond encodeInspection (id : Word → Word)
  have hr := FrameWordScans.polyTime_comp hhead normalizedReportTime
  have hpair : polyTime inspectionPairInput
      (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      (fun p : TableInspection × Word => (p.2, normalizedReport p.1)) :=
    RetainedPair.reencode (id : TableInspection × Word → TableInspection × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (eb := (id : Word → Word)) (ec := frameReply) hbody hr)
  have hswap : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (p.2, p.1)) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have hpromote : polyTime (fun p : Word × Option Word => separatePair (p.1, frameReply p.2))
      optionalPair (fun p => p.2.map fun report => (p.1, report)) :=
    RetainedPair.reencode (id : Word × Option Word → Word × Option Word)
      (fun p => by simp) (fun _ => rfl) (RetainedPair.promoteEncodedTime (id : Word → Word))
  have hm := FrameWordScans.polyTime_comp hpair hpromote
  have h := FrameWordScans.polyTime_comp hm hswap
  apply RetainedPair.reencode (id : TableInspection × Word → TableInspection × Word)
    (eb := optionalPair) (fun _ => rfl) ?_ h
  rintro ⟨info, tail⟩
  simp only [normalizedReadOutput, comp_def, id_eq, Option.map_map]

theorem readNormalizedReportTime
    (hread : polyTime separatePair optionalPair
      (fun p : Word × Word => readFrameInspection number w k p.1 p.2)) :
    polyTime separatePair optionalPair
      (fun p : Word × Word => readNormalizedReport number w k p.1 p.2) := by
  have htyped : polyTime separatePair inspectionOptInput
      (fun p : Word × Word => readInspectionTyped number w k p.1 p.2) := by
    apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
      (fun _ => rfl) ?_ hread
    rintro ⟨store, input⟩
    change inspectionOptInput (readInspectionTyped number w k store input) =
      optionalPair (readFrameInspection number w k store input)
    rw [typedInspection_read number w k store input]
    unfold inspectionOptInput
    cases readInspectionTyped number w k store input with
    | none => rfl
    | some p => cases p; rfl
  have hProjection : polyTime inspectionOptInput optionalPair
      (fun p : Option (TableInspection × Word) => p.bind normalizedReadOutput) := by
    have h := RetainedPair.runOptional (ea := inspectionPairInput) (eb := optionalPair)
      normalizedReadOutputTime
    refine RetainedPair.reencode (id : Option (TableInspection × Word) → Option (TableInspection × Word))
      (eb := (id : Word → Word)) ?_ ?_ h
    · rintro (_ | p) <;> rfl
    · rintro (_ | p) <;> rfl
  have h := FrameWordScans.polyTime_comp htyped hProjection
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
    (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  simp only [comp_def, id_eq]
  unfold readNormalizedReport
  cases readInspectionTyped number w k store input with
  | none => rfl
  | some p =>
    obtain ⟨info, tail⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some, normalizedReadOutput]
    cases normalizedReport info <;> rfl

/-- The timed shared scanner supplies the complete internal normalization
transducer, including the rejecting, full-table, and retained-table cases. -/
theorem normalizeFrameTime_of_inspectionReader
    (hread : polyTime separatePair optionalPair
      (fun p : Word × Word => readFrameInspection number w k p.1 p.2)) :
    FrameEncodingSpec.RetainingTime (normalizeFrame number w k) := by
  obtain ⟨c, hc⟩ := readNormalizedReport_bound number w k
  have hcollect := TableScan.collectTypedTime (readNormalizedReport number w k) c hc
    (TableScan.stepStateTime (readNormalizedReport number w k) (readNormalizedReportTime number w k hread))
  have hscan := normalizedInspectionTime_of_collect number w k (readNormalizedReport number w k)
    (readNormalizedReport_exact number w k) hcollect
  exact normalizeTime_of_inspection number w k RetainedPair.concatTime hscan

end RecordNormalization


section FrameBoundaryRuntime

open TimeModelSpec (Word polyTime maxArity SymbolEnumeration)
open ExplicitCSPTablesSpec (RelationData)

theorem normalizeFrameTime {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    FrameEncodingSpec.RetainingTime (normalizeFrame number w k) :=
  RecordNormalization.normalizeFrameTime_of_inspectionReader number w k
    (RecordNormalization.readFrameInspectionTime number w k
      (RecordNormalization.readInspectionPolyTime number w k))

theorem externalTime : FrameEncodingSpec.ExternalTime := by
  intro L B _ number m w rel symbols
  exact ⟨externalFrameTime B number w rel symbols,
    initialFrameTime_of_normalize B number w rel symbols
      (RetainedPair.forget (normalizeFrameTime number w (maxArity L)))⟩

end FrameBoundaryRuntime


section RawInspectionControl

namespace RecordNormalization

open TimeModelSpec (Word polyTime unary readUnary separatePair optionalPair)
open FrameWordScansSpec (Instruction Config Runs ExactRuns compile machine
  unaryNext skipUnary_runs transfer_runs)
open Function (update)
open Polynomial (C X)
open Turing
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

/-- The raw control fields of a checked table are its nonempty-row flag
and unary rank. The normalized payload is not required for these tests. -/
def inspectionControl (info : TableInspection) : Word :=
  decide (0 < info.rowCount) :: unary info.rank

private def rawControl (word : Word) : Word :=
  match readUnary word with
  | none => []
  | some (count, rank) => decide (0 < count) :: rank

private inductive ControlPort
  | input | buffer | output
  deriving DecidableEq, Fintype

private inductive ControlLabel
  | enter | skip | prepare (flag : Bool) | restore (flag : Bool) | emit (flag : Bool) | done
  deriving Fintype

private def rawControlCode : ControlLabel → Instruction ControlPort ControlLabel
  | .enter => .pop .input (unaryNext .skip (.prepare false) .done)
  | .skip => .pop .input (unaryNext .skip (.prepare true) .done)
  | .prepare flag => .transfer .input .buffer (by decide) (.restore flag)
  | .restore flag => .transfer .buffer .output (by decide) (.emit flag)
  | .emit flag => .push .output flag .done
  | .done => .stop

private def controlStock (input buffer output : Word) : ControlPort → Word
  | .input => input
  | .buffer => buffer
  | .output => output

@[simp] private theorem controlUpInput (input buffer output value : Word) :
    update (controlStock input buffer output) .input value = controlStock value buffer output := by
  funext i
  cases i <;> rfl

@[simp] private theorem controlUpBuffer (input buffer output value : Word) :
    update (controlStock input buffer output) .buffer value = controlStock input value output := by
  funext i
  cases i <;> rfl

@[simp] private theorem controlUpOutput (input buffer output value : Word) :
    update (controlStock input buffer output) .output value = controlStock input buffer value := by
  funext i
  cases i <;> rfl

private theorem controlDone (result : Word) (s : Option Bool) :
    Runs rawControlCode ⟨some .done, s, controlStock [] [] result⟩
      ⟨none, none, controlStock [] [] result⟩ 1 := Runs.one rfl

private theorem copyRank_runs (flag : Bool) (rank : Word) (s : Option Bool) :
    Runs rawControlCode ⟨some (.prepare flag), s, controlStock rank [] []⟩
      ⟨none, none, controlStock [] [] (flag :: rank)⟩ (2 * rank.length + 4) := by
  have a : ExactRuns rawControlCode
      ⟨some (.prepare flag), s, controlStock rank [] []⟩
      ⟨some (.restore flag), none, controlStock [] rank.reverse []⟩ (rank.length + 1) := by
    simpa [controlStock] using transfer_runs rawControlCode (.prepare flag) (.restore flag)
      ControlPort.input ControlPort.buffer (by decide) rfl (controlStock rank [] []) s
  have b : ExactRuns rawControlCode
      ⟨some (.restore flag), none, controlStock [] rank.reverse []⟩
      ⟨some (.emit flag), none, controlStock [] [] rank⟩ (rank.length + 1) := by
    simpa [controlStock] using transfer_runs rawControlCode (.restore flag) (.emit flag)
      ControlPort.buffer ControlPort.output (by decide) rfl (controlStock [] rank.reverse []) none
  have c : Runs rawControlCode ⟨some (.emit flag), none, controlStock [] [] rank⟩
      ⟨some .done, none, controlStock [] [] (flag :: rank)⟩ 1 := Runs.one (by
        simp [compile, rawControlCode, controlStock])
  exact (((a.append b).bounded le_rfl).append c |>.append (controlDone _ none)).mono (by omega)

private theorem rawControl_runs (w : Word) :
    Runs rawControlCode ⟨some .enter, none, controlStock w [] []⟩
      ⟨none, none, controlStock [] [] (rawControl w)⟩ (2 * w.length + 6) := by
  cases w with
  | nil =>
    have h : Runs rawControlCode ⟨some .enter, none, controlStock [] [] []⟩
        ⟨some .done, none, controlStock [] [] []⟩ 1 := Runs.one (by
          simp [compile, rawControlCode, unaryNext, controlStock])
    exact (h.append (controlDone [] none)).mono (by simp)
  | cons b tail =>
    cases b with
    | false =>
      have h : Runs rawControlCode ⟨some .enter, none, controlStock (false :: tail) [] []⟩
          ⟨some (.prepare false), some false, controlStock tail [] []⟩ 1 := Runs.one (by
            simp [compile, rawControlCode, unaryNext, controlStock])
      simpa [rawControl, readUnary] using
        (h.append (copyRank_runs false tail (some false))).mono
          (by simp only [List.length_cons, Nat.mul_add]; omega :
            1 + (2 * tail.length + 4) ≤ 2 * (false :: tail).length + 6)
    | true =>
      have h : Runs rawControlCode ⟨some .enter, none, controlStock (true :: tail) [] []⟩
          ⟨some .skip, some true, controlStock tail [] []⟩ 1 := Runs.one (by
            simp [compile, rawControlCode, unaryNext, controlStock])
      have scan := skipUnary_runs rawControlCode ControlPort.input .skip (.prepare true) .done rfl
        (controlStock [] [] []) (some true) tail
      cases hr : readUnary tail with
      | none =>
        rw [hr] at scan
        simp only [controlUpInput] at scan
        simp only [rawControl, readUnary, hr, Option.map_none]
        exact ((h.append (scan.bounded le_rfl)).append (controlDone [] none)).mono (by
          simp only [List.length_cons]; omega)
      | some p =>
        obtain ⟨n, rank⟩ := p
        rw [hr] at scan
        simp only [controlUpInput] at scan
        have hn := congrArg List.length (readUnary_exact.mp hr)
        simp [unary] at hn
        simp only [rawControl, readUnary, hr, Option.map_some]
        change Runs rawControlCode _ ⟨none, none, controlStock [] [] (true :: rank)⟩ _
        exact ((h.append (scan.bounded le_rfl)).append (copyRank_runs true rank (some false))).mono (by
          simp only [List.length_cons]; omega)

private theorem rawControlTime : polyTime id id rawControl := by
  let tm := machine rawControlCode ControlPort.input ControlPort.output .enter
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 2 * X + C 6)
  intro w
  change Runs rawControlCode (initList tm (w.map id)) (haltList tm ((rawControl w).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hin : initList tm w = ⟨some .enter, none, controlStock w [] []⟩ := by
    unfold initList
    congr 1
    funext i
    change ControlPort at i
    cases i <;> rfl
  have hout : haltList tm (rawControl w) = ⟨none, none, controlStock [] [] (rawControl w)⟩ := by
    unfold haltList
    congr 1
    funext i
    change ControlPort at i
    cases i <;> rfl
  rw [hin, hout]
  exact rawControl_runs w

/-- Obtain the two raw control fields from an encoded inspection while
charging the input scan that skips the normalized payload. -/
theorem inspectionControlTime : polyTime encodeInspection id inspectionControl := by
  let raw (info : TableInspection) := unary info.rowCount ++ unary info.rank
  have front : polyTime encodeInspection id raw :=
    RetainedPair.reencode (fun info : TableInspection =>
      (raw info, optionalPair (info.normalized.map (fun (full, table, rank) =>
        (full :: unary rank, FrameEncodingSpec.writeTable table)))))
      (fun _ => rfl) (fun _ => rfl) (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have h := FrameWordScans.polyTime_comp front rawControlTime
  apply RetainedPair.reencode (id : TableInspection → TableInspection) (eb := id)
    (fun _ => rfl) ?_ h
  intro info
  have he : readUnary (raw info) = some (info.rowCount, unary info.rank) := readUnary_exact.mpr rfl
  simp [rawControl, inspectionControl, he]

end RecordNormalization

end RawInspectionControl


section ControlReader

namespace RecordNormalization

open TimeModelSpec (Word polyTime separatePair optionalPair unary)
open FrameEncodingSpec (readTable)
open FrameWordScans (recordStream)

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

theorem readInspectionTypedTime :
    polyTime separatePair inspectionOptInput
      (fun p : Word × Word => readInspectionTyped number w k p.1 p.2) := by
  have h := readFrameInspectionTime number w k (readInspectionPolyTime number w k)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
    (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  change inspectionOptInput (readInspectionTyped number w k store input) =
    optionalPair (readFrameInspection number w k store input)
  rw [typedInspection_read number w k store input]
  cases readInspectionTyped number w k store input with
  | none => rfl
  | some p => cases p; rfl

noncomputable def readControlReport (store input : Word) : Option (Word × Word) :=
  (readInspectionTyped number w k store input).map (fun p => (inspectionControl p.1, p.2))

theorem readControlReportTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readControlReport number w k p.1 p.2) := by
  have hPair : polyTime inspectionPairInput separatePair
      (fun p : TableInspection × Word => (inspectionControl p.1, p.2)) :=
    RetainedPair.mapLeftEncoded inspectionControlTime
  have hMap : polyTime inspectionOptInput optionalPair
      (Option.map fun p : TableInspection × Word => (inspectionControl p.1, p.2)) := by
    apply RetainedPair.reencode (id : Option (TableInspection × Word) →
      Option (TableInspection × Word)) (fun p => by cases p <;> rfl) ?_
      (RetainedPair.mapOptionalTime hPair)
    intro p
    cases p <;> rfl
  exact FrameWordScans.polyTime_comp (readInspectionTypedTime number w k) hMap

theorem readControlReport_exact (ds : List (List Nat)) (input : Word) :
    readControlReport number w k (DomainHeader.encode ds) input =
      (readTable input).bind fun (T, tail) =>
        ((inspectTable number w k ds T).map inspectionControl).map fun report => (report, tail) := by
  unfold readControlReport readInspectionTyped
  rw [readFrameInspection_header]
  unfold inspectionReport
  cases h : readTable input with
  | none => rfl
  | some p =>
    obtain ⟨table, tail⟩ := p
    cases hi : inspectTable number w k ds table with
    | none => simp [hi, Option.bind_eq_bind]
    | some info => simp [hi, Option.bind_eq_bind]

theorem readControlReport_bound :
    ∃ c : Nat, ∀ store input report tail,
      readControlReport number w k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1) := by
  obtain ⟨c, hc⟩ := readFrameInspection_bound number w k
  refine ⟨c, ?_⟩
  intro store input report tail h
  unfold readControlReport at h
  obtain ⟨⟨info, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  have heq := Prod.mk.inj he
  obtain ⟨hout, htail⟩ := heq
  subst report
  subst tail
  have hread : readFrameInspection number w k store input = some (encodeInspection info, rest) := by
    simp [typedInspection_read number w k store input, hr]
  obtain ⟨hs, hl⟩ := hc store input (encodeInspection info) rest hread
  refine ⟨hs, le_trans ?_ hl⟩
  rw [encodeInspection, TopicsUA.CSP.separatePair_length]
  simp only [inspectionControl, List.length_cons, List.length_append]
  omega

noncomputable def collectControl (input : Word) : Option (Word × Word) :=
  TableScan.collectRecord (DomainHeader.closedTest number w)
    (fun ds T => (inspectTable number w k ds T).map inspectionControl) input

theorem collectControlTime : polyTime id optionalPair (collectControl number w k) := by
  obtain ⟨c, hc⟩ := readControlReport_bound number w k
  have hcollect := TableScan.collectTypedTime (readControlReport number w k) c hc
    (TableScan.stepStateTime (readControlReport number w k) (readControlReportTime number w k))
  have h := FrameWordScans.polyTime_comp (DomainHeader.closedPairTime number w) hcollect
  have he : TableScan.collect (readControlReport number w k) ∘
      DomainHeader.paired (DomainHeader.closedTest number w) = collectControl number w k := by
    funext input
    exact TableScan.collect_frameRecord (DomainHeader.closedTest number w)
      (fun ds T => (inspectTable number w k ds T).map inspectionControl)
      (readControlReport number w k) (readControlReport_exact number w k) input
  rwa [← he]

theorem collectControl_exact (input : Word) :
    collectControl number w k input =
      (FrameEncodingSpec.readRecord input).bind fun R =>
        (inspectRecord number w k R).map fun reports =>
          (DomainHeader.encode R.domains, recordStream (reports.map inspectionControl)) := by
  unfold collectControl TableScan.collectRecord
  cases h : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    unfold inspectRecord DomainHeader.closedTest
    split
    · have hmap : (R.tables.mapM fun T => (inspectTable number w k R.domains T).map inspectionControl) =
          (R.tables.mapM (inspectTable number w k R.domains)).map (List.map inspectionControl) := by
        generalize R.tables = tables
        induction tables with
        | nil => rfl
        | cons T ts ih =>
          simp only [List.mapM_cons, ih]
          cases inspectTable number w k R.domains T <;>
            cases ts.mapM (inspectTable number w k R.domains) <;> rfl
      rw [hmap]
      cases R.tables.mapM (inspectTable number w k R.domains) <;> rfl
    · rfl

end RecordNormalization

end ControlReader


section UnaryPrefixTiming

namespace DomainHeader

open TimeModelSpec (Word polyTime unary readUnary)
open FrameWordScansSpec (Instruction Config Runs ExactRuns compile machine unaryNext discard_runs)
open Function (update)
open Polynomial (C X)
open Turing

set_option backward.isDefEq.respectTransparency false

/-- Keep precisely the leading unary field. Unterminated fields reject. -/
def unaryPrefix (input : Word) : Word :=
  ((readUnary input).map (unary ∘ Prod.fst)).getD []

private inductive UnaryPort
  | input | output
  deriving DecidableEq, Fintype

private inductive UnaryLabel
  | begin | read | tick | clearInput | clearOutput | done
  deriving Fintype

private def unaryCode : UnaryLabel → Instruction UnaryPort UnaryLabel
  | .begin => .push .output false .read
  | .read => .pop .input (unaryNext .tick .clearInput .clearOutput)
  | .tick => .push .output true .read
  | .clearInput => .discard .input .done
  | .clearOutput => .discard .output .done
  | .done => .stop

private def unaryStock (input output : Word) : UnaryPort → Word
  | .input => input
  | .output => output

@[simp] private theorem unaryUpIn (input output value : Word) :
    update (unaryStock input output) .input value = unaryStock value output := by
  funext p
  cases p <;> rfl

@[simp] private theorem unaryUpOut (input output value : Word) :
    update (unaryStock input output) .output value = unaryStock input value := by
  funext p
  cases p <;> rfl

private def readResult (saved : Nat) (input : Word) : Word :=
  ((readUnary input).map (fun pair => unary (saved + pair.1))).getD []

private theorem unaryRead (input : Word) (saved : Nat) (state : Option Bool) :
    Runs unaryCode ⟨some .read, state, unaryStock input (unary saved)⟩
      ⟨none, none, unaryStock [] (readResult saved input)⟩ (3 * input.length + saved + 4) := by
  have halt (w : Word) (r : Option Bool) :
      Runs unaryCode ⟨some .done, r, unaryStock [] w⟩ ⟨none, none, unaryStock [] w⟩ 1 :=
    Runs.one rfl
  induction input generalizing saved state with
  | nil =>
    have start : Runs unaryCode ⟨some .read, state, unaryStock [] (unary saved)⟩
        ⟨some .clearOutput, none, unaryStock [] (unary saved)⟩ 1 := Runs.one (by
          simp [compile, unaryCode, unaryNext, unaryStock])
    have clear : ExactRuns unaryCode ⟨some .clearOutput, none, unaryStock [] (unary saved)⟩
        ⟨some .done, none, unaryStock [] []⟩ (saved + 2) := by
      simpa [unaryStock, unary] using discard_runs unaryCode .clearOutput .done UnaryPort.output
        rfl (unaryStock [] (unary saved)) none
    exact ((start.append (clear.bounded le_rfl)).append (halt [] none)).mono (by
      simp only [List.length_nil]; omega)
  | cons bit tail ih =>
    cases bit with
    | false =>
      have start : Runs unaryCode ⟨some .read, state, unaryStock (false :: tail) (unary saved)⟩
          ⟨some .clearInput, some false, unaryStock tail (unary saved)⟩ 1 := Runs.one (by
            simp [compile, unaryCode, unaryNext, unaryStock])
      have clear : ExactRuns unaryCode ⟨some .clearInput, some false, unaryStock tail (unary saved)⟩
          ⟨some .done, none, unaryStock [] (unary saved)⟩ (tail.length + 1) := by
        simpa [unaryStock] using discard_runs unaryCode .clearInput .done UnaryPort.input
          rfl (unaryStock tail (unary saved)) (some false)
      simp only [readResult, readUnary, Option.map_some, Nat.add_zero, Option.getD_some]
      exact ((start.append (clear.bounded le_rfl)).append (halt (unary saved) none)).mono (by
        simp only [List.length_cons]; omega)
    | true =>
      have start : Runs unaryCode ⟨some .read, state, unaryStock (true :: tail) (unary saved)⟩
          ⟨some .tick, some true, unaryStock tail (unary saved)⟩ 1 := Runs.one (by
            simp [compile, unaryCode, unaryNext, unaryStock])
      have tick : Runs unaryCode ⟨some .tick, some true, unaryStock tail (unary saved)⟩
          ⟨some .read, some true, unaryStock tail (unary (saved + 1))⟩ 1 := Runs.one (by
            simp [compile, unaryCode, unaryStock, unary, List.replicate_succ])
      have he : readResult saved (true :: tail) = readResult (saved + 1) tail := by
        cases h : readUnary tail with
        | none => simp [readResult, readUnary, h]
        | some p =>
          obtain ⟨n, rest⟩ := p
          simp [readResult, readUnary, h, Nat.add_right_comm, Nat.add_assoc]
      rw [he]
      exact ((start.append tick).append (ih (saved + 1) (some true))).mono (by
        simp only [List.length_cons]; omega)

/-- The leading field is read and its unary bits explicitly copied,
with a uniform time bound on both successful and malformed words. -/
theorem unaryPrefixTime : polyTime id id unaryPrefix := by
  let tm := machine unaryCode UnaryPort.input UnaryPort.output .begin
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 3 * X + C 5)
  intro input
  change Runs unaryCode (initList tm (input.map id)) (haltList tm ((unaryPrefix input).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hin : initList tm input = ⟨some .begin, none, unaryStock input []⟩ := by
    unfold initList
    congr 1
    funext p
    change UnaryPort at p
    cases p <;> rfl
  have hout : haltList tm (unaryPrefix input) = ⟨none, none, unaryStock [] (unaryPrefix input)⟩ := by
    unfold haltList
    congr 1
    funext p
    change UnaryPort at p
    cases p <;> rfl
  have begin : Runs unaryCode ⟨some .begin, none, unaryStock input []⟩
      ⟨some .read, none, unaryStock input (unary 0)⟩ 1 := Runs.one (by
        simp [compile, unaryCode, unaryStock, unary])
  rw [hin, hout]
  have he : readResult 0 input = unaryPrefix input := by
    simp [readResult, unaryPrefix, Function.comp_def]
  have run := unaryRead input 0 none
  rw [he] at run
  exact (begin.append run).mono (by omega)


open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
@[simp] theorem unaryPrefix_encode (domains : List (List Nat)) :
    unaryPrefix (encode domains) = unary (domains.foldr (fun d acc => max d.length acc) 0) := by
  have hr : readUnary (encode domains) =
      some (domains.foldr (fun d acc => max d.length acc) 0,
        unary (domains.map List.length).sum ++ FrameWordScansSpec.writeCounted
          (domains.map (FrameEncodingSpec.writeList unary))) :=
    readUnary_exact.mpr (by simp [encode, List.append_assoc])
  simp [unaryPrefix, hr, Function.comp_def]

end DomainHeader

end UnaryPrefixTiming


section BoundedControlReports

open TimeModelSpec (Word polyTime unary readUnary separatePair)
open FrameWordScansSpec (readSeparatePair writeCounted readWhole)
open RecordNormalization (TableInspection inspectionControl)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace ControlSummary

private def metadataRange (rankBound : Nat) : List Word :=
  (List.range (rankBound + 1)).flatMap fun r => [false :: unary r, true :: unary r]

private theorem metadataRange_length (b : Nat) : (metadataRange b).length = 2 * (b + 1) := by
  simp [metadataRange, List.length_flatMap, Nat.mul_comm]

private theorem rawMetadata_mem (b : Nat) (I : TableInspection) (hI : I.rank ≤ b) :
    inspectionControl I ∈ metadataRange b := by
  unfold metadataRange
  apply List.mem_flatMap.mpr
  refine ⟨I.rank, List.mem_range.mpr (Nat.lt_succ_of_le hI), ?_⟩
  by_cases h : 0 < I.rowCount <;> simp [inspectionControl, h]

private theorem dedupMetadata_count (b : Nat) (tables : List TableInspection)
    (hb : ∀ I ∈ tables, I.rank ≤ b) :
    ((tables.map inspectionControl).dedup).length ≤ 2 * (b + 1) := by
  rw [← metadataRange_length b]
  apply (List.nodup_dedup _).length_le_of_subset
  intro x hx
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
  exact rawMetadata_mem b I (hb I hI)

private theorem counted_metadata_length (b : Nat) (xs : List Word)
    (hb : ∀ x ∈ xs, x.length ≤ b + 2) :
    (writeCounted xs).length ≤ (2 * b + 6) * xs.length + 1 := by
  have hsum : (xs.flatMap fun x => TimeModelSpec.pairWords x []).length ≤ (2 * b + 5) * xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := hb x (List.mem_cons_self ..)
      have htail := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, List.length_append, TopicsUA.CSP.pairWords_length,
        List.length_nil, Nat.add_zero, List.length_cons, Nat.mul_succ]
      omega
  simp only [writeCounted, unary, List.length_replicate, List.length_append, List.length_singleton]
  rw [show (2 * b + 6) * xs.length = (2 * b + 5) * xs.length + xs.length by
    rw [show 2 * b + 6 = (2 * b + 5) + 1 by omega, Nat.add_mul, Nat.one_mul]]
  omega

/-- Equal raw summaries can be discarded. Their wire store is bounded by
a fixed finite catalogue even when the frame has arbitrarily many tables. -/
def metadataWidth (b : Nat) : Nat := (2 * b + 6) * (2 * (b + 1)) + 1

theorem dedupMetadata_bound (b : Nat) (tables : List TableInspection)
    (hb : ∀ I ∈ tables, I.rank ≤ b) :
    (writeCounted (tables.map inspectionControl).dedup).length ≤ metadataWidth b := by
  have hword (x : Word) (hx : x ∈ (tables.map inspectionControl).dedup) : x.length ≤ b + 2 := by
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    have h := hb I hI
    simp [inspectionControl, unary]
    omega
  exact (counted_metadata_length b _ hword).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (dedupMetadata_count b tables hb)) _)

private def readMaximum (input : Word) : Option Nat := do
  let (x, []) ← readUnary input | none
  pure x

@[simp] private theorem readMaximum_unary (n : Nat) : readMaximum (unary n) = some n := by
  have h : readUnary (unary n) = some (n, []) := readUnary_exact.mpr (by simp)
  simp [readMaximum, h]

private def metadataGood (input : Word) : Bool := input.head?.getD false

private def metadataRank (input : Word) : Nat := (readMaximum input.tail).getD 0

private def summarize (maximum : Nat) (reports : List Word) : Word :=
  reports.isEmpty :: reports.all metadataGood ::
    RankSummary.encode (maximum, reports.foldr (fun info rank => max (metadataRank info) rank) 0)

private theorem maxFold_atMost {α : Type*} (score : α → Nat) (xs : List α) (n : Nat) :
    xs.foldr (fun x t => max (score x) t) 0 ≤ n ↔ ∀ x ∈ xs, score x ≤ n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem summarize_dedup (maximum : Nat) (reports : List Word) :
    summarize maximum reports.dedup = summarize maximum reports := by
  have hempty : reports.dedup.isEmpty = reports.isEmpty := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff,
      List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    simp
  have hall : reports.dedup.all metadataGood = reports.all metadataGood := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    simp
  have hmax (n : Nat) : (reports.dedup.foldr (fun info rank => max (metadataRank info) rank) 0 ≤ n) ↔
      reports.foldr (fun info rank => max (metadataRank info) rank) 0 ≤ n := by
    rw [maxFold_atMost, maxFold_atMost]
    simp
  have hscore := le_antisymm ((hmax _).mpr le_rfl) ((hmax _).mp le_rfl)
  rw [summarize, summarize, hempty, hall, hscore]

private theorem summarize_inspections (R : FrameEncodingSpec.FrameRecord) (tables : List TableInspection) :
    summarize (RecordStatistics.domainMaximum R) (tables.map inspectionControl) =
      inspectionSummary R tables := by
  simp [summarize, inspectionSummary, metadataGood, metadataRank, List.foldr_map, List.all_map,
    inspectionControl, Function.comp_def]

def finishMetadata (d b : Nat) (input : Word) : Word :=
  if input.length ≤ 2 * d + metadataWidth b + 4 then
    (do
      let (domain, true :: records) ← readSeparatePair input | none
      let maximum ← readMaximum domain
      let reports ← readWhole records
      pure (summarize maximum reports)).getD []
  else []

/-- A finite lookup reads all distinct raw reports and the domain maximum. -/
theorem finishMetadataTime (d b : Nat) : polyTime id id (finishMetadata d b) := by
  have h : FrameLocalTablesSpec.RetainingTime (finishMetadata d b) :=
    FrameLocalTables.finiteLookupTime (2 * d + metadataWidth b + 4) _
      (fun input h => by simp [finishMetadata, Nat.not_le_of_gt h])
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

theorem finishMetadata_agrees (d b : Nat) (R : FrameEncodingSpec.FrameRecord)
    (tables : List TableInspection) (hd : RecordStatistics.domainMaximum R ≤ d)
    (hb : ∀ I ∈ tables, I.rank ≤ b) :
    finishMetadata d b (separatePair (unary (RecordStatistics.domainMaximum R),
      true :: writeCounted (tables.map inspectionControl).dedup)) = inspectionSummary R tables := by
  let n := RecordStatistics.domainMaximum R
  let raw := tables.map inspectionControl
  let words := writeCounted raw.dedup
  have hwords : words.length ≤ metadataWidth b := dedupMetadata_bound b tables hb
  have hlen : (separatePair (unary n, true :: words)).length ≤ 2 * d + metadataWidth b + 4 := by
    rw [TopicsUA.CSP.separatePair_length]
    simp only [unary, List.length_append, List.length_replicate, List.length_nil, List.length_cons]
    change n ≤ d at hd
    omega
  have hp := (FrameWordScans.separatePairCodec _ _ _).mpr (rfl :
    separatePair (unary n, true :: words) = _)
  have hc : FrameWordScansSpec.readCounted words = some (raw.dedup, []) := by
    simpa only [words, List.append_nil] using FrameWordScans.codec.1 raw.dedup []
  have hr : readWhole words = some raw.dedup := by
    simp [readWhole, hc]
  change finishMetadata d b (separatePair (unary n, true :: words)) = _
  rw [finishMetadata]
  simp only [hlen, ite_true, hp, Option.bind_eq_bind, Option.bind_some, readMaximum_unary,
    hr]
  rw [summarize_dedup]
  exact summarize_inspections R tables

end ControlSummary
end BoundedControlReports


section ControlRuntime

namespace ControlSummary

open TimeModelSpec (Word polyTime separatePair optionalPair unary)
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream)
open RecordNormalization (TableInspection inspectionControl)

private def compactMetadata (input : Word) : Word :=
  FrameWordScansSpec.dedup (QueryDispatch.strip (CountedRecords.dropEmpty input))

private theorem compactMetadataTime : polyTime id id compactMetadata :=
  FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime)
    (RetainedPair.forget FrameWordScans.dedupTime)

private theorem compactMetadata_stream (reports : List TableInspection) :
    compactMetadata (recordStream (reports.map inspectionControl)) =
      true :: writeCounted (reports.map inspectionControl).dedup := by
  have hfilter :
      (reports.map inspectionControl).filter (fun report => !report.isEmpty) =
        reports.map inspectionControl := by
    apply List.filter_eq_self.mpr
    intro word hword
    obtain ⟨info, _, rfl⟩ := List.mem_map.mp hword
    rfl
  unfold compactMetadata
  rw [CountedRecords.dropEmpty_recordStream, hfilter]
  change FrameWordScansSpec.dedup (writeCounted (reports.map inspectionControl)) = _
  have h := FrameWordScans.codec.1 (reports.map inspectionControl) []
  rw [List.append_nil] at h
  simp [FrameWordScansSpec.dedup, FrameWordScansSpec.readWhole, h, FrameWordScansSpec.reply]

private def finishPair (d b : Nat) (p : Word × Word) : Word :=
  finishMetadata d b (separatePair (DomainHeader.unaryPrefix p.1, compactMetadata p.2))

private theorem finishPairTime (d b : Nat) : polyTime separatePair id (finishPair d b) := by
  have hlookup : polyTime separatePair id (fun p => finishMetadata d b (separatePair p)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) (finishMetadataTime d b)
  exact FrameWordScans.polyTime_comp (g := fun p : Word × Word =>
    finishMetadata d b (separatePair p))
    (RetainedPair.mapPair DomainHeader.unaryPrefixTime compactMetadataTime) hlookup

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

private theorem metadataBounds (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k : Nat) (R : FrameRecord) (reports : List TableInspection)
    (h : RecordNormalization.inspectRecord number w k R = some reports) :
    RecordStatistics.domainMaximum R ≤ Fintype.card A ∧
      ∀ report ∈ reports, report.rank ≤ RankSummary.tableBound (Fintype.card A) k := by
  obtain ⟨S, hs⟩ := Option.isSome_iff_exists.mp
    ((RecordNormalization.inspectRecord_valid (w := w) number k R).mp (by simp [h]))
  obtain ⟨he, ha⟩ := restore_shape number k R S hs
  have hcanon : RecordNormalization.inspectRecord number w k (recordOf number S) =
      some (S.tables.map (RecordNormalization.canonicalInspection number k S)) :=
    RecordNormalization.inspectRecord_recordOf number k S ha
  rw [he, h] at hcanon
  have hdomain (x : S.Variable) : (S.domains x).card ≤ Fintype.card A := by
    simpa using Finset.card_le_univ (S.domains x)
  constructor
  · rw [← he, RecordStatistics.domainMaximum_recordOf]
    exact Finset.sup_le (fun x _ => hdomain x)
  · rw [Option.some.inj hcanon]
    intro info hin
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hin
    exact (ExplicitCSPTables.rank_bound (Fintype.card A) k T
      (fun x => by simpa using hdomain x) (ha T hT)).le

theorem inspectWordTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime id id (inspectWord number w k) := by
  let d := Fintype.card A
  let b := RankSummary.tableBound d k
  have hFinish : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map (finishPair d b)).getD []) := by
    exact RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (eb := (id : Word → Word)) (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (finishPairTime d b))
  have hr := FrameWordScans.polyTime_comp (RecordNormalization.collectControlTime number w k) hFinish
  apply RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word)) (fun _ => rfl) ?_ hr
  intro input
  simp only [id_eq, Function.comp_apply, RecordNormalization.collectControl_exact, inspectWord, FrameEncoding.readRecord]
  cases hR : FrameEncodingSpec.readRecord input with
  | none => rfl
  | some R =>
    simp only [Option.bind_some]
    cases hrep : RecordNormalization.inspectRecord number w k R with
    | none => simp [hrep]
    | some reports =>
      simp only [hrep, Option.map_some, Option.getD_some]
      obtain ⟨hd, hb⟩ := metadataBounds number w k R reports hrep
      change inspectionSummary R reports =
        finishPair d b (DomainHeader.encode R.domains, recordStream (reports.map inspectionControl))
      unfold finishPair
      rw [DomainHeader.unaryPrefix_encode, compactMetadata_stream]
      simpa only [RecordStatistics.domainMaximum] using
        (finishMetadata_agrees d b R reports hd hb).symm

end ControlSummary

theorem internalTime : FrameEncodingSpec.InternalTime := by
  apply internalTime_of_scans
  · intro A _ _ m w number k
    exact RetainedPair.forget (normalizeFrameTime number w k)
  · intro A _ _ m w number k
    exact ControlSummary.inspectWordTime number w k

end ControlRuntime

end TopicsUA.CSP.FrameEncoding
