import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameLocalTables

/-! Finite lookups for the bounded parts of the frame encoding. -/

namespace TopicsUA.CSP.FrameLocalTables

open UniversalAlgebra WalksSpec FiniteDecisionSpec TimeModelSpec
open ExplicitCSPTablesSpec (RelationData explicitTableDecidableEq)
open FrameLocalTablesSpec

universe u v

abbrev rawWord := @FrameLocalTablesSpec.rawWord
noncomputable abbrev decodeRaw := @FrameLocalTablesSpec.decodeRaw
noncomputable abbrev decodeDomain := @FrameLocalTablesSpec.decodeDomain
abbrev normalizeReply := @FrameLocalTablesSpec.normalizeReply
noncomputable abbrev tableReply := @FrameLocalTablesSpec.tableReply
noncomputable abbrev domainReply := @FrameLocalTablesSpec.domainReply
abbrev patternWord := @FrameLocalTablesSpec.patternWord

def diagonalTable {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (rel : RelationData B) {r : Nat} (p : Pattern L r) : RawTable B.Carrier r :=
  FrameLocalTablesSpec.diagonalTable B rel p

noncomputable def externalReply {L : Signature.{v}} (B : Template.{v,u} L)
    [LinearOrder B.Carrier] (rel : RelationData B)
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (symbols : SymbolEnumeration L) (k : Nat) (input : Word) : Word :=
  FrameLocalTablesSpec.externalReply B rel number symbols k input

private theorem readUnary_append (n : Nat) (tail : Word) :
    readUnary (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readUnary (unary n ++ tail)).map _ = _
    rw [ih]
    rfl

private def readCounted {X : Type*} (read : Word → Option (X × Word))
    (input : Word) : Option (List X × Word) :=
  match readUnary input with
  | none => none
  | some (n, rest) => readList read n rest

private theorem readCounted_append {X : Type*} (read : Word → Option (X × Word))
    (write : X → Word) (h : ∀ a rest, read (write a ++ rest) = some (a, rest))
    (xs : List X) (rest : Word) :
    readCounted read (counted write xs ++ rest) = some (xs, rest) := by
  have go (ys : List X) :
      readList read ys.length (ys.flatMap write ++ rest) = some (ys, rest) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [readList, List.append_assoc, h, ih]
  simp [readCounted, counted, List.append_assoc, readUnary_append, go]

private def readTokens := readCounted readUnary
private def readTokenLists := readCounted readTokens

private theorem readTokens_append (xs : List Nat) (rest : Word) :
    readTokens (counted unary xs ++ rest) = some (xs, rest) :=
  readCounted_append readUnary unary readUnary_append xs rest

private theorem readTokenLists_append (xs : List (List Nat)) (rest : Word) :
    readTokenLists (counted (counted unary) xs ++ rest) = some (xs, rest) :=
  readCounted_append readTokens (counted unary) readTokens_append xs rest

private theorem counted_tokens_inj {xs ys : List Nat} {tail rest : Word}
    (h : counted unary xs ++ tail = counted unary ys ++ rest) :
    xs = ys ∧ tail = rest := by
  have e := congrArg readTokens h
  simpa only [readTokens_append, Option.some.injEq, Prod.mk.injEq] using e

private theorem counted_tokenLists_inj {xs ys : List (List Nat)} {tail rest : Word}
    (h : counted (counted unary) xs ++ tail = counted (counted unary) ys ++ rest) :
    xs = ys ∧ tail = rest := by
  have e := congrArg readTokenLists h
  simpa only [readTokenLists_append, Option.some.injEq, Prod.mk.injEq] using e

private theorem map_tokens_inj {A : Type u} [Fintype A]
    (number : A ≃ Fin (Fintype.card A)) : Function.Injective (tokens number) :=
  List.map_injective_iff.mpr (fun _ _ h => number.injective (Fin.ext h))

private theorem domainTokens_inj {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) : Function.Injective (domainTokens number) := by
  intro U V h
  have e := map_tokens_inj number h
  simpa using congrArg List.toFinset e

private theorem rawWord_as_counts {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {r : Nat} (T : RawTable A r) :
    rawWord number T =
      counted (counted unary) (List.ofFn fun i => domainTokens number (T.domains i)) ++
        counted (counted unary) ((orderedRows T.table).map (tokens number)) := by
  have h : List.ofFn (fun i => domainTokens number (T.domains i)) =
      (List.ofFn T.domains).map (domainTokens number) :=
    (List.map_ofFn (f := T.domains) (g := domainTokens number)).symm
  rw [h]
  simp only [FrameLocalTablesSpec.rawWord, counted, rowsWord, List.length_map, List.flatMap_map]
  rfl

private theorem rawWord_inj {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (r : Nat) :
    Function.Injective (rawWord number (r := r)) := by
  intro P Q h
  rw [rawWord_as_counts, rawWord_as_counts] at h
  obtain ⟨hD, hR⟩ := counted_tokenLists_inj h
  have domains : P.domains = Q.domains := by
    apply funext
    intro i
    exact domainTokens_inj number (congrFun (List.ofFn_inj.mp hD) i)
  have rows : orderedRows P.table = orderedRows Q.table := by
    apply List.map_injective_iff.mpr (map_tokens_inj number)
    exact (counted_tokenLists_inj (tail := []) (rest := []) (by simpa using hR)).1
  cases P with
  | mk U R =>
    cases Q with
    | mk V S =>
      change U = V at domains
      subst V
      have eqTable : (RawTable.mk U R).table = (RawTable.mk U S).table := by
        apply tableKey_injective
        exact congrArg (fun rs => toLex ((Finset.univ : Finset (Fin r)).sort (· ≤ ·), rs)) rows
      cases eqTable
      rfl

private theorem domainWord_inj {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) : Function.Injective (domainWord number) := by
  intro U V h
  exact domainTokens_inj number
    (counted_tokens_inj (tail := []) (rest := []) (by simpa [domainWord] using h)).1

private theorem choose_code_iff {X : Type*} (write : X → Word)
    (inj : Function.Injective write) (input : Word) (x : X) :
    (open Classical in if h : ∃ y, write y = input then some h.choose else none) =
      some x ↔ write x = input := by
  classical
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun e => inj (h.choose_spec.trans e.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h ⟨x, e⟩

private theorem decodeRaw_iff {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (r : Nat) (input : Word) (T : RawTable A r) :
    decodeRaw number r input = some T ↔ rawWord number T = input :=
  choose_code_iff _ (rawWord_inj number r) input T

private theorem decodeDomain_iff {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (input : Word) (U : Finset A) :
    decodeDomain number input = some U ↔ domainWord number U = input := by
  unfold decodeDomain FrameLocalTablesSpec.decodeDomain
  by_cases h : ∃ V, domainWord number V = input
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun e => domainWord_inj number (h.choose_spec.trans e.symm)
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    exact fun e => h ⟨U, e⟩

theorem localRoundTrips : LocalRoundTripsStatement.{u} := by
  intro A _ _ number
  exact ⟨fun _ _ => (decodeRaw_iff ..).mpr rfl, fun _ _ _ => (decodeRaw_iff ..).mp,
    fun _ => (decodeDomain_iff ..).mpr rfl, fun _ _ => (decodeDomain_iff ..).mp⟩

private theorem option_isSome_iff {X : Type*} {o : Option X} :
    o.isSome ↔ ∃ x, o = some x := by
  cases o <;> simp

private theorem exists_map_eq {X Y : Type*} (f : X → Y) (ys : List Y)
    (h : ∀ y ∈ ys, ∃ x, f x = y) : ∃ xs : List X, xs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := h y (by simp)
    obtain ⟨xs, hxs⟩ := ih fun z hz => h z (by simp [hz])
    exact ⟨x :: xs, by simp [hx, hxs]⟩

private theorem orderedRows_pairwise {A : Type u} [LinearOrder A]
    {V : Type v} [LinearOrder V] {U : V → Finset A} (T : ExplicitTable (Domains U)) :
    (orderedRows T).Pairwise (· < ·) :=
  (T.rows.image rowKey).sortedLT_sort.pairwise

theorem canonicalRecords : CanonicalRecordsStatement.{u} := by
  classical
  intro A _ _ number
  constructor
  · intro ds
    rw [option_isSome_iff]
    simp only [decodeDomain_iff]
    constructor
    · rintro ⟨U, hU⟩
      have e := (counted_tokens_inj (tail := []) (rest := []) (by simpa [domainWord] using hU)).1
      exact ⟨U.sort (· ≤ ·), U.sortedLT_sort.pairwise, e.symm⟩
    · rintro ⟨xs, hxs, rfl⟩
      refine ⟨xs.toFinset, ?_⟩
      have e : xs.toFinset.sort = xs := by
        apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
          xs.toFinset.sortedLT_sort.pairwise hxs
        simp
      simp [domainWord, domainTokens, e]
  · intro r ds rows
    rw [option_isSome_iff]
    simp only [decodeRaw_iff]
    constructor
    · rintro ⟨T, hT⟩
      rw [rawWord_as_counts] at hT
      obtain ⟨hd, hr⟩ := counted_tokenLists_inj hT
      obtain ⟨rs, hrs⟩ := exists_map_eq rowKey (orderedRows T.table) (by
        intro x hx
        change x ∈ (T.rows.image (rowKey (U := T.domains))).sort at hx
        obtain ⟨row, _, h⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
        exact ⟨row, h⟩)
      refine ⟨T.domains, rs, hd.symm, ?_, ?_⟩
      · rw [hrs]
        exact orderedRows_pairwise T.table
      · rw [hrs]
        exact (counted_tokenLists_inj (tail := []) (rest := []) (by simpa using hr)).1.symm
    · rintro ⟨U, rs, rfl, hs, rfl⟩
      let T : RawTable A r := ⟨U, rs.toFinset⟩
      refine ⟨T, ?_⟩
      have e : orderedRows T.table = rs.map rowKey := by
        apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (orderedRows_pairwise T.table) hs
        intro a
        change a ∈ (rs.toFinset.image rowKey).sort ↔ a ∈ rs.map rowKey
        simp [Finset.mem_image, List.mem_map]
      rw [rawWord_as_counts, e]

private theorem readUnary_rawWord {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) {r : Nat} (T : RawTable A r) :
    readUnary (rawWord number T) =
      some (r, (List.ofFn T.domains).flatMap (domainWord number) ++
        rowsWord number (orderedRows T.table)) := by
  simp [FrameLocalTablesSpec.rawWord, counted, List.append_assoc, readUnary_append]

theorem localReplyCorrect : LocalReplyCorrectStatement.{u} := by
  intro A _ _ number m w k
  have table_encode (r) (T : RawTable A r) (hk : r ≤ k) :
      tableReply number w k (rawWord number T) =
        if ∀ i, Frame.operationClosed (w := w) (T.domains i) then
          true :: (rawSummary k T ++ normalizeReply number k T)
        else [] := by
    have ht := (decodeRaw_iff number r (rawWord number T) T).mpr rfl
    simp [tableReply, FrameLocalTablesSpec.tableReply, readUnary_rawWord, hk, decodeRaw] at ht ⊢
    rw [ht]
  refine ⟨table_encode, ?_, ?_, ?_⟩
  · intro input
    constructor
    · intro h
      unfold FrameLocalTablesSpec.tableReply at h
      cases hr : readUnary input with
      | none => simp [hr] at h
      | some data =>
        obtain ⟨r, tail⟩ := data
        by_cases hk : r ≤ k
        · simp only [hr, hk, ite_true] at h
          cases ht : decodeRaw number r input with
          | none => simp [ht] at h
          | some T =>
            have hclosed : ∀ i, Frame.operationClosed (w := w) (T.domains i) := by
              simpa [decodeRaw, ht] using h
            exact ⟨r, T, hk, (decodeRaw_iff ..).mp ht, hclosed⟩
        · simp [hr, hk] at h
    · rintro ⟨r, T, hk, rfl, hclosed⟩
      simp [table_encode r T hk, hclosed]
  · intro U
    unfold FrameLocalTablesSpec.domainReply
    have h := (decodeDomain_iff number (domainWord number U) U).mpr rfl
    simp only [h]
  · intro input
    unfold FrameLocalTablesSpec.domainReply
    cases h : decodeDomain number input with
    | none =>
      simp only [decodeDomain] at h
      rw [h]
      simp only [List.isEmpty_nil, Bool.true_eq_false, false_iff]
      rintro ⟨U, hu⟩
      have e := (decodeDomain_iff number input U).mpr hu
      rw [decodeDomain, h] at e
      contradiction
    | some U =>
      simp only [decodeDomain] at h
      rw [h]
      exact ⟨fun _ => ⟨U, (decodeDomain_iff ..).mp h⟩, fun _ => rfl⟩

private theorem patternWord_inj {L : Signature.{v}} (symbols : SymbolEnumeration L) (r : Nat) :
    Function.Injective (patternWord symbols (r := r)) := by
  rintro ⟨⟨s, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩ h
  simp only [patternWord, FrameLocalTablesSpec.patternWord, List.append_assoc] at h
  have h' := congrArg readUnary (List.append_cancel_left h :
    unary (symbols s).val ++ counted unary (List.ofFn fun i => (p i).val) =
      unary (symbols t).val ++ counted unary (List.ofFn fun i => (q i).val))
  simp only [readUnary_append, Option.some.injEq, Prod.mk.injEq] at h'
  have hs : s = t := symbols.injective (Fin.ext h'.1)
  subst t
  have hq' := (counted_tokens_inj (tail := []) (rest := []) (by simpa using h'.2)).1
  have e : p = q := funext fun i => Fin.ext (congrFun (List.ofFn_inj.mp hq') i)
  subst q
  rfl

private theorem decodePattern_iff {L : Signature.{v}} (symbols : SymbolEnumeration L)
    (k r : Nat) (input : Word) (p : Pattern L r) :
    decodePattern symbols k r input = some p ↔
      L.arity p.val.1 ≤ k ∧ patternWord symbols p = input := by
  unfold decodePattern
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun e => patternWord_inj symbols r (h.choose_spec.2.trans e.2.symm)
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h ⟨p, e⟩

private theorem readUnary_patternWord {L : Signature.{v}} (symbols : SymbolEnumeration L)
    {r : Nat} (p : Pattern L r) :
    readUnary (patternWord symbols p) =
      some (r, unary (symbols p.val.1).val ++
        counted unary (List.ofFn fun i => (p.val.2 i).val)) := by
  simp [patternWord, FrameLocalTablesSpec.patternWord, List.append_assoc, readUnary_append]

theorem externalCorrect : ExternalCorrect.{u,v} := by
  intro L B _ rel number symbols k
  have on_code (r) (p : Pattern L r) (hr : r ≤ k) (hp : L.arity p.val.1 ≤ k) :
      externalReply B rel number symbols k (patternWord symbols p) =
        true :: rowsWord number (orderedRows (diagonalTable B rel p).table) := by
    have h := (decodePattern_iff symbols k r _ p).mpr ⟨hp, rfl⟩
    simp [externalReply, FrameLocalTablesSpec.externalReply, readUnary_patternWord,
      hr, h, diagonalTable]
  refine ⟨on_code, ?_⟩
  intro input
  constructor
  · intro h
    unfold FrameLocalTablesSpec.externalReply at h
    cases hr : readUnary input with
    | none => simp [hr] at h
    | some data =>
      obtain ⟨r, tail⟩ := data
      by_cases hk : r ≤ k
      · simp only [hr, hk, ite_true] at h
        cases hp : decodePattern symbols k r input with
        | none => simp [hp] at h
        | some p =>
          obtain ⟨ha, he⟩ := (decodePattern_iff ..).mp hp
          exact ⟨r, p, hk, ha, he⟩
      · simp [hr, hk] at h
  · rintro ⟨r, p, hr, hp, rfl⟩
    change (externalReply B rel number symbols k (patternWord symbols p)).isEmpty = false
    rw [on_code r p hr hp]
    rfl

private theorem counted_length_le {X : Type*} (write : X → Word)
    (xs : List X) (n : Nat) (h : ∀ x ∈ xs, (write x).length ≤ n) :
    (counted write xs).length ≤ xs.length + 1 + xs.length * n := by
  have flat (ys : List X) (hy : ∀ x ∈ ys, (write x).length ≤ n) :
      (ys.flatMap write).length ≤ ys.length * n := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have ht := ih (fun x hx => hy x (by simp [hx]))
      have hh := hy y (by simp)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      omega
  simp only [counted, unary, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.zero_add]
  exact Nat.add_le_add_left (flat xs h) (xs.length + 1)

private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem tokens_width {A : Type u} [Fintype A]
    (number : A ≃ Fin (Fintype.card A)) (xs : List A) (x : Nat)
    (hx : x ∈ tokens number xs) : (unary x).length ≤ Fintype.card A := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  rw [unary_length]
  exact (number a).isLt

theorem patternBounds : PatternBounds.{v} := by
  intro L symbols k r p hr hp
  have h := counted_length_le unary (List.ofFn fun i => (p.val.2 i).val) k (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rw [unary_length]
    exact (p.val.2 i).isLt.trans_le hr)
  rw [List.length_ofFn] at h
  have h' := Nat.mul_le_mul_right k hp
  have hs := (symbols p.val.1).isLt
  simp only [FrameLocalTablesSpec.patternWord, List.length_append, unary_length,
    patternBound]
  omega

private theorem rowKey_length {A : Type u} [LinearOrder A] {V : Type v} [LinearOrder V]
    {U : V → Finset A} {s : Finset V} (row : ScopeTuple (Domains U) s) :
    (rowKey row).length = s.card := by
  simp [rowKey]

private theorem local_rows_card_le {A : Type u} [Fintype A] [LinearOrder A]
    {r : Nat} (T : RawTable A r) :
    T.rows.card ≤ Fintype.card A ^ r := by
  classical
  let f (row : ScopeTuple (Domains T.domains) (Finset.univ : Finset (Fin r))) (i : Fin r) : A :=
    (row ⟨i, Finset.mem_univ _⟩).val
  have hf : Function.Injective f := by
    intro a b e
    funext i
    apply Subtype.ext
    exact congrFun e i.val
  have hcard := (Finset.card_le_univ T.rows).trans (Fintype.card_le_of_injective f hf)
  rwa [Fintype.card_fun, Fintype.card_fin] at hcard

theorem localWordBounds : LocalWordBoundsStatement.{u} := by
  intro A _ _ number
  let d := Fintype.card A
  have dom (U : Finset A) : (domainWord number U).length ≤ d + 1 + d * d := by
    have h := counted_length_le unary (domainTokens number U) d (tokens_width number _)
    have hw : (domainTokens number U).length ≤ d := by
      simpa [domainTokens, tokens, d] using Finset.card_le_univ U
    exact h.trans (by gcongr)
  refine ⟨dom, ?_⟩
  intro k r T hr
  have hdom := counted_length_le (domainWord number) (List.ofFn T.domains)
    (d + 1 + d * d) (fun U _ => dom U)
  rw [List.length_ofFn] at hdom
  have hdom' := hdom.trans (show r + 1 + r * (d + 1 + d * d) ≤
      k + 1 + k * (d + 1 + d * d) by gcongr)
  have hrow (row : List A) (hmem : row ∈ orderedRows T.table) :
      (counted unary (tokens number row)).length ≤ k + 1 + k * d := by
    change row ∈ (T.rows.image (rowKey (U := T.domains))).sort at hmem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hmem)
    have hlen : (tokens number (rowKey x)).length = r := by
      rw [tokens, List.length_map, rowKey_length]
      simp
    have h := counted_length_le unary (tokens number (rowKey x)) d (tokens_width number _)
    rw [hlen] at h
    exact h.trans (by gcongr)
  have hrows : (rowsWord number (orderedRows T.table)).length ≤
      (orderedRows T.table).length + 1 + (orderedRows T.table).length * (k + 1 + k * d) := by
    unfold rowsWord
    simpa only [List.length_map] using
      counted_length_le (counted unary) ((orderedRows T.table).map (tokens number))
        (k + 1 + k * d) (by simpa only [List.forall_mem_map] using hrow)
  have hcard : (orderedRows T.table).length ≤ d ^ r := by
    change (T.rows.image (rowKey (U := T.domains))).sort.length ≤ d ^ r
    rw [Finset.length_sort]
    exact Finset.card_image_le.trans (local_rows_card_le T)
  have hcard' : (orderedRows T.table).length ≤ (max 1 d) ^ k :=
    hcard.trans ((Nat.pow_le_pow_left (le_max_right 1 d) _).trans
      (Nat.pow_le_pow_right (by omega) hr))
  have hrows' := hrows.trans (show
      (orderedRows T.table).length + 1 + (orderedRows T.table).length * (k + 1 + k * d) ≤
        (max 1 d) ^ k + 1 + (max 1 d) ^ k * (k + 1 + k * d) by gcongr)
  simpa [FrameLocalTablesSpec.rawWord, rawBound, d, Nat.add_assoc] using
    Nat.add_le_add hdom' hrows'

section Machine

open Turing StateTransition Turing.TM2

private abbrev ShortWord (bound : Nat) := {input : Word // input.length ≤ bound}

private theorem shortWord_finite (bound : Nat) : Finite (ShortWord bound) := by
  let encode (x : ShortWord bound) : Σ n : Fin (bound + 1), Fin n.val → Bool :=
    ⟨⟨x.val.length, Nat.lt_succ_of_le x.property⟩, x.val.get⟩
  refine Finite.of_injective encode ?_
  intro x y h
  apply Subtype.ext
  have e := congrArg (fun t : Σ n : Fin (bound + 1), Fin n.val → Bool =>
    List.ofFn t.2) h
  simpa [encode] using e

private def collect (bound : Nat) (word : Word) : Option (ShortWord bound) :=
  if h : word.length ≤ bound then some ⟨word, h⟩ else none

private def extend {bound : Nat} (seen : Option (ShortWord bound)) (bit : Bool) :
    Option (ShortWord bound) :=
  seen.bind fun acc => collect bound (acc.val ++ [bit])

private theorem extend_collect (bound : Nat) (seen : Word) (bit : Bool) :
    extend (collect bound seen) bit = collect bound (seen ++ [bit]) := by
  by_cases h : seen.length ≤ bound
  · simp [extend, collect, h]
  · have h' : ¬ (seen ++ [bit]).length ≤ bound := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      omega
    simp only [collect, dite_eq_right h, dite_eq_right h', extend, Option.bind_none]

private inductive Port where
  | input | saved | output
  deriving DecidableEq

private instance : Fintype Port where
  elems := {.input, .saved, .output}
  complete := by intro p; cases p <;> simp

private abbrev Control (bound : Nat) := Option (ShortWord bound) ⊕ Unit

private abbrev Statement (bound : Nat) := Stmt (fun _ : Port => Bool) (Control bound) (Option Bool)
private abbrev Configuration (bound : Nat) := Cfg (fun _ : Port => Bool) (Control bound) (Option Bool)

private def stocks (input saved output : Word) : Port → Word
  | .input => input
  | .saved => saved
  | .output => output

private def cfg {bound : Nat} (atLabel : Option (Control bound)) (input saved output : Word) :
    Configuration bound :=
  ⟨atLabel, none, stocks input saved output⟩

@[simp] private theorem stocks_input (i s o : Word) : stocks i s o .input = i := rfl
@[simp] private theorem stocks_saved (i s o : Word) : stocks i s o .saved = s := rfl
@[simp] private theorem stocks_output (i s o : Word) : stocks i s o .output = o := rfl

@[simp] private theorem update_input (i s o w : Word) :
    Function.update (stocks i s o) Port.input w = stocks w s o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_saved (i s o w : Word) :
    Function.update (stocks i s o) Port.saved w = stocks i w o := by
  funext p
  cases p <;> rfl

@[simp] private theorem update_output (i s o w : Word) :
    Function.update (stocks i s o) Port.output w = stocks i s w := by
  funext p
  cases p <;> rfl

/-- Each finite-control entry contains a fixed output word. Its pushes can
be included in the same TM2 statement since the program is fixed. -/
private def pushWord {bound : Nat} (word : Word) (next : Statement bound) : Statement bound :=
  match word with
  | [] => next
  | b :: bs => pushWord bs (.push .output (fun _ => b) next)

private theorem stepAux_pushWord {bound : Nat} (word : Word) (next : Statement bound)
    (state : Option Bool) (input saved output : Word) :
    stepAux (pushWord word next) state (stocks input saved output) =
      stepAux next state (stocks input saved (word ++ output)) := by
  induction word generalizing next with
  | nil => rfl
  | cons b bs ih => simp [pushWord, ih]

private def program {bound : Nat} (f : Word → Word) : Control bound → Statement bound
  | .inl seen =>
    .pop .input (fun _ b => b) <|
      .branch Option.isSome
        (.push .saved (fun b => b.getD false)
          (.goto fun b => .inl (extend seen (b.getD false))))
        (pushWord (false :: (seen.map (fun x => f x.val)).getD [])
          (.load (fun _ => none) (.goto fun _ => .inr ())))
  | .inr () =>
    .pop .saved (fun _ b => b) <|
      .branch Option.isSome
        (.push .output (fun b => b.getD false)
          (.push .output (fun _ => true)
            (.load (fun _ => none) (.goto fun _ => .inr ()))))
        (.load (fun _ => none) .halt)

/-- Read configurations after a nonempty pop carry the last bit in the finite state. -/
private def readCfg {bound : Nat} (seen : Word) (last : Option Bool) (rest : Word) :
    Configuration bound :=
  ⟨some (.inl (collect bound seen)), last, stocks rest seen.reverse []⟩

private def Runs {bound : Nat} (f : Word → Word) (start finish : Configuration bound)
    (steps : Nat) : Prop :=
  Nonempty (EvalsToInTime (TM2.step (program f)) start (some finish) steps)

private theorem runs_next {bound : Nat} {f : Word → Word} {a b c : Configuration bound}
    {n : Nat} (step : TM2.step (program f) a = some b) (run : Runs f b c n) :
    Runs f a c (n + 1) := by
  obtain ⟨h⟩ := run
  exact ⟨EvalsToInTime.trans _ 1 n a b (some c) ⟨⟨1, step⟩, le_rfl⟩ h⟩

private theorem restore_runs {bound : Nat} (f : Word → Word) (saved output : Word) :
    Runs f (cfg (bound := bound) (some (.inr ())) [] saved output)
      (cfg none [] [] (saved.reverse.flatMap (fun b => [true, b]) ++ output))
      (saved.length + 1) := by
  induction saved generalizing output with
  | nil =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change TM2.step (program f) (cfg (some (.inr ())) [] [] output) =
      some (cfg none [] [] output)
    simp [cfg, program]
  | cons bit saved ih =>
    simpa [List.reverse_cons, List.flatMap_append, List.append_assoc, Nat.add_assoc] using
      runs_next (f := f) (a := cfg (some (.inr ())) [] (bit :: saved) output)
        (b := cfg (some (.inr ())) [] saved ([true, bit] ++ output)) (by
          simp [cfg, program]) (ih ([true, bit] ++ output))

private theorem read_runs {bound : Nat} (f : Word → Word)
    (outside : ∀ input, bound < input.length → f input = [])
    (rest seen : Word) (last : Option Bool) :
    Runs f (readCfg (bound := bound) seen last rest)
      (cfg none [] [] (separatePair (seen ++ rest, f (seen ++ rest))))
      (2 * rest.length + seen.length + 2) := by
  induction rest generalizing seen last with
  | nil =>
    have seed : ((collect bound seen).unattach.map f).getD [] = f seen := by
      by_cases h : seen.length ≤ bound
      · simp [collect, h]
      · simp [collect, h, outside _ (by omega : bound < seen.length)]
    simpa [separatePair, Nat.add_assoc] using
      runs_next (f := f) (a := readCfg seen last [])
        (b := cfg (some (.inr ())) [] seen.reverse (false :: f seen))
        (by simp [readCfg, cfg, program, stepAux_pushWord, seed])
        (restore_runs (bound := bound) f seen.reverse (false :: f seen))
  | cons bit rest ih =>
    have step : TM2.step (program f) (readCfg (bound := bound) seen last (bit :: rest)) =
        some (readCfg (seen ++ [bit]) (some bit) rest) := by
      simp [readCfg, program, extend_collect, List.reverse_append]
    have h := runs_next step (ih (seen ++ [bit]) (some bit))
    rw [List.append_assoc] at h
    have steps : 2 * rest.length + (seen ++ [bit]).length + 2 + 1 =
        2 * (bit :: rest).length + seen.length + 2 := by
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      omega
    rw [steps] at h
    exact h

theorem finiteLookupTime : FiniteLookupTime := by
  intro bound f outside
  let : Finite (ShortWord bound) := shortWord_finite bound
  let : Fintype (ShortWord bound) := Fintype.ofFinite _
  let tm : FinTM2 := {
    K := Port
    k₀ := .input
    k₁ := .output
    Γ := fun _ => Bool
    Λ := Control bound
    main := .inl (collect bound [])
    σ := Option Bool
    initialState := none
    m := program f
  }
  let machine : TM2ComputableInPolyTime id separatePair (fun input : Word => (input, f input)) := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 2 * Polynomial.X + 2
    outputsFun := by
      intro input
      have init : initList tm input = readCfg (bound := bound) [] none input := by
        change Cfg.mk _ _ _ = Cfg.mk _ _ _
        congr 1
        funext p
        cases p <;> rfl
      have finish : haltList tm (separatePair (input, f input)) =
          cfg (bound := bound) none [] [] (separatePair (input, f input)) := by
        change Cfg.mk _ _ _ = Cfg.mk _ _ _
        congr 1
        funext p
        cases p <;> rfl
      change EvalsToInTime (TM2.step (program f))
        (initList tm (input.map id))
        (some (haltList tm ((separatePair (input, f input)).map id))) _
      simp only [List.map_id_fun, id, init, finish, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      exact Classical.choice (by
        simpa only [Runs, List.nil_append, List.length_nil, Nat.add_zero] using
          read_runs f outside input [] none)
  }
  exact ⟨machine, ⟨fun _ => inferInstanceAs (Fintype Bool)⟩⟩

end Machine

theorem localTime : LocalTime.{u,v} := by
  constructor
  · intro A _ _ number m w k
    constructor
    · refine finiteLookupTime (rawBound (Fintype.card A) k) _ ?_
      intro input h
      by_contra hn
      have hs : (tableReply number w k input).isEmpty = false := by
        cases ht : tableReply number w k input <;> simp_all
      obtain ⟨r, T, hk, he, _⟩ := (localReplyCorrect number w k).2.1 input |>.mp hs
      exact Nat.not_lt_of_ge ((localWordBounds number).2 k r T hk) (he ▸ h)
    · refine finiteLookupTime (Fintype.card A + 1 + Fintype.card A * Fintype.card A) _ ?_
      intro input h
      by_contra hn
      have hs : (domainReply number w input).isEmpty = false := by
        cases ht : domainReply number w input <;> simp_all
      obtain ⟨U, he⟩ := (localReplyCorrect number w k).2.2.2 input |>.mp hs
      exact Nat.not_lt_of_ge ((localWordBounds number).1 U) (he ▸ h)
  · intro L B _ rel number symbols k
    refine finiteLookupTime (patternBound (Fintype.card L.Symbol) k) _ ?_
    intro input h
    by_contra hn
    have hs : (externalReply B rel number symbols k input).isEmpty = false := by
      change externalReply B rel number symbols k input ≠ [] at hn
      cases ht : externalReply B rel number symbols k input <;> simp_all
    obtain ⟨r, p, hr, hp, he⟩ := (externalCorrect B rel number symbols k).2 input |>.mp hs
    exact Nat.not_lt_of_ge (patternBounds symbols k r p hr hp) (he ▸ h)

section Relabel

set_option backward.isDefEq.respectTransparency false

open ExplicitCSPTablesSpec (project cylinder supportTest essentialScope normalize isFull
  unarySize unarySizeSum rank)

variable {A : Type u} [LinearOrder A] {V : Type v} {W : Type*}
  [LinearOrder V] [LinearOrder W] {U : V → Finset A} {D : W → Finset A}
  {p : Finset V} {q : Finset W}

private def relabelRow (e : p ≃o q) (hd : ∀ i, D (e i).val = U i.val) :
    ScopeTuple (Domains U) p ≃ ScopeTuple (Domains D) q :=
  e.toEquiv.piCongr fun i => Equiv.subtypeEquivRight fun a => by
    change a ∈ U i.val ↔ a ∈ D (e i).val
    rw [hd]

omit [LinearOrder A] in
private theorem relabelRow_val (e : p ≃o q) (hd : ∀ i, D (e i).val = U i.val)
    (row : ScopeTuple (Domains U) p) (i : p) :
    (relabelRow e hd row (e i)).val = (row i).val := by
  unfold relabelRow
  change ((Equiv.piCongr (W := fun j : p => ↥(U j.val))
    (Z := fun j : q => ↥(D j.val)) e.toEquiv _) row (e.toEquiv i)).val = _
  rw [Equiv.piCongr_apply_apply]
  rfl

private theorem sorted_indices (e : p ≃o q) :
    ((Finset.univ : Finset p).sort (· ≤ ·)).map e =
      (Finset.univ : Finset q).sort (· ≤ ·) := by
  change ((Finset.univ : Finset p).sort (· ≤ ·)).map e.toEquiv.toEmbedding = _
  rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm), Finset.map_univ_equiv]

omit [LinearOrder A] in
private theorem relabelRow_key (e : p ≃o q) (hd : ∀ i, D (e i).val = U i.val)
    (row : ScopeTuple (Domains U) p) :
    rowKey (relabelRow e hd row) = rowKey row := by
  unfold rowKey
  rw [← sorted_indices e, List.map_map]
  exact List.map_congr_left (fun i _ => relabelRow_val e hd row i)

private structure TableMatch (P : ExplicitTable (Domains U)) (Q : ExplicitTable (Domains D)) where
  order : P.scope ≃o Q.scope
  domains : ∀ i, D (order i).val = U i.val
  mem_rows : ∀ row, relabelRow order domains row ∈ Q.rows ↔ row ∈ P.rows

variable {P : ExplicitTable (Domains U)} {Q : ExplicitTable (Domains D)}

private theorem mem_orderedRows (P : ExplicitTable (Domains U))
    (row : ScopeTuple (Domains U) P.scope) : rowKey row ∈ orderedRows P ↔ row ∈ P.rows := by
  change rowKey row ∈ (P.rows.image rowKey).sort (· ≤ ·) ↔ row ∈ P.rows
  simp [Finset.mem_image, (rowKey_injective P.scope).eq_iff]

private def matchOfOrderedRows (e : P.scope ≃o Q.scope)
    (hd : ∀ i, D (e i).val = U i.val) (hr : orderedRows P = orderedRows Q) :
    TableMatch P Q :=
  ⟨e, hd, fun row => by
    rw [← mem_orderedRows Q, relabelRow_key, ← hr, mem_orderedRows]⟩

omit [LinearOrder A] in
private theorem TableMatch.map_rows (h : TableMatch P Q) :
    P.rows.map (relabelRow h.order h.domains).toEmbedding = Q.rows := by
  ext row
  obtain ⟨x, rfl⟩ := (relabelRow h.order h.domains).surjective row
  simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply] using (h.mem_rows x).symm

private theorem TableMatch.orderedRows (h : TableMatch P Q) : orderedRows P = orderedRows Q := by
  change (P.rows.image rowKey).sort (· ≤ ·) = (Q.rows.image rowKey).sort (· ≤ ·)
  rw [← h.map_rows, Finset.map_eq_image, Finset.image_image]
  congr 2
  funext x
  exact relabelRow_key h.order h.domains x |>.symm

omit [LinearOrder A] in
private theorem TableMatch.isFull (h : TableMatch P Q) : isFull P ↔ isFull Q := by
  unfold ExplicitCSPTablesSpec.isFull
  rw [← h.map_rows, ← Finset.map_univ_equiv (relabelRow h.order h.domains)]
  exact (Finset.map_injective _).eq_iff.symm

private def subsetOrder (e : P.scope ≃o Q.scope) (hp : p ⊆ P.scope) (hq : q ⊆ Q.scope)
    (h : ∀ i : P.scope, i.val ∈ p ↔ (e i).val ∈ q) : p ≃o q where
  toFun i := ⟨(e ⟨i.val, hp i.property⟩).val, (h _).mp i.property⟩
  invFun j := ⟨(e.symm ⟨j.val, hq j.property⟩).val,
    (h _).mpr (by simp)⟩
  left_inv i := by apply Subtype.ext; simp
  right_inv j := by apply Subtype.ext; simp
  map_rel_iff' {i j} := e.le_iff_le (x := ⟨i.val, hp i.property⟩)
    (y := ⟨j.val, hp j.property⟩)

omit [LinearOrder A] in
private theorem restrict_relabel (h : TableMatch P Q) (hp : p ⊆ P.scope) (hq : q ⊆ Q.scope)
    (hs : ∀ i : P.scope, i.val ∈ p ↔ (h.order i).val ∈ q)
    (row : ScopeTuple (Domains U) P.scope) :
    Table.restrictTupleSpec hq (relabelRow h.order h.domains row) =
      relabelRow (subsetOrder h.order hp hq hs) (fun i => h.domains ⟨i, hp i.property⟩)
        (Table.restrictTupleSpec hp row) := by
  funext j
  obtain ⟨i, rfl⟩ := (subsetOrder h.order hp hq hs).surjective j
  apply Subtype.ext
  change (relabelRow h.order h.domains row (h.order ⟨i.val, hp i.property⟩)).val = _
  rw [relabelRow_val, relabelRow_val]
  rfl

private def TableMatch.project (h : TableMatch P Q) (hp : p ⊆ P.scope) (hq : q ⊆ Q.scope)
    (hs : ∀ i : P.scope, i.val ∈ p ↔ (h.order i).val ∈ q) :
    TableMatch (project P p hp) (project Q q hq) := by
  refine ⟨subsetOrder h.order hp hq hs, fun i => h.domains ⟨i, hp i.property⟩, ?_⟩
  intro row
  change _ ∈ Q.rows.image (Table.restrictTupleSpec hq) ↔
    row ∈ P.rows.image (Table.restrictTupleSpec hp)
  rw [← h.map_rows, Finset.map_eq_image, Finset.image_image]
  simp only [Finset.mem_image, Function.comp_apply, Equiv.toEmbedding_apply, restrict_relabel h hp hq hs]
  exact exists_congr fun a => and_congr_right fun _ => (relabelRow _ _).injective.eq_iff

private theorem TableMatch.support (h : TableMatch P Q) (hp : p ⊆ P.scope)
    (hq : q ⊆ Q.scope) (hs : ∀ i : P.scope, i.val ∈ p ↔ (h.order i).val ∈ q) :
    supportTest P p hp ↔ supportTest Q q hq := by
  let EP := (cylinder (ExplicitCSPTablesSpec.project P p hp) P.scope hp).rows
  let EQ := (cylinder (ExplicitCSPTablesSpec.project Q q hq) Q.scope hq).rows
  have hc : EP.map (relabelRow h.order h.domains).toEmbedding = EQ := by
    ext row
    obtain ⟨a, rfl⟩ := (relabelRow h.order h.domains).surjective row
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    change (_ ∈ Finset.univ.filter _) ↔ (_ ∈ Finset.univ.filter _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrict_relabel h hp hq hs]
    exact ((h.project hp hq hs).mem_rows _).symm
  change EP = P.rows ↔ EQ = Q.rows
  rw [← hc, ← h.map_rows]
  exact (Finset.map_injective _).eq_iff.symm

private theorem TableMatch.essential (h : TableMatch P Q) (i : P.scope) :
    i.val ∈ essentialScope P ↔ (h.order i).val ∈ essentialScope Q := by
  simp only [essentialScope, Finset.mem_filter, i.property, (h.order i).property, true_and]
  apply not_congr
  apply h.support
  intro j
  have he : j.val = i.val ↔ (h.order j).val = (h.order i).val := by
    rw [Subtype.val_injective.eq_iff, Subtype.val_injective.eq_iff, h.order.injective.eq_iff]
  simp only [Finset.mem_erase, j.property, (h.order j).property, and_true]
  exact not_congr he

private def TableMatch.normalize (h : TableMatch P Q) :
    TableMatch (normalize P) (normalize Q) :=
  h.project (Finset.filter_subset _ _) (Finset.filter_subset _ _) h.essential

omit [LinearOrder V] in
private theorem unarySize_asValues (T : ExplicitTable (Domains U)) (j : T.scope) :
    unarySize T j = (T.rows.image (fun row => (row j).val)).card := by
  change (T.rows.image (fun row => row j)).card =
    (T.rows.image (Subtype.val ∘ fun row => row j)).card
  rw [← Finset.image_image, Finset.card_image_of_injective _ Subtype.val_injective]

private theorem TableMatch.unarySize (h : TableMatch P Q) (i : P.scope) :
    unarySize P i = unarySize Q (h.order i) := by
  rw [unarySize_asValues, unarySize_asValues, ← h.map_rows, Finset.map_eq_image, Finset.image_image]
  congr 2
  funext row
  exact (relabelRow_val h.order h.domains row i).symm

private theorem TableMatch.rank (h : TableMatch P Q) (d k : Nat) :
    rank d k P = rank d k Q := by
  have hs := Fintype.card_congr h.order.toEquiv
  simp only [Fintype.card_coe] at hs
  have hr := congrArg Finset.card h.map_rows
  rw [Finset.card_map] at hr
  have hu : unarySizeSum P = unarySizeSum Q :=
    Fintype.sum_equiv h.order.toEquiv _ _ h.unarySize
  simp only [ExplicitCSPTablesSpec.rank, hs, hr, hu]

theorem relabelCorrect : RelabelCorrect.{u,v} := by
  intro A _ _ V _ r U P Q k e hd hr
  let h := matchOfOrderedRows e hd hr
  exact ⟨h.essential, h.normalize.orderedRows, h.normalize.isFull, h.rank _ _, h.normalize.rank _ _⟩

theorem normalizeReplyCorrect : NormalizeReplyCorrect.{u,v} := by
  intro A _ _ V _ number r U P Q k e hd hr
  let h := matchOfOrderedRows e hd hr
  have hdomains : (∀ i : Fin r, (P.domains i).Nonempty) ↔
      ∀ i : Q.scope, (U i.val).Nonempty := by
    constructor
    · intro ha j
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hd]
      exact ha i.val
    · intro ha i
      rw [← hd ⟨i, Finset.mem_univ _⟩]
      exact ha (e ⟨i, Finset.mem_univ _⟩)
  have hnonempty : P.rows.Nonempty ↔ Q.rows.Nonempty := by
    change (P.table.rows).Nonempty ↔ Q.rows.Nonempty
    rw [← h.map_rows, Finset.map_nonempty]
  have hm : mask (normalize P.table).scope = List.ofFn (fun i : Fin r =>
      decide ((e ⟨i, Finset.mem_univ _⟩).val ∈ (normalize Q).scope)) := by
    apply congrArg List.ofFn
    funext i
    exact decide_eq_decide.mpr (h.essential ⟨i, Finset.mem_univ _⟩)
  unfold FrameLocalTablesSpec.normalizeReply
  have guard := and_congr hdomains hnonempty
  simp only [guard, hm, h.normalize.orderedRows, h.normalize.rank,
    decide_eq_decide.mpr h.normalize.isFull]

end Relabel

section External

set_option backward.isDefEq.respectTransparency false

open ExplicitCSPTablesSpec (occurrence cap)

private noncomputable def scopeOrder {r n : Nat} (e : Fin r ↪o Fin n)
    {q : Finset (Fin n)} (hs : Finset.univ.map e.toEmbedding = q) :
    (Finset.univ : Finset (Fin r)) ≃o q where
  toEquiv := Equiv.ofBijective
    (fun i => ⟨e i.val, hs ▸ Finset.mem_map_of_mem e.toEmbedding i.property⟩)
    ⟨by
      intro i j h
      apply Subtype.ext
      exact e.injective (congrArg Subtype.val h),
     by
      intro j
      have hm : j.val ∈ Finset.univ.map e.toEmbedding := hs ▸ j.property
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hm
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩⟩
  map_rel_iff' := e.le_iff_le

private theorem fullCap_rows {A : Type u} [Fintype A] [LinearOrder A] {V : Type v}
    [LinearOrder V] (T : ExplicitTable (fun _ : V => A)) :
    orderedRows (U := fun _ => Finset.univ) (cap T (fun _ => Finset.univ)) =
      (T.rows.image (fun row => ((Finset.univ : Finset T.scope).sort (· ≤ ·)).map row)).sort
        (· ≤ ·) := by
  change ((Finset.univ.filter fun (row : ScopeTuple (Domains fun _ => Finset.univ) T.scope) =>
    (fun i => (row i).val) ∈ T.rows).image (rowKey (U := fun _ => Finset.univ))).sort _ = _
  congr 1
  ext key
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, rowKey]
  constructor
  · rintro ⟨row, hr, rfl⟩
    exact ⟨fun i => (row i).val, hr, rfl⟩
  · rintro ⟨row, hr, rfl⟩
    exact ⟨fun i => ⟨row i, Finset.mem_univ _⟩, hr, rfl⟩

private theorem diagonalOnScope {L : Signature.{v}} (B : Template.{v,u} L)
    [LinearOrder B.Carrier] (rel : RelationData B) {r n : Nat} (s : L.Symbol)
    (p : Fin (L.arity s) → Fin r) (hp : Function.Surjective p)
    (e : Fin r ↪o Fin n) :
    let T := occurrence B rel (⟨s, e ∘ p⟩ : Constraint L n)
    (Finset.univ.map e.toEmbedding = T.scope) ∧
      orderedRows (diagonalTable B rel (⟨⟨s, p⟩, hp⟩ : Pattern L r)).table =
        orderedRows (U := fun _ => Finset.univ) (cap T (fun _ => Finset.univ)) := by
  let T := occurrence B rel (⟨s, e ∘ p⟩ : Constraint L n)
  let P := (diagonalTable B rel (⟨⟨s, p⟩, hp⟩ : Pattern L r)).table
  have hs : Finset.univ.map e.toEmbedding = T.scope := by
    ext x
    change x ∈ Finset.univ.map e.toEmbedding ↔ x ∈ Finset.univ.image (e ∘ p)
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := hp i
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨p j, rfl⟩
  refine ⟨hs, ?_⟩
  let iso := scopeOrder e hs
  have hd (i : (Finset.univ : Finset (Fin r))) :
      (fun _ : Fin n => (Finset.univ : Finset B.Carrier)) (iso i).val =
        (fun _ : Fin r => (Finset.univ : Finset B.Carrier)) i.val := rfl
  have matchTables : TableMatch P (cap T (fun _ => Finset.univ)) := by
    refine ⟨iso, hd, ?_⟩
    intro row
    change (relabelRow iso hd row) ∈
        (Finset.univ.filter (fun a : ScopeTuple (Domains (fun _ => Finset.univ)) T.scope =>
          (fun i => (a i).val) ∈ T.rows)) ↔
      row ∈ (Finset.univ.filter (fun a : ScopeTuple (Domains (fun _ => Finset.univ))
        (Finset.univ : Finset (Fin r)) =>
          (fun j => (a ⟨p j, Finset.mem_univ _⟩).val) ∈ rel s))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (fun i => (relabelRow iso hd row i).val) ∈
        (Finset.univ.filter (fun a : ScopeTuple (fun _ => B.Carrier) T.scope =>
          (fun j => a ⟨e (p j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩) ∈ rel s)) ↔
      (fun j => (row ⟨p j, Finset.mem_univ _⟩).val) ∈ rel s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Iff.of_eq
    congr 1
    funext j
    change (relabelRow iso hd row (iso ⟨p j, Finset.mem_univ _⟩)).val =
      (row ⟨p j, Finset.mem_univ _⟩).val
    exact relabelRow_val iso hd row _
  exact matchTables.orderedRows

theorem diagonalCorrect : DiagonalCorrect.{u,v} := by
  intro L B _ rel n r c p e hs h
  rcases p with ⟨⟨s, p⟩, hp⟩
  rcases c with ⟨t, c⟩
  change s = t at hs
  subst t
  have he : c = e ∘ p := by
    funext j
    exact (h j).symm
  subst c
  have hm := diagonalOnScope B rel s p hp e
  refine ⟨hm.1, hm.2.trans ?_, hm.2⟩
  exact fullCap_rows _

theorem templateFrameRows : TemplateFrameRows.{u,v} := by
  intro L B _ rel number symbols m w I j k
  let c : Constraint L I.numVars := I.constraints[j]
  change L.arity c.1 ≤ k → _
  intro hk
  let scope := Finset.univ.image c.2
  let r := scope.card
  let iso : Fin r ≃o scope := scope.orderIsoOfFin rfl
  let e : Fin r ↪o Fin I.numVars := scope.orderEmbOfFin rfl
  let p (i : Fin (L.arity c.1)) : Fin r :=
    iso.symm ⟨c.2 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have surj : Function.Surjective p := by
    intro i
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (iso i).property
    refine ⟨a, iso.injective ?_⟩
    change iso (iso.symm ⟨c.2 a, _⟩) = iso i
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext ha
  let pat : Pattern L r := ⟨⟨c.1, p⟩, surj⟩
  let T := occurrence B rel c
  let Q := cap T (fun _ => Finset.univ)
  have hpos (i : Fin (L.arity c.1)) : e (p i) = c.2 i := by
    change (iso (iso.symm ⟨c.2 i, _⟩)).val = _
    rw [OrderIso.apply_symm_apply]
  have hscope : r ≤ k := by
    apply le_trans _ hk
    exact (Finset.card_image_le (f := c.2)).trans_eq (by simp)
  have hd := diagonalCorrect B rel c pat e rfl hpos
  refine ⟨r, pat, e, Q, rfl, hpos, hd.1, ?_, ?_⟩
  · simp [templateFrame, Q, T, c]
  · rw [externalCorrect B rel number symbols k |>.1 r pat hscope hk, hd.2.2]

end External

end TopicsUA.CSP.FrameLocalTables
