import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityWordSemantics
import Batteries.Tactic.OpenPrivate

/-!
# Numerical semantics of equality elimination

The first stage reads the ordered equality pairs and the variable count.
The second reads and rewrites the ordinary constraint stream. Every read has
a defined result on arbitrary bit words. Exact parsing and the size bounds
are proved separately.
-/

namespace TopicsUA.CSP.EqualityWordSemantics

open TimeModelSpec (unary readUnary)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel


universe u

open EqualityWordSemanticsSpec

theorem takeNumber_nil : takeNumber [] = (0, []) := rfl

theorem takeNumber_false (w : Word) : takeNumber (false :: w) = (0, w) := rfl

theorem takeNumber_true (w : Word) :
    takeNumber (true :: w) = ((takeNumber w).1 + 1, (takeNumber w).2) := by
  cases h : readUnary w with
  | none => simp [takeNumber, readUnary, h]
  | some field =>
    rcases field with ⟨n, rest⟩
    simp [takeNumber, readUnary, h]

private theorem readUnary_none (w : Word) (h : readUnary w = none) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [readUnary] at h
    · rw [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (ih (by simpa [readUnary] using h))

theorem takeNumber_form : TakeNumberForm := by
  intro w
  cases h : readUnary w with
  | none => exact Or.inr (by simpa [takeNumber, h] using readUnary_none w h)
  | some field =>
    rcases field with ⟨n, rest⟩
    exact Or.inl (by simpa [takeNumber, h] using readUnary_exact.mp h)

theorem takeNumber_length : TakeNumberLength := by
  intro w
  rcases takeNumber_form w with h | ⟨h, tail⟩
  · conv => rhs; rw [h]
    simp [unary]
  · conv => rhs; rw [h]
    simp [tail]

theorem takeNumber_encode (n : Nat) (w : Word) :
    takeNumber (unary n ++ w) = (n, w) := by
  simp [takeNumber, readUnary_encode]

theorem readMany_cons {α : Type*} (read : Word → α × Word) (n : Nat) (w : Word) :
    readMany read (n + 1) w =
      ((read w).1 :: (readMany read n (read w).2).1, (readMany read n (read w).2).2) := by
  simp only [readMany]

theorem readMany_length : ReadManyLength := by
  intro α read n w
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [readMany_cons, List.length_cons, ih]

theorem readMany_encode : ReadManyEncode := by
  intro α read write xs w h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxs (y : α) (hy : y ∈ xs) := h y (List.mem_cons_of_mem _ hy)
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
      readMany_cons, h x List.mem_cons_self, ih hxs]

theorem readEdge_encode : ReadEdgeEncode := by
  rintro ⟨x, y⟩ w
  simp [readEdge, edgeWord, List.append_assoc, takeNumber_encode]

theorem readPrefix_encode (es : List Edge) (n : Nat) (w : Word) :
    readPrefix (unary es.length ++ es.flatMap edgeWord ++ true :: (unary n ++ w)) =
      ⟨es, n, w⟩ := by
  simp only [readPrefix, List.append_assoc, takeNumber_encode,
    readMany_encode readEdge edgeWord es _ (fun e _ rest => readEdge_encode e rest),
    List.tail_cons]

theorem arityTable_length : ArityTableLength.{u} := by
  intro L e
  simp [arityTable]

theorem arityTable_lookup : ArityTableLookup.{u} := by
  intro L e s
  simp [arity, arityTable, (e s).isLt]

theorem arityTable_bound : ArityTableBound.{u} := by
  intro L e s
  simp only [arity, arityTable, List.getElem?_ofFn]
  split
  · exact Finset.le_sup (f := L.arity) (Finset.mem_univ _)
  · exact Nat.zero_le _

theorem scopeWord_numbered {L : Signature.{u}} (e : SymbolEnumeration L) {n : Nat}
    (c : Constraint L n) : scopeWord (numberedScope e c) = TimeModelSpec.encodeConstraint e c := by
  unfold scopeWord numerals numberedScope TimeModelSpec.encodeConstraint
  rw [show (List.ofFn fun j => (c.2 j).val) = (List.ofFn c.2).map Fin.val from
    List.map_ofFn.symm, List.flatMap_map]

theorem readScope_encode : ReadScopeEncode := by
  rintro arities ⟨s, xs⟩ w h
  change arity arities s = xs.length at h
  simp only [readScope, scopeWord, numerals, List.append_assoc, takeNumber_encode, h,
    readMany_encode takeNumber unary xs w (fun x _ rest => takeNumber_encode x rest)]

theorem readScopes_encode : ReadScopesEncode := by
  intro arities cs w h
  simp only [readScopes, scopesWord, List.append_assoc, takeNumber_encode,
    readMany_encode (readScope arities) scopeWord cs w
      (fun c hc rest => readScope_encode arities c rest (h c hc))]

theorem readScopes_length : ReadScopesLength := by
  intro arities w
  change (readMany (readScope arities) (takeNumber w).1 (takeNumber w).2).1.length = _
  exact readMany_length _ _ _

theorem transform_encode : TransformEncode := by
  intro arities es n cs h
  have hc := readScopes_encode arities cs [] h
  rw [List.append_nil] at hc
  simp only [transform, inputWord,
    readPrefix_encode, scopeOutput, hc]

theorem transform_encode_instance : TransformEncodeInstance.{u} := by
  intro L e I es
  have henc : inputWord es I.numVars (I.constraints.map (numberedScope e)) =
      unary es.length ++ es.flatMap edgeWord ++ TimeModelSpec.encodeInstance e I := by
    simp only [inputWord, scopesWord, List.length_map, List.flatMap_map,
      scopeWord_numbered, TimeModelSpec.encodeInstance, List.cons_append,
      List.nil_append, List.append_assoc]
  rw [← henc]
  apply transform_encode
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  change arity (arityTable e) (e d.1).val = (List.ofFn fun j => (d.2 j).val).length
  rw [arityTable_lookup, List.length_ofFn]

private theorem takeNumber_bounds (B : Nat) (w : Word) (hw : w.length ≤ B) :
    (takeNumber w).1 ≤ B ∧ (takeNumber w).2.length ≤ B := by
  have h := takeNumber_length w
  omega

/-- An iteration preserves a common size bound when each read preserves it
for the remainder and establishes the field predicate. -/
theorem readMany_bounds {α : Type*} (read : Word → α × Word) (P : α → Prop) (B : Nat)
    (hread : ∀ w, w.length ≤ B → (read w).2.length ≤ B ∧ P (read w).1)
    (n : Nat) (w : Word) (hw : w.length ≤ B) :
    (readMany read n w).2.length ≤ B ∧ ∀ x ∈ (readMany read n w).1, P x := by
  induction n generalizing w with
  | zero => exact ⟨hw, by simp [readMany]⟩
  | succ n ih =>
    obtain ⟨hr, hx⟩ := hread w hw
    obtain ⟨hrest, hxs⟩ := ih (read w).2 hr
    rw [readMany_cons]
    exact ⟨hrest, List.forall_mem_cons.mpr ⟨hx, hxs⟩⟩

theorem readEdge_bounds (B : Nat) (w : Word) (hw : w.length ≤ B) :
    (readEdge w).2.length ≤ B ∧ (readEdge w).1.1 ≤ B ∧ (readEdge w).1.2 ≤ B := by
  obtain ⟨hx, hr⟩ := takeNumber_bounds B w hw
  obtain ⟨hy, ht⟩ := takeNumber_bounds B (takeNumber w).2 hr
  exact ⟨ht, hx, hy⟩

theorem readPrefix_bounds : ReadPrefixBounds := by
  intro w
  let k := takeNumber w
  let pairs := readMany readEdge k.1 k.2
  have hk := takeNumber_bounds w.length w le_rfl
  have hp := readMany_bounds readEdge (fun e => e.1 ≤ w.length ∧ e.2 ≤ w.length)
    w.length (readEdge_bounds w.length) k.1 k.2 hk.2
  have hd : pairs.2.tail.length ≤ w.length :=
    by rw [List.length_tail]; exact (Nat.sub_le ..).trans hp.1
  have hn := takeNumber_bounds w.length pairs.2.tail hd
  exact ⟨(readMany_length readEdge k.1 k.2).le.trans hk.1, hn.1, hn.2, hp.2⟩

theorem readScope_bounds (arities : List Nat) (B : Nat) (w : Word) (hw : w.length ≤ B) :
    (readScope arities w).2.length ≤ B ∧
      (readScope arities w).1.1 ≤ B ∧
      (readScope arities w).1.2.length = arity arities (readScope arities w).1.1 ∧
      ∀ i ∈ (readScope arities w).1.2, i ≤ B := by
  let s := takeNumber w
  obtain ⟨hs, hr⟩ := takeNumber_bounds B w hw
  have h := readMany_bounds takeNumber (· ≤ B) B
    (fun r hr => (takeNumber_bounds B r hr).symm) (arity arities s.1) s.2 hr
  exact ⟨h.1, hs, readMany_length takeNumber (arity arities s.1) s.2, h.2⟩

theorem readScopes_bounds : ReadScopesBounds := by
  intro arities w
  let m := takeNumber w
  have hm := takeNumber_bounds w.length w le_rfl
  have h := readMany_bounds (readScope arities)
    (fun c => c.1 ≤ w.length ∧ c.2.length = arity arities c.1 ∧ ∀ i ∈ c.2, i ≤ w.length)
    w.length (readScope_bounds arities w.length) m.1 m.2 hm.2
  exact ⟨(readScopes_length arities w).le.trans hm.1, h.1, h.2⟩

theorem relabel_length : RelabelLength := by
  intro table e
  exact List.length_map _

private theorem relabel_preserves (P : Nat → Prop) (hzero : P 0) (table : List Nat) (e : Edge)
    (h : ∀ x ∈ table, P x) : ∀ x ∈ relabel table e, P x := by
  have hlookup : P (table[e.1]?.getD 0) := by
    cases he : table[e.1]? with
    | none => exact hzero
    | some v => exact h v (List.mem_of_getElem? he)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  split
  · exact hlookup
  · exact h x hx

theorem relabel_bound : RelabelBound := by
  intro B table e
  exact relabel_preserves (· ≤ B) (Nat.zero_le B) table e

theorem labels_length : LabelsLength := by
  intro n es
  exact es.foldlRecOn relabel List.length_range (fun table h p _ =>
    (relabel_length table p).trans h)

theorem labels_bound : LabelsBound := by
  intro n es
  cases n with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (labels_length 0 es)
    simp [hnil]
  | succ n =>
    exact es.foldlRecOn (motive := fun table => ∀ x ∈ table, x < n + 1)
      relabel (fun _ h => List.mem_range.mp h)
      (fun table h p _ => relabel_preserves (· < n + 1) (Nat.zero_lt_succ _) table p h)

theorem representatives_bounds : RepresentativesBounds := by
  intro table
  exact ⟨(List.dedup_sublist table).length_le, fun _ => List.mem_dedup.mp⟩

theorem remap_bounds : RemapBounds := by
  intro table repr c
  refine ⟨rfl, List.length_map _, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact List.idxOf_le_length

private theorem length_flatMap_le {α β : Type*} (write : α → List β) (xs : List α) (K : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ K) :
    (xs.flatMap write).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      using Nat.add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

theorem numerals_length : NumeralsLength := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [numerals, List.flatMap_cons, List.length_append, unary_length,
      List.length_cons, List.sum_cons] at ih ⊢
    omega

theorem numerals_length_bound : NumeralsLengthBound := by
  intro B xs h
  exact length_flatMap_le unary xs (B + 1) (fun x hx => by
    rw [unary_length]
    exact Nat.succ_le_succ (h x hx))

theorem edges_length_bound : EdgesLengthBound := by
  intro B es h
  apply length_flatMap_le
  intro e he
  obtain ⟨hx, hy⟩ := h e he
  simp only [edgeWord, List.length_append, unary_length]
  omega

theorem scopeWord_length_bound (B A : Nat) (c : Scope) (hs : c.1 ≤ B)
    (ha : c.2.length ≤ A) (hi : ∀ i ∈ c.2, i ≤ B) :
    (scopeWord c).length ≤ (A + 1) * (B + 1) := by
  simp only [scopeWord, List.length_append, unary_length, Nat.succ_mul]
  rw [Nat.add_comm (A * (B + 1))]
  exact Nat.add_le_add (Nat.succ_le_succ hs)
    ((numerals_length_bound B c.2 hi).trans (Nat.mul_le_mul_right _ ha))

theorem scopes_length_bound : ScopesLengthBound := by
  intro B A cs h
  simp only [scopesWord, List.length_append, unary_length]
  exact Nat.add_le_add_left (length_flatMap_le scopeWord cs _ (fun c hc =>
    scopeWord_length_bound B A c (h c hc).1 (h c hc).2.1 (h c hc).2.2)) _

theorem transform_length_bound : TransformLengthBound := by
  intro arities A w hA
  let B := w.length
  let p := readPrefix w
  let table := labels p.numVars p.edges
  let repr := representatives table
  let cs := (readScopes arities p.rest).1
  obtain ⟨_, hvars, hrest, _⟩ := readPrefix_bounds w
  have hr : repr.length ≤ B :=
    (representatives_bounds table).1.trans ((labels_length p.numVars p.edges).le.trans hvars)
  have hc := readScopes_bounds arities p.rest
  have hcount : cs.length ≤ B := hc.1.trans hrest
  have hblock := scopes_length_bound B A (cs.map (remap table repr)) (by
    intro c h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    obtain ⟨hs, ha, _⟩ := hc.2.2 d hd
    obtain ⟨htag, hlen, hindex⟩ := remap_bounds table repr d
    exact ⟨htag ▸ hs.trans hrest, hlen ▸ ha.le.trans (hA d.1), fun i hi => (hindex i hi).trans hr⟩)
  change (outputWord table repr cs).length ≤
    3 + 2 * B + B * ((A + 1) * (B + 1))
  simp only [outputWord, List.length_cons, List.length_append, unary_length,
    List.length_map] at hblock ⊢
  have hprod := Nat.mul_le_mul_right ((A + 1) * (B + 1)) hcount
  omega

-- The public implementation uses the numerical data model from the Specs.
abbrev Edge := EqualityWordSemanticsSpec.Edge
abbrev Scope := EqualityWordSemanticsSpec.Scope
abbrev Prefix := EqualityWordSemanticsSpec.Prefix

abbrev takeNumber := EqualityWordSemanticsSpec.takeNumber
abbrev readMany := @EqualityWordSemanticsSpec.readMany
abbrev readEdge := EqualityWordSemanticsSpec.readEdge
abbrev readPrefix := EqualityWordSemanticsSpec.readPrefix
abbrev arityTable := @EqualityWordSemanticsSpec.arityTable
abbrev arity := EqualityWordSemanticsSpec.arity
abbrev numberedScope := @EqualityWordSemanticsSpec.numberedScope
abbrev readScope := EqualityWordSemanticsSpec.readScope
abbrev readScopes := EqualityWordSemanticsSpec.readScopes
abbrev relabel := EqualityWordSemanticsSpec.relabel
abbrev labels := EqualityWordSemanticsSpec.labels
abbrev representatives := EqualityWordSemanticsSpec.representatives
abbrev remap := EqualityWordSemanticsSpec.remap
abbrev numerals := EqualityWordSemanticsSpec.numerals
abbrev edgeWord := EqualityWordSemanticsSpec.edgeWord
abbrev scopeWord := EqualityWordSemanticsSpec.scopeWord
abbrev scopesWord := EqualityWordSemanticsSpec.scopesWord
abbrev inputWord := EqualityWordSemanticsSpec.inputWord
abbrev outputWord := EqualityWordSemanticsSpec.outputWord
abbrev scopeOutput := EqualityWordSemanticsSpec.scopeOutput
abbrev transform := EqualityWordSemanticsSpec.transform

end TopicsUA.CSP.EqualityWordSemantics
