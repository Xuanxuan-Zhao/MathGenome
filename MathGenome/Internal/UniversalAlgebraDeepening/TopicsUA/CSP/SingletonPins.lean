import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SingletonPins
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityElimination
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Mathlib.Data.Fintype.Pi

namespace TopicsUA.CSP.SingletonPins

open TimeModelSpec (cspLanguage manyOneReduction polyTime)
open PinStructureSpec (pinSignature pinExpansion)

universe u v

section Instances

variable {L : Signature.{u}} (C : Template.{u, v} L)

private abbrev Anchors := Fintype.card C.Carrier

private def atom (enumerate : C.Carrier ≃ Fin (Anchors C)) {n : Nat}
    (s : L.Symbol) (t : Fin (L.arity s) → C.Carrier) : Constraint L (Anchors C + n) :=
  ⟨s, Fin.castAdd n ∘ enumerate ∘ t⟩

private noncomputable def diagram (enumerate : C.Carrier ≃ Fin (Anchors C)) (n : Nat) :
    List (Constraint L (Anchors C + n)) := by
  classical
  exact (Finset.univ.toList :
      List (Σ s : L.Symbol, Fin (L.arity s) → C.Carrier)).filterMap
    (fun ⟨s, t⟩ => if t ∈ C.Rel s then some (atom C (n := n) enumerate s t) else none)

private def baseConstraint {n : Nat} :
    Constraint (pinSignature C) n → Option (Constraint L (Anchors C + n))
  | ⟨.inl s, t⟩ => some ⟨s, Fin.natAdd (Anchors C) ∘ t⟩
  | ⟨.inr _, _⟩ => none

private def pinEquality (enumerate : C.Carrier ≃ Fin (Anchors C)) {n : Nat} :
    Constraint (pinSignature C) n → Option (Fin (Anchors C + n) × Fin (Anchors C + n))
  | ⟨.inl _, _⟩ => none
  | ⟨.inr c, t⟩ => some (Fin.natAdd (Anchors C) (t (0 : Fin 1)), Fin.castAdd n (enumerate c))

private noncomputable def withAnchors (enumerate : C.Carrier ≃ Fin (Anchors C))
    (I : Instance (pinSignature C)) : InstanceWithEqualities L where
  base := ⟨Anchors C + I.numVars, diagram C enumerate I.numVars ++
    I.constraints.filterMap (baseConstraint C)⟩
  equalities := I.constraints.filterMap (pinEquality C enumerate)

private def includeConstraint {n : Nat} (c : Constraint L n) : Constraint (pinSignature C) n :=
  ⟨.inl c.1, c.2⟩

private def includeInstance (I : Instance L) : Instance (pinSignature C) :=
  ⟨I.numVars, I.constraints.map (includeConstraint C)⟩

private theorem includeInstance_iff (I : Instance L) :
    Specs.satisfiable (includeInstance C I) (pinExpansion C) ↔ Specs.satisfiable I C := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun c hc => ?_⟩
    exact ha (includeConstraint C c) (List.mem_map_of_mem hc)
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro d hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    exact ha c hc

private theorem diagram_mem (enumerate : C.Carrier ≃ Fin (Anchors C))
    {n : Nat} (s : L.Symbol) (t : Fin (L.arity s) → C.Carrier) (ht : t ∈ C.Rel s) :
    atom C (n := n) enumerate s t ∈ diagram C enumerate n := by
  classical
  apply List.mem_filterMap.mpr
  exact ⟨⟨s, t⟩, by simp, by simp [ht]⟩

private theorem diagram_mem_iff (enumerate : C.Carrier ≃ Fin (Anchors C))
    {n : Nat} (c : Constraint L (Anchors C + n)) :
    c ∈ diagram C enumerate n ↔
      ∃ (s : L.Symbol) (t : Fin (L.arity s) → C.Carrier), t ∈ C.Rel s ∧ atom C enumerate s t = c := by
  classical
  constructor
  · intro hc
    obtain ⟨⟨s, t⟩, _, h⟩ := List.mem_filterMap.mp hc
    by_cases ht : t ∈ C.Rel s
    · exact ⟨s, t, ht, by simpa [ht] using h⟩
    · simp [ht] at h
  · rintro ⟨s, t, ht, rfl⟩
    exact diagram_mem C enumerate s t ht

private theorem withAnchors_iff
    (hCore : Specs.isCore C) (enumerate : C.Carrier ≃ Fin (Anchors C))
    (I : Instance (pinSignature C)) :
    Specs.satisfiable (EqualityEliminationSpec.eliminate (withAnchors C enumerate I)) C ↔
      Specs.satisfiable I (pinExpansion C) := by
  rw [EqualityElimination.satisfiable_iff]
  constructor
  · rintro ⟨a, ha, heq⟩
    let f : C.Carrier → C.Carrier := fun c => a (Fin.castAdd I.numVars (enumerate c))
    have hf : Specs.isHom C.toRelStructure C.toRelStructure f := by
      intro s t ht
      exact ha (atom C enumerate s t) (List.mem_append_left _
        (diagram_mem C enumerate s t ht))
    obtain ⟨p, hp, _, hpInv⟩ := hCore ⟨f, hf⟩
    change (p : C.Carrier → C.Carrier) = f at hp
    refine ⟨fun i => p.symm (a (Fin.natAdd (Anchors C) i)), ?_⟩
    rintro ⟨s, t⟩ hc
    cases s with
    | inl r =>
      have hR := ha ⟨r, Fin.natAdd (Anchors C) ∘ t⟩
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨⟨.inl r, t⟩, hc, rfl⟩))
      exact hpInv r (fun j => a (Fin.natAdd (Anchors C) (t j))) hR
    | inr c =>
      change (fun j : Fin 1 => p.symm (a (Fin.natAdd (Anchors C) (t j)))) = fun _ => c
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have h := heq (Fin.natAdd (Anchors C) (t (0 : Fin 1)), Fin.castAdd I.numVars (enumerate c))
        (List.mem_filterMap.mpr ⟨⟨.inr c, t⟩, hc, rfl⟩)
      change a (Fin.natAdd (Anchors C) (t (0 : Fin 1))) = f c at h
      rw [h, ← hp, Equiv.symm_apply_apply]
  · rintro ⟨a, ha⟩
    change Fin I.numVars → C.Carrier at a
    let b : Fin (Anchors C + I.numVars) → C.Carrier := Fin.addCases enumerate.symm a
    have bLeft (c : C.Carrier) : b (Fin.castAdd I.numVars (enumerate c)) = c := by
      exact (Fin.addCases_left (motive := fun _ => C.Carrier) (left := enumerate.symm)
        (right := a) (enumerate c)).trans (enumerate.symm_apply_apply c)
    have bRight (i : Fin I.numVars) : b (Fin.natAdd (Anchors C) i) = a i := by
      exact Fin.addCases_right (motive := fun _ => C.Carrier) (left := enumerate.symm)
        (right := a) i
    refine ⟨b, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hd | hb
      · obtain ⟨s, t, ht, rfl⟩ := (diagram_mem_iff C enumerate c).mp hd
        change (fun j => b (Fin.castAdd I.numVars (enumerate (t j)))) ∈ C.Rel s
        simpa only [bLeft] using ht
      · obtain ⟨⟨s, t⟩, ht, h⟩ := List.mem_filterMap.mp hb
        cases s with
        | inl r =>
          have h' : (⟨r, Fin.natAdd (Anchors C) ∘ t⟩ : Constraint L _) = c :=
            Option.some.inj h
          subst c
          have ht' : (fun j => a (t j)) ∈ C.Rel r := ha ⟨.inl r, t⟩ ht
          change (fun j => b (Fin.natAdd (Anchors C) (t j))) ∈ C.Rel r
          rw [show (fun j => b (Fin.natAdd (Anchors C) (t j))) =
            (fun j => a (t j)) from funext (fun j => bRight (t j))]
          exact ht'
        | inr _ => simp [baseConstraint] at h
    · intro e he
      obtain ⟨⟨s, t⟩, ht, h⟩ := List.mem_filterMap.mp he
      cases s with
      | inl _ => simp [pinEquality] at h
      | inr c =>
        have h' : (Fin.natAdd (Anchors C) (t (0 : Fin 1)), Fin.castAdd I.numVars (enumerate c)) = e :=
          Option.some.inj h
        subst e
        have ht' : (fun j : Fin 1 => a (t j)) = fun _ => c := ha ⟨.inr c, t⟩ ht
        change b (Fin.natAdd (Anchors C) (t (0 : Fin 1))) = b (Fin.castAdd I.numVars (enumerate c))
        rw [bLeft, bRight]
        exact congrFun ht' (0 : Fin 1)

private theorem reductionOfTranslation {L' : Signature}
    {D : Template L'} (e : SymbolEnumeration L') (e' : SymbolEnumeration L)
    (translate : Instance L' → Instance L)
    (hSat : ∀ I, Specs.satisfiable I D ↔ Specs.satisfiable (translate I) C)
    (f : Word → Word) (hf : polyTime id id f)
    (hValid : ∀ I, f (encodeInstance e I) = encodeInstance e' (translate I))
    (hInvalid : ∀ w, decodeInstance e w = none → f w = []) :
    manyOneReduction (cspLanguage e D) (cspLanguage e' C) := by
  refine ⟨f, hf, ?_⟩
  intro w
  cases h : decodeInstance e w with
  | none =>
    rw [hInvalid w h]
    change (∃ I, decodeInstance e w = some I ∧ Specs.satisfiable I D) ↔ _
    rw [h]
    exact iff_of_false (fun ⟨_, hi, _⟩ => by cases hi) (cspLanguage_empty e' C)
  | some I =>
    rw [← (decodeInstance_exact e w I).mp h, hValid I]
    change CspLanguage e D (encodeInstance e I) ↔
      CspLanguage e' C (encodeInstance e' (translate I))
    rw [cspLanguage_encode, cspLanguage_encode]
    exact hSat I

end Instances


section WordMachine

open StackProgram
open scoped StackProgram
open TimeModelSpec (unary readUnary Word)
open private takeNumber_form consumeComparison_exec from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.UnaryStackPrograms
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private abbrev put := @Function.update Register (fun _ => Word) inferInstance
private abbrev ones (n : Nat) : Word := List.replicate n true

private theorem swapUpdates {i j : Register} (h : i ≠ j) (x y : Word) (s : Memory) :
    put (put s i x) j y = put (put s j y) i x :=
  Function.update_comm h x y s

private theorem putTwice (s : Memory) (i : Register) (x y : Word) :
    put (put s i x) i y = put s i y :=
  @Function.update_idem Register _ (fun _ => Word) i x y s

private theorem putOther (s : Memory) {i j : Register} (h : j ≠ i) (x : Word) :
    put s i x j = s j :=
  Function.update_of_ne h _ _

private theorem putEmpty (s : Memory) (i : Register) (h : s i = []) : put s i [] = s :=
  update_empty s i h


/-- Accumulate a flag when a header, field, or index is invalid. -/
private abbrev reject := pushBit mismatch true

private def readHeader : Program :=
  Program.branch (.bit source true) (popBit source) (reject ;;ₛ popBit source)

/-- Read a unary field, recording an absent separator. The default number is the
length of the remaining input, as in the equality-elimination machine. -/
private def checkedField (dst : Register) : Program :=
  transfer (.bit source true) dst ;;ₛ
    Program.branch (.nonempty source) (popBit source) reject

private theorem checkedField_exec {dst : Register} (hd : dst ≠ source)
    (hm : dst ≠ mismatch) (s : Memory) :
    let (n, rest) := StackProgram.takeNumber (s source)
    let t := put (put s source rest) dst (ones n ++ s dst)
    ExecutesWithin (checkedField dst) s
      (if (TimeModelSpec.readUnary (s source)).isSome then t
       else put t mismatch (true :: s mismatch)) (2 * n + 3) := by
  have form := takeNumber_form (s source)
  generalize h : StackProgram.takeNumber (s source) = p at form ⊢
  obtain ⟨n, rest⟩ := p
  change s source = unary n ++ rest ∨ (s source = ones n ∧ rest = []) at form
  rcases form with he | ⟨he, hr⟩
  · have ht : TimeModelSpec.readUnary (s source) = some (n, rest) := by
      rw [he]
      exact readUnary_encode n rest
    simp only [ht, Option.isSome_some, ite_true]
    let t := put (put s source (false :: rest)) dst (ones n ++ s dst)
    have ts : t source = false :: rest := by simp [t, Function.update_of_ne hd.symm]
    have tr : Executes (transfer (.bit source true) dst) s t (2 * n + 1) := by
      simpa only [t, Test.reg, List.reverse_replicate, List.length_replicate] using
        transfer_exec (.bit source true) dst hd.symm s (ones n) (false :: rest)
          (by simpa [Test.reg, TimeModelSpec.unary, List.append_assoc] using he)
          (fun b hb => by rw [(List.mem_replicate.mp hb).2]; rfl) rfl
    have br : Executes (Program.branch (.nonempty source) (popBit source) reject) t
        (put t source rest) (1 + 1) := by
      refine .yes (by simp [Test.run, Test.reg, Test.accept, ts]) ?_
      simpa [Operation.run, ts] using (Executes.operation (.pop source) t)
    have e : put t source rest = put (put s source rest) dst (ones n ++ s dst) := by
      rw [show t = put (put s source (false :: rest)) dst (ones n ++ s dst) from rfl,
        swapUpdates hd, putTwice]
    exact (tr.within.seq br.within).weaken (by omega) |> fun r => e ▸ r
  · subst rest
    have ht : TimeModelSpec.readUnary (s source) = none := by
      rw [he]
      clear h he
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, TimeModelSpec.readUnary, ih]
    simp only [ht, Option.isSome_none]
    let t := put (put s source []) dst (ones n ++ s dst)
    have tr : Executes (transfer (.bit source true) dst) s t (2 * n + 1) := by
      simpa only [t, Test.reg, List.reverse_replicate, List.length_replicate] using
        transfer_exec (.bit source true) dst hd.symm s (ones n) []
          (by simpa [Test.reg] using he)
          (fun b hb => by rw [(List.mem_replicate.mp hb).2]; rfl) rfl
    have ts : t source = [] := by simp [t, Function.update_of_ne hd.symm]
    have tm : t mismatch = s mismatch := by
      simp [t, Function.update_of_ne hm.symm, Function.update_of_ne (by decide : mismatch ≠ source)]
    have br : Executes (Program.branch (.nonempty source) (popBit source) reject) t
        (put t mismatch (true :: s mismatch)) (1 + 1) := by
      refine .no (by simp [Test.run, Test.reg, Test.accept, ts]) ?_
      simpa [Operation.run, tm] using (Executes.operation (.push mismatch true) t)
    exact (tr.within.seq br.within).weaken (by omega)

private theorem readHeader_exec (s : Memory) :
    ExecutesWithin readHeader s
      (put (if (s source).head? == some true then s else put s mismatch (true :: s mismatch))
        source (s source).tail) 3 := by
  cases h : ((s source).head? == some true)
  · let t := put s mismatch (true :: s mismatch)
    have ht : t source = s source := Function.update_of_ne (by decide) _ _
    have r : Executes readHeader s (put t source (s source).tail) (1 + (1 + 1)) := by
      refine .no h (.seq (.operation (.push mismatch true) s) ?_)
      simpa [Operation.run, ht] using (Executes.operation (.pop source) t)
    simpa [h, t] using r.within
  · have r : Executes readHeader s (put s source (s source).tail) (1 + 1) :=
      .yes h (.operation (.pop source) s)
    simpa [h] using r.within.weaken (show 1 + 1 ≤ 3 by decide)

private def checkCoordinate : Program :=
  copy numeral leftLabel ;;ₛ copy varCount rightLabel ;;ₛ
  consumeComparison leftLabel rightLabel ;;ₛ
  Program.branch (.nonempty rightLabel) (clear rightLabel) reject

private theorem checkCoordinate_exec (s : Memory) (i n : Nat)
    (hi : s numeral = ones i) (hn : s varCount = ones n)
    (hc : s copyBuffer = []) (hl : s leftLabel = []) (hr : s rightLabel = []) :
    ExecutesWithin checkCoordinate s
      (put s mismatch
        (if i < n then s mismatch else if i = n then true :: s mismatch else true :: true :: s mismatch))
      (9 * i + 7 * n + 8) := by
  let t := put s leftLabel (ones i)
  let u := put t rightLabel (ones n)
  have r₁ : Executes (copy numeral leftLabel) s t (5 * i + 2) := by
    simpa [copy, t, hi, hl] using (copyOnto_exec (src := numeral) (dst := leftLabel)
      (scratch := copyBuffer) (by decide) (by decide) (by decide) s hc)
  have r₂ : Executes (copy varCount rightLabel) t u (5 * n + 2) := by
    have ht : t copyBuffer = [] := by simpa (disch := decide) [t, Function.update_of_ne] using hc
    simpa (disch := decide) [copy, u, t, hn, hr, Function.update_of_ne] using
      (copyOnto_exec (src := varCount) (dst := rightLabel)
        (scratch := copyBuffer) (by decide) (by decide) (by decide) t ht)
  let v := put (put s rightLabel (ones (n - i))) mismatch
    (if n < i then true :: s mismatch else s mismatch)
  have r₃ : ExecutesWithin (consumeComparison leftLabel rightLabel) u v (4 * i + 2) := by
    have h₁ : u leftLabel = ones i := by simp (disch := decide) [u, t, Function.update_of_ne]
    have h₂ : u rightLabel = ones n := by simp [u]
    have h₃ := consumeComparison_exec (by decide) (by decide) (by decide) u i n h₁ h₂
    have hleft : put u leftLabel [] = put s rightLabel (ones n) := by
      rw [show u = put (put s leftLabel (ones i)) rightLabel (ones n) from rfl,
        swapUpdates (show rightLabel ≠ leftLabel by decide), putTwice,
        putEmpty s leftLabel hl]
    change ExecutesWithin _ u (put (put (put u leftLabel []) rightLabel _) mismatch _) _ at h₃
    rw [hleft, putTwice] at h₃
    simpa (disch := decide) [v, u, t, Function.update_of_ne] using h₃
  have vr : v rightLabel = ones (n - i) := by
    simp (disch := decide) [v, Function.update_of_ne]
  have r₄ : ExecutesWithin
      (Program.branch (.nonempty rightLabel) (clear rightLabel) reject) v
      (put s mismatch
        (if i < n then s mismatch else if i = n then true :: s mismatch else true :: true :: s mismatch))
      (2 * n + 2) := by
    by_cases hij : i < n
    · have ht : (Test.nonempty rightLabel).run v = true := by
        cases hd : n - i with
        | zero => omega
        | succ d => simp [Test.run, Test.reg, Test.accept, vr, hd, List.replicate_succ]
      have hfinal : put v rightLabel [] = put s mismatch (s mismatch) := by
        simp only [v, Nat.not_lt_of_ge hij.le, ite_false]
        rw [swapUpdates (show mismatch ≠ rightLabel by decide), putTwice,
          putEmpty s rightLabel hr]
      rw [ite_eq_left hij, ← hfinal]
      apply (ExecutesWithin.yes ht (clear_exec rightLabel v).within).weaken
      simp [vr]
      omega
    · have hzero : n - i = 0 := Nat.sub_eq_zero_of_le (by omega)
      have ht : (Test.nonempty rightLabel).run v = false := by
        simp [Test.run, Test.reg, Test.accept, vr, hzero]
      have e : put v mismatch (true :: v mismatch) = put s mismatch
          (if i < n then s mismatch else if i = n then true :: s mismatch else true :: true :: s mismatch) := by
        simp only [v, hzero, List.replicate_zero, putEmpty s rightLabel hr, putTwice,
          ite_eq_right hij]
        by_cases he : i = n
        · simp [he]
        · simp [he, show n < i by omega]
      rw [← e]
      exact (ExecutesWithin.no ht (Executes.operation (.push mismatch true) v).within).weaken
        (by omega)
  exact (r₁.within.seq (r₂.within.seq (r₃.seq r₄))).weaken (by omega)

private def writeWord (dst : Register) : Word → Program
  | [] => noAction
  | b :: w => pushBit dst b ;;ₛ writeWord dst w

private theorem writeWord_exec {dst : Register} (hd : dst ≠ skip)
    (w : Word) (s : Memory) (hs : s skip = []) :
    Executes (writeWord dst w) s (put s dst (w.reverse ++ s dst)) (w.length + 1) := by
  induction w generalizing s with
  | nil =>
    have hp : put s skip (s skip).tail = s := by
      rw [hs, List.tail_nil]
      exact update_empty s skip hs
    simpa [writeWord, Operation.run, hp] using (Executes.operation (.pop skip) s)
  | cons b w ih =>
    let t := put s dst (b :: s dst)
    have ht : t skip = [] := by simpa [t, Function.update_of_ne hd.symm] using hs
    have run := (Executes.operation (.push dst b) s).seq (ih t ht)
    simpa [t, writeWord, Operation.run, List.reverse_cons, List.append_assoc,
      Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using run

private def writeCoordinate (offset : Nat) (dst : Register) : Program :=
  checkedField numeral ;;ₛ checkCoordinate ;;ₛ
    loadNat numeral offset ;;ₛ emitUnary numeral dst

private def fieldErrors (w mistakes : Word) : Word :=
  if (TimeModelSpec.readUnary w).isSome then mistakes else true :: mistakes

private def indexErrors (i n : Nat) (mistakes : Word) : Word :=
  if i < n then mistakes else if i = n then true :: mistakes else true :: true :: mistakes

private theorem writeCoordinate_exec (offset : Nat) {dst : Register}
    (hd : dst = reverseEdges ∨ dst = reverseResult) (s : Memory) (n : Nat)
    (hn : s varCount = ones n) (hz : s numeral = []) (hl : s leftLabel = [])
    (hr : s rightLabel = []) (hc : s copyBuffer = []) (hs : s skip = []) :
    let w := s source
    let (i, rest) := StackProgram.takeNumber w
    let t := put (put s source rest) mismatch (indexErrors i n (fieldErrors w (s mismatch)))
    ExecutesWithin (writeCoordinate offset dst) s
      (put t dst ((unary (offset + i)).reverse ++ s dst))
      (13 * i + 7 * n + 3 * offset + 14) := by
  have ds : dst ≠ source := by rcases hd with rfl | rfl <;> decide
  have dm : dst ≠ mismatch := by rcases hd with rfl | rfl <;> decide
  have dn : dst ≠ numeral := by rcases hd with rfl | rfl <;> decide
  let w := s source
  change let (i, rest) := StackProgram.takeNumber w; _
  generalize he : StackProgram.takeNumber w = q
  obtain ⟨i, rest⟩ := q
  dsimp only
  have read := checkedField_exec (dst := numeral) (by decide) (by decide) s
  rw [show StackProgram.takeNumber (s source) = (i, rest) from he] at read
  let a := put (put (put s source rest) numeral (ones i)) mismatch
    (fieldErrors w (s mismatch))
  have read' : ExecutesWithin (checkedField numeral) s a (2 * i + 3) := by
    dsimp only at read
    by_cases h : (TimeModelSpec.readUnary w).isSome
    · let m := put (put s source rest) numeral (ones i)
      have hm : m mismatch = s mismatch := by
        simp (disch := decide) [m, Function.update_of_ne]
      have eq : a = m := by
        simp only [a, fieldErrors, h, ite_true, ← hm]
        exact Function.update_eq_self _ _
      simpa only [eq, w, h, ite_true, hz, List.append_nil] using read
    · simpa [a, fieldErrors, w, h, hz] using read
  let b := put a mismatch (indexErrors i n (fieldErrors w (s mismatch)))
  have aget : a mismatch = fieldErrors w (s mismatch) := by simp [a]
  have check : ExecutesWithin checkCoordinate a b (9 * i + 7 * n + 8) := by
    unfold b indexErrors
    rw [← aget]
    apply checkCoordinate_exec
    all_goals simp (disch := decide) [a, Function.update_of_ne, hn, hl, hr, hc]
  have bi : b numeral = ones i := by
    simp (disch := decide) [a, b, Function.update_of_ne]
  have bs : b skip = [] := by
    simpa (disch := decide) [a, b, Function.update_of_ne] using hs
  let c := put b numeral (ones (offset + i))
  have shift : Executes (loadNat numeral offset) b c (offset + 1) := by
    have sh := loadNat_exec numeral (by decide) offset b bs
    rw [bi, ← List.replicate_add] at sh
    exact sh
  have emit := emitUnary_exec (src := numeral) (dst := dst) dn.symm c (offset + i)
    (show c numeral = ones (offset + i) by simp [c])
  have e : put c numeral [] =
      put (put s source rest) mismatch (indexErrors i n (fieldErrors w (s mismatch))) := by
    simp only [c, b, a, putTwice]
    rw [swapUpdates (show mismatch ≠ numeral by decide) (indexErrors i n (fieldErrors w (s mismatch))) [],
      putTwice]
    have h : (put s source rest) numeral = [] := by
      simpa (disch := decide) [Function.update_of_ne] using hz
    rw [putEmpty _ _ h]
  have ed : c dst = s dst := by simp [c, b, a, Function.update_of_ne, ds, dm, dn]
  change Executes (emitUnary numeral dst) c
    (put (put c numeral []) dst ((unary (offset + i)).reverse ++ c dst)) _ at emit
  rw [e, ed] at emit
  have run := read'.seq (check.seq (shift.within.seq emit.within))
  exact run.weaken (by omega)


private structure CoordinateScan where
  rest : Word
  mistakes : Word
  reversed : Word

private def scanCoordinates (n offset : Nat) : Nat → CoordinateScan → CoordinateScan
  | 0, s => s
  | k + 1, s =>
    let (i, rest) := StackProgram.takeNumber s.rest
    scanCoordinates n offset k
      ⟨rest, indexErrors i n (fieldErrors s.rest s.mistakes),
        (unary (offset + i)).reverse ++ s.reversed⟩

private def writeCoordinates (offset : Nat) (dst : Register) : Program :=
  .loop (.nonempty coordinateCount) (popBit coordinateCount ;;ₛ writeCoordinate offset dst)

private def coordinateMemory (s : Memory) (dst : Register) (a : CoordinateScan) : Memory :=
  put (put (put s source a.rest) mismatch a.mistakes) dst a.reversed

private theorem coordinateMemory_update (s : Memory) {dst : Register}
    (hd : dst = reverseEdges ∨ dst = reverseResult) (a b : CoordinateScan) :
    coordinateMemory (coordinateMemory s dst a) dst b = coordinateMemory s dst b := by
  have hs : dst ≠ source := by rcases hd with rfl | rfl <;> decide
  have hm : dst ≠ mismatch := by rcases hd with rfl | rfl <;> decide
  unfold coordinateMemory
  rw [swapUpdates hs a.reversed b.rest, swapUpdates (show mismatch ≠ source by decide) a.mistakes b.rest,
    putTwice, swapUpdates hm a.reversed b.mistakes, putTwice, putTwice]

private theorem coordinateMemory_eq_self (s : Memory) {dst : Register} :
    coordinateMemory s dst ⟨s source, s mismatch, s dst⟩ = s := by
  unfold coordinateMemory
  rw [show put s source (s source) = s from Function.update_eq_self _ _,
    show put s mismatch (s mismatch) = s from Function.update_eq_self _ _,
    show put s dst (s dst) = s from Function.update_eq_self _ _]

private theorem writeCoordinates_exec (offset : Nat) {dst : Register}
    (hd : dst = reverseEdges ∨ dst = reverseResult) (s : Memory) (n k B : Nat)
    (hn : s varCount = ones n) (hz : s numeral = []) (hl : s leftLabel = [])
    (hr : s rightLabel = []) (hc : s copyBuffer = []) (hs : s skip = [])
    (hk : s coordinateCount = ones k) (hnB : n ≤ B) (hw : (s source).length ≤ B) :
    ExecutesWithin (writeCoordinates offset dst) s
      (coordinateMemory (put s coordinateCount []) dst
        (scanCoordinates n offset k ⟨s source, s mismatch, s dst⟩))
      ((20 * B + 3 * offset + 16) * k + 1) := by
  have hs' : dst ≠ source := by rcases hd with rfl | rfl <;> decide
  have hm : dst ≠ mismatch := by rcases hd with rfl | rfl <;> decide
  have hk' : dst ≠ coordinateCount := by rcases hd with rfl | rfl <;> decide
  have hd' (r : Register) (he : r ∉ [reverseEdges, reverseResult]) : r ≠ dst := by
    rintro rfl
    rcases hd with rfl | rfl <;> simp at he
  induction k generalizing s with
  | zero =>
    have hnil : s coordinateCount = [] := hk
    have stop : (Test.nonempty coordinateCount).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hnil]
    simpa only [writeCoordinates, scanCoordinates, putEmpty _ _ hnil, coordinateMemory_eq_self, Nat.mul_zero,
      Nat.zero_add] using (Executes.done (p := popBit coordinateCount ;;ₛ
        writeCoordinate offset dst) stop).within
  | succ k ih =>
    have yes : (Test.nonempty coordinateCount).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hk, List.replicate_succ]
    let t := put s coordinateCount (ones k)
    have pop : Executes (popBit coordinateCount) s t 1 := by
      simpa [Operation.run, hk, List.replicate_succ, t] using
        (Executes.operation (.pop coordinateCount) s)
    have get (r : Register) (h : r ≠ coordinateCount) : t r = s r :=
      Function.update_of_ne h _ _
    let q := StackProgram.takeNumber (s source)
    let z : CoordinateScan :=
      ⟨q.2, indexErrors q.1 n (fieldErrors (s source) (s mismatch)),
        (unary (offset + q.1)).reverse ++ s dst⟩
    let u := coordinateMemory t dst z
    have r₁ := writeCoordinate_exec offset hd t n
      ((get _ (by decide)).trans hn) ((get _ (by decide)).trans hz)
      ((get _ (by decide)).trans hl) ((get _ (by decide)).trans hr)
      ((get _ (by decide)).trans hc) ((get _ (by decide)).trans hs)
    have r₂ : ExecutesWithin (writeCoordinate offset dst) t u
        (13 * q.1 + 7 * n + 3 * offset + 14) := by
      simp only [get source (by decide), get mismatch (by decide), get dst hk'] at r₁
      rcases he : q with ⟨i, rest⟩
      have eq : StackProgram.takeNumber (s source) = (i, rest) := he
      rw [eq] at r₁
      simpa only [u, coordinateMemory, z, he] using r₁
    have getU (r : Register) (h₁ : r ≠ source) (h₂ : r ≠ mismatch) (h₃ : r ≠ dst)
        (h₄ : r ≠ coordinateCount) : u r = s r := by
      simp [u, coordinateMemory, Function.update_of_ne, h₁, h₂, h₃, get _ h₄]
    have getK : u coordinateCount = ones k := by
      unfold u coordinateMemory
      rw [putOther _ hk'.symm, putOther _ (show coordinateCount ≠ mismatch by decide),
        putOther _ (show coordinateCount ≠ source by decide)]
      simp [t]
    have len := StackProgram.takeNumber_length (s source)
    have len₁ : q.1 ≤ B := by
      change q.1 + q.2.length ≤ (s source).length at len
      omega
    have len₂ : q.2.length ≤ B := by
      change q.1 + q.2.length ≤ (s source).length at len
      omega
    have us : u source = z.rest := by
      unfold u coordinateMemory
      rw [putOther _ hs'.symm, putOther _ (show source ≠ mismatch by decide)]
      simp
    have um : u mismatch = z.mistakes := by
      simp [u, coordinateMemory, Function.update_of_ne, hm.symm]
    have ud : u dst = z.reversed := by simp [u, coordinateMemory]
    have r₃ := ih u
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hn)
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hz)
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hl)
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hr)
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hc)
      ((getU _ (by decide) (by decide) (hd' _ (by decide)) (by decide)).trans hs)
      getK (by simpa only [us, z] using len₂)
    rw [us, um, ud] at r₃
    have e : put u coordinateCount [] = coordinateMemory (put s coordinateCount []) dst z := by
      unfold u coordinateMemory t
      rw [swapUpdates hk', swapUpdates (show mismatch ≠ coordinateCount by decide),
        swapUpdates (show source ≠ coordinateCount by decide), putTwice]
    rw [e, coordinateMemory_update _ hd] at r₃
    have r := ExecutesWithin.next yes (pop.within.seq r₂) r₃
    have scan : scanCoordinates n offset (k + 1) ⟨s source, s mismatch, s dst⟩ =
        scanCoordinates n offset k z := by
      cases hq : q
      have h : StackProgram.takeNumber (s source) = q := rfl
      simp only [scanCoordinates, h, hq, z]
    rw [scan, Nat.mul_succ]
    exact r.weaken (by omega)


private inductive RelationRoute
  | ordinary (targetCode arity : Nat)
  | pinned (anchor : Nat)

private def writeRelation (offset : Nat) : RelationRoute → Program
  | .ordinary targetCode arity =>
    pushBit repCount true ;;ₛ writeWord reverseResult (unary targetCode) ;;ₛ
      loadNat coordinateCount arity ;;ₛ writeCoordinates offset reverseResult
  | .pinned anchor =>
    pushBit edgeCount true ;;ₛ writeCoordinate offset reverseEdges ;;ₛ
      writeWord reverseEdges (unary anchor)

/-- A fixed finite branch tree consumes a unary source symbol code. -/
private def dispatchRelation (offset : Nat) : List RelationRoute → Program
  | [] => clear numeral ;;ₛ reject
  | route :: routes =>
    .branch (.empty numeral) (writeRelation offset route)
      (popBit numeral ;;ₛ dispatchRelation offset routes)

private def translateRelations (offset : Nat) (routes : List RelationRoute) : Program :=
  .loop (.nonempty relationCount)
    (popBit relationCount ;;ₛ checkedField numeral ;;ₛ dispatchRelation offset routes)

private def assembleTranslation (offset : Nat) (includeEqualities : Bool) : Program :=
  reverseOnto reverseResult destination ;;ₛ
    pushUnary repCount destination ;;ₛ
    loadNat varCount offset ;;ₛ pushUnary varCount destination ;;ₛ
    pushBit destination true ;;ₛ
    (if includeEqualities then
      reverseOnto reverseEdges destination ;;ₛ pushUnary edgeCount destination
     else noAction)

private def clearRegisters : List Register → Program
  | [] => noAction
  | k :: ks => clear k ;;ₛ clearRegisters ks

private def workRegisters : List Register :=
  (List.finRange 32).filter (· != destination)

private def discardTranslation : Program := clearRegisters workRegisters

private def readCounts (diagramCount : Nat) (diagramCode : Word) : Program :=
  readHeader ;;ₛ checkedField varCount ;;ₛ checkedField relationCount ;;ₛ
    writeWord reverseResult diagramCode ;;ₛ loadNat repCount diagramCount

private def finishTranslation (offset : Nat) (includeEqualities : Bool) : Program :=
  .branch (.empty source)
    (.branch (.empty mismatch)
      (assembleTranslation offset includeEqualities ;;ₛ clearRegisters workRegisters)
      discardTranslation)
    discardTranslation

private def translateWord (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) : Program :=
  readCounts diagramCount diagramCode ;;ₛ translateRelations offset routes ;;ₛ
    finishTranslation offset includeEqualities

private structure TranslationScan where
  rest : Word
  mistakes : Word
  ordinaryCount : Nat
  equalityCount : Nat
  reversedOrdinary : Word
  reversedEqualities : Word

private def scanRelation (offset n : Nat) (routes : List RelationRoute)
    (s : TranslationScan) : TranslationScan :=
  let (symbol, rest) := StackProgram.takeNumber s.rest
  let mistakes := fieldErrors s.rest s.mistakes
  match routes[symbol]? with
  | none => { s with rest := rest, mistakes := true :: mistakes }
  | some (.ordinary targetCode arity) =>
    let c := scanCoordinates n offset arity
      ⟨rest, mistakes, (unary targetCode).reverse ++ s.reversedOrdinary⟩
    { s with
      rest := c.rest
      mistakes := c.mistakes
      ordinaryCount := s.ordinaryCount + 1
      reversedOrdinary := c.reversed }
  | some (.pinned anchor) =>
    let c := scanCoordinates n offset 1 ⟨rest, mistakes, s.reversedEqualities⟩
    { s with
      rest := c.rest
      mistakes := c.mistakes
      equalityCount := s.equalityCount + 1
      reversedEqualities := (unary anchor).reverse ++ c.reversed }

private def scanRelations (offset n : Nat) (routes : List RelationRoute) :
    Nat → TranslationScan → TranslationScan
  | 0, s => s
  | m + 1, s => scanRelations offset n routes m (scanRelation offset n routes s)

private def translation (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) (w : Word) : Word :=
  let headerErrors := if w.head? == some true then [] else [true]
  let (n, afterVars) := StackProgram.takeNumber w.tail
  let (m, afterCount) := StackProgram.takeNumber afterVars
  let result := scanRelations offset n routes m
    ⟨afterCount, fieldErrors afterVars (fieldErrors w.tail headerErrors),
      diagramCount, 0, diagramCode.reverse, []⟩
  if result.rest.isEmpty && result.mistakes.isEmpty then
    let ordinary := [true] ++ unary (offset + n) ++ unary result.ordinaryCount ++
      result.reversedOrdinary.reverse
    if includeEqualities then
      unary result.equalityCount ++ result.reversedEqualities.reverse ++ ordinary
    else ordinary
  else []


private def RelationRoute.cost (offset B : Nat) : RelationRoute → Nat
  | .ordinary code arity => code + arity + 5 + (20 * B + 3 * offset + 16) * arity
  | .pinned anchor => 20 * B + 3 * offset + anchor + 17

private def translatedRelation (offset n : Nat) (route : RelationRoute) (s : Memory) : Memory :=
  match route with
  | .ordinary code arity =>
    let a := scanCoordinates n offset arity
      ⟨s source, s mismatch, (unary code).reverse ++ s reverseResult⟩
    coordinateMemory (put s repCount (true :: s repCount)) reverseResult a
  | .pinned anchor =>
    let a := scanCoordinates n offset 1 ⟨s source, s mismatch, s reverseEdges⟩
    coordinateMemory (put s edgeCount (true :: s edgeCount)) reverseEdges
      { a with reversed := (unary anchor).reverse ++ a.reversed }

private def ScratchEmpty (s : Memory) : Prop :=
  s numeral = [] ∧ s leftLabel = [] ∧ s rightLabel = [] ∧
    s copyBuffer = [] ∧ s skip = [] ∧ s coordinateCount = []

private theorem writeRelation_exec (offset n B : Nat) (route : RelationRoute) (s : Memory)
    (he : ScratchEmpty s) (hn : s varCount = ones n) (hnB : n ≤ B) (hw : (s source).length ≤ B) :
    ExecutesWithin (writeRelation offset route) s (translatedRelation offset n route s)
      (route.cost offset B) := by
  rcases he with ⟨hz, hl, hr, hc, hs, hk⟩
  cases route with
  | ordinary code arity =>
    let a := put s repCount (true :: s repCount)
    let b := put a reverseResult ((unary code).reverse ++ s reverseResult)
    let c := put b coordinateCount (ones arity)
    have r₁ : Executes (pushBit repCount true) s a 1 := .operation _ _
    have r₂ : Executes (writeWord reverseResult (unary code)) a b (code + 2) := by
      simpa (disch := decide) [a, b, Function.update_of_ne, TimeModelSpec.unary, Nat.add_assoc]
        using writeWord_exec (dst := reverseResult) (by decide) (unary code) a
          ((putOther _ (by decide) _).trans hs)
    have r₃ : Executes (loadNat coordinateCount arity) b c (arity + 1) := by
      have bs : b skip = [] := by
        simpa (disch := decide) [a, b, Function.update_of_ne] using hs
      have bk : b coordinateCount = [] := by
        simpa (disch := decide) [a, b, Function.update_of_ne] using hk
      simpa only [c, bk, List.append_nil] using loadNat_exec coordinateCount (by decide) arity b bs
    have preserves (k : Register) (h₁ : k ≠ coordinateCount) (h₂ : k ≠ reverseResult)
        (h₃ : k ≠ repCount) : c k = s k := by
      unfold c b a
      rw [putOther _ h₁, putOther _ h₂, putOther _ h₃]
    have cs : c coordinateCount = ones arity := by simp [c]
    have cr : c reverseResult = (unary code).reverse ++ s reverseResult := by
      unfold c
      rw [putOther _ (show reverseResult ≠ coordinateCount by decide)]
      simp [b]
    have r₄ := writeCoordinates_exec offset (dst := reverseResult) (Or.inr rfl) c n arity B
      ((preserves _ (by decide) (by decide) (by decide)).trans hn)
      ((preserves _ (by decide) (by decide) (by decide)).trans hz)
      ((preserves _ (by decide) (by decide) (by decide)).trans hl)
      ((preserves _ (by decide) (by decide) (by decide)).trans hr)
      ((preserves _ (by decide) (by decide) (by decide)).trans hc)
      ((preserves _ (by decide) (by decide) (by decide)).trans hs)
      cs hnB (by rw [preserves _ (by decide) (by decide) (by decide)]; exact hw)
    have cDone : put c coordinateCount [] = b := by
      unfold c
      rw [putTwice, putEmpty]
      simpa (disch := decide) [a, b, Function.update_of_ne] using hk
    rw [cDone, preserves source (by decide) (by decide) (by decide),
      preserves mismatch (by decide) (by decide) (by decide), cr] at r₄
    have e (x : CoordinateScan) : coordinateMemory b reverseResult x =
        coordinateMemory a reverseResult x := by
      unfold coordinateMemory b
      rw [swapUpdates (show reverseResult ≠ source by decide),
        swapUpdates (show reverseResult ≠ mismatch by decide), putTwice]
    rw [e] at r₄
    apply (r₁.within.seq (r₂.within.seq (r₃.within.seq r₄))).weaken
    simp only [RelationRoute.cost]
    omega
  | pinned anchor =>
    let a := put s edgeCount (true :: s edgeCount)
    have r₁ : Executes (pushBit edgeCount true) s a 1 := .operation _ _
    have keep (r : Register) (hr : r ≠ edgeCount) : a r = s r := putOther _ hr _
    let x := StackProgram.takeNumber (s source)
    let y : CoordinateScan :=
      ⟨x.2, indexErrors x.1 n (fieldErrors (s source) (s mismatch)),
        (unary (offset + x.1)).reverse ++ s reverseEdges⟩
    let b := coordinateMemory a reverseEdges y
    have r₂ : ExecutesWithin (writeCoordinate offset reverseEdges) a b
        (13 * x.1 + 7 * n + 3 * offset + 14) := by
      have r := writeCoordinate_exec offset (dst := reverseEdges) (Or.inl rfl) a n
        ((keep _ (by decide)).trans hn) ((keep _ (by decide)).trans hz)
        ((keep _ (by decide)).trans hl) ((keep _ (by decide)).trans hr)
        ((keep _ (by decide)).trans hc) ((keep _ (by decide)).trans hs)
      simp only [keep source (by decide), keep mismatch (by decide), keep reverseEdges (by decide)] at r
      rcases hx : x with ⟨i, rest⟩
      have hx' : StackProgram.takeNumber (s source) = (i, rest) := hx
      rw [hx'] at r
      simpa only [b, y, hx, coordinateMemory] using r
    have bs : b skip = [] := by
      simpa (disch := decide) [a, b, coordinateMemory, Function.update_of_ne] using hs
    have r₃ := writeWord_exec (dst := reverseEdges) (by decide) (unary anchor) b bs
    have br : b reverseEdges = y.reversed := by simp [b, coordinateMemory]
    have doneMem : put b reverseEdges ((unary anchor).reverse ++ b reverseEdges) =
        translatedRelation offset n (.pinned anchor) s := by
      rw [br]
      unfold b coordinateMemory translatedRelation
      rw [putTwice]
      have q : scanCoordinates n offset 1 ⟨s source, s mismatch, s reverseEdges⟩ = y := by
        rcases hx : x with ⟨i, rest⟩
        have hx' : StackProgram.takeNumber (s source) = (i, rest) := hx
        simp only [scanCoordinates, y, hx', hx]
      rw [q]
      rfl
    rw [doneMem] at r₃
    have xle : x.1 ≤ B := by
      have h := StackProgram.takeNumber_length (s source)
      change x.1 + x.2.length ≤ (s source).length at h
      omega
    have len : (unary anchor).length = anchor + 1 := by simp [TimeModelSpec.unary]
    rw [len] at r₃
    apply (r₁.within.seq (r₂.seq r₃.within)).weaken
    simp only [RelationRoute.cost]
    omega

private theorem dispatchRelation_exec (offset n B K : Nat) (routes : List RelationRoute)
    (hcost : ∀ r ∈ routes, r.cost offset B ≤ K) (s : Memory) (j : Nat)
    (hj : s numeral = ones j) (he : ScratchEmpty (put s numeral []))
    (hn : s varCount = ones n) (hnB : n ≤ B) (hw : (s source).length ≤ B) :
    ExecutesWithin (dispatchRelation offset routes) s
      (match routes[j]? with
       | none => put (put s numeral []) mismatch (true :: s mismatch)
       | some r => translatedRelation offset n r (put s numeral []))
      (2 * j + K + 2) := by
  induction routes generalizing s j with
  | nil =>
    have r₁ := clear_exec numeral s
    have hm : put s numeral [] mismatch = s mismatch := putOther _ (by decide) _
    have r₂ : Executes reject (put s numeral [])
        (put (put s numeral []) mismatch (true :: s mismatch)) 1 := by
      rw [← hm]
      exact .operation _ _
    rw [hj, List.length_replicate] at r₁
    exact (r₁.within.seq r₂.within).weaken (by omega)
  | cons r routes ih =>
    cases j with
    | zero =>
      have hz : s numeral = [] := hj
      have yes : (Test.empty numeral).run s = true := by
        simp [Test.run, Test.reg, Test.accept, hz]
      rw [putEmpty _ _ hz] at he ⊢
      simp only [List.getElem?_cons_zero]
      exact (ExecutesWithin.yes (q := popBit numeral ;;ₛ dispatchRelation offset routes) yes
        ((writeRelation_exec offset n B r s he hn hnB hw).weaken
          (hcost r (by simp)))).weaken (by omega)
    | succ j =>
      let t := put s numeral (ones j)
      have no : (Test.empty numeral).run s = false := by
        simp [Test.run, Test.reg, Test.accept, hj, List.replicate_succ]
      have r₁ : Executes (popBit numeral) s t 1 := by
        simpa only [Operation.run, t, hj, List.replicate_succ, List.tail_cons] using
          Executes.operation (.pop numeral) s
      have hclear : put t numeral [] = put s numeral [] := putTwice .. 
      have r₂ := ih (fun r hr => hcost r (by simp [hr])) t j (by simp [t])
        (hclear.symm ▸ he) ((putOther _ (by decide) _).trans hn)
        (by change (put s numeral (ones j) source).length ≤ B
            rw [putOther _ (show source ≠ numeral by decide)]
            exact hw)
      have hm : t mismatch = s mismatch := putOther _ (by decide) _
      rw [hclear, hm] at r₂
      simp only [List.getElem?_cons_succ]
      exact (ExecutesWithin.no (p := writeRelation offset r) no
        (r₁.within.seq r₂)).weaken (by omega)


private def readFieldMemory (s : Memory) (dst : Register) : Memory :=
  let q := StackProgram.takeNumber (s source)
  put (put (put s source q.2) dst (ones q.1 ++ s dst)) mismatch
    (fieldErrors (s source) (s mismatch))

private theorem checkedField_normalized {dst : Register} (hd : dst ≠ source)
    (hm : dst ≠ mismatch) (s : Memory) :
    ExecutesWithin (checkedField dst) s (readFieldMemory s dst)
      (2 * (StackProgram.takeNumber (s source)).1 + 3) := by
  have h := checkedField_exec hd hm s
  generalize eq : StackProgram.takeNumber (s source) = p at h ⊢
  obtain ⟨n, rest⟩ := p
  dsimp only at h
  unfold readFieldMemory
  rw [eq]
  dsimp only
  by_cases yes : (TimeModelSpec.readUnary (s source)).isSome
  · let t := put (put s source rest) dst (ones n ++ s dst)
    have tm : t mismatch = s mismatch :=
      (putOther _ hm.symm _).trans (putOther _ (by decide) _)
    have t' : put t mismatch (s mismatch) = t := by
      rw [← tm]
      exact Function.update_eq_self _ _
    have e : fieldErrors (s source) (s mismatch) = s mismatch := by simp [fieldErrors, yes]
    rw [e]
    change ExecutesWithin _ s (put t mismatch (s mismatch)) _
    rw [t']
    simpa [yes, t] using h
  · simpa [fieldErrors, yes] using h

private def afterSymbol (offset n : Nat) (route : Option RelationRoute) (s : Memory) : Memory :=
  match route with
  | none => put (put s numeral []) mismatch (true :: s mismatch)
  | some r => translatedRelation offset n r (put s numeral [])

private def translatedStep (offset n : Nat) (routes : List RelationRoute) (s : Memory) : Memory :=
  let a := put s relationCount (s relationCount).tail
  let code := (StackProgram.takeNumber (s source)).1
  afterSymbol offset n routes[code]? (readFieldMemory a numeral)

private theorem translatedRelation_frame (offset n : Nat) (route : RelationRoute) (s : Memory)
    {k : Register} (hs : k ≠ source) (hm : k ≠ mismatch) (hb : k ≠ reverseResult)
    (he : k ≠ reverseEdges) (hp : k ≠ repCount) (hq : k ≠ edgeCount) :
    translatedRelation offset n route s k = s k := by
  cases route <;> simp only [translatedRelation, coordinateMemory, putOther _ hs, putOther _ hm,
    putOther _ hb, putOther _ he, putOther _ hp, putOther _ hq]

private theorem translatedStep_frame (offset n : Nat) (routes : List RelationRoute) (s : Memory)
    {k : Register} (hs : k ≠ source) (hm : k ≠ mismatch) (hb : k ≠ reverseResult)
    (he : k ≠ reverseEdges) (hp : k ≠ repCount) (hq : k ≠ edgeCount) :
    translatedStep offset n routes s k =
      (put (put s relationCount (s relationCount).tail) numeral []) k := by
  unfold translatedStep afterSymbol
  cases routes[(StackProgram.takeNumber (s source)).1]? <;> dsimp only
  · rw [putOther _ hm]
    by_cases hn : k = numeral
    · subst k; simp
    · simp only [putOther _ hn, readFieldMemory, putOther _ hs, putOther _ hm]
  · rw [translatedRelation_frame _ _ _ _ hs hm hb he hp hq]
    by_cases hn : k = numeral
    · subst k; simp
    · simp only [putOther _ hn, readFieldMemory, putOther _ hs, putOther _ hm]

private theorem scanCoordinates_rest (n offset k : Nat) (a : CoordinateScan) :
    (scanCoordinates n offset k a).rest.length ≤ a.rest.length := by
  induction k generalizing a with
  | zero => exact le_rfl
  | succ k ih =>
    rcases h : StackProgram.takeNumber a.rest with ⟨i, rest⟩
    have bounds := StackProgram.takeNumber_length a.rest
    rw [h] at bounds
    simp only [scanCoordinates, h]
    exact (ih _).trans (by dsimp at bounds ⊢; omega)

private theorem translatedStep_rest (offset n : Nat) (routes : List RelationRoute) (s : Memory) :
    (translatedStep offset n routes s source).length ≤ (s source).length := by
  have hq : (readFieldMemory (put s relationCount (s relationCount).tail) numeral source) =
      (StackProgram.takeNumber (s source)).2 := by
    simp only [readFieldMemory, putOther _ (show source ≠ mismatch by decide),
      putOther _ (show source ≠ numeral by decide), Function.update_self,
      putOther _ (show source ≠ relationCount by decide)]
  have hlen := StackProgram.takeNumber_length (s source)
  have hle : (StackProgram.takeNumber (s source)).2.length ≤ (s source).length := by omega
  unfold translatedStep afterSymbol
  cases routes[(StackProgram.takeNumber (s source)).1]? with
  | none =>
    simpa only [putOther _ (show source ≠ mismatch by decide),
      putOther _ (show source ≠ numeral by decide), hq] using hle
  | some r =>
    cases r <;> simp only [translatedRelation, coordinateMemory,
      putOther _ (show source ≠ reverseEdges by decide),
      putOther _ (show source ≠ reverseResult by decide), putOther _ (show source ≠ mismatch by decide),
      putOther _ (show source ≠ numeral by decide), Function.update_self, hq]
    all_goals exact (scanCoordinates_rest _ _ _ _).trans hle

private theorem translatedStep_exec (offset n B K : Nat) (routes : List RelationRoute)
    (hcost : ∀ r ∈ routes, r.cost offset B ≤ K) (s : Memory)
    (he : ScratchEmpty s) (hn : s varCount = ones n) (hnB : n ≤ B) (hw : (s source).length ≤ B) :
    ExecutesWithin (popBit relationCount ;;ₛ checkedField numeral ;;ₛ dispatchRelation offset routes) s
      (translatedStep offset n routes s) (4 * B + K + 6) := by
  let a := put s relationCount (s relationCount).tail
  let b := readFieldMemory a numeral
  let q := StackProgram.takeNumber (s source)
  have aq : StackProgram.takeNumber (a source) = q :=
    congrArg _ (putOther _ (by decide) _)
  have r₁ : Executes (popBit relationCount) s a 1 := .operation _ _
  have r₂ := checkedField_normalized (dst := numeral) (by decide) (by decide) a
  rw [aq] at r₂
  have bj : b numeral = ones q.1 := by
    have he' := he.1
    simp only [b, readFieldMemory, aq, putOther _ (show numeral ≠ mismatch by decide),
      Function.update_self, a, putOther _ (show numeral ≠ relationCount by decide), he', List.append_nil]
  have be : ScratchEmpty (put b numeral []) := by
    rcases he with ⟨hz, hl, hr, hc, hs, hk⟩
    exact ⟨by simp, by simpa (disch := decide) [b, readFieldMemory, a, putOther] using hl,
      by simpa (disch := decide) [b, readFieldMemory, a, putOther] using hr,
      by simpa (disch := decide) [b, readFieldMemory, a, putOther] using hc,
      by simpa (disch := decide) [b, readFieldMemory, a, putOther] using hs,
      by simpa (disch := decide) [b, readFieldMemory, a, putOther] using hk⟩
  have bn : b varCount = ones n := by
    simpa (disch := decide) [b, readFieldMemory, a, putOther] using hn
  have bounds := StackProgram.takeNumber_length (s source)
  change q.1 + q.2.length ≤ (s source).length at bounds
  have bw : (b source).length ≤ B := by
    have e : b source = q.2 := by simp (disch := decide) [b, readFieldMemory, aq]
    rw [e]
    omega
  have r₃ := dispatchRelation_exec offset n B K routes hcost b q.1 bj be bn hnB bw
  exact (r₁.within.seq (r₂.seq r₃)).weaken (by omega)


private def translatedSteps (offset n : Nat) (routes : List RelationRoute) : Nat → Memory → Memory
  | 0, s => s
  | m + 1, s => translatedSteps offset n routes m (translatedStep offset n routes s)

private theorem translateRelations_exec (offset n B K m : Nat) (routes : List RelationRoute)
    (hcost : ∀ r ∈ routes, r.cost offset B ≤ K) (s : Memory)
    (he : ScratchEmpty s) (hn : s varCount = ones n) (hnB : n ≤ B)
    (hw : (s source).length ≤ B) (hm : s relationCount = ones m) :
    ExecutesWithin (translateRelations offset routes) s (translatedSteps offset n routes m s)
      ((4 * B + K + 7) * m + 1) := by
  induction m generalizing s with
  | zero =>
    have no : (Test.nonempty relationCount).run s = false := by
      simp [Test.run, Test.accept, Test.reg, hm]
    simpa only [translatedSteps, translateRelations, Nat.mul_zero, Nat.zero_add] using
      (Executes.done (p := popBit relationCount ;;ₛ checkedField numeral ;;ₛ
        dispatchRelation offset routes) no).within
  | succ m ih =>
    let t := translatedStep offset n routes s
    have yes : (Test.nonempty relationCount).run s = true := by
      simp [Test.run, Test.accept, Test.reg, hm, List.replicate_succ]
    have r₁ := translatedStep_exec offset n B K routes hcost s he hn hnB hw
    have keep (k : Register) (hs : k ≠ source) (hm : k ≠ mismatch) (hb : k ≠ reverseResult)
        (he : k ≠ reverseEdges) (hp : k ≠ repCount) (hq : k ≠ edgeCount) :
        t k = (put (put s relationCount (s relationCount).tail) numeral []) k :=
      translatedStep_frame offset n routes s hs hm hb he hp hq
    have keepOther (k : Register) (hs : k ≠ source) (hm : k ≠ mismatch) (hb : k ≠ reverseResult)
        (he : k ≠ reverseEdges) (hp : k ≠ repCount) (hq : k ≠ edgeCount)
        (hr : k ≠ relationCount) (hz : k ≠ numeral) : t k = s k :=
      (keep k hs hm hb he hp hq).trans ((putOther _ hz _).trans (putOther _ hr _))
    have ht : ScratchEmpty t := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp
      all_goals first
        | exact (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans he.2.1
        | exact (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans he.2.2.1
        | exact (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans he.2.2.2.1
        | exact (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans he.2.2.2.2.1
        | exact (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans he.2.2.2.2.2
    have tn : t varCount = ones n :=
      (keepOther _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hn
    have tm : t relationCount = ones m := by
      rw [keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        putOther _ (show relationCount ≠ numeral by decide)]
      simp [hm, List.replicate_succ]
    have r₂ := ih t ht tn ((translatedStep_rest offset n routes s).trans hw) tm
    have run := ExecutesWithin.next yes r₁ r₂
    have hsum : 1 + (4 * B + K + 6) + ((4 * B + K + 7) * m + 1) =
        (4 * B + K + 7) * (m + 1) + 1 := by rw [Nat.mul_succ]; omega
    rw [hsum] at run
    exact run


/-- Each counted step increases an individual stack length by at most one. -/
private theorem registerLength_le {p : Program} {s t : Memory} {cost : Nat}
    (h : Executes p s t cost) (k : Register) : (t k).length ≤ (s k).length + cost := by
  induction h with
  | operation op s =>
    cases op with
    | push r b =>
      by_cases e : k = r
      · subst k; simp [Operation.run]
      · simp [Operation.run, Function.update_of_ne e]
    | pop r =>
      by_cases e : k = r
      · subst k
        have ht := List.length_tail (l := s r)
        simpa [Operation.run] using (show (s r).tail.length ≤ (s r).length + 1 by omega)
      · simp [Operation.run, Function.update_of_ne e]
    | move a b =>
      cases e : s a with
      | nil => simp [Operation.run, e]
      | cons x xs =>
        by_cases eb : k = b
        · subst k
          by_cases ea : b = a
          · subst b
            simp [Operation.run, e]
          · simp [Operation.run, e, Function.update_of_ne ea]
        · by_cases ea : k = a
          · subst k
            simp [Operation.run, e, Function.update_of_ne eb]
            omega
          · simp [Operation.run, e, Function.update_of_ne eb, Function.update_of_ne ea]
    | copyTop a b =>
      cases e : s a with
      | nil => simp [Operation.run, e]
      | cons x xs =>
        by_cases eb : k = b
        · subst k
          simp [Operation.run, e]
        · simp [Operation.run, e, Function.update_of_ne eb]
  | seq _ _ h₁ h₂ => omega
  | yes _ _ h => omega
  | no _ _ h => omega
  | done _ => omega
  | next _ _ _ h₁ h₂ => omega

private theorem boundedRegisterLength {p : Program} {s t : Memory} {cost : Nat}
    (h : ExecutesWithin p s t cost) (k : Register) : (t k).length ≤ (s k).length + cost := by
  obtain ⟨steps, hsteps, run⟩ := h
  exact (registerLength_le run k).trans (Nat.add_le_add_left hsteps _)


private def cleared (ks : List Register) (s : Memory) : Memory :=
  fun k => if k ∈ ks then [] else s k

private theorem clearRegisters_exec (ks : List Register) (s : Memory) (B : Nat)
    (hskip : s skip = []) (hB : ∀ k ∈ ks, (s k).length ≤ B) :
    ExecutesWithin (clearRegisters ks) s (cleared ks s) ((2 * B + 1) * ks.length + 1) := by
  induction ks generalizing s with
  | nil =>
    have e : put s skip (s skip).tail = s := by
      rw [hskip, List.tail_nil, putEmpty _ _ hskip]
    have r := Executes.operation (.pop skip) s
    change Executes noAction s (put s skip (s skip).tail) 1 at r
    rw [e] at r
    have h : cleared [] s = s := by funext k; simp [cleared]
    simpa only [clearRegisters, h, List.length_nil, Nat.mul_zero, Nat.zero_add] using r.within
  | cons k ks ih =>
    let t := put s k []
    have r₁ := clear_exec k s
    have r₁' : ExecutesWithin (clear k) s t (2 * B + 1) := r₁.within.weaken (by
      have := hB k (by simp)
      omega)
    have ht (r : Register) : t r = if r = k then [] else s r := by
      by_cases h : r = k
      · subst r; simp [t]
      · simp [t, h]
    have r₂ := ih t (by rw [ht]; split <;> simp [hskip]) (fun r hr => by
      rw [ht]
      split
      · simp
      · exact hB r (by simp [hr]))
    have hmem : cleared ks t = cleared (k :: ks) s := by
      funext r
      by_cases h : r = k <;> by_cases hm : r ∈ ks <;> simp [cleared, ht, h, hm]
    rw [hmem] at r₂
    have cost : (2 * B + 1) + ((2 * B + 1) * ks.length + 1) =
        (2 * B + 1) * (k :: ks).length + 1 := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    rw [← cost]
    exact r₁'.seq r₂

private theorem clearsWork (s : Memory) : cleared workRegisters s = output (s destination) := by
  funext k
  by_cases h : k = destination
  · subst k; simp [cleared, workRegisters, output]
  · simp [cleared, workRegisters, output, h, destination]


private theorem pushUnary_raw {src dst : Register} (hne : src ≠ dst) (s : Memory) :
    Executes (pushUnary src dst) s
      (put (put s src []) dst ((s src).reverse ++ false :: s dst))
      (2 * (s src).length + 2) := by
  let t := put s dst (false :: s dst)
  have ts : t src = s src := putOther _ hne _
  have td : t dst = false :: s dst := by simp [t]
  have a : Executes (pushBit dst false) s t 1 := .operation _ _
  have b := reverseOnto_exec hne t
  change Executes _ t (put (put t src []) dst ((t src).reverse ++ t dst)) _ at b
  rw [ts, td] at b
  have e : put (put t src []) dst ((s src).reverse ++ false :: s dst) =
      put (put s src []) dst ((s src).reverse ++ false :: s dst) := by
    unfold t
    rw [swapUpdates hne.symm, putTwice]
  rw [e] at b
  simpa only [pushUnary, Nat.add_comm 1 (2 * (s src).length + 1), Nat.add_assoc,
    Nat.reduceAdd] using a.seq b

private def assembleOutput (offset : Nat) (includeEqualities : Bool) (s : Memory) : Word :=
  let base := true :: ((s varCount).reverse ++ ones offset ++ false ::
    ((s repCount).reverse ++ false :: ((s reverseResult).reverse ++ s destination)))
  if includeEqualities then
    (s edgeCount).reverse ++ false :: ((s reverseEdges).reverse ++ base)
  else base

private theorem assembleTranslation_exec (offset B : Nat) (includeEqualities : Bool) (s : Memory)
    (hskip : s skip = []) (hB : ∀ k, (s k).length ≤ B) :
    ∃ t, ExecutesWithin (assembleTranslation offset includeEqualities) s t (10 * B + 3 * offset + 10) ∧
      t destination = assembleOutput offset includeEqualities s ∧ t skip = [] := by
  let a := put (put s reverseResult []) destination ((s reverseResult).reverse ++ s destination)
  let b := put (put a repCount []) destination
    ((s repCount).reverse ++ false :: ((s reverseResult).reverse ++ s destination))
  let c := put b varCount (ones offset ++ s varCount)
  let d := put (put c varCount []) destination
    ((s varCount).reverse ++ ones offset ++ false ::
      ((s repCount).reverse ++ false :: ((s reverseResult).reverse ++ s destination)))
  let e := put d destination (true :: d destination)
  have aKeep (k : Register) (h₁ : k ≠ reverseResult) (h₂ : k ≠ destination) : a k = s k :=
    (putOther _ h₂ _).trans (putOther _ h₁ _)
  have bKeep (k : Register) (h₁ : k ≠ repCount) (h₂ : k ≠ reverseResult)
      (h₃ : k ≠ destination) : b k = s k :=
    (putOther _ h₃ _).trans ((putOther _ h₁ _).trans (aKeep k h₂ h₃))
  have cKeep (k : Register) (h₁ : k ≠ varCount) (h₂ : k ≠ repCount)
      (h₃ : k ≠ reverseResult) (h₄ : k ≠ destination) : c k = s k :=
    (putOther _ h₁ _).trans (bKeep k h₂ h₃ h₄)
  have eKeep (k : Register) (h₁ : k ≠ varCount) (h₂ : k ≠ repCount)
      (h₃ : k ≠ reverseResult) (h₄ : k ≠ destination) : e k = s k :=
    (putOther _ h₄ _).trans ((putOther _ h₄ _).trans ((putOther _ h₁ _).trans
      (cKeep k h₁ h₂ h₃ h₄)))
  have ra : Executes (reverseOnto reverseResult destination) s a
      (2 * (s reverseResult).length + 1) := reverseOnto_exec (by decide) s
  have rb : Executes (pushUnary repCount destination) a b (2 * (s repCount).length + 2) := by
    have h := pushUnary_raw (src := repCount) (dst := destination) (by decide) a
    rw [aKeep _ (by decide) (by decide)] at h
    exact h
  have rc : Executes (loadNat varCount offset) b c (offset + 1) := by
    have h := loadNat_exec varCount (by decide) offset b
      ((bKeep _ (by decide) (by decide) (by decide)).trans hskip)
    have hv := bKeep varCount (by decide) (by decide) (by decide)
    rw [hv] at h
    exact h
  have rd : Executes (pushUnary varCount destination) c d
      (2 * (offset + (s varCount).length) + 2) := by
    have h := pushUnary_raw (src := varCount) (dst := destination) (by decide) c
    have cv : c varCount = ones offset ++ s varCount := by simp [c]
    have cd : c destination = b destination := putOther _ (by decide) _
    rw [cv, cd] at h
    simpa only [d, b, Function.update_self, List.reverse_append, List.reverse_replicate,
      List.length_append, List.length_replicate, List.append_assoc, Nat.add_comm offset] using h
  have re : Executes (pushBit destination true) d e 1 := .operation _ _
  have es : e skip = [] := (eKeep _ (by decide) (by decide) (by decide) (by decide)).trans hskip
  cases includeEqualities
  · have rn : Executes noAction e e 1 := by
      have h := Executes.operation (.pop skip) e
      change Executes noAction e (put e skip (e skip).tail) 1 at h
      simpa only [es, List.tail_nil, putEmpty _ _ es] using h
    refine ⟨e, ?_, ?_, es⟩
    · have h₁ := hB reverseResult
      have h₂ := hB repCount
      have h₃ := hB varCount
      exact (ra.within.seq (rb.within.seq (rc.within.seq (rd.within.seq (re.within.seq rn.within))))).weaken (by omega)
    · simp [e, d, assembleOutput]
  · let f := put (put e reverseEdges []) destination
      ((s reverseEdges).reverse ++ e destination)
    let g := put (put f edgeCount []) destination
      ((s edgeCount).reverse ++ false :: ((s reverseEdges).reverse ++ e destination))
    have rf : Executes (reverseOnto reverseEdges destination) e f
        (2 * (s reverseEdges).length + 1) := by
      have h := reverseOnto_exec (src := reverseEdges) (dst := destination) (by decide) e
      rw [eKeep _ (by decide) (by decide) (by decide) (by decide)] at h
      exact h
    have fg : f edgeCount = s edgeCount := by
      exact (putOther _ (by decide) _).trans ((putOther _ (by decide) _).trans
        (eKeep _ (by decide) (by decide) (by decide) (by decide)))
    have rg : Executes (pushUnary edgeCount destination) f g (2 * (s edgeCount).length + 2) := by
      have h := pushUnary_raw (src := edgeCount) (dst := destination) (by decide) f
      rw [fg] at h
      exact h
    refine ⟨g, ?_, ?_, ?_⟩
    · have h₁ := hB reverseResult
      have h₂ := hB repCount
      have h₃ := hB varCount
      have h₄ := hB reverseEdges
      have h₅ := hB edgeCount
      exact (ra.within.seq (rb.within.seq (rc.within.seq (rd.within.seq
        (re.within.seq (rf.within.seq rg.within)))))).weaken (by omega)
    · simp [g, e, d, assembleOutput]
    · simpa (disch := decide) [g, f, putOther] using es


private def readCountsMemory (diagramCount : Nat) (diagramCode w : Word) : Memory :=
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  let headerErrors := if w.head? == some true then [] else [true]
  put (put (put (put (put (put (input []) source m.2) varCount (ones n.1))
      relationCount (ones m.1)) mismatch (fieldErrors n.2 (fieldErrors w.tail headerErrors)))
    reverseResult diagramCode.reverse) repCount (ones diagramCount)

private theorem readCounts_exec (diagramCount : Nat) (diagramCode w : Word) :
    ExecutesWithin (readCounts diagramCount diagramCode) (input w)
      (readCountsMemory diagramCount diagramCode w)
      (4 * w.length + diagramCode.length + diagramCount + 11) := by
  let s := input w
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  let bad := if w.head? == some true then [] else [true]
  let a := put (put (input []) source w.tail) mismatch bad
  let b := put (put (put (input []) source n.2) varCount (ones n.1))
    mismatch (fieldErrors w.tail bad)
  let c := put (put (put (put (input []) source m.2) varCount (ones n.1))
      relationCount (ones m.1)) mismatch (fieldErrors n.2 (fieldErrors w.tail bad))
  let d := put c reverseResult diagramCode.reverse
  have initial (k : Register) (h : k ≠ source) : s k = [] := by
    unfold s input
    exact Function.update_of_ne h _ _
  have r₀ : ExecutesWithin readHeader s a 3 := by
    have r := readHeader_exec s
    have e : (put (if (s source).head? == some true then s else
        put s mismatch (true :: s mismatch)) source (s source).tail) = a := by
      have ss : s source = w := by simp [s, input, source]
      have em : s mismatch = [] := initial mismatch (by decide)
      rw [ss, em]
      by_cases h : w.head? == some true
      · simp only [h, ite_true, a, bad]
        unfold s input
        change put (put (fun _ : Register => ([] : Word)) source w) source w.tail =
          put (put (put (fun _ : Register => ([] : Word)) source []) source w.tail) mismatch []
        simp only [putTwice]
        rw [putEmpty]
        exact putOther _ (by decide) _
      · simp only [h, a, bad]
        unfold s input
        change put (put (put (fun _ : Register => ([] : Word)) source w) mismatch [true])
            source w.tail =
          put (put (put (fun _ : Register => ([] : Word)) source []) source w.tail) mismatch [true]
        rw [swapUpdates (show mismatch ≠ source by decide), putTwice, putTwice]
    change ExecutesWithin _ (input w) a _
    rw [← e]
    exact r
  have r₁ : ExecutesWithin (checkedField varCount) a b (2 * n.1 + 3) := by
    have r := checkedField_normalized (dst := varCount) (by decide) (by decide) a
    have as : a source = w.tail := by simp (disch := decide) [a]
    have av : a varCount = [] := by simp (disch := decide) [a, input, source]
    have am : a mismatch = bad := by simp [a]
    have out : readFieldMemory a varCount = b := by
      unfold readFieldMemory
      rw [as, av, am]
      dsimp only
      rw [List.append_nil]
      change put (put (put a source n.2) varCount (ones n.1)) mismatch (fieldErrors w.tail bad) = b
      unfold a b
      rw [swapUpdates (show mismatch ≠ source by decide), putTwice,
        swapUpdates (show mismatch ≠ varCount by decide), putTwice]
    rw [out, as] at r
    exact r
  have r₂ : ExecutesWithin (checkedField relationCount) b c (2 * m.1 + 3) := by
    have r := checkedField_normalized (dst := relationCount) (by decide) (by decide) b
    have bs : b source = n.2 := by simp (disch := decide) [b]
    have bv : b relationCount = [] := by simp (disch := decide) [b, input, source]
    have bm : b mismatch = fieldErrors w.tail bad := by simp [b]
    have out : readFieldMemory b relationCount = c := by
      unfold readFieldMemory
      rw [bs, bv, bm]
      dsimp only
      rw [List.append_nil]
      change put (put (put b source m.2) relationCount (ones m.1)) mismatch
        (fieldErrors n.2 (fieldErrors w.tail bad)) = c
      unfold b c
      rw [swapUpdates (show mismatch ≠ source by decide),
        swapUpdates (show varCount ≠ source by decide), putTwice,
        swapUpdates (show mismatch ≠ relationCount by decide), putTwice]
    rw [out, bs] at r
    exact r
  have r₃ : Executes (writeWord reverseResult diagramCode) c d (diagramCode.length + 1) := by
    have cs : c skip = [] := by simp (disch := decide) [c, input, source]
    have cr : c reverseResult = [] := by simp (disch := decide) [c, input, source]
    simpa only [d, cr, List.append_nil] using writeWord_exec (dst := reverseResult) (by decide)
      diagramCode c cs
  have r₄ : Executes (loadNat repCount diagramCount) d (readCountsMemory diagramCount diagramCode w)
      (diagramCount + 1) := by
    have ds : d skip = [] := by simp (disch := decide) [d, c, input, source]
    have dp : d repCount = [] := by simp (disch := decide) [d, c, input, source]
    simpa only [dp, List.append_nil, readCountsMemory, d, c, n, m, bad] using
      loadNat_exec repCount (by decide) diagramCount d ds
  have hn : n.1 + n.2.length ≤ w.tail.length := StackProgram.takeNumber_length _
  have hm : m.1 + m.2.length ≤ n.2.length := StackProgram.takeNumber_length _
  have hd : w.tail.length ≤ w.length := by cases w <;> simp
  exact (r₀.seq (r₁.seq (r₂.seq (r₃.within.seq r₄.within)))).weaken (by omega)

private def finishOutput (offset : Nat) (includeEqualities : Bool) (s : Memory) : Word :=
  if (s source).isEmpty && (s mismatch).isEmpty then assembleOutput offset includeEqualities s
  else s destination

private theorem finishTranslation_exec (offset B : Nat) (includeEqualities : Bool) (s : Memory)
    (hskip : s skip = []) (hB : ∀ k, (s k).length ≤ B) :
    ExecutesWithin (finishTranslation offset includeEqualities) s
      (output (finishOutput offset includeEqualities s)) (800 * B + 300 * offset + 800) := by
  have wlen : workRegisters.length ≤ 32 := by
    unfold workRegisters
    exact (List.length_filter_le ..).trans (by simp)
  have discard : ExecutesWithin discardTranslation s (output (s destination)) ((2 * B + 1) * 32 + 1) := by
    have r := clearRegisters_exec workRegisters s B hskip (fun k _ => hB k)
    rw [clearsWork] at r
    exact r.weaken (by gcongr)
  by_cases hsource : s source = []
  · have yes : (Test.empty source).run s = true := by simp [Test.run, Test.reg, Test.accept, hsource]
    by_cases hm : s mismatch = []
    · have ym : (Test.empty mismatch).run s = true := by simp [Test.run, Test.reg, Test.accept, hm]
      obtain ⟨t, run, ht, hts⟩ := assembleTranslation_exec offset B includeEqualities s hskip hB
      have bounds (k : Register) : (t k).length ≤ 11 * B + 3 * offset + 10 := by
        have h := boundedRegisterLength run k
        have h' := hB k
        omega
      have r := clearRegisters_exec workRegisters t (11 * B + 3 * offset + 10) hts
        (fun k _ => bounds k)
      rw [clearsWork, ht] at r
      have rr := r.weaken (show (2 * (11 * B + 3 * offset + 10) + 1) * workRegisters.length + 1 ≤
          (2 * (11 * B + 3 * offset + 10) + 1) * 32 + 1 by gcongr)
      have z := ExecutesWithin.yes (q := discardTranslation) yes
        (ExecutesWithin.yes (q := discardTranslation) ym (run.seq rr))
      unfold finishOutput
      simp only [hsource, hm, List.isEmpty_nil, Bool.and_self, ite_true]
      exact z.weaken (by omega)
    · have nm : (Test.empty mismatch).run s = false := by
        cases e : s mismatch <;> simp [Test.run, Test.reg, Test.accept, e] at hm ⊢
      have z := ExecutesWithin.yes (q := discardTranslation) yes
        (ExecutesWithin.no (p := assembleTranslation offset includeEqualities ;;ₛ
          clearRegisters workRegisters) nm discard)
      have hm' : (s mismatch).isEmpty = false := by cases e : s mismatch <;> simp_all
      simp only [finishOutput, hsource, hm', List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, ite_false]
      exact z.weaken (by omega)
  · have no : (Test.empty source).run s = false := by
      cases e : s source <;> simp [Test.run, Test.reg, Test.accept, e] at hsource ⊢
    have z := ExecutesWithin.no (p := .branch (.empty mismatch)
      (assembleTranslation offset includeEqualities ;;ₛ clearRegisters workRegisters)
      discardTranslation) no discard
    have hs : (s source).isEmpty = false := by cases e : s source <;> simp_all
    simp only [finishOutput, hs, Bool.false_and, Bool.false_eq_true, ite_false]
    exact z.weaken (by omega)


private noncomputable def routePolynomial (offset : Nat) : RelationRoute → Polynomial Nat
  | .ordinary code arity =>
    Polynomial.C (code + arity + 5) +
      (Polynomial.C 20 * Polynomial.X + Polynomial.C (3 * offset + 16)) * Polynomial.C arity
  | .pinned anchor =>
    Polynomial.C 20 * Polynomial.X + Polynomial.C (3 * offset + anchor + 17)

private theorem routePolynomial_eval (offset B : Nat) (route : RelationRoute) :
    (routePolynomial offset route).eval B = route.cost offset B := by
  cases route <;> simp [routePolynomial, RelationRoute.cost, Nat.add_assoc]

private noncomputable def dispatchBound (offset : Nat) : List RelationRoute → Polynomial Nat
  | [] => 0
  | r :: rs => routePolynomial offset r + dispatchBound offset rs

private theorem dispatchBound_le (offset B : Nat) (routes : List RelationRoute)
    (r : RelationRoute) (hr : r ∈ routes) : r.cost offset B ≤ (dispatchBound offset routes).eval B := by
  induction routes with
  | nil => simp at hr
  | cons a as ih =>
    rw [dispatchBound, Polynomial.eval_add, routePolynomial_eval]
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have h := ih hr
      omega

private def translatedMemory (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (w : Word) : Memory :=
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  translatedSteps offset n.1 routes m.1 (readCountsMemory diagramCount diagramCode w)

private def convertedWord (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) (w : Word) : Word :=
  finishOutput offset includeEqualities (translatedMemory offset diagramCount diagramCode routes w)

private noncomputable def scanningBound (offset diagramCount wordLength : Nat) (routes : List RelationRoute) :
    Polynomial Nat :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C (wordLength + diagramCount + 11) +
    ((Polynomial.C 4 * Polynomial.X + dispatchBound offset routes + Polynomial.C 7) *
      Polynomial.X + 1)

private theorem scan_exec (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (w : Word) :
    ExecutesWithin (readCounts diagramCount diagramCode ;;ₛ translateRelations offset routes)
      (input w) (translatedMemory offset diagramCount diagramCode routes w)
      ((scanningBound offset diagramCount diagramCode.length routes).eval w.length) := by
  let s := readCountsMemory diagramCount diagramCode w
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  let B := w.length
  let K := (dispatchBound offset routes).eval B
  have h₁ : n.1 + n.2.length ≤ w.tail.length := StackProgram.takeNumber_length _
  have h₂ : m.1 + m.2.length ≤ n.2.length := StackProgram.takeNumber_length _
  have ht : w.tail.length ≤ B := by cases w <;> simp [B]
  have he : ScratchEmpty s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) [s, readCountsMemory, input, source]
  have hn : s varCount = ones n.1 := by simp (disch := decide) [s, readCountsMemory, n]
  have hm : s relationCount = ones m.1 := by simp (disch := decide) [s, readCountsMemory, m, n]
  have hw : (s source).length ≤ B := by
    have eq : s source = m.2 := by simp (disch := decide) [s, readCountsMemory, m, n]
    rw [eq]
    omega
  have run := translateRelations_exec offset n.1 B K m.1 routes
    (fun r hr => dispatchBound_le offset B routes r hr) s he hn (by omega) hw hm
  have hmul : (4 * B + K + 7) * m.1 ≤ (4 * B + K + 7) * B :=
    Nat.mul_le_mul_left _ (by omega)
  have run' := (readCounts_exec diagramCount diagramCode w).seq run
  apply run'.weaken
  simp only [scanningBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  change 4 * B + diagramCode.length + diagramCount + 11 + ((4 * B + K + 7) * m.1 + 1) ≤
    4 * B + (diagramCode.length + diagramCount + 11) + ((4 * B + K + 7) * B + 1)
  omega

private theorem translatedSteps_keep (offset n : Nat) (routes : List RelationRoute)
    (m : Nat) (s : Memory) {k : Register}
    (hs : k ≠ source) (hm : k ≠ mismatch) (hb : k ≠ reverseResult) (he : k ≠ reverseEdges)
    (hp : k ≠ repCount) (hq : k ≠ edgeCount) (hr : k ≠ relationCount) (hz : k ≠ numeral) :
    translatedSteps offset n routes m s k = s k := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    change translatedSteps offset n routes m (translatedStep offset n routes s) k = s k
    rw [ih, translatedStep_frame _ _ _ _ hs hm hb he hp hq, putOther _ hz, putOther _ hr]

private theorem convertedWord_exec (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) :
    ∃ bound, HasPolynomialExecution (translateWord offset diagramCount diagramCode routes includeEqualities)
      (convertedWord offset diagramCount diagramCode routes includeEqualities) bound := by
  let q := scanningBound offset diagramCount diagramCode.length routes
  refine ⟨q + (Polynomial.C 800 * (Polynomial.X + q) + Polynomial.C (300 * offset + 800)), ?_⟩
  intro w
  let t := translatedMemory offset diagramCount diagramCode routes w
  have r₁ := scan_exec offset diagramCount diagramCode routes w
  change ExecutesWithin _ (input w) t (q.eval w.length) at r₁
  have b (k : Register) : (t k).length ≤ w.length + q.eval w.length := by
    have hb := boundedRegisterLength r₁ k
    have hk : ((input w) k).length ≤ w.length := by by_cases h : k = 0 <;> simp [input, h]
    omega
  have hs : t skip = [] := by
    unfold t translatedMemory
    rw [translatedSteps_keep _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) [readCountsMemory, input, source]
  have r₂ := finishTranslation_exec offset _ includeEqualities t hs b
  -- Reassociate the two counted stages and cleanup in the actual stack program.
  obtain ⟨i, hi, ri⟩ := r₁
  obtain ⟨j, hj, rj⟩ := r₂
  cases ri with
  | seq r₀ r₁ =>
    refine ⟨_, ?_, .seq r₀ (.seq r₁ rj)⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega


private structure ScanMemoryAgrees (s : Memory) (r : TranslationScan) : Prop where
  source_eq : s source = r.rest
  errors_eq : s mismatch = r.mistakes
  ordinary_count_eq : s repCount = ones r.ordinaryCount
  equality_count_eq : s edgeCount = ones r.equalityCount
  ordinary_eq : s reverseResult = r.reversedOrdinary
  equalities_eq : s reverseEdges = r.reversedEqualities

private theorem scanStep_agrees (offset n : Nat) (routes : List RelationRoute)
    (s : Memory) (r : TranslationScan) (h : ScanMemoryAgrees s r) :
    ScanMemoryAgrees (translatedStep offset n routes s) (scanRelation offset n routes r) := by
  let a := put s relationCount (s relationCount).tail
  let b := readFieldMemory a numeral
  let c := put b numeral []
  have keep (k : Register) (h₁ : k ≠ source) (h₂ : k ≠ mismatch)
      (h₃ : k ≠ numeral) (h₄ : k ≠ relationCount) : c k = s k := by
    unfold c b readFieldMemory a
    simp only [putOther _ h₁, putOther _ h₂, putOther _ h₃, putOther _ h₄]
  obtain ⟨hsource, hbad, hb, he, hrev, hre⟩ := h
  rcases hq : StackProgram.takeNumber r.rest with ⟨i, rest⟩
  have aq : StackProgram.takeNumber (a source) = (i, rest) := by
    rw [show a source = s source from putOther _ (by decide) _, hsource, hq]
  have am : a mismatch = r.mistakes := (putOther _ (by decide) _).trans hbad
  have cs : c source = rest := by
    unfold c b readFieldMemory
    simp (disch := decide) [aq]
  have cm : c mismatch = fieldErrors r.rest r.mistakes := by
    unfold c b readFieldMemory
    simp only [putOther _ (show mismatch ≠ numeral by decide), Function.update_self,
      am, show a source = r.rest from (putOther _ (by decide) _).trans hsource]
  have cb : c repCount = ones r.ordinaryCount :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans hb
  have ce : c edgeCount = ones r.equalityCount :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans he
  have cr : c reverseResult = r.reversedOrdinary :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans hrev
  have cq : c reverseEdges = r.reversedEqualities :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans hre
  have bm : b mismatch = c mismatch := (putOther _ (by decide) _).symm
  have bKeep (k : Register) (h : k ≠ numeral) : b k = c k := (putOther _ h _).symm
  have bs := (bKeep source (by decide)).trans cs
  have be := (bKeep edgeCount (by decide)).trans ce
  have bp := (bKeep repCount (by decide)).trans cb
  have br := (bKeep reverseResult (by decide)).trans cr
  have bq := (bKeep reverseEdges (by decide)).trans cq
  have bm' := bm.trans cm
  unfold translatedStep scanRelation
  rw [hsource, hq]
  dsimp only
  change ScanMemoryAgrees (afterSymbol offset n routes[i]? b)
    (match routes[i]? with
     | none => { r with rest := rest, mistakes := true :: fieldErrors r.rest r.mistakes }
     | some (.ordinary code arity) => _
     | some (.pinned anchor) => _)
  cases routes[i]? with
  | none =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) [afterSymbol, ← show c = put b numeral [] from rfl, cs, cm,
        cb, ce, cr, cq, bm]
  | some route =>
    cases route with
    | ordinary code arity =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := decide) [afterSymbol, translatedRelation, coordinateMemory,
          ← show c = put b numeral [] from rfl, bs, bm', bp, br, ce, cq, List.replicate_succ]
    | pinned anchor =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp (disch := decide) [afterSymbol, translatedRelation, coordinateMemory,
          ← show c = put b numeral [] from rfl, bs, bm', be, bq, cb, cr, List.replicate_succ]

private theorem scanSteps_agrees (offset n : Nat) (routes : List RelationRoute)
    (m : Nat) (s : Memory) (r : TranslationScan) (h : ScanMemoryAgrees s r) :
    ScanMemoryAgrees (translatedSteps offset n routes m s) (scanRelations offset n routes m r) := by
  induction m generalizing s r with
  | zero => exact h
  | succ m ih => exact ih _ _ (scanStep_agrees offset n routes s r h)


private theorem convertedWord_eq (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) (w : Word) :
    convertedWord offset diagramCount diagramCode routes includeEqualities w =
      translation offset diagramCount diagramCode routes includeEqualities w := by
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  let s := readCountsMemory diagramCount diagramCode w
  let bad := if w.head? == some true then [] else [true]
  let a : TranslationScan := ⟨m.2, fieldErrors n.2 (fieldErrors w.tail bad),
    diagramCount, 0, diagramCode.reverse, []⟩
  let t := translatedMemory offset diagramCount diagramCode routes w
  let r := scanRelations offset n.1 routes m.1 a
  have h : ScanMemoryAgrees s a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) [s, a, readCountsMemory, n, m, bad, input, source]
  obtain ⟨ht, htbad, hb, he, hr, hq⟩ :
      ScanMemoryAgrees t r := scanSteps_agrees offset n.1 routes m.1 s a h
  have destination_empty : t destination = [] := by
    unfold t translatedMemory
    rw [translatedSteps_keep _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) [readCountsMemory, input, source]
  have count : t varCount = ones n.1 := by
    unfold t translatedMemory
    rw [translatedSteps_keep _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    simp (disch := decide) [readCountsMemory, n]
  have bound : assembleOutput offset includeEqualities t =
      (let ordinary := [true] ++ unary (offset + n.1) ++ unary r.ordinaryCount ++
        r.reversedOrdinary.reverse
       if includeEqualities then
          unary r.equalityCount ++ r.reversedEqualities.reverse ++ ordinary
       else ordinary) := by
    simp only [assembleOutput, count, hb, he, hr, hq, destination_empty, List.append_nil,
      TimeModelSpec.unary, List.reverse_replicate]
    rw [Nat.add_comm offset, List.replicate_add]
    cases includeEqualities <;> simp [List.append_assoc]
  change finishOutput offset includeEqualities t = _
  unfold finishOutput
  rw [ht, htbad, bound, destination_empty]
  rcases hn : n with ⟨i, afterVars⟩
  rcases hm : m with ⟨j, afterCount⟩
  have hn' : StackProgram.takeNumber w.tail = (i, afterVars) := hn
  have hm' : StackProgram.takeNumber afterVars = (j, afterCount) := by
    have ee : n.2 = afterVars := congrArg Prod.snd hn
    simpa only [m, ee] using hm
  simp only [translation, hn', hm', r, a, n, m, bad]

private theorem translation_exec (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (includeEqualities : Bool) :
    ∃ bound, HasPolynomialExecution (translateWord offset diagramCount diagramCode routes includeEqualities)
      (translation offset diagramCount diagramCode routes includeEqualities) bound := by
  obtain ⟨q, h⟩ := convertedWord_exec offset diagramCount diagramCode routes includeEqualities
  exact ⟨q, fun w => convertedWord_eq offset diagramCount diagramCode routes includeEqualities w ▸ h w⟩


private def encodeCoordinates {n k : Nat} (offset : Nat) (a : Fin k → Fin n) : Word :=
  (List.ofFn a).flatMap (fun i => unary (offset + i.val))

private theorem encodeCoordinates_cons {n k : Nat} (offset : Nat)
    (i : Fin n) (a : Fin k → Fin n) :
    encodeCoordinates offset (Fin.cons i a) = unary (offset + i.val) ++ encodeCoordinates offset a := by
  simp [encodeCoordinates, List.ofFn_succ]

private theorem indexErrors_empty_iff (i n : Nat) (bad : Word) :
    indexErrors i n bad = [] ↔ i < n ∧ bad = [] := by
  unfold indexErrors
  split
  · simp_all
  · split <;> simp_all

private theorem fieldErrors_empty_iff (w bad : Word) :
    fieldErrors w bad = [] ↔ (TimeModelSpec.readUnary w).isSome ∧ bad = [] := by
  unfold fieldErrors
  split <;> simp_all

private def finishedCoordinates (r : CoordinateScan) : Option (Word × Word) :=
  if r.mistakes = [] then some (r.rest, r.reversed) else none

private theorem scanCoordinates_parse (n offset k : Nat) (a : CoordinateScan) :
    finishedCoordinates (scanCoordinates n offset k a) =
      if a.mistakes = [] then
        (TimeModelSpec.readTuple (TimeModelSpec.readIndex n) k a.rest).map
          (fun (t, rest) => (rest, (encodeCoordinates offset t).reverse ++ a.reversed))
      else none := by
  induction k generalizing a with
  | zero =>
    simp [scanCoordinates, finishedCoordinates, TimeModelSpec.readTuple, encodeCoordinates]
    rfl
  | succ k ih =>
    rcases ht : StackProgram.takeNumber a.rest with ⟨i, rest⟩
    have htake := StackProgram.takeNumber_eq_readUnary a.rest
    simp only [scanCoordinates, ht]
    rw [ih]
    simp only [indexErrors_empty_iff, fieldErrors_empty_iff]
    cases h : TimeModelSpec.readUnary a.rest with
    | none =>
      simp [h, TimeModelSpec.readTuple, TimeModelSpec.readIndex]
    | some p =>
      obtain ⟨j, tail⟩ := p
      rw [h, ht] at htake
      simp only [Option.getD_some, Prod.mk.injEq] at htake
      obtain ⟨rfl, rfl⟩ := htake
      by_cases hlt : i < n <;> by_cases hb : a.mistakes = [] <;>
        simp [h, hlt, hb, TimeModelSpec.readTuple, TimeModelSpec.readIndex]
      cases htuple : TimeModelSpec.readTuple (TimeModelSpec.readIndex n) k rest with
      | none => rfl
      | some result =>
        obtain ⟨t, suffix⟩ := result
        simp [encodeCoordinates_cons, List.append_assoc]


private def RelationRoute.arity : RelationRoute → Nat
  | .ordinary _ a => a
  | .pinned _ => 1

private def routeList {L : Signature} (e : SymbolEnumeration L) (route : L.Symbol → RelationRoute) :
    List RelationRoute :=
  List.ofFn (route ∘ e.symm)

private theorem routeList_get {L : Signature} (e : SymbolEnumeration L)
    (route : L.Symbol → RelationRoute) (j : Nat) :
    (routeList e route)[j]? =
      if h : j < Fintype.card L.Symbol then some (route (e.symm ⟨j, h⟩)) else none := by
  by_cases h : j < Fintype.card L.Symbol
  · have h' : j < (routeList e route).length := by simpa [routeList] using h
    rw [List.getElem?_eq_getElem h', dite_eq_left h]
    simp [routeList]
  · rw [dite_eq_right h, List.getElem?_eq_none]
    simpa [routeList] using (Nat.le_of_not_gt h)

private def finishedScan (s : TranslationScan) : Option TranslationScan :=
  if s.mistakes = [] then some s else none

private def emitConstraint {L : Signature} {n : Nat} (offset : Nat) (route : L.Symbol → RelationRoute)
    (a : TranslationScan) (c : Constraint L n) : TranslationScan :=
  match route c.1 with
  | .ordinary code _ =>
    { a with
      ordinaryCount := a.ordinaryCount + 1
      reversedOrdinary := (encodeCoordinates offset c.2).reverse ++
        (unary code).reverse ++ a.reversedOrdinary }
  | .pinned anchor =>
    { a with
      equalityCount := a.equalityCount + 1
      reversedEqualities := (unary anchor).reverse ++
        (encodeCoordinates offset c.2).reverse ++ a.reversedEqualities }

private theorem finishedScan_fromCoordinates (f : CoordinateScan → TranslationScan)
    (hm : ∀ a, (f a).mistakes = a.mistakes) (a : CoordinateScan) :
    finishedScan (f a) = (finishedCoordinates a).map (fun (w, rev) => f ⟨w, [], rev⟩) := by
  unfold finishedScan finishedCoordinates
  rw [hm]
  split
  · rename_i h
    cases a
    simp_all
  · rfl

private theorem scanRelation_parse {L : Signature} (e : SymbolEnumeration L)
    (route : L.Symbol → RelationRoute) (arity : ∀ s, (route s).arity = L.arity s)
    (offset n : Nat) (a : TranslationScan) :
    finishedScan (scanRelation offset n (routeList e route) a) =
      if a.mistakes = [] then (TimeModelSpec.readConstraint e n a.rest).map
        (fun (c, rest) => { emitConstraint offset route a c with rest := rest })
      else none := by
  rcases ht : StackProgram.takeNumber a.rest with ⟨i, rest⟩
  have htake := StackProgram.takeNumber_eq_readUnary a.rest
  simp only [scanRelation, ht, routeList_get]
  by_cases hb : i < Fintype.card L.Symbol
  · let s := e.symm ⟨i, hb⟩
    rw [dite_eq_left hb]
    change finishedScan (match some (route s) with | _ => _) = _
    have emit (k : Nat) (rev : Word) (f : CoordinateScan → TranslationScan)
        (hf : ∀ x, (f x).mistakes = x.mistakes) := calc
      finishedScan (f (scanCoordinates n offset k ⟨rest, fieldErrors a.rest a.mistakes, rev⟩)) =
          (finishedCoordinates (scanCoordinates n offset k
            ⟨rest, fieldErrors a.rest a.mistakes, rev⟩)).map
              (fun (w, v) => f ⟨w, [], v⟩) := finishedScan_fromCoordinates f hf _
      _ = _ := by rw [scanCoordinates_parse]
    have hAr := arity s
    cases hr : route s with
    | ordinary code k =>
      rw [hr] at hAr
      change k = L.arity s at hAr
      subst k
      rw [emit (L.arity s) ((unary code).reverse ++ a.reversedOrdinary) (fun c =>
        { a with
          rest := c.rest
          mistakes := c.mistakes
          ordinaryCount := a.ordinaryCount + 1
          reversedOrdinary := c.reversed }) (fun _ => rfl)]
      simp only [fieldErrors_empty_iff]
      cases h : TimeModelSpec.readUnary a.rest with
      | none => simp [h, TimeModelSpec.readConstraint, TimeModelSpec.readIndex]
      | some p =>
        obtain ⟨j, tail⟩ := p
        rw [h, ht] at htake
        simp only [Option.getD_some, Prod.mk.injEq] at htake
        obtain ⟨rfl, rfl⟩ := htake
        have hidx : TimeModelSpec.readIndex (Fintype.card L.Symbol) a.rest = some (⟨i, hb⟩, rest) := by
          simp [TimeModelSpec.readIndex, h, hb]
        have hread : TimeModelSpec.readConstraint e n a.rest =
            (match TimeModelSpec.readTuple (TimeModelSpec.readIndex n) (L.arity s) rest with
             | none => none
             | some (f, tail) => some (⟨s, f⟩, tail)) := by
          unfold TimeModelSpec.readConstraint
          rw [hidx]
          rfl
        rw [hread]
        by_cases bad : a.mistakes = []
        · cases hrest : TimeModelSpec.readTuple (TimeModelSpec.readIndex n) (L.arity s) rest with
          | none => simp [bad]
          | some p =>
            obtain ⟨f, tail⟩ := p
            simp [bad, emitConstraint, hr, List.append_assoc]
        · simp [bad]
    | pinned anchor =>
      rw [hr] at hAr
      change 1 = L.arity s at hAr
      have hcoords := congrArg (fun k => scanCoordinates n offset k
        ⟨rest, fieldErrors a.rest a.mistakes, a.reversedEqualities⟩) hAr
      rw [hcoords, emit (L.arity s) a.reversedEqualities (fun c =>
        { a with
          rest := c.rest
          mistakes := c.mistakes
          equalityCount := a.equalityCount + 1
          reversedEqualities := (unary anchor).reverse ++ c.reversed }) (fun _ => rfl)]
      simp only [fieldErrors_empty_iff]
      cases h : TimeModelSpec.readUnary a.rest with
      | none => simp [h, TimeModelSpec.readConstraint, TimeModelSpec.readIndex]
      | some p =>
        obtain ⟨j, tail⟩ := p
        rw [h, ht] at htake
        simp only [Option.getD_some, Prod.mk.injEq] at htake
        obtain ⟨rfl, rfl⟩ := htake
        have hidx : TimeModelSpec.readIndex (Fintype.card L.Symbol) a.rest = some (⟨i, hb⟩, rest) := by
          simp [TimeModelSpec.readIndex, h, hb]
        have hread : TimeModelSpec.readConstraint e n a.rest =
            (match TimeModelSpec.readTuple (TimeModelSpec.readIndex n) (L.arity s) rest with
             | none => none
             | some (f, tail) => some (⟨s, f⟩, tail)) := by
          unfold TimeModelSpec.readConstraint
          rw [hidx]
          rfl
        rw [hread]
        by_cases bad : a.mistakes = []
        · cases hrest : TimeModelSpec.readTuple (TimeModelSpec.readIndex n) (L.arity s) rest with
          | none => simp [bad]
          | some p =>
            obtain ⟨f, tail⟩ := p
            simp [bad, emitConstraint, hr, List.append_assoc]
        · simp [bad]
  · rw [dite_eq_right hb]
    cases h : TimeModelSpec.readUnary a.rest with
    | none => simp [finishedScan, TimeModelSpec.readConstraint, TimeModelSpec.readIndex, h]
    | some p =>
      obtain ⟨j, tail⟩ := p
      rw [h, ht] at htake
      simp only [Option.getD_some, Prod.mk.injEq] at htake
      obtain ⟨rfl, rfl⟩ := htake
      simp [finishedScan, TimeModelSpec.readConstraint, TimeModelSpec.readIndex, h, hb]


private theorem finishedScan_none {a : TranslationScan} :
    finishedScan a = none ↔ a.mistakes ≠ [] := by
  by_cases h : a.mistakes = [] <;> simp [finishedScan, h]

private theorem finishedScan_some {a b : TranslationScan} :
    finishedScan a = some b ↔ a.mistakes = [] ∧ a = b := by
  by_cases h : a.mistakes = [] <;> simp [finishedScan, h]

private theorem scanRelations_parse {L : Signature} (e : SymbolEnumeration L)
    (route : L.Symbol → RelationRoute) (arity : ∀ s, (route s).arity = L.arity s)
    (offset n m : Nat) (a : TranslationScan) :
    finishedScan (scanRelations offset n (routeList e route) m a) =
      if a.mistakes = [] then (TimeModelSpec.readList (TimeModelSpec.readConstraint e n) m a.rest).map
        (fun (cs, rest) => { cs.foldl (emitConstraint offset route) a with rest := rest })
      else none := by
  have keep (b : TranslationScan) (cs : List (Constraint L n)) (rest f : Word) :
      ({ cs.foldl (emitConstraint offset route) { b with rest := f } with rest := rest } :
        TranslationScan) =
      { cs.foldl (emitConstraint offset route) b with rest := rest } := by
    induction cs generalizing b with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.foldl_cons]
      have he : emitConstraint offset route { b with rest := f } c =
          { emitConstraint offset route b c with rest := f } := by
        unfold emitConstraint
        cases route c.1 <;> rfl
      rw [he, ih]
  induction m generalizing a with
  | zero => cases a; rfl
  | succ m ih =>
    simp only [scanRelations]
    rw [ih]
    have one := scanRelation_parse e route arity offset n a
    let z := scanRelation offset n (routeList e route) a
    change (if z.mistakes = [] then _ else _) = _
    by_cases ha : a.mistakes = []
    · rw [ite_eq_left ha] at one ⊢
      cases hp : TimeModelSpec.readConstraint e n a.rest with
      | none =>
        have hz : z.mistakes ≠ [] := finishedScan_none.mp (by simpa only [hp, Option.map_none] using one)
        rw [ite_eq_right hz]
        simp [TimeModelSpec.readList, hp]
      | some p =>
        obtain ⟨c, rest⟩ := p
        have co := finishedScan_some.mp (show finishedScan z = some
          { emitConstraint offset route a c with rest := rest } by simpa only [hp, Option.map_some] using one)
        let b := emitConstraint offset route a c
        rw [ite_eq_left co.1]
        rw [show scanRelation offset n (routeList e route) a = { b with rest := rest } from co.2]
        simp only [TimeModelSpec.readList, hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        cases TimeModelSpec.readList (TimeModelSpec.readConstraint e n) m rest with
        | none => rfl
        | some p =>
          obtain ⟨cs, tail⟩ := p
          simpa [b] using keep b cs tail rest
    · have hz : z.mistakes ≠ [] := finishedScan_none.mp (by simpa only [ha, ite_false] using one)
      simp only [ha, hz, ite_false]


private def renderScan (offset n : Nat) (includeEqualities : Bool) (r : TranslationScan) : Word :=
  let ordinary := [true] ++ unary (offset + n) ++ unary r.ordinaryCount ++ r.reversedOrdinary.reverse
  if includeEqualities then
    unary r.equalityCount ++ r.reversedEqualities.reverse ++ ordinary
  else ordinary

private def initialScan (diagramCount : Nat) (diagramCode : Word) : TranslationScan :=
  ⟨[], [], diagramCount, 0, diagramCode.reverse, []⟩

private theorem translation_eq_decode {L : Signature} (e : SymbolEnumeration L)
    (route : L.Symbol → RelationRoute) (arity : ∀ s, (route s).arity = L.arity s)
    (offset diagramCount : Nat) (diagramCode : Word) (includeEqualities : Bool) (w : Word) :
    translation offset diagramCount diagramCode (routeList e route) includeEqualities w =
      match decodeInstance e w with
      | none => []
      | some I => renderScan offset I.numVars includeEqualities
          (I.constraints.foldl (emitConstraint offset route) (initialScan diagramCount diagramCode)) := by
  let n := StackProgram.takeNumber w.tail
  let m := StackProgram.takeNumber n.2
  let bad := if w.head? == some true then [] else [true]
  let a := { initialScan diagramCount diagramCode with
    rest := m.2
    mistakes := fieldErrors n.2 (fieldErrors w.tail bad) }
  let result := scanRelations offset n.1 (routeList e route) m.1 a
  let render (n : Nat) (q : Option TranslationScan) : Word :=
    match q with
    | none => []
    | some r => if r.rest = [] then renderScan offset n includeEqualities r else []
  have hr : translation offset diagramCount diagramCode (routeList e route) includeEqualities w =
      render n.1 (finishedScan result) := by
    have e₁ : StackProgram.takeNumber w.tail = (n.1, n.2) := (Prod.eta _).symm
    have e₂ : StackProgram.takeNumber n.2 = (m.1, m.2) := (Prod.eta _).symm
    unfold translation
    rw [e₁]
    dsimp only
    rw [e₂]
    change (if result.rest.isEmpty && result.mistakes.isEmpty then
      renderScan offset n.1 includeEqualities result else []) = _
    by_cases hb : result.mistakes = []
    · by_cases he : result.rest = []
      · simp [finishedScan, render, hb, he]
      · have hr : result.rest.isEmpty = false := by cases hq : result.rest <;> simp_all
        simp [finishedScan, render, hb, he, hr]
    · have hr : result.mistakes.isEmpty = false := by cases hq : result.mistakes <;> simp_all
      simp [finishedScan, render, hb, hr]
  rw [hr]
  unfold result
  rw [scanRelations_parse e route arity]
  have ha : a.mistakes = [] ↔ (TimeModelSpec.readUnary n.2).isSome ∧
      (TimeModelSpec.readUnary w.tail).isSome ∧ bad = [] := by
    change fieldErrors n.2 (fieldErrors w.tail bad) = [] ↔ _
    rw [fieldErrors_empty_iff, fieldErrors_empty_iff]
  simp only [show a.rest = m.2 from rfl, ha]
  cases w with
  | nil => rfl
  | cons bit w =>
    cases bit with
    | false =>
      have hb : bad ≠ [] := by simp [bad]
      simp [hb, render, TimeModelSpec.decodeInstance, decodeInstance]
    | true =>
      cases hn : TimeModelSpec.readUnary w with
      | none =>
        have h : TimeModelSpec.readUnary (true :: w).tail = none := hn
        simp [hn, render, TimeModelSpec.decodeInstance, decodeInstance]
      | some p =>
        obtain ⟨nv, rest⟩ := p
        have hn' : n = (nv, rest) := by
          simp [n, StackProgram.takeNumber_eq_readUnary, hn]
        have eq : n.2 = rest := congrArg Prod.snd hn'
        cases hm : TimeModelSpec.readUnary rest with
        | none =>
          have h : TimeModelSpec.readUnary (true :: w).tail = some (nv, rest) := hn
          simp [eq, hm, hn, render, TimeModelSpec.decodeInstance, decodeInstance]
        | some p =>
          obtain ⟨mc, body⟩ := p
          have hm' : m = (mc, body) := by
            simp [m, eq, StackProgram.takeNumber_eq_readUnary, hm]
          have h : TimeModelSpec.readUnary (true :: w).tail = some (nv, rest) := hn
          have b : bad = [] := by simp [bad]
          have nval : n.1 = nv := congrArg Prod.fst hn'
          subst nv
          have mval : m.1 = mc := congrArg Prod.fst hm'
          have mrest : m.2 = body := congrArg Prod.snd hm'
          simp only [mval, mrest, eq, h, hn, hm, b, Option.isSome_some, and_self, ite_true,
            decodeInstance, TimeModelSpec.decodeInstance]
          cases hs : TimeModelSpec.readList (TimeModelSpec.readConstraint e n.1) mc body with
          | none => rfl
          | some p =>
            obtain ⟨cs, tail⟩ := p
            cases tail with
            | nil =>
              have eA : a = { initialScan diagramCount diagramCode with rest := body } := by
                simp [a, hm', eq, hm, hn, b, fieldErrors, initialScan]
              have forgetRest (cs : List (Constraint L n.1)) (b : TranslationScan) (q : Word) :
                  renderScan offset n.1 includeEqualities
                    (cs.foldl (emitConstraint offset route) { b with rest := q }) =
                  renderScan offset n.1 includeEqualities (cs.foldl (emitConstraint offset route) b) := by
                induction cs generalizing b with
                | nil => rfl
                | cons c cs ih =>
                  simp only [List.foldl_cons]
                  have eC : emitConstraint offset route { b with rest := q } c =
                      { emitConstraint offset route b c with rest := q } := by
                    unfold emitConstraint
                    cases route c.1 <;> rfl
                  rw [eC, ih]
              simpa [hs, render, eA, renderScan] using forgetRest cs (initialScan diagramCount diagramCode) body
            | cons b tail => simp [render]


private def ordinaryBlock {L : Signature} {n : Nat} (offset : Nat) (route : L.Symbol → RelationRoute)
    (c : Constraint L n) : Option Word :=
  match route c.1 with
  | .ordinary code _ => some (unary code ++ encodeCoordinates offset c.2)
  | .pinned _ => none

private def equalityBlock {L : Signature} {n : Nat} (offset : Nat) (route : L.Symbol → RelationRoute)
    (c : Constraint L n) : Option Word :=
  match route c.1 with
  | .ordinary _ _ => none
  | .pinned anchor => some (encodeCoordinates offset c.2 ++ unary anchor)

private theorem fold_emitConstraint {L : Signature} {n : Nat}
    (offset : Nat) (route : L.Symbol → RelationRoute)
    (constraints : List (Constraint L n)) (a : TranslationScan) :
    constraints.foldl (emitConstraint offset route) a =
      { a with
        ordinaryCount := a.ordinaryCount + (constraints.filterMap (ordinaryBlock offset route)).length
        equalityCount := a.equalityCount + (constraints.filterMap (equalityBlock offset route)).length
        reversedOrdinary := (constraints.filterMap (ordinaryBlock offset route)).flatten.reverse ++
          a.reversedOrdinary
        reversedEqualities := (constraints.filterMap (equalityBlock offset route)).flatten.reverse ++
          a.reversedEqualities } := by
  induction constraints generalizing a with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    cases hh : route c.1 with
    | ordinary code k =>
      simp [emitConstraint, ordinaryBlock, equalityBlock, hh, List.reverse_append,
        List.append_assoc, Nat.add_assoc, Nat.add_comm 1]
    | pinned anchor =>
      simp [emitConstraint, ordinaryBlock, equalityBlock, hh, List.reverse_append,
        List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem render_fold {L : Signature} {n : Nat}
    (offset diagramCount : Nat) (diagramCode : Word) (route : L.Symbol → RelationRoute)
    (cs : List (Constraint L n)) (includeEqualities : Bool) :
    let bs := cs.filterMap (ordinaryBlock offset route)
    let es := cs.filterMap (equalityBlock offset route)
    let ordinary := [true] ++ unary (offset + n) ++ unary (diagramCount + bs.length) ++
      diagramCode ++ bs.flatten
    renderScan offset n includeEqualities (cs.foldl (emitConstraint offset route)
      (initialScan diagramCount diagramCode)) =
      if includeEqualities then unary es.length ++ es.flatten ++ ordinary else ordinary := by
  rw [fold_emitConstraint]
  cases includeEqualities <;>
    simp [renderScan, initialScan, List.reverse_append, List.append_assoc]

end WordMachine

section InstanceEncoding

open TimeModelSpec (Word unary encodeConstraint)

variable {L : Signature.{u}} (C : Template.{u, v} L)

private def inclusionRoute (ePin : SymbolEnumeration (pinSignature C)) (s : L.Symbol) : RelationRoute :=
  .ordinary (ePin (.inl s)).val (L.arity s)

private def removalRoute (e : SymbolEnumeration L) (enumerate : C.Carrier ≃ Fin (Anchors C)) :
    (pinSignature C).Symbol → RelationRoute
  | .inl s => .ordinary (e s).val (L.arity s)
  | .inr c => .pinned (enumerate c).val

private theorem removalRoute_arity (e : SymbolEnumeration L)
    (enumerate : C.Carrier ≃ Fin (Anchors C)) (s : (pinSignature C).Symbol) :
    (removalRoute C e enumerate s).arity = (pinSignature C).arity s := by cases s <;> rfl

private noncomputable def diagramWord (e : SymbolEnumeration L)
    (enumerate : C.Carrier ≃ Fin (Anchors C)) :=
  (diagram C enumerate 0).flatMap (encodeConstraint e)

private theorem diagram_encoding (e : SymbolEnumeration L) (enumerate : C.Carrier ≃ Fin (Anchors C))
    (n : Nat) :
    (diagram C enumerate n).length = (diagram C enumerate 0).length ∧
    (diagram C enumerate n).flatMap (encodeConstraint e) = diagramWord C e enumerate := by
  classical
  unfold diagramWord diagram
  let all : List (Σ s : L.Symbol, Fin (L.arity s) → C.Carrier) := Finset.univ.toList
  change (all.filterMap _).length = (all.filterMap _).length ∧
    (all.filterMap _).flatMap _ = (all.filterMap _).flatMap _
  induction all with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨s, t⟩ := p
    by_cases h : t ∈ C.Rel s
    · have code : encodeConstraint e (atom C (n := n) enumerate s t) =
          encodeConstraint e (atom C (n := 0) enumerate s t) := by
        simp only [encodeConstraint, atom, List.flatMap_def, List.map_ofFn, Function.comp_def]
        rfl
      simp [h, code, ih.1, ih.2]
    · simpa only [List.filterMap_cons, ite_eq_right h] using ih

private theorem include_word (e : SymbolEnumeration L) (ePin : SymbolEnumeration (pinSignature C))
    (w : Word) :
    translation 0 0 [] (routeList e (inclusionRoute C ePin)) false w =
      match decodeInstance e w with
      | none => []
      | some I => encodeInstance ePin (includeInstance C I) := by
  rw [translation_eq_decode e (inclusionRoute C ePin) (fun _ => rfl)]
  cases decodeInstance e w with
  | none => rfl
  | some I =>
    dsimp only
    rw [render_fold]
    have base (c : Constraint L I.numVars) :
        ordinaryBlock 0 (inclusionRoute C ePin) c =
          some (encodeConstraint ePin (includeConstraint C c)) := by
      simp only [ordinaryBlock, inclusionRoute, includeConstraint, encodeConstraint,
        encodeCoordinates, Nat.zero_add]
      rfl
    simp [base, List.filterMap_eq_map', TimeModelSpec.encodeInstance, includeInstance,
      List.flatMap_def, Function.comp_def]

private theorem remove_word (e : SymbolEnumeration L) (ePin : SymbolEnumeration (pinSignature C))
    (enumerate : C.Carrier ≃ Fin (Anchors C)) (w : Word) :
    translation (Anchors C) (diagram C enumerate 0).length (diagramWord C e enumerate)
      (routeList ePin (removalRoute C e enumerate)) true w =
      match decodeInstance ePin w with
      | none => []
      | some I => EqualityEliminationSpec.encode e (withAnchors C enumerate I) := by
  rw [translation_eq_decode ePin (removalRoute C e enumerate) (removalRoute_arity C e enumerate)]
  cases decodeInstance ePin w with
  | none => rfl
  | some I =>
    dsimp only
    rw [render_fold]
    have d := diagram_encoding C e enumerate I.numVars
    have base (c : Constraint (pinSignature C) I.numVars) :
        ordinaryBlock (Anchors C) (removalRoute C e enumerate) c =
          (baseConstraint C c).map (encodeConstraint e) := by
      obtain ⟨s, t⟩ := c
      cases s with
      | inl s =>
        simp only [ordinaryBlock, removalRoute, baseConstraint, Option.map_some,
          encodeConstraint, encodeCoordinates, List.flatMap_def, List.map_ofFn, Function.comp_def]
        rfl
      | inr c => rfl
    have pin (c : Constraint (pinSignature C) I.numVars) :
        equalityBlock (Anchors C) (removalRoute C e enumerate) c =
          (pinEquality C enumerate c).map (fun p => unary p.1.val ++ unary p.2.val) := by
      obtain ⟨s, t⟩ := c
      cases s with
      | inl s => rfl
      | inr c =>
        change Fin 1 → Fin I.numVars at t
        change (some (encodeCoordinates (Anchors C) (k := 1) t ++ unary (enumerate c).val)) =
          some (unary (Anchors C + (t (0 : Fin 1)).val) ++ unary (enumerate c).val)
        change some ((List.ofFn (n := 1) t).flatMap (fun i => unary (Anchors C + i.val)) ++ _) = _
        rw [List.ofFn_succ]
        simp
    have dWord : ((diagram C enumerate I.numVars).map (encodeConstraint e)).flatten =
        diagramWord C e enumerate := d.2
    simp [base, pin, ← List.map_filterMap, d.1, dWord, EqualityEliminationSpec.encode,
      TimeModelSpec.encodeInstance, withAnchors, List.flatMap_def, List.append_assoc]

end InstanceEncoding

section EqualityPass

open StackProgram
open scoped StackProgram
open TimeModelSpec (Word)

private def moveOutputToInput : Program :=
  reverseOnto destination reverseEdges ;;ₛ reverseOnto reverseEdges source

private theorem moveOutputToInput_exec (w : Word) :
    ExecutesWithin moveOutputToInput (output w) (input w) (4 * w.length + 2) := by
  let s := output w
  let t := put (put s destination []) reverseEdges w.reverse
  have ss : s source = [] := by simp [s, output, source]
  have sd : s destination = w := by simp [s, output, destination]
  have se : s reverseEdges = [] := by simp [s, output, reverseEdges]
  have h₁ : Executes (reverseOnto destination reverseEdges) s t (2 * w.length + 1) := by
    have h := reverseOnto_exec (src := destination) (dst := reverseEdges) (by decide) s
    simpa only [sd, se, List.append_nil, t] using h
  have tRev : t reverseEdges = w.reverse := by simp [t]
  have tSrc : t source = [] := by simp (disch := decide) [t, ss]
  have emptyMem : put t reverseEdges [] = input [] := by
    simp only [t, putTwice]
    have u : put s destination [] = input [] := by
      funext j
      by_cases hj : j = destination
      · subst j; simp [destination, input]
      · simp [s, output, input, destination, hj]
    rw [u, putEmpty]
    simp [input, reverseEdges]
  have h₂ := reverseOnto_exec (src := reverseEdges) (dst := source) (by decide) t
  change Executes _ t (put (put t reverseEdges []) source ((t reverseEdges).reverse ++ t source)) _ at h₂
  simp only [tRev, tSrc, List.reverse_reverse, List.append_nil, List.length_reverse, emptyMem] at h₂
  have hIn : put (input []) source w = input w := by exact putTwice _ _ _ _
  rw [hIn] at h₂
  exact (h₁.within.seq h₂.within).weaken (by omega)

private def runEqualityPass (arities : List Nat) : Program :=
  .branch (.nonempty destination)
    (moveOutputToInput ;;ₛ EqualityClassMachine.classStage ;;ₛ EqualityScopeMachine.program arities)
    noAction

private def equalityPass (arities : List Nat) (w : Word) : Word :=
  if w = [] then [] else EqualityWordSemantics.transform arities w

private theorem equalityPass_exec (arities : List Nat) :
    ∃ q : Polynomial Nat, ∀ w,
      ExecutesWithin (runEqualityPass arities) (output w) (output (equalityPass arities w))
        (q.eval w.length) := by
  obtain ⟨scopeBound, scopes⟩ := EqualityScopeMachine.executes arities
  refine ⟨EqualityClassMachineSpec.timeBound + scopeBound +
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 3), ?_⟩
  intro w
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  by_cases he : w = []
  · subst w
    have skipEmpty : (output []) skip = [] := by decide
    have r : Executes noAction (output []) (output []) 1 := by
      have r := Executes.operation (.pop skip) (output [])
      change Executes noAction _ (put (output []) skip ((output []) skip).tail) 1 at r
      simpa only [skipEmpty, List.tail_nil, putEmpty _ _ skipEmpty] using r
    have hr : (Test.nonempty destination).run (output []) = false := by rfl
    simp only [equalityPass, ite_true]
    exact (ExecutesWithin.no (p := moveOutputToInput ;;ₛ EqualityClassMachine.classStage ;;ₛ
      EqualityScopeMachine.program arities) hr r.within).weaken (by omega)
  · have hr : (Test.nonempty destination).run (output w) = true := by
      cases w <;> simp_all [Test.run, Test.reg, Test.accept, output, destination]
    let p := EqualityWordSemantics.readPrefix w
    let labels := EqualityWordSemantics.labels p.numVars p.edges
    let reps := EqualityWordSemantics.representatives labels
    have classRun := EqualityClassMachine.classStage_exec w
    obtain ⟨restBound, tableLen, tableBound, valuesBound, repsBound, repsMember, _, _⟩ :=
      EqualityClassMachine.classStage_sizes w
    have hval : ∀ x ∈ labels, x ≤ w.length := fun x hx =>
      (valuesBound x hx).le.trans (tableLen ▸ tableBound)
    have scan := scopes w.length p.rest labels reps restBound tableBound
      (repsBound.trans tableBound) hval (fun x hx => hval x (repsMember x hx))
    rw [equalityPass, ite_eq_right he]
    exact (ExecutesWithin.yes (q := noAction) hr
      ((moveOutputToInput_exec w).seq (classRun.seq scan))).weaken (by omega)

private theorem eval_monotone (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp hab) (hq hab)
  | monomial n c =>
    intro a b hab
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

private theorem translationWithElimination_time (offset diagramCount : Nat) (diagramCode : Word)
    (routes : List RelationRoute) (arities : List Nat) :
    polyTime id id (fun w => equalityPass arities (translation offset diagramCount diagramCode routes true w)) := by
  obtain ⟨q, runFirst⟩ := translation_exec offset diagramCount diagramCode routes true
  obtain ⟨r, runSecond⟩ := equalityPass_exec arities
  refine polyTime_of_execution
    (translateWord offset diagramCount diagramCode routes true ;;ₛ runEqualityPass arities)
    _ (q + r.comp q) ?_
  intro w
  let t := translation offset diagramCount diagramCode routes true w
  have run := runFirst w
  have ht : t.length ≤ q.eval w.length := by
    have h := boundedRegisterLength run destination
    simpa [t, output, input, destination] using h
  rw [Polynomial.eval_add, Polynomial.eval_comp]
  exact run.seq ((runSecond t).weaken (eval_monotone r ht))

end EqualityPass

/-- Add the original constraints to the signature with pins, preserving their scopes. -/
theorem addPinSignature : SingletonPinsSpec.AddPinSignature.{u, v} := by
  intro L C e ePin
  let routes := routeList e (inclusionRoute C ePin)
  let f := translation 0 0 [] routes false
  obtain ⟨q, run⟩ := translation_exec 0 0 [] routes false
  refine reductionOfTranslation (pinExpansion C) e ePin (includeInstance C)
    (fun I => (includeInstance_iff C I).symm) f (StackProgram.polyTime_of_execution _ _ q run) ?_ ?_
  · intro I
    change translation 0 0 [] routes false (encodeInstance e I) = _
    rw [include_word C e ePin, decodeInstance_encode]
  · intro w h
    change translation 0 0 [] routes false w = _
    rw [include_word C e ePin, h]

open private transform_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityElimination in
/-- Reduce the pinned CSP over a core to the original CSP by enforcing the
positive atomic diagram on anchors and eliminating the pin equalities. -/
theorem removePins : SingletonPinsSpec.RemovePins.{u, v} := by
  intro L C e ePin core
  let enumerate := Fintype.equivFin C.Carrier
  let routes := routeList ePin (removalRoute C e enumerate)
  let size := (diagram C enumerate 0).length
  let code := diagramWord C e enumerate
  let arities := EqualityWordSemantics.arityTable e
  let f := fun w => equalityPass arities (translation (Anchors C) size code routes true w)
  let translate := fun I => EqualityEliminationSpec.eliminate (withAnchors C enumerate I)
  refine reductionOfTranslation C ePin e translate
    (fun I => (withAnchors_iff C core enumerate I).symm) f
    (translationWithElimination_time (Anchors C) size code routes arities) ?_ ?_
  · intro I
    change equalityPass arities (translation (Anchors C) size code routes true (encodeInstance ePin I)) = _
    rw [remove_word C e ePin enumerate, decodeInstance_encode]
    have nonempty : EqualityEliminationSpec.encode e (withAnchors C enumerate I) ≠ [] := by
      simp [EqualityEliminationSpec.encode, TimeModelSpec.unary, List.append_assoc]
    rw [equalityPass, ite_eq_right nonempty]
    exact transform_encode e (withAnchors C enumerate I)
  · intro w h
    change equalityPass arities (translation (Anchors C) size code routes true w) = []
    rw [remove_word C e ePin enumerate, h]
    rfl

end TopicsUA.CSP.SingletonPins
