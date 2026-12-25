import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Queries
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Simulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Encoding
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Inductions

namespace JointGeometry.CounterEncoding

open Specs.JointGeometry
open Specs.JointGeometry.CounterWords Specs.JointGeometry.CounterQueries
open Specs.JointGeometry.WordDefs (Word length Step Path Joined)
open Specs.JointGeometry.BinaryModel (ReplacementInput WordData)
open JointGeometry.CounterMachine (Program Instruction)

open private length_add length_letter length_lift from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Tagged

noncomputable section

abbrev Represents {Q : Type} [Finite Q] (r : ℕ) (P : Program Q) (a : ReplacementInput) : Prop :=
  Specs.JointGeometry.CounterEncoding.Represents r P a

private theorem privatePort_length {Q : Type} (r : ℕ) (q : Q) (side : Bool)
    (t : Fin 2) (i : Fin 3) : length (privatePort (r := r) q side t i) = 3 := by
  change JointGeometry.Word.length
    (Amplifier.letter (controlLetter (.inr (q, side))) +
      (Amplifier.endpoint r t (counterIndex i) 0).embDomain amp) = 3
  rw [length_add, length_letter, length_lift]
  unfold Amplifier.endpoint
  rw [add_zero, length_add, length_letter, length_letter]

private theorem instruction_size {Q : Type} (r : ℕ) (q : Q) (i : Option (Instruction Q)) :
    (instructionRules r q i).length ≤ 4 ∧
      ∀ v ∈ instructionRules r q i, length v.1 ≤ 5 ∧ length v.2 ≤ 5 := by
  cases i with
  | none => simp [instructionRules]
  | some i =>
    cases i <;>
      simp [instructionRules, ordinaryRule, zeroRules, privatePort_length, length_add, length_letter]

private theorem chain_size {Q : Type} [Finite Q] (r : ℕ) (P : Program Q) (b : Bool)
    (i : Fin 3) :
    ∀ v ∈ chainLinks r P b i, length v.1 ≤ 5 ∧ length v.2 ≤ 5 := by
  simp [chainLinks, privatePort_length, length_letter]

private theorem sumEnumeration_perm {Q R : Type} [Fintype Q] [Fintype R]
    (t : List (Q ⊕ R)) (ht : t.Nodup) (hall : ∀ q, q ∈ t) :
    t.Perm ((Finset.univ.toList : List Q).map Sum.inl ++
      (Finset.univ.toList : List R).map Sum.inr) := by
  apply (List.perm_ext_iff_of_nodup ht ?_).mpr
  · intro x
    cases x <;> simp [hall]
  · rw [List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
    simp

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ k) :
    (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem querySize : Specs.JointGeometry.CounterEncoding.QuerySize := by
  intro Q inst r P
  classical
  have cardSize : Fintype.card (QueryAlphabet r Q) =
      10 * (r + 1) + 3 * (Fintype.card Q + 6) + 3 := by
    change Fintype.card (Amplifier.TaggedAlphabet r ⊕
      (((Q ⊕ (Bool × Fin 3)) ⊕ ((Q ⊕ (Bool × Fin 3)) × Bool)) ⊕ Fin 3)) = _
    simp
    omega
  refine ⟨cardSize, ?_, ?_, fun b => length_letter _ _⟩
  · let enum := Fintype.ofFinite (State Q)
    let t : List (State Q) := @Finset.toList _ (@Finset.univ _ enum)
    let f := fun (q : State Q) => instructionRules r q ((extendedProgram P).instruction q)
    have hp := (sumEnumeration_perm t (Finset.nodup_toList _) (fun q => by simp [t])).flatMap_right f
    have hr : (programRules r (extendedProgram P)).length ≤ 4 * Fintype.card Q := by
      change (t.flatMap f).length ≤ _
      rw [hp.length_eq, List.flatMap_append, List.flatMap_map, List.flatMap_map, List.length_append]
      have hz : ((Finset.univ.toList : List (Bool × Fin 3)).flatMap (fun q => f (Sum.inr q))).length = 0 := by
        simp [f, extendedProgram, instructionRules]
      rw [hz, Nat.add_zero]
      have h := flatMap_length_le (Finset.univ.toList : List Q) (f ∘ Sum.inl) 4
        (fun q _ => (instruction_size r _ _).1)
      simpa using h
    simp only [queryRules, rules, amplifierRules, Specs.JointGeometry.Amplifier.liftRules, List.length_append,
      List.length_map, JointGeometry.Amplifier.taggedRules_length, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, chainLinks, List.length_cons, List.length_nil] at *
    omega
  · intro v hv
    simp only [queryRules, rules, amplifierRules, Specs.JointGeometry.Amplifier.liftRules, List.mem_append,
      List.mem_map, List.mem_flatMap] at hv
    rcases hv with (⟨w, hw, rfl⟩ | hw) | ⟨b, _, i, _, hw⟩
    · simpa only [length_lift] using (JointGeometry.Amplifier.taggedSizeBounds r).2.2 w hw
    · obtain ⟨q, _, h⟩ := List.mem_flatMap.mp hw
      exact (instruction_size r q _).2 v h
    · exact chain_size r P b i v hw

private theorem step_rename {α β : Type} (e : Word α ≃+ Word β)
    {rs : List (Word α × Word α)} {ss : List (Word β × Word β)}
    (h : ss.Perm (rs.map fun (u,v) => (e u, e v))) (a b : Word α) :
    Step ss (e a) (e b) ↔ Step rs a b := by
  constructor
  · rintro ⟨v, hv, w, hw⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (h.mem_iff.mp hv)
    refine ⟨u, hu, e.symm w, ?_⟩
    apply Or.imp _ _ hw
    all_goals
      rintro ⟨h₁, h₂⟩
      exact ⟨e.injective (by rw [map_add, e.apply_symm_apply]; exact h₁),
        e.injective (by rw [map_add, e.apply_symm_apply]; exact h₂)⟩
  · rintro ⟨v, hv, w, hw⟩
    refine ⟨(e v.1, e v.2), h.mem_iff.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩), e w, ?_⟩
    exact hw.imp
      (fun ⟨h₁,h₂⟩ => ⟨by rw [h₁, map_add], by rw [h₂, map_add]⟩)
      (fun ⟨h₁,h₂⟩ => ⟨by rw [h₁, map_add], by rw [h₂, map_add]⟩)

private theorem joined_rename {α β : Type} (e : Word α ≃+ Word β)
    {rs : List (Word α × Word α)} {ss : List (Word β × Word β)}
    (h : ss.Perm (rs.map fun (u,v) => (e u, e v))) (a b : Word α) :
    Joined ss (e a) (e b) ↔ Joined rs a b := by
  constructor
  · rintro ⟨l, ha, hb, hl⟩
    have hf (x y : Word β) : Step ss x y → Step rs (e.symm x) (e.symm y) := by
      intro hs
      apply (step_rename e h _ _).mp
      simpa
    exact ⟨l.map e.symm, by simp [ha], by simp [hb], List.isChain_map_of_isChain _ hf hl⟩
  · rintro ⟨l, ha, hb, hl⟩
    exact ⟨l.map e, by simp [ha], by simp [hb],
      List.isChain_map_of_isChain _ (fun a b => (step_rename e h a b).mpr) hl⟩

theorem renamingCorrect : Specs.JointGeometry.CounterEncoding.RenamingCorrect := by
  intro Q _ r P a h
  obtain ⟨e, hr, hl, hs⟩ := h
  change Joined a.ruleValues a.left.value a.right.value ↔ _
  rw [hl, hs]
  simpa only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.embDomain_eq_mapDomain, Equiv.toEmbedding, Function.Embedding.coeFn_mk] using
    (joined_rename (Finsupp.domCongr e)
      (by simpa only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
        Finsupp.embDomain_eq_mapDomain, Equiv.toEmbedding, Function.Embedding.coeFn_mk] using hr)
      (queryWord r false) (queryWord r true))

section RuleData

open Specs.JointGeometry.Amplifier
open Specs.JointGeometry.BinaryModel

private abbrev LetterRecords (L : Type) := List (L × ℕ)
private abbrev RuleRecords (L : Type) := LetterRecords L × LetterRecords L

private abbrev RuleData (n : ℕ) := WordData n × WordData n

private abbrev ruleValue {n : ℕ} (v : RuleData n) : Word (Fin n) × Word (Fin n) :=
  (v.1.value, v.2.value)

private theorem value_append {n : ℕ} (u v : WordData n) :
    (u ++ v : WordData n).value = u.value + v.value := by
  simp [WordData.value, List.sum_append]

private abbrev symbol {n : ℕ} (i : Fin n) : WordData n := [(i, 1)]

private theorem value_symbol {n : ℕ} (i : Fin n) :
    (symbol i).value = Finsupp.single i 1 := by simp [WordData.value]

private abbrev drawLetter {α : Type} {n : ℕ} (name : α → Fin n) (a : α) :
    Word (Fin n) := Finsupp.mapDomain name (letter a)

private abbrev renameRule {α : Type} {n : ℕ} (name : α → Fin n) (v : Word α × Word α) :
    Word (Fin n) × Word (Fin n) :=
  (Finsupp.mapDomain name v.1, Finsupp.mapDomain name v.2)

private theorem mapDomain_lift {α β : Type} {n : ℕ}
    (name : β → Fin n) (e : α ↪ β) (u : Word α) :
    Finsupp.mapDomain name (u.embDomain e) = Finsupp.mapDomain (name ∘ e) u := by
  rw [Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_comp]

private def baseData {n : ℕ} (name : TaggedAlphabet 0 → Fin n) : List (RuleData n) :=
  List.ofFn fun i : Fin 4 =>
    ([(name (taggedTop 0 s), 1), (name (taggedTop 0 (c i)), 1)],
      [(name (taggedTop 0 f), 1), (name (taggedTop 0 (c i)), 1),
        (name (taggedTop 0 (b i)), 2)])

private theorem baseData_values {n : ℕ} (name : TaggedAlphabet 0 → Fin n) :
    (baseData name).map ruleValue = baseRules.map (renameRule name) := by
  simp [baseData, baseRules, WordData.value, renameRule,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_assoc]

private def linkData {n : ℕ} (lower : LevelLetter → Fin n) (S F : Fin n) :
    List (RuleData n) :=
  let sc := fun i => [(lower s, 1), (lower (c i), 1)]
  let fc := fun i => [(lower f, 1), (lower (c i), 1)]
  [(symbol S, sc 0), (fc 0, sc 1),
    (fc 1 ++ symbol (lower (b 0)), fc 2 ++ symbol (lower (b 3))),
    (sc 2, sc 1), (sc 2, fc 3), (sc 3, symbol F)]

private theorem linkData_values {α : Type} {n : ℕ} (name : α → Fin n)
    (lower : LevelLetter → α) (S F : α) :
    (linkData (name ∘ lower) (name S) (name F)).map ruleValue =
      (linkRules lower S F).map (renameRule name) := by
  simp [linkData, linkRules, WordData.value, renameRule, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, add_assoc]

private def topData {n : ℕ} (r : ℕ) (name : TaggedAlphabet (r+1) → Fin n) :
    List (RuleData n) :=
  let lower := fun a => name (taggedLower r (taggedTop r a))
  let upper := fun a => name (taggedTop (r+1) a)
  linkData lower (upper s) (upper f) ++
    List.ofFn fun i : Fin 4 =>
      let context := [(lower f, 1), (lower (c 1), 1), (upper (c i), 1)]
      (context ++ symbol (lower (b 1)),
        context ++ [(upper (b i), 1), (lower (b 2), 1)])

private theorem topData_values {n : ℕ} (r : ℕ) (name : TaggedAlphabet (r+1) → Fin n) :
    (topData r name).map ruleValue = (taggedTopRules r).map (renameRule name) := by
  simp only [topData, taggedTopRules, List.map_append]
  let lower := fun a => taggedLower r (taggedTop r a)
  rw [show (fun a => name (taggedLower r (taggedTop r a))) = name ∘ lower from rfl,
    linkData_values]
  dsimp only [lower]
  simp [ruleValue, WordData.value, renameRule, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, add_assoc]

/-- Emit the base and one template for each successive tagged amplifier level. -/
private def amplifierData {n : ℕ} : (r : ℕ) → (TaggedAlphabet r → Fin n) → List (RuleData n)
  | 0, name => baseData name
  | r+1, name => amplifierData r (name ∘ taggedLower r) ++ topData r name

private theorem amplifierData_values {n : ℕ} (r : ℕ) (name : TaggedAlphabet r → Fin n) :
    (amplifierData r name).map ruleValue = (taggedRules r).map (renameRule name) := by
  induction r with
  | zero => exact baseData_values name
  | succ r ih =>
    simp [amplifierData, Specs.JointGeometry.Amplifier.taggedRules, ih, topData_values,
      Specs.JointGeometry.Amplifier.liftRules, List.map_map, renameRule, mapDomain_lift]

private def ordinaryData {r : ℕ} {Q L : Type} (name : Alphabet r Q → L)
    (q q' : Q) (a b : Alphabet r Q) : RuleRecords L :=
  ([(name (controlLetter (.inl q)), 1), (name a, 1)],
   [(name (controlLetter (.inl q')), 1), (name b, 1)])

private theorem ordinaryData_value {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n)
    (q q' : Q) (a b : Alphabet r Q) :
    ruleValue (ordinaryData name q q' a b) = renameRule name (ordinaryRule q q' a b) := by
  simp [ordinaryData, ordinaryRule, WordData.value, renameRule,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private def privatePortData {r : ℕ} {Q L : Type} (name : Alphabet r Q → L)
    (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3) : LetterRecords L :=
  [(name (controlLetter (.inr (q, side))), 1),
   (name (amp (lowerState r t)), 1),
   (name (amp (taggedTop r (c (counterIndex i)))), 1)]

private theorem privatePortData_value {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n)
    (q : Q) (side : Bool) (t : Fin 2) (i : Fin 3) :
    WordData.value (privatePortData name q side t i) = Finsupp.mapDomain name (privatePort q side t i) := by
  simp only [privatePort, Finsupp.mapDomain_add, Amplifier.endpoint, mapDomain_lift]
  simp [privatePortData, WordData.value, Finsupp.mapDomain_single]

private def controlData {r : ℕ} {Q L : Type} (name : Alphabet r Q → L)
    (q : Q) : LetterRecords L :=
  [(name (controlLetter (.inl q)), 1)]

private theorem controlData_value {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n) (q : Q) :
    WordData.value (controlData name q) = drawLetter name (controlLetter (.inl q)) := by
  simp [controlData, WordData.value, Finsupp.mapDomain_single]

private def instructionData {r : ℕ} {Q L : Type} (name : Alphabet r Q → L) (q : Q) :
    Option (Instruction Q) → List (RuleRecords L)
  | none => []
  | some (.increment i q') => [ordinaryData name q q' (complementLetter i) (counterLetter i)]
  | some (.decrement i q') => [ordinaryData name q q' (counterLetter i) (complementLetter i)]
  | some (.branch i z p) =>
    [ordinaryData name q p (counterLetter i) (counterLetter i),
     (controlData name q, privatePortData name q false 1 i),
     (privatePortData name q false 0 i, privatePortData name q true 0 i),
     (privatePortData name q true 1 i, controlData name z)]

private theorem instructionData_values {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n)
    (q : Q) (i : Option (Instruction Q)) :
    (instructionData name q i).map ruleValue = (instructionRules r q i).map (renameRule name) := by
  cases i with
  | none => rfl
  | some i =>
    cases i <;>
      simp only [instructionData, instructionRules, zeroRules, List.map_cons, List.map_nil,
        ordinaryData_value, Prod.mk.injEq, List.cons.injEq, true_and]
    simp [privatePortData_value, controlData_value]

private def chainData {r : ℕ} {Q L : Type} [Finite Q] (name : QueryAlphabet r Q → L)
    (P : Program Q) (accept : Bool) (i : Fin 3) : List (RuleRecords L) :=
  [(controlData name (chainState accept i), privatePortData name (chainState accept i) false 0 i),
   (privatePortData name (chainState accept i) false 1 i,
      controlData name (nextChainState P accept i))]

private theorem chainData_values {n r : ℕ} {Q : Type} [Finite Q]
    (name : QueryAlphabet r Q → Fin n) (P : Program Q) (accept : Bool) (i : Fin 3) :
    (chainData name P accept i).map ruleValue = (chainLinks r P accept i).map (renameRule name) := by
  simp [chainData, chainLinks, ruleValue, renameRule, privatePortData_value, controlData_value]

private abbrev controls {Q : Type} {k : ℕ} (index : Q ≃ Fin k) : List Q :=
  List.ofFn index.symm

private theorem controls_perm {Q : Type} [Fintype Q] {k : ℕ} (index : Q ≃ Fin k) :
    (Finset.univ.toList : List Q).Perm (controls index) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr
  · intro q
    simp only [Finset.mem_toList, Finset.mem_univ, true_iff]
    exact List.mem_ofFn.mpr ⟨index q, index.symm_apply_apply q⟩
  · rw [show controls index = _ from List.ofFn_eq_map]
    exact (List.nodup_finRange _).map index.symm.injective

/-- Generate the sparse data from a finite numbering of the program states and
a finite numbering of the query alphabet. -/
def queryInput {n r k : ℕ} {Q : Type} [Finite Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q ≃ Fin n) (P : Program Q) : ReplacementInput :=
  { arity := n
    rules := amplifierData r (name ∘ amp) ++
      ((controls index).flatMap fun q =>
        instructionData name (.inl q) ((P.instruction q).map liftInstruction)) ++
      ([false, true].flatMap fun accept =>
        ([0, 1, 2] : List (Fin 3)).flatMap fun i => chainData name P accept i)
    left := controlData name (chainState false 0)
    right := controlData name (chainState true 0) }

private theorem mapped_amplifier_rules {n r : ℕ} {Q : Type}
    (name : Alphabet r Q → Fin n) :
    (amplifierData r (name ∘ amp)).map ruleValue = (amplifierRules r Q).map (renameRule name) := by
  simp only [amplifierRules, Specs.JointGeometry.Amplifier.liftRules, amplifierData_values,
    List.map_map, renameRule, Function.comp_def, mapDomain_lift]

private theorem mapped_program_rules {n r k : ℕ} {Q : Type} [Finite Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q → Fin n) (P : Program Q) :
    (((controls index).flatMap fun q =>
        instructionData name (.inl q) ((P.instruction q).map liftInstruction)).map ruleValue).Perm
      ((programRules r (extendedProgram P)).map (renameRule name)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (State Q) := Fintype.ofFinite (State Q)
  let t : List (State Q) := Finset.univ.toList
  let f := fun q => instructionRules r q ((extendedProgram P).instruction q)
  have hp := (sumEnumeration_perm t (Finset.nodup_toList _) (fun q => by simp [t])).flatMap_right f
  change List.Perm _ ((t.flatMap f).map (renameRule name))
  rw [List.map_flatMap]
  refine (List.Perm.flatMap_left _ (fun q _ => List.Perm.of_eq (instructionData_values name _ _))).trans ?_
  change (((controls index).flatMap fun q => (f (.inl q)).map (renameRule name))).Perm _
  refine ((controls_perm index).symm.flatMap_right _).trans ?_
  refine List.Perm.trans ?_ (hp.symm.map (renameRule name))
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map, List.map_append, List.map_flatMap]
  have hz : (Finset.univ.toList : List (Bool × Fin 3)).flatMap (fun q => f (.inr q)) = [] := by
    simp [f, extendedProgram, instructionRules]
  simp [hz]

theorem queryInput_represents {n r k : ℕ} {Q : Type} [Finite Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q ≃ Fin n) (P : Program Q) :
    Represents r P (queryInput index name P) := by
  refine ⟨name, ?_, ?_, ?_⟩
  · change (_ : List (Word (Fin n) × Word (Fin n))).Perm _
    simp only [queryInput, ReplacementInput.ruleValues, queryRules, rules, List.map_append]
    have he (w : Word (QueryAlphabet r Q)) :
        w.embDomain name.toEmbedding = Finsupp.mapDomain name w :=
      Finsupp.embDomain_eq_mapDomain _ _
    simp only [he]
    rw [mapped_amplifier_rules]
    have hc :
        (([false, true].flatMap fun b =>
          ([0, 1, 2] : List (Fin 3)).flatMap fun i => chainData name P b i).map ruleValue) =
        (([false, true].flatMap fun b =>
          ([0, 1, 2] : List (Fin 3)).flatMap fun i => chainLinks r P b i).map (renameRule name)) := by
      simp only [List.map_flatMap, chainData_values]
    rw [hc]
    exact ((List.Perm.refl _).append (mapped_program_rules index name P)).append (List.Perm.refl _)
  all_goals simp [queryInput, queryWord, controlData_value, Finsupp.embDomain_eq_mapDomain]

private def PositiveWord {n : ℕ} (w : WordData n) : Prop :=
  ∀ a ∈ w, 0 < a.2

private def PositiveRules {n : ℕ} (rules : List (RuleData n)) : Prop :=
  ∀ v ∈ rules, PositiveWord v.1 ∧ PositiveWord v.2

@[simp] private theorem positiveWord_nil (n : ℕ) : PositiveWord ([] : WordData n) := by
  simp [PositiveWord]

@[simp] private theorem positiveWord_cons {n : ℕ} (a : Fin n × ℕ) (w : WordData n) :
    PositiveWord (a :: w) ↔ 0 < a.2 ∧ PositiveWord w := by
  simp [PositiveWord, or_imp, forall_and]

@[simp] private theorem positiveRules_nil (n : ℕ) : PositiveRules ([] : List (RuleData n)) := by
  simp [PositiveRules]

@[simp] private theorem positiveRules_cons {n : ℕ} (v : RuleData n) (vs : List (RuleData n)) :
    PositiveRules (v :: vs) ↔ (PositiveWord v.1 ∧ PositiveWord v.2) ∧ PositiveRules vs := by
  simp [PositiveRules, or_imp, forall_and]
  tauto

@[simp] private theorem positiveRules_append {n : ℕ} (us vs : List (RuleData n)) :
    PositiveRules (us ++ vs) ↔ PositiveRules us ∧ PositiveRules vs := by
  simp [PositiveRules, or_imp, forall_and]
  tauto

private theorem ampData_positive {n r : ℕ} (name : TaggedAlphabet r → Fin n) :
    PositiveRules (amplifierData r name) := by
  induction r with
  | zero => simp [amplifierData, baseData]
  | succ r ih => simp [amplifierData, topData, linkData, ih, symbol]

private theorem instructionData_positive {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n)
    (q : Q) (instr : Option (Instruction Q)) :
    PositiveRules (instructionData name q instr) := by
  cases instr with
  | none => simp [instructionData]
  | some instr =>
    cases instr <;> simp [instructionData, ordinaryData, controlData, privatePortData]

private theorem chainData_positive {n r : ℕ} {Q : Type} [Finite Q]
    (name : QueryAlphabet r Q → Fin n) (P : Program Q) (b : Bool) (i : Fin 3) :
    PositiveRules (chainData name P b i) := by
  simp [chainData, controlData, privatePortData]

private theorem queryInput_positive {n r k : ℕ} {Q : Type} [Finite Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q ≃ Fin n) (P : Program Q) :
    PositiveRules (queryInput index name P).rules ∧
      PositiveWord (queryInput index name P).left ∧ PositiveWord (queryInput index name P).right := by
  refine ⟨?_, by simp [queryInput, controlData], by simp [queryInput, controlData]⟩
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · rcases List.mem_append.mp h with ha | hp
    · exact ampData_positive _ v ha
    · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hp
      exact instructionData_positive _ _ _ v hq
  · obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hb
    exact chainData_positive _ P b i v hi

private theorem wordData_weight {n : ℕ} (w : WordData n) :
    JointGeometry.Word.length w.value = (w.map Prod.snd).sum := by
  induction w with
  | nil => simp [WordData.value, JointGeometry.Word.length, length]
  | cons a w ih =>
    change JointGeometry.Word.length (Finsupp.single a.1 a.2 + WordData.value w) = a.2 + (w.map Prod.snd).sum
    rw [length_add, length_letter, ih]

private theorem records_le_weight {n : ℕ} (w : WordData n) (h : PositiveWord w) :
    w.length ≤ (w.map Prod.snd).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (by simp)
    have hw := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem exponent_le_weight {n : ℕ} {w : WordData n} {a : Fin n × ℕ} (h : a ∈ w) :
    a.2 ≤ (w.map Prod.snd).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.snd) h)

private theorem encodeNat_length_le {a b : ℕ} (h : a ≤ b) :
    (encodeNat a).length ≤ 2 * b.size + 1 := by
  change (JointGeometry.BinaryModel.encodeNat a).length ≤ _
  rw [JointGeometry.BinaryModel.encodeNat_length]
  have := Nat.size_le_size h
  omega

private abbrev sideBitBound (n : ℕ) := 5 * (2 * n.size + 8) + 7

private theorem wordBitBound {n : ℕ} (w : WordData n) (h : PositiveWord w)
    (hd : JointGeometry.Word.length w.value ≤ 5) : (encodeWord w).length ≤ sideBitBound n := by
  have hw := (wordData_weight w).symm.trans_le hd
  have hcount := (records_le_weight w h).trans hw
  have hrecords := flatMap_length_le w (encodePair encodeSymbol encodeNat) (2*n.size+8) (by
    intro a ha
    simp only [encodePair, encodeSymbol, List.length_append]
    have hi := encodeNat_length_le a.1.isLt.le
    have he := encodeNat_length_le ((exponent_le_weight ha).trans hw)
    change (encodeNat a.2).length ≤ 7 at he
    have hs : 5 = Nat.size 5 + 2 := by decide
    have he' : (encodeNat a.2).length ≤ 7 := he
    have he'' : (encodeNat a.2).length ≤ 7 := he'
    omega)
  have hhead := encodeNat_length_le hcount
  have hbody := hrecords.trans (Nat.mul_le_mul_left _ hcount)
  simp only [encodeWord, encodeList, List.length_append]
  change (encodeNat w.length).length + _ ≤ _
  change (encodeNat w.length).length ≤ 7 at hhead
  unfold sideBitBound
  omega


end RuleData

theorem representedInput_size {Q : Type} [Fintype Q] (r : ℕ) (P : Program Q)
    (a : ReplacementInput) (h : Represents r P a) :
    a.HasBoundedSides 5 ∧
      a.arity = 10 * (r + 1) + 3 * (Fintype.card Q + 6) + 3 ∧
      a.rules.length ≤ 4 + 10 * r + 4 * Fintype.card Q + 12 := by
  obtain ⟨e, hr, hl, hs⟩ := h
  obtain ⟨hc, hn, hv, hq⟩ := querySize r P
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hr.mem_iff.mp h)
    simpa only [length_lift] using hv u hu
  · rw [hl]
    exact (length_lift _ _).trans (hq false)
  · rw [hs]
    exact (length_lift _ _).trans (hq true)
  · simpa using (Fintype.card_congr e).symm.trans hc
  · have hlen := hr.length_eq
    simp only [ReplacementInput.ruleValues, List.length_map] at hlen
    exact hlen.trans_le hn

open Specs.JointGeometry.BinaryModel (encodeReplacement encodeNat encodePair encodeWord encodeList) in
/-- Bound the size of the fully framed binary stream using the bit width of a
letter index and the number of rules. -/
theorem queryInput_bitLength {n r k : ℕ} {Q : Type} [Fintype Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q ≃ Fin n) (P : Program Q) :
    let a := queryInput index name P
    (encodeReplacement a).length ≤
      (2 * a.arity.size + 1) + (2 * a.rules.length.size + 1) +
        (a.rules.length + 1) * (2 * (5 * (2 * a.arity.size + 8) + 7)) := by
  let a := queryInput index name P
  obtain ⟨hpos, hleft, hright⟩ := queryInput_positive index name P
  have hb := (representedInput_size r P a (queryInput_represents index name P)).1
  have hbound (v : RuleData a.arity) (hv : v ∈ a.rules) :
      JointGeometry.Word.length v.1.value ≤ 5 ∧
      JointGeometry.Word.length v.2.value ≤ 5 :=
    hb.1 (ruleValue v) (List.mem_map_of_mem hv)
  have hleft' : JointGeometry.Word.length a.left.value ≤ 5 := hb.2.1.trans_le (by decide)
  have hright' : JointGeometry.Word.length a.right.value ≤ 5 := hb.2.2.trans_le (by decide)
  have hwords := flatMap_length_le a.rules (encodePair encodeWord encodeWord)
    (2 * sideBitBound a.arity) (fun v hv => by
      have h₁ := wordBitBound v.1 (hpos v hv).1 (hbound v hv).1
      have h₂ := wordBitBound v.2 (hpos v hv).2 (hbound v hv).2
      simp only [encodePair, List.length_append]
      omega)
  have ha := encodeNat_length_le (a := a.arity) le_rfl
  have hr := encodeNat_length_le (a := a.rules.length) le_rfl
  have hl := wordBitBound a.left hleft hleft'
  have hs := wordBitBound a.right hright hright'
  change (encodeReplacement a).length ≤
    (2 * a.arity.size + 1) + (2 * a.rules.length.size + 1) +
      (a.rules.length + 1) * (2 * sideBitBound a.arity)
  rw [Nat.mul_comm (a.rules.length + 1), Nat.mul_add, Nat.mul_one]
  simp only [encodeReplacement, encodeList, List.length_append]
  unfold sideBitBound at *
  omega

theorem queryInput_decodes {n r k : ℕ} {Q : Type} [Finite Q]
    (index : Q ≃ Fin k) (name : QueryAlphabet r Q ≃ Fin n) (P : Program Q) :
    BinaryModel.readReplacement (BinaryModel.encodeReplacement (queryInput index name P)) =
      some (queryInput index name P, []) := by
  simpa using JointGeometry.BinaryModel.readReplacement_encodeReplacement (queryInput index name P) []

section ConcreteCompiler

open CounterMachine.Simulation
open Specs.JointGeometry.BinaryModel (Bits Machine encodeReplacement)
open Specs.JointGeometry.Amplifier (LevelLetter TaggedAlphabet)

private abbrev FixedControl (m : Machine 1) :=
  (TMState m × BinaryModel.Symbol m.work) ⊕
  (TMState m × Side × BinaryModel.Symbol m.work × CounterMachine.Stack.PushState (Base m)) ⊕
  (TMState m × Side × CounterMachine.Stack.PopState (Base m)) ⊕ (Fin 3 ⊕ Fin 3 ⊕ Unit)

private def splitControls (m : Machine 1) (n : ℕ) :
    Control m n ≃ (Fin (n + 1) × CounterMachine.Stack.PushState (Base m)) ⊕ FixedControl m where
  toFun
    | .load i phase => .inl (i, phase)
    | .read q a => .inr (.inl (q, a))
    | .push q d a phase => .inr (.inr (.inl (q, d, a, phase)))
    | .pop q d phase => .inr (.inr (.inr (.inl (q, d, phase))))
    | .test i => .inr (.inr (.inr (.inr (.inl i))))
    | .lower i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .accept => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl (i, phase) => .load i phase
    | .inr (.inl (q, a)) => .read q a
    | .inr (.inr (.inl (q, d, a, phase))) => .push q d a phase
    | .inr (.inr (.inr (.inl (q, d, phase)))) => .pop q d phase
    | .inr (.inr (.inr (.inr (.inl i)))) => .test i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .lower i
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .accept
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (⟨i, phase⟩ | (⟨q,a⟩ | (⟨q,d,a,phase⟩ | (⟨q,d,phase⟩ | (i | (i | ⟨⟩))))))
    all_goals rfl

private def programIndex {m : Machine 1} {k l : ℕ}
    (loader : CounterMachine.Stack.PushState (Base m) ≃ Fin k) (fixed : FixedControl m ≃ Fin l)
    (n : ℕ) : Control m n ≃ Fin ((n+1)*k+l) :=
  (splitControls m n).trans
    ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) loader).trans finProdFinEquiv) fixed).trans
      finSumFinEquiv)

private def levelIndex : LevelLetter ≃ Fin 10 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private def queryIndex {Q : Type} {k : ℕ} (e : Q ≃ Fin k) (r : ℕ) :
    QueryAlphabet r Q ≃ Fin ((r+1)*10 + ((k+6) + (k+6)*2 + 3)) :=
  let ampIndex : TaggedAlphabet r ≃ Fin ((r+1)*10) :=
    (Equiv.prodCongr (Equiv.refl _) levelIndex).trans finProdFinEquiv
  let stIndex : State Q ≃ Fin (k+6) :=
    (Equiv.sumCongr e ((Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans
      finProdFinEquiv)).trans finSumFinEquiv
  let cIndex : CounterWords.Control (State Q) ≃ Fin ((k+6) + (k+6)*2) :=
    (Equiv.sumCongr stIndex ((Equiv.prodCongr stIndex finTwoEquiv.symm).trans
      finProdFinEquiv)).trans finSumFinEquiv
  (Equiv.sumCongr ampIndex ((Equiv.sumCongr cIndex (Equiv.refl _)).trans
    finSumFinEquiv)).trans finSumFinEquiv

private theorem programIndex_load_val {m : Machine 1} {k l : ℕ}
    (loader : CounterMachine.Stack.PushState (Base m) ≃ Fin k) (fixed : FixedControl m ≃ Fin l)
    (n : ℕ) (i : Fin (n+1)) (phase : CounterMachine.Stack.PushState (Base m)) :
    (programIndex loader fixed n (.load i phase)).val = (loader phase).val + k*i.val := rfl

private theorem programIndex_fixed_val {m : Machine 1} {k l : ℕ}
    (loader : CounterMachine.Stack.PushState (Base m) ≃ Fin k) (fixed : FixedControl m ≃ Fin l)
    (n : ℕ) (c : FixedControl m) :
    (programIndex loader fixed n ((splitControls m n).symm (.inr c))).val =
      (n+1)*k + (fixed c).val := by
  unfold programIndex
  simp only [Equiv.trans_apply]
  rw [(splitControls m n).apply_symm_apply]
  rfl

private theorem queryIndex_level_val {Q : Type} {k : ℕ} (e : Q ≃ Fin k) (r : ℕ)
    (a : TaggedAlphabet r) :
    (queryIndex e r (.inl a)).val = (levelIndex a.2).val + 10*a.1.val := rfl

private def queryStateRank {Q : Type} {k : ℕ} (e : Q ≃ Fin k) : State Q → ℕ
  | .inl c => (e c).val
  | .inr (b, i) => k + (i.val + 3*(finTwoEquiv.symm b).val)

private theorem queryIndex_state_val {Q : Type} {k : ℕ} (e : Q ≃ Fin k) (r : ℕ)
    (c : State Q) :
    (queryIndex e r (controlLetter (.inl c))).val =
      (r+1)*10 + queryStateRank e c := by
  rcases c with c | ⟨b,i⟩ <;> rfl

private theorem queryIndex_private_val {Q : Type} {k : ℕ} (e : Q ≃ Fin k) (r : ℕ)
    (c : State Q) (b : Bool) :
    (queryIndex e r (controlLetter (.inr (c,b)))).val =
      (r+1)*10 + ((k+6) + ((finTwoEquiv.symm b).val + 2*queryStateRank e c)) := by
  rcases c with c | ⟨u,i⟩ <;> rfl

private theorem queryIndex_counter_val {Q : Type} {k : ℕ} (e : Q ≃ Fin k) (r : ℕ)
    (i : Fin 3) :
    (queryIndex e r (counterLetter i)).val = (r+1)*10 + ((k+6)+(k+6)*2+i.val) := rfl

/-- The compiler uses a fixed numbering for the loading phases and a fixed
numbering for the states outside the loader. Only the loader index ranges
over the input length. -/
noncomputable def compiledInput (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    ReplacementInput :=
  let e := programIndex (Fintype.equivFin (CounterMachine.Stack.PushState (Base m)))
    (Fintype.equivFin (FixedControl m)) x.length
  queryInput e (queryIndex e ((levelPolynomial m p).eval x.length)) (compile m x)

theorem compiledInput_represents (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    Represents ((levelPolynomial m p).eval x.length) (compile m x) (compiledInput m p x) :=
  queryInput_represents _ _ _

theorem compiledInput_decodes (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    BinaryModel.readReplacement (encodeReplacement (compiledInput m p x)) =
      some (compiledInput m p x, []) :=
  queryInput_decodes _ _ _

private theorem forward_iff_reaches {Q : Type} [Finite Q] (P : Program Q) (E : ℕ)
    (a b : CounterMachine.Configuration Q) (ha : CounterMachine.Spec.bounded a E) :
    Spec.Forward P E a b ↔ Relation.ReflTransGen (CounterMachine.Spec.step P (some E)) a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | step _ e _ ih => exact (ih (P.step_preserves_bound _ _ _ e)).head e
  · intro h
    induction h with
    | refl => exact .refl ha
    | tail _ edge ih =>
      exact ih.append (.step ih.last edge (.refl (P.step_preserves_bound _ _ _ edge)))

theorem compiledInput_accepts (m : Machine 1) (p : Polynomial ℕ) (x : Bits)
    (L : BinaryModel.Language)
    (hL : BinaryModel.DecidesInSpace m L (fun n => 2 ^ p.eval n)) :
    (compiledInput m p x).Accepts ↔ L x := by
  have h := renamingCorrect _ _ _ (compiledInput_represents m p x)
  have hb : CounterMachine.Spec.bounded (CounterMachine.Spec.initialConfig (compile m x))
      (Specs.JointGeometry.Amplifier.exponent ((levelPolynomial m p).eval x.length)) := by
    simp [CounterMachine.Spec.bounded, CounterMachine.Spec.initialConfig]
  exact h.trans ((JointGeometry.CounterQueries.queryReachability _ _).trans
    ((forward_iff_reaches _ _ _ _ hb).symm.trans (compile_correct m L p hL x).2))

private def instructionArity {Q : Type} : Option (Instruction Q) → ℕ
  | none => 0
  | some (.branch ..) => 4
  | some (.increment ..) | some (.decrement ..) => 1

private theorem instructionData_length {n r : ℕ} {Q : Type} (name : Alphabet r Q → Fin n)
    (q : Q) (instr : Option (Instruction Q)) :
    (instructionData name q instr).length = instructionArity instr := by
  cases instr with
  | none => rfl
  | some instr => cases instr <;> rfl

private theorem instructionArity_lift {Q : Type} (instr : Option (Instruction Q)) :
    instructionArity (instr.map liftInstruction) = instructionArity instr := by
  cases instr with
  | none => rfl
  | some instr => cases instr <;> rfl

private theorem amplifierData_length {n : ℕ} (r : ℕ) (name : Amplifier.TaggedAlphabet r → Fin n) :
    (amplifierData r name).length = 4 + 10*r := by
  simpa [JointGeometry.Amplifier.taggedRules_length] using congrArg List.length (amplifierData_values r name)

private def loaderArity {b : ℕ} : CounterMachine.Stack.PushState b → ℕ
  | .drain | .transfer | .done => 4
  | .take | .addScratch _ | .lower | .raise | .addDigit _ => 1

private theorem loadArity (m : Machine 1) (x : Bits) (i : Fin (x.length+1))
    (phase : CounterMachine.Stack.PushState (Base m)) :
    instructionArity (table m x (.load i phase)) = if i.val = 0 then 4 else loaderArity phase := by
  by_cases h : i.val = 0
  · simp [table, h, jump, instructionArity]
  · cases phase <;>
      simp [table, h, CounterMachine.Stack.pushProgram, Instruction.mapState,
        jump, instructionArity, loaderArity]

private def fixedState (m : Machine 1) (n : ℕ) (q : FixedControl m) : Control m n :=
  (splitControls m n).symm (.inr q)

private theorem fixedArity (m : Machine 1) (x : Bits) (q : FixedControl m) :
    instructionArity (table m x (fixedState m x.length q)) =
      instructionArity (table m [] (fixedState m 0 q)) := by
  rcases q with (⟨q,a⟩ | (⟨q,d,a,phase⟩ | (⟨q,d,phase⟩ | (i | (i | ⟨⟩)))))
  · change instructionArity (table m x (.read q a)) = instructionArity (table m [] (.read q a))
    cases ht : m.transition q (fun _ => a) with
    | halt b => cases b <;> simp [table, ht, jump, instructionArity]
    | next q' write move =>
      cases hm : move 0 <;> simp [table, ht, hm, jump, instructionArity]
  · cases phase <;>
      simp [fixedState, splitControls, table, CounterMachine.Stack.pushProgram,
        Instruction.mapState, jump, instructionArity]
  · cases phase <;>
      simp [fixedState, splitControls, table, CounterMachine.Stack.popProgram,
        Instruction.mapState, jump, instructionArity]
  all_goals rfl

private def loadBlockArity (m : Machine 1) : ℕ :=
  ∑ phase : CounterMachine.Stack.PushState (Base m), loaderArity phase

private def staticArity (m : Machine 1) : ℕ :=
  ∑ q : FixedControl m, instructionArity (table m [] (fixedState m 0 q))

theorem compiledInput_ruleCount (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    (compiledInput m p x).rules.length =
      4 + 10 * (levelPolynomial m p).eval x.length +
        (4 * Fintype.card (CounterMachine.Stack.PushState (Base m)) +
          x.length * loadBlockArity m + staticArity m) + 12 := by
  let e := programIndex (Fintype.equivFin (CounterMachine.Stack.PushState (Base m)))
    (Fintype.equivFin (FixedControl m)) x.length
  let r := (levelPolynomial m p).eval x.length
  let name := queryIndex e r
  have hcount : (List.ofFn fun i => instructionArity (table m x (e.symm i))).sum =
      4 * Fintype.card (CounterMachine.Stack.PushState (Base m)) +
        x.length * loadBlockArity m + staticArity m := by
    rw [List.sum_ofFn]
    let f := fun (q : Control m x.length) => instructionArity (table m x q)
    rw [show (∑ i, f (e.symm i)) = ∑ q, f q by
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    let g := splitControls m x.length
    rw [show (∑ q, f q) = ∑ s, f (g.symm s) by
      exact Fintype.sum_equiv g _ _ (fun q => by rw [g.symm_apply_apply])]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
    change ((∑ phase, instructionArity (table m x (.load 0 phase))) +
      (∑ i : Fin x.length, ∑ phase, instructionArity (table m x (.load i.succ phase)))) +
      (∑ q : FixedControl m, instructionArity (table m x (fixedState m x.length q))) = _
    simp [loadArity, fixedArity, staticArity, loadBlockArity, Nat.mul_comm]
  change (queryInput e name (compile m x)).rules.length = _
  simp only [queryInput, List.length_append, amplifierData_length, List.length_flatMap,
    List.map_ofFn, instructionData_length, instructionArity_lift, Function.comp_def,
    show (compile m x).instruction = table m x from rfl]
  rw [hcount]
  rfl

private theorem size_le_number (n : ℕ) : n.size ≤ n := by
  apply Nat.size_le.mpr
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega

theorem compiledInput_bitLength (m : Machine 1) (p : Polynomial ℕ) :
    ∃ bound : Polynomial ℕ, ∀ x : Bits,
      (encodeReplacement (compiledInput m p x)).length ≤ bound.eval x.length := by
  let C := Fintype.card (CounterMachine.Stack.PushState (Base m)) + Fintype.card (Control m 0)
  let b := Polynomial.C 100 + Polynomial.C 10 * levelPolynomial m p +
    Polynomial.C (4*C) * (Polynomial.X + 1)
  refine ⟨Polynomial.C 120 * (b+1)^2, fun x => ?_⟩
  let a := compiledInput m p x
  let limit := b.eval x.length
  let e := programIndex (Fintype.equivFin (CounterMachine.Stack.PushState (Base m)))
    (Fintype.equivFin (FixedControl m)) x.length
  have hbit := queryInput_bitLength e
    (queryIndex e ((levelPolynomial m p).eval x.length)) (compile m x)
  change (encodeReplacement a).length ≤ _ at hbit
  have ha := (representedInput_size _ _ _ (compiledInput_represents m p x))
  have hs : Fintype.card (Control m x.length) ≤ C * (x.length + 1) := control_card _ _
  have hr : limit = 100 + 10 * (levelPolynomial m p).eval x.length + (4*C)*(x.length+1) := by
    simp [limit, b]
  have hcard : a.arity ≤ limit := by
    have h := ha.2.1
    change a.arity = _ at h
    rw [h, hr, mul_assoc]
    omega
  have hnum : a.rules.length ≤ limit := by
    have h := ha.2.2
    change a.rules.length ≤ _ at h
    rw [hr, mul_assoc]
    omega
  have hindex : a.arity.size ≤ limit := (size_le_number _).trans hcard
  have hcount : a.rules.length.size ≤ limit := (size_le_number _).trans hnum
  have hbound :
      (2 * a.arity.size + 1) + (2 * a.rules.length.size + 1) +
        (a.rules.length+1)*(2*(5*(2*a.arity.size+8)+7)) ≤
      (2*limit+1)+(2*limit+1)+(limit+1)*(2*(5*(2*limit+8)+7)) := by gcongr
  have hout : (2*limit+1)+(2*limit+1)+(limit+1)*(2*(5*(2*limit+8)+7)) ≤
      120*(limit+1)^2 := by nlinarith
  have he : (Polynomial.C 120 * (b+1)^2).eval x.length = 120*(limit+1)^2 := by simp [limit]
  rw [he]
  exact (hbit.trans hbound).trans hout

/-- Machine execution of this bit stream suffices to finish the encoding theorem. -/
theorem polynomialEncoding_of_computability
    (h : ∀ (m : Machine 1) (p : Polynomial ℕ),
      BinaryModel.PolyTimeComputable (fun x => encodeReplacement (compiledInput m p x))) :
    Specs.JointGeometry.CounterEncoding.PolynomialEncoding := by
  intro m p
  refine ⟨levelPolynomial m p, _, Control m, fun _ => inferInstance, compile m,
    fun x => encodeReplacement (compiledInput m p x), h m p, control_card m, ?_⟩
  intro x
  have hrep := compiledInput_represents m p x
  obtain ⟨hb, har, hrc⟩ := representedInput_size _ _ _ hrep
  refine ⟨compiledInput m p x, hrep, hb, har, hrc, rfl, compiledInput_decodes m p x, ?_⟩
  intro L hL
  exact (compile_correct m L p hL x).2

end ConcreteCompiler

section UnaryPrinter

open Specs.JointGeometry.Transducers
open Specs.JointGeometry.BinaryModel (Bits Move encodeNat)
open Function (update)
open private registers_ext nonempty_nil nonempty_cons
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Transducers

private def splitUnaryStep {k : ℕ} (src dst scratch : Fin k) : Program k :=
  scanEdit (fun i => if i = src then .pop
    else if i = dst ∨ i = scratch then .push true else .keep)

private def splitUnary {k : ℕ} (src dst scratch : Fin k) : Program k :=
  .loop (nonemptyStack src) (splitUnaryStep src dst scratch)

private def splitState {k : ℕ} (r : Registers k) (src dst scratch : Fin k) (n : ℕ) :
    Registers k :=
  { r with stack := update (update (update r.stack src []) dst
      (List.replicate n true ++ r.stack dst)) scratch (List.replicate n true ++ r.stack scratch) }

private theorem splitUnary_executes {k : ℕ} (x : Bits) {src dst scratch : Fin k}
    (hd : src ≠ dst) (hs : src ≠ scratch) (hds : dst ≠ scratch) (n : ℕ) (r : Registers k)
    (hr : r.stack src = List.replicate n true) :
    (splitUnary src dst scratch).Executes x r (splitState r src dst scratch n) (2*n+1) := by
  induction n generalizing r with
  | zero =>
    have hnil : r.stack src = [] := hr
    have he : splitState r src dst scratch 0 = r := by
      refine registers_ext rfl ?_ rfl
      funext i
      by_cases ha : i = src
      · subst i; simp [splitState, hd, hs, hnil]
      by_cases hb : i = dst
      · subst i; simp [splitState, hds]
      by_cases hc : i = scratch
      · subst i; simp [splitState]
      · simp [splitState, Function.update_of_ne, ha, hb, hc]
    simpa only [splitUnary, he, Nat.mul_zero, Nat.zero_add] using
      (Program.Executes.done (p := splitUnaryStep src dst scratch) (nonempty_nil (x := x) hnil))
  | succ n ih =>
    let s := ((⟨fun i => if i = src then .pop
       else if i = dst ∨ i = scratch then .push true else .keep, .stay, none⟩ : Edit k)).apply r
    have h₁ : (splitUnaryStep src dst scratch).Executes x r s 1 :=
      .edit (fun _ => _) r
    have hsrc : s.stack src = List.replicate n true := by
      simp [s, Edit.apply, StackChange.apply, hr, List.replicate_succ]
    have hdst : s.stack dst = true :: r.stack dst := by
      simp [s, Edit.apply, StackChange.apply, hd.symm]
    have hscratch : s.stack scratch = true :: r.stack scratch := by
      simp [s, Edit.apply, StackChange.apply, hs.symm]
    have h₂ := ih s hsrc
    have he : splitState s src dst scratch n = splitState r src dst scratch (n + 1) := by
      refine registers_ext (by simp [splitState, s, Edit.apply, Move.offset]) ?_ rfl
      funext i
      by_cases ha : i = src
      · subst i; simp [splitState, hd, hs]
      by_cases hb : i = dst
      · subst i
        simp [splitState, hds, hdst, List.replicate_succ', List.append_assoc]
      by_cases hc : i = scratch
      · subst i
        simp [splitState, hscratch, List.replicate_succ', List.append_assoc]
      · simp [splitState, Function.update_of_ne, ha, hb, hc, s, Edit.apply, StackChange.apply]
    rw [he] at h₂
    have ht : 2 * (n+1) + 1 = 1 + 1 + (2*n+1) := by omega
    rw [ht]
    have hc : nonemptyStack src (r.view x) = true :=
      nonempty_cons (by simpa only [List.replicate_succ] using hr)
    exact Program.Executes.next hc h₁ h₂

/-- Add the unary content of the source to the destination and restore the source. -/
def addUnary {k : ℕ} (src dst scratch : Fin k) : Program k :=
  .seq (splitUnary src dst scratch) (transferStack scratch src)

theorem addUnary_executes {k : ℕ} (x : Bits) {src dst scratch : Fin k}
    (hd : src ≠ dst) (hs : src ≠ scratch) (hds : dst ≠ scratch) (n : ℕ) (r : Registers k)
    (hr : r.stack src = List.replicate n true) (hscratch : r.stack scratch = []) :
    (addUnary src dst scratch).Executes x r
      { r with stack := update r.stack dst (List.replicate n true ++ r.stack dst) } (4*n+2) := by
  let s := splitState r src dst scratch n
  have h₁ := splitUnary_executes x hd hs hds n r hr
  have h₂ := JointGeometry.Transducers.transferStack_correct x scratch src s hs.symm
  have hss : s.stack scratch = List.replicate n true := by simp [s, splitState, hscratch]
  have hsr : s.stack src = [] := by simp [s, splitState, hd, hs]
  rw [hss, hsr, List.reverse_replicate, List.append_nil, List.length_replicate] at h₂
  have he : { s with stack := update (update s.stack scratch []) src (List.replicate n true) } =
      { r with stack := update r.stack dst (List.replicate n true ++ r.stack dst) } := by
    refine registers_ext rfl ?_ rfl
    funext i
    by_cases ha : i = src
    · subst i; simp [hd, hr]
    by_cases hb : i = dst
    · subst i; simp [Function.update_of_ne, hd.symm, hds, s, splitState]
    by_cases hc : i = scratch
    · subst i; simp [Function.update_of_ne, hs.symm, hds.symm, hscratch]
    · simp [Function.update_of_ne, ha, hb, hc, s, splitState]
  rw [he] at h₂
  have ht : 4*n+2 = (2*n+1) + (2*n+1) := by omega
  rw [ht]
  exact .seq h₁ h₂

/-- Emit the binary encoding of a unary register while preserving it. -/
def emitRegister {k : ℕ} (src dst scratch : Fin k) : Program k :=
  .seq (addUnary src dst scratch) (emitUnaryAsNat dst scratch)

theorem emitRegister_executes {k : ℕ} (x : Bits) {src dst scratch : Fin k}
    (hd : src ≠ dst) (hs : src ≠ scratch) (hds : dst ≠ scratch) (n : ℕ) (r : Registers k)
    (hr : r.stack src = List.replicate n true) (hcopy : r.stack dst = [])
    (hscratch : r.stack scratch = []) :
    ∃ t ≤ 16*n+4, (emitRegister src dst scratch).Executes x r
      { r with reversed := (encodeNat n).reverse ++ r.reversed } t := by
  let s : Registers k := { r with stack := update r.stack dst (List.replicate n true ++ r.stack dst) }
  have h₁ := addUnary_executes x hd hs hds n r hr hscratch
  have hsd : s.stack dst = List.replicate n true := by simp [s, hcopy]
  have hss : s.stack scratch = [] := by simp [s, hds.symm, hscratch]
  obtain ⟨t, ht, h₂⟩ := JointGeometry.Transducers.emitUnaryAsNat_correct x dst scratch s n hds hsd hss
  have he : { s with stack := update s.stack dst [], reversed := (encodeNat n).reverse ++ s.reversed } =
      { r with reversed := (encodeNat n).reverse ++ r.reversed } := by
    refine registers_ext rfl ?_ rfl
    funext i
    by_cases hi : i = dst
    · subst i; simp [hcopy]
    · simp [s, Function.update_of_ne hi]
  rw [he] at h₂
  exact ⟨4*n+2+t, by omega, .seq h₁ h₂⟩

private def inputPresent {k : ℕ} (v : View k) : Bool := v.1.isSome

/-- Count input symbols from the current head to the right end of input. -/
def countInput {k : ℕ} (dst : Fin k) : Program k :=
  .loop inputPresent (scanEdit (fun i => if i = dst then .push true else .keep) .right)

theorem countInput_executes {k : ℕ} (x : Bits) (dst : Fin k) (i : ℕ)
    (r : Registers k) (hh : r.head = i) (hi : i ≤ x.length) :
    (countInput dst).Executes x r
      { r with
        head := (x.length : ℤ)
        stack := update r.stack dst (List.replicate (x.length - i) true ++ r.stack dst) }
      (2 * (x.length - i) + 1) := by
  generalize h : x.length - i = n
  induction n generalizing i r with
  | zero =>
    have hix : i = x.length := by omega
    subst i
    have hst : update r.stack dst (r.stack dst) = r.stack := Function.update_eq_self _ _
    have hstop : inputPresent (r.view x) = false := by
      simp [inputPresent, Registers.view, hh]
    have he : ({ r with head := (x.length : ℤ), stack := r.stack } : Registers k) = r := by
      cases r; simp_all
    simpa only [countInput, List.replicate_zero, List.nil_append, hst, he, Nat.mul_zero, Nat.zero_add] using
      (Program.Executes.done (p := scanEdit (fun i => if i = dst then .push true else .keep) .right) hstop)
  | succ n ih =>
    let s : Registers k :=
      { r with head := (i+1 : ℕ), stack := update r.stack dst (true :: r.stack dst) }
    have hgo : inputPresent (r.view x) = true := by
      have hil : i < x.length := by omega
      simp [inputPresent, Registers.view, hh, List.getElem?_eq_getElem hil]
    have hstep : (scanEdit (fun i => if i = dst then .push true else .keep) .right).Executes x r s 1 := by
      have he : ({
          stack := fun i => if i = dst then .push true else .keep
          input := Move.right
          emit := none } : Edit k).apply r = s := by
        refine registers_ext (by simp [Edit.apply, Move.offset, s, hh]) ?_ rfl
        funext j
        by_cases hj : j = dst
        · subst j; simp [Edit.apply, s, StackChange.apply]
        · simp [Edit.apply, s, StackChange.apply, hj]
      exact he ▸ .edit (fun _ => _) r
    have htail := ih (i+1) s rfl (by omega) (by omega)
    have he : { s with
        head := (x.length : ℤ)
        stack := update s.stack dst (List.replicate n true ++ s.stack dst) } =
        { r with
          head := (x.length : ℤ)
          stack := update r.stack dst (List.replicate (n+1) true ++ r.stack dst) } := by
      refine registers_ext rfl ?_ rfl
      funext j
      by_cases hj : j = dst
      · subst j; simp [s, List.replicate_succ', List.append_assoc]
      · simp [s, Function.update_of_ne hj]
    rw [he] at htail
    have htime : 2 * (n+1) + 1 = 1 + 1 + (2*n+1) := by omega
    rw [htime]
    exact Program.Executes.next hgo hstep htail


private def addProductBody {k : ℕ} (fuel factor dst scratch : Fin k) : Program k :=
  .seq (discardTop fuel) (addUnary factor dst scratch)

/-- Consume a unary multiplier and add the product to the destination. -/
def addProduct {k : ℕ} (fuel factor dst scratch : Fin k) : Program k :=
  .loop (nonemptyStack fuel) (addProductBody fuel factor dst scratch)

private def productState {k : ℕ} (r : Registers k) (fuel dst : Fin k) (a b : ℕ) : Registers k :=
  { r with stack := update (update r.stack fuel []) dst (List.replicate (a*b) true ++ r.stack dst) }

theorem addProduct_executes {k : ℕ} (x : Bits) {fuel factor dst scratch : Fin k}
    (hff : fuel ≠ factor) (hfd : fuel ≠ dst) (hfs : fuel ≠ scratch)
    (hd : factor ≠ dst) (hs : factor ≠ scratch) (hds : dst ≠ scratch)
    (a b : ℕ) (r : Registers k) (hfuel : r.stack fuel = List.replicate a true)
    (hfactor : r.stack factor = List.replicate b true) (hwork : r.stack scratch = []) :
    (addProduct fuel factor dst scratch).Executes x r (productState r fuel dst a b)
      (a*(4*b+4)+1) := by
  induction a generalizing r with
  | zero =>
    have hnil : r.stack fuel = [] := hfuel
    have he : productState r fuel dst 0 b = r := by
      have hu : update r.stack fuel [] = r.stack := by rw [← hnil, Function.update_eq_self]
      simp [productState, hu]
    simpa only [he, addProduct, Nat.zero_mul, Nat.zero_add] using
      (Program.Executes.done (p := addProductBody fuel factor dst scratch)
        (nonempty_nil (x := x) hnil))
  | succ a ih =>
    let s : Registers k := { r with stack := update r.stack fuel (List.replicate a true) }
    let t : Registers k := { s with stack := update s.stack dst (List.replicate b true ++ s.stack dst) }
    have ha : (discardTop fuel).Executes x r s 1 := by
      have he : ({
          stack := fun i => if i = fuel then .pop else .keep
          input := Move.stay
          emit := none } : Edit k).apply r = s := by
        refine registers_ext (by simp [Edit.apply, Move.offset, s]) ?_ rfl
        funext i
        by_cases hi : i = fuel
        · subst i; simp [Edit.apply, StackChange.apply, s, hfuel, List.replicate_succ]
        · simp [Edit.apply, StackChange.apply, s, hi]
      exact he ▸ .edit (fun _ => _) r
    have h₁ : (addProductBody fuel factor dst scratch).Executes x r t (1+(4*b+2)) :=
      .seq ha (addUnary_executes x hd hs hds b s
        (by simp [s, Function.update_of_ne hff.symm, hfactor])
        (by simp [s, Function.update_of_ne hfs.symm, hwork]))
    have hf : t.stack fuel = List.replicate a true := by simp [t, s, Function.update_of_ne hfd]
    have hfa : t.stack factor = List.replicate b true := by
      simp [t, s, Function.update_of_ne, hd, hff.symm, hfactor]
    have hwo : t.stack scratch = [] := by
      simp [t, s, Function.update_of_ne, hds.symm, hfs.symm, hwork]
    have h₂ := ih t hf hfa hwo
    have he : productState t fuel dst a b = productState r fuel dst (a+1) b := by
      refine registers_ext rfl ?_ rfl
      funext i
      by_cases h₁ : i = fuel
      · subst i; simp [productState, hfd]
      by_cases h₂ : i = dst
      · subst i
        simp only [productState, t, s, Function.update_self, Function.update_of_ne hfd.symm]
        rw [← List.append_assoc, List.replicate_append_replicate, Nat.succ_mul]
      · simp [productState, t, s, Function.update_of_ne, h₁, h₂]
    rw [he] at h₂
    have hc : nonemptyStack fuel (r.view x) = true := nonempty_cons
      (by simpa only [List.replicate_succ] using hfuel)
    rw [Nat.succ_mul]
    have eq : a*(4*b+4)+(4*b+4)+1 = 1+(1+(4*b+2))+(a*(4*b+4)+1) := by omega
    rw [eq]
    exact Program.Executes.next hc h₁ h₂


private def pushTrue {k : ℕ} (dst : Fin k) : Program k :=
  scanEdit (fun i => if i = dst then .push true else .keep)

private def addConstant {k : ℕ} (dst : Fin k) : ℕ → Program k
  | 0 => scanEdit (fun _ => .keep)
  | n+1 => .seq (pushTrue dst) (addConstant dst n)

private theorem addConstant_executes {k : ℕ} (x : Bits) (dst : Fin k) (n : ℕ) (r : Registers k) :
    (addConstant dst n).Executes x r
      { r with stack := update r.stack dst (List.replicate n true ++ r.stack dst) } (n+1) := by
  induction n generalizing r with
  | zero =>
    have h : (⟨fun _ => .keep, .stay, none⟩ : Edit k).apply r = r :=
      registers_ext (by simp [Edit.apply, Move.offset]) rfl rfl
    have e := Program.Executes.edit (input := x)
      (fun _ => (⟨fun _ => .keep, .stay, none⟩ : Edit k)) r
    rw [h] at e
    cases r
    simpa [addConstant, scanEdit, Function.update_eq_self] using e
  | succ n ih =>
    let s := (⟨fun i => if i = dst then .push true else .keep, .stay, none⟩ : Edit k).apply r
    have he : (pushTrue dst).Executes x r s 1 := .edit (fun _ => _) r
    have h := ih s
    have hs : ({ s with stack := update s.stack dst (List.replicate n true ++ s.stack dst) } :
        Registers k) =
      { r with stack := update r.stack dst (List.replicate (n+1) true ++ r.stack dst) } := by
      refine registers_ext (by simp [s, Edit.apply, Move.offset]) ?_ rfl
      funext i
      by_cases hi : i = dst
      · subst i
        simp [s, Edit.apply, StackChange.apply, List.replicate_succ', List.append_assoc]
      · simp [s, Edit.apply, StackChange.apply, hi]
    rw [hs] at h
    have ht : n+1+1 = 1+(n+1) := by omega
    rw [addConstant, ht]
    exact .seq he h

/-- A finite sum of unary register operands with a fixed nonnegative offset.
Repeated register operands encode fixed integer coefficients. -/
structure Affine (k : ℕ) where
  offset : ℕ
  terms : List (Fin k)

def Affine.eval {k : ℕ} (a : Affine k) (r : Registers k) : ℕ :=
  a.offset + (a.terms.map fun i => (r.stack i).length).sum

private def addAffine {k : ℕ} (dst scratch : Fin k) : Affine k → Program k
  | ⟨c, []⟩ => addConstant dst c
  | ⟨c, src :: rest⟩ => .seq (addUnary src dst scratch) (addAffine dst scratch ⟨c, rest⟩)

private theorem addAffine_executes {k : ℕ} (x : Bits) {dst scratch : Fin k} (hds : dst ≠ scratch)
    (a : Affine k) (r : Registers k) (he : r.stack scratch = [])
    (h : ∀ i ∈ a.terms, i ≠ dst ∧ i ≠ scratch ∧ r.stack i = List.replicate (r.stack i).length true) :
    ∃ t ≤ 4 * a.eval r + 2 * a.terms.length + 1,
      (addAffine dst scratch a).Executes x r
        { r with stack := update r.stack dst (List.replicate (a.eval r) true ++ r.stack dst) } t := by
  obtain ⟨c, sources⟩ := a
  induction sources generalizing r with
  | nil =>
    refine ⟨c+1, by simp [Affine.eval]; omega, ?_⟩
    simpa [Affine.eval, addAffine] using addConstant_executes x dst c r
  | cons src rest ih =>
    let n := (r.stack src).length
    obtain ⟨hd, hs, hn⟩ := h src (by simp)
    let s : Registers k := { r with stack := update r.stack dst (List.replicate n true ++ r.stack dst) }
    have h₁ := addUnary_executes x hd hs hds n r hn he
    have hrest (i : Fin k) (hi : i ∈ rest) := h i (List.mem_cons_of_mem _ hi)
    obtain ⟨t, ht, h₂⟩ := ih s (by simp [s, Function.update_of_ne hds.symm, he])
      (fun i hi => by simpa [s, Function.update_of_ne (hrest i hi).1] using hrest i hi)
    have hmap : (rest.map fun i => (s.stack i).length) = rest.map (fun i => (r.stack i).length) :=
      List.map_congr_left fun i hi => by simp [s, Function.update_of_ne (hrest i hi).1]
    let a' : Affine k := ⟨c, rest⟩
    have hv : a'.eval s + n = (⟨c, src :: rest⟩ : Affine k).eval r := by
      simp [Affine.eval, a', hmap, n]
      omega
    let w := List.replicate ((⟨c, src :: rest⟩ : Affine k).eval r) true ++ r.stack dst
    have out : ({ s with stack := update s.stack dst (List.replicate (a'.eval s) true ++ s.stack dst) } :
        Registers k) = { r with stack := update r.stack dst w } := by
      refine registers_ext rfl ?_ rfl
      funext i
      by_cases hi : i = dst
      · subst i
        simp only [s, w, Function.update_self]
        rw [← List.append_assoc, List.replicate_append_replicate, hv]
      · simp [s, Function.update_of_ne hi]
    rw [out] at h₂
    refine ⟨4*n+2+t, ?_, ?_⟩
    · change t ≤ 4 * a'.eval s + 2 * rest.length + 1 at ht
      simp only [List.length_cons, ← hv]
      omega
    · simpa only [addAffine, w] using (Program.Executes.seq h₁ h₂)

/-- Print the value of an affine index expression in canonical binary framing. -/
def emitAffine {k : ℕ} (dst scratch : Fin k) (a : Affine k) : Program k :=
  .seq (addAffine dst scratch a) (emitUnaryAsNat dst scratch)

theorem emitAffine_executes {k : ℕ} (x : Bits) {dst scratch : Fin k} (hds : dst ≠ scratch)
    (a : Affine k) (r : Registers k) (hd : r.stack dst = []) (he : r.stack scratch = [])
    (h : ∀ i ∈ a.terms, i ≠ dst ∧ i ≠ scratch ∧ r.stack i = List.replicate (r.stack i).length true) :
    ∃ t ≤ 16 * a.eval r + 2 * a.terms.length + 3,
      (emitAffine dst scratch a).Executes x r
        { r with reversed := (encodeNat (a.eval r)).reverse ++ r.reversed } t := by
  let s : Registers k :=
    { r with stack := update r.stack dst (List.replicate (a.eval r) true ++ r.stack dst) }
  obtain ⟨t, ht, h₁⟩ := addAffine_executes x hds a r he h
  obtain ⟨u, hu, h₂⟩ := JointGeometry.Transducers.emitUnaryAsNat_correct x dst scratch s (a.eval r)
    hds (by simp [s, hd]) (by simp [s, Function.update_of_ne hds.symm, he])
  have out : ({ s with
      stack := update s.stack dst []
      reversed := (encodeNat (a.eval r)).reverse ++ s.reversed } : Registers k) =
      { r with reversed := (encodeNat (a.eval r)).reverse ++ r.reversed } := by
    refine registers_ext rfl ?_ rfl
    funext i
    by_cases hi : i = dst
    · subst i; simp [hd]
    · simp [s, Function.update_of_ne hi]
  rw [out] at h₂
  exact ⟨t+u, by omega, .seq h₁ h₂⟩


/-- Emit a fixed sequence of affine expressions as framed natural numbers. -/
def emitFields {k : ℕ} (dst scratch : Fin k) : List (Affine k) → Program k
  | [] => scanEdit (fun _ => .keep)
  | a :: rest => .seq (emitAffine dst scratch a) (emitFields dst scratch rest)

def fieldBits {k : ℕ} (as : List (Affine k)) (r : Registers k) : Bits :=
  as.flatMap fun a => encodeNat (a.eval r)

private def fieldCost {k : ℕ} (as : List (Affine k)) (r : Registers k) : ℕ :=
  (as.map fun a => 16*a.eval r + 2*a.terms.length + 3).sum + 1

theorem emitFields_executes {k : ℕ} (x : Bits) {dst scratch : Fin k} (hds : dst ≠ scratch)
    (as : List (Affine k)) (r : Registers k) (hd : r.stack dst = []) (he : r.stack scratch = [])
    (h : ∀ a ∈ as, ∀ i ∈ a.terms,
      i ≠ dst ∧ i ≠ scratch ∧ r.stack i = List.replicate (r.stack i).length true) :
    ∃ t ≤ fieldCost as r,
      (emitFields dst scratch as).Executes x r
        { r with reversed := (fieldBits as r).reverse ++ r.reversed } t := by
  induction as generalizing r with
  | nil =>
    have e := Program.Executes.edit (input := x)
      (fun _ => (⟨fun _ => .keep, .stay, none⟩ : Edit k)) r
    have h' : (⟨fun _ => .keep, .stay, none⟩ : Edit k).apply r = r :=
      registers_ext (by simp [Edit.apply, Move.offset]) rfl rfl
    rw [h'] at e
    exact ⟨1, by simp [fieldCost], by simpa [emitFields, fieldBits, scanEdit] using e⟩
  | cons a as ih =>
    obtain ⟨u, hu, h₁⟩ := emitAffine_executes x hds a r hd he (h a (by simp))
    let s := { r with reversed := (encodeNat (a.eval r)).reverse ++ r.reversed }
    obtain ⟨t, ht, h₂⟩ := ih s hd he (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hs (as : List (Affine k)) : fieldBits as s = fieldBits as r := rfl
    rw [hs] at h₂
    have eq : { s with reversed := (fieldBits as r).reverse ++ s.reversed } =
        { r with reversed := (fieldBits (a :: as) r).reverse ++ r.reversed } := by
      simp [fieldBits, s, List.reverse_append, List.append_assoc]
    rw [eq] at h₂
    refine ⟨u+t, ?_, .seq h₁ h₂⟩
    change t ≤ fieldCost as r at ht
    simp only [fieldCost, List.map_cons, List.sum_cons] at ht ⊢
    omega


private def lowerFuel {k : ℕ} (fuel : Fin k) (r : Registers k) : Registers k :=
  { r with stack := update r.stack fuel (r.stack fuel).tail }

private theorem discardTop_executes {k : ℕ} (x : Bits) (fuel : Fin k) (r : Registers k) :
    (discardTop fuel).Executes x r (lowerFuel fuel r) 1 := by
  have he : (⟨fun i => if i = fuel then .pop else .keep, .stay, none⟩ : Edit k).apply r =
      lowerFuel fuel r := by
    refine registers_ext (by simp [Edit.apply, Move.offset, lowerFuel]) ?_ rfl
    funext i
    by_cases hi : i = fuel
    · subst i; simp [Edit.apply, lowerFuel, StackChange.apply]
    · simp [Edit.apply, lowerFuel, StackChange.apply, hi]
  exact he ▸ .edit (fun _ => _) r

/-- Iterate a body once per unit in a disposable unary fuel register. -/
def repeatWithFuel {k : ℕ} (fuel : Fin k) (body : Program k) : Program k :=
  .loop (nonemptyStack fuel) (.seq (discardTop fuel) body)

theorem repeatWithFuel_executes {k : ℕ} (x : Bits) (fuel : Fin k) (body : Program k)
    (invariant : ℕ → Registers k → Prop) (cost : ℕ) (step : ∀ j r,
      invariant (j+1) r → r.stack fuel = List.replicate (j+1) true →
      ∃ t ≤ cost, ∃ s, body.Executes x (lowerFuel fuel r) s t ∧ invariant j s ∧
        s.stack fuel = List.replicate j true)
    (j : ℕ) (r : Registers k) (h : invariant j r) (hf : r.stack fuel = List.replicate j true) :
    ∃ t ≤ j*(cost+2)+1, ∃ s, (repeatWithFuel fuel body).Executes x r s t ∧ invariant 0 s := by
  induction j generalizing r with
  | zero => exact ⟨1, by simp, r, .done (nonempty_nil hf), h⟩
  | succ j ih =>
    obtain ⟨a, ha, s, hs, h₁, hfs⟩ := step j r h hf
    obtain ⟨b, hb, z, hz, h₂⟩ := ih s h₁ hfs
    have hgo : nonemptyStack fuel (r.view x) = true :=
      nonempty_cons (by simpa only [List.replicate_succ] using hf)
    refine ⟨1+(1+a)+b, ?_, z, .next hgo (.seq (discardTop_executes x fuel r) hs) hz, h₂⟩
    rw [Nat.succ_mul]
    omega


private def wordFields {k : ℕ} {L : Type} (index : L → Affine k) (w : LetterRecords L) : List (Affine k) :=
  ⟨w.length, []⟩ :: w.flatMap (fun (j, e) => [index j, ⟨e, []⟩])

private def ruleFields {k : ℕ} {L : Type} (index : L → Affine k) (rs : List (RuleRecords L)) :
    List (Affine k) := rs.flatMap fun (u, v) => wordFields index u ++ wordFields index v

private theorem wordFields_bits {k m : ℕ} {L : Type} (index : L → Affine k) (name : L → Fin m)
    (r : Registers k) (h : ∀ i, (index i).eval r = (name i).val) (w : LetterRecords L) :
    fieldBits (wordFields index w) r = BinaryModel.encodeWord (w.map fun (j,e) => (name j,e)) := by
  change fieldBits (wordFields index w) r =
    Specs.JointGeometry.BinaryModel.encodeWord (w.map fun (j,e) => (name j,e))
  simp only [fieldBits, wordFields, List.flatMap_cons, Specs.JointGeometry.BinaryModel.encodeWord,
    Specs.JointGeometry.BinaryModel.encodeList, List.length_map, List.flatMap_map, List.flatMap_assoc]
  have hc : (⟨w.length, []⟩ : Affine k).eval r = w.length := by simp [Affine.eval]
  rw [hc]
  congr 1
  apply List.flatMap_congr
  rintro ⟨j,e⟩ _
  simp only [List.flatMap_nil, List.append_nil,
    Specs.JointGeometry.BinaryModel.encodePair, Specs.JointGeometry.BinaryModel.encodeSymbol, h]
  simp [Affine.eval]

private theorem ruleFields_bits {k m : ℕ} {L : Type} (index : L → Affine k) (name : L → Fin m)
    (r : Registers k) (h : ∀ i, (index i).eval r = (name i).val) (rs : List (RuleRecords L)) :
    fieldBits (ruleFields index rs) r =
      rs.flatMap fun (u,v) =>
        BinaryModel.encodePair BinaryModel.encodeWord BinaryModel.encodeWord
          (u.map fun (j,e) => (name j,e), v.map fun (j,e) => (name j,e)) := by
  simp only [fieldBits, ruleFields, List.flatMap_assoc]
  apply List.flatMap_congr
  rintro ⟨u,v⟩ _
  rw [List.flatMap_append]
  exact congrArg₂ List.append (wordFields_bits index name r h u) (wordFields_bits index name r h v)

private def baseFields {k : ℕ} : List (Affine k) :=
  ruleFields (fun i : Fin 10 => ⟨i.val, []⟩) (baseData (fun a => levelIndex a.2))

private def topFields {k : ℕ} (level : Fin k) : List (Affine k) :=
  ruleFields (fun i : Fin 20 => ⟨i.val, List.replicate 10 level⟩)
    (topData 0 ((Equiv.prodCongr (Equiv.refl (Fin 2)) levelIndex).trans finProdFinEquiv))

private def printLevel {k : ℕ} (level dst scratch : Fin k) : Program k :=
  .seq (emitFields dst scratch (topFields level)) (pushTrue level)

/-- Print the amplifier records, beginning at level zero. The fuel register
holds the number of extensions above the base level. -/
def printAmplifier {k : ℕ} (fuel level dst scratch : Fin k) : Program k :=
  .seq (emitFields dst scratch baseFields) (repeatWithFuel fuel (printLevel level dst scratch))


private def levelRegisters {k : ℕ} (level : Fin k) (j : ℕ) : Registers k :=
  { Registers.empty k with stack := update (fun _ => []) level (List.replicate j true) }

private def levelBits {k : ℕ} (level : Fin k) (j : ℕ) : Bits :=
  fieldBits (topFields level) (levelRegisters level j)

private theorem topFields_operand {k : ℕ} (level : Fin k) (a : Affine k)
    (ha : a ∈ topFields level) (i : Fin k) (hi : i ∈ a.terms) : i = level := by
  obtain ⟨⟨u, v⟩, _, h⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp h with h | h
  all_goals
    rcases List.mem_cons.mp h with he | he
    · subst a; simp at hi
    · obtain ⟨⟨j,e⟩, _, hj⟩ := List.mem_flatMap.mp he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact List.eq_of_mem_replicate hi
      · simp at hi

private theorem fieldBits_eq {k : ℕ} (as : List (Affine k)) (r s : Registers k)
    (h : ∀ a ∈ as, ∀ i ∈ a.terms, r.stack i = s.stack i) :
    fieldBits as r = fieldBits as s := by
  unfold fieldBits
  apply List.flatMap_congr
  intro a ha
  congr 1
  unfold Affine.eval
  rw [List.map_congr_left (fun i hi => by rw [h a ha i hi])]

private theorem fieldCost_mono {k : ℕ} (as : List (Affine k)) (r s : Registers k)
    (h : ∀ a ∈ as, ∀ i ∈ a.terms, (r.stack i).length ≤ (s.stack i).length) :
    fieldCost as r ≤ fieldCost as s := by
  unfold fieldCost
  gcongr
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha : a.eval r ≤ a.eval s := by
      unfold Affine.eval
      gcongr
      have h' := h a (by simp)
      generalize ha : a.terms = terms at h' ⊢
      clear ha
      induction terms with
      | nil => simp
      | cons i is ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h' i (by simp)) (ih (fun j hj => h' j (List.mem_cons_of_mem _ hj)))
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

theorem printLevel_executes {k : ℕ} (x : Bits) {level dst scratch : Fin k}
    (hld : level ≠ dst) (hls : level ≠ scratch) (hds : dst ≠ scratch)
    (j upper : ℕ) (r : Registers k) (hj : j ≤ upper)
    (hl : r.stack level = List.replicate j true) (hd : r.stack dst = []) (hs : r.stack scratch = []) :
    ∃ t ≤ fieldCost (topFields level) (levelRegisters level upper) + 1,
      (printLevel level dst scratch).Executes x r
        { r with
          stack := update r.stack level (List.replicate (j+1) true)
          reversed := (levelBits level j).reverse ++ r.reversed } t := by
  have hterms (a : Affine k) (ha : a ∈ topFields level) (i : Fin k) (hi : i ∈ a.terms) :
      i = level := topFields_operand level a ha i hi
  obtain ⟨t, ht, h₁⟩ := emitFields_executes x hds (topFields level) r hd hs (fun a ha i hi => by
    rw [hterms a ha i hi]
    exact ⟨hld, hls, by simp [hl]⟩)
  have eq : fieldBits (topFields level) r = levelBits level j := by
    apply fieldBits_eq
    intro a ha i hi
    rw [hterms a ha i hi, hl]
    simp [levelRegisters]
  rw [eq] at h₁
  let s : Registers k := { r with reversed := (levelBits level j).reverse ++ r.reversed }
  have he : (pushTrue level).Executes x s
      { s with stack := update s.stack level (List.replicate (j+1) true) } 1 := by
    have heq : (⟨fun i => if i = level then .push true else .keep, .stay, none⟩ : Edit k).apply s =
        { s with stack := update s.stack level (List.replicate (j+1) true) } := by
      refine registers_ext (by simp [Edit.apply, Move.offset]) ?_ rfl
      funext i
      by_cases hi : i = level
      · subst i; simp [s, Edit.apply, StackChange.apply, hl, List.replicate_succ]
      · simp [Edit.apply, StackChange.apply, hi]
    exact heq ▸ .edit (fun _ => _) s
  have hcost := fieldCost_mono (topFields level) r (levelRegisters level upper)
    (fun a ha i hi => by simpa [hterms a ha i hi, hl, levelRegisters] using hj)
  exact ⟨t+1, by omega, .seq h₁ he⟩


private def levelStream {k : ℕ} (level : Fin k) (start count : ℕ) : Bits :=
  (List.range' start count).flatMap (levelBits level)

theorem printAmplifier_executes {k : ℕ} (x : Bits) {fuel level dst scratch : Fin k}
    (hfl : fuel ≠ level) (hfd : fuel ≠ dst) (hfs : fuel ≠ scratch)
    (hld : level ≠ dst) (hls : level ≠ scratch) (hds : dst ≠ scratch)
    (n : ℕ) (r : Registers k) (hf : r.stack fuel = List.replicate n true)
    (hl : r.stack level = []) (hd : r.stack dst = []) (hs : r.stack scratch = []) :
    ∃ t ≤ fieldCost baseFields r + n*(fieldCost (topFields level) (levelRegisters level n) + 3)+1,
      ∃ s, (printAmplifier fuel level dst scratch).Executes x r s t ∧
        s.stack fuel = [] ∧ s.stack level = List.replicate n true ∧ s.head = r.head ∧
        (∀ i, i ≠ fuel → i ≠ level → s.stack i = r.stack i) ∧
        s.reversed = (fieldBits baseFields r ++ levelStream level 0 n).reverse ++ r.reversed := by
  let r₀ : Registers k := { r with reversed := (fieldBits baseFields r).reverse ++ r.reversed }
  obtain ⟨base, hb, hbase⟩ := emitFields_executes x hds baseFields r hd hs (fun a ha i hi => by
    unfold baseFields ruleFields at ha
    obtain ⟨⟨u,v⟩, _, ha⟩ := List.mem_flatMap.mp ha
    rcases List.mem_append.mp ha with ha | ha
    all_goals
      rcases List.mem_cons.mp ha with he | he
      · subst a; simp at hi
      · obtain ⟨⟨_,_⟩, _, hw⟩ := List.mem_flatMap.mp he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> simp at hi)
  let goalBits := (fieldBits baseFields r ++ levelStream level 0 n).reverse ++ r.reversed
  let inv (j : ℕ) (s : Registers k) : Prop :=
    j ≤ n ∧ s.stack fuel = List.replicate j true ∧
      s.stack level = List.replicate (n-j) true ∧ s.head = r.head ∧
      (∀ i, i ≠ fuel → i ≠ level → s.stack i = r.stack i) ∧
      (levelStream level (n-j) j).reverse ++ s.reversed = goalBits
  have hstart : inv n r₀ := by
    simp [inv, r₀, goalBits, hf, hl, List.reverse_append, List.append_assoc]
  have step (j : ℕ) (s : Registers k) (h : inv (j+1) s)
      (hF : s.stack fuel = List.replicate (j+1) true) :
      ∃ t ≤ fieldCost (topFields level) (levelRegisters level n)+1, ∃ z,
        (printLevel level dst scratch).Executes x (lowerFuel fuel s) z t ∧ inv j z ∧
          z.stack fuel = List.replicate j true := by
    obtain ⟨hj, _, hL, hH, hkeep, hrev⟩ := h
    let u := lowerFuel fuel s
    have hD : u.stack dst = [] := by
      simpa [u, lowerFuel, Function.update_of_ne hfd.symm] using
        (hkeep dst hfd.symm hld.symm).trans hd
    have hS : u.stack scratch = [] := by
      simpa [u, lowerFuel, Function.update_of_ne hfs.symm] using
        (hkeep scratch hfs.symm hls.symm).trans hs
    have hL' : u.stack level = List.replicate (n-(j+1)) true := by
      simpa [u, lowerFuel, Function.update_of_ne hfl.symm] using hL
    obtain ⟨t, ht, hrun⟩ := printLevel_executes x hld hls hds (n-(j+1)) n u
      (Nat.sub_le _ _) hL' hD hS
    let z : Registers k :=
      { u with
        stack := update u.stack level (List.replicate (n-(j+1)+1) true)
        reversed := (levelBits level (n-(j+1))).reverse ++ u.reversed }
    have hfuel : z.stack fuel = List.replicate j true := by
      simp [z, u, lowerFuel, Function.update_of_ne hfl, hF, List.replicate_succ]
    have hadd : n-(j+1)+1 = n-j := by omega
    have hstream : levelStream level (n-(j+1)) (j+1) =
        levelBits level (n-(j+1)) ++ levelStream level (n-j) j := by
      unfold levelStream
      rw [List.range'_succ, List.flatMap_cons, hadd]
    refine ⟨t, ht, z, hrun, ⟨by omega, hfuel, by simp [z, hadd], hH, ?_, ?_⟩, hfuel⟩
    · intro i hi hli
      simpa [z, u, lowerFuel, Function.update_of_ne hi, Function.update_of_ne hli] using hkeep i hi hli
    · simpa [z, u, lowerFuel, hstream, List.reverse_append, List.append_assoc] using hrev
  obtain ⟨t, ht, z, hrun, hz⟩ := repeatWithFuel_executes x fuel (printLevel level dst scratch)
    inv _ step n r₀ hstart hf
  obtain ⟨_, hF, hL, hH, hkeep, hh⟩ := hz
  change t ≤ n*(fieldCost (topFields level) (levelRegisters level n) + 3)+1 at ht
  exact ⟨base+t, by omega, z, .seq hbase hrun, hF, by simpa using hL, hH, hkeep,
    by simpa [levelStream, goalBits] using hh⟩


private def ruleStream {n : ℕ} (rs : List (RuleData n)) : Bits :=
  rs.flatMap (Specs.JointGeometry.BinaryModel.encodePair
    Specs.JointGeometry.BinaryModel.encodeWord Specs.JointGeometry.BinaryModel.encodeWord)

private def mapRuleData {α β : Type} (f : α → β) (r : RuleRecords α) : RuleRecords β :=
  (r.1.map fun (j,e) => (f j,e), r.2.map fun (j,e) => (f j,e))

private def canonicalAmpIndex (r n : ℕ) (h : (r+1)*10 ≤ n) (a : Amplifier.TaggedAlphabet r) :
    Fin n :=
  Fin.castLE h (finProdFinEquiv (a.1, levelIndex a.2))

private theorem canonicalAmpIndex_val (r n : ℕ) (h : (r+1)*10 ≤ n)
    (a : Amplifier.TaggedAlphabet r) :
    (canonicalAmpIndex r n h a).val = (levelIndex a.2).val + 10*a.1.val := rfl

private theorem levelBits_eq {k : ℕ} (level : Fin k) (j n : ℕ) (h : (j+2)*10 ≤ n) :
    levelBits level j = ruleStream (topData j (canonicalAmpIndex (j+1) n h)) := by
  let index (i : Fin 20) : Affine k := ⟨i.val, List.replicate 10 level⟩
  let name (i : Fin 20) : Fin n := ⟨10*j+i, by have := i.isLt; omega⟩
  let smallIndex : Amplifier.TaggedAlphabet 1 → Fin 20 :=
    (Equiv.prodCongr (Equiv.refl (Fin 2)) levelIndex).trans finProdFinEquiv
  let small := topData 0 smallIndex
  have he (i : Fin 20) : (index i).eval (levelRegisters level j) = (name i).val := by
    simp [index, Affine.eval, levelRegisters, name]
    omega
  change fieldBits (ruleFields index small) (levelRegisters level j) = _
  rw [ruleFields_bits index name _ he]
  change ruleStream (small.map (mapRuleData name)) = _
  have lower (a : Amplifier.LevelLetter) :
      name (smallIndex (Amplifier.taggedLower 0 (Amplifier.taggedTop 0 a))) =
        canonicalAmpIndex (j+1) n h (Amplifier.taggedLower j (Amplifier.taggedTop j a)) := by
    apply Fin.ext
    change 10*j + ((levelIndex a).val + 10*0) = (levelIndex a).val + 10*j
    omega
  have upper (a : Amplifier.LevelLetter) :
      name (smallIndex (Amplifier.taggedTop 1 a)) =
        canonicalAmpIndex (j+1) n h (Amplifier.taggedTop (j+1) a) := by
    apply Fin.ext
    change 10*j + ((levelIndex a).val + 10*1) = (levelIndex a).val + 10*(j+1)
    omega
  congr 1
  simp [small, topData, linkData, mapRuleData, symbol, lower, upper]

private theorem baseFields_bits {k : ℕ} (r : Registers k) (n : ℕ) (hn : 10 ≤ n) :
    fieldBits baseFields r = ruleStream (baseData (canonicalAmpIndex 0 n hn)) := by
  let name (i : Fin 10) := Fin.castLE hn i
  have h (i : Fin 10) : (⟨i.val, []⟩ : Affine k).eval r = (name i).val := by
    simp [Affine.eval, name]
  unfold baseFields
  rw [ruleFields_bits _ name _ h]
  change ruleStream ((baseData (fun a => levelIndex a.2)).map (mapRuleData name)) = _
  rfl

private theorem amplifier_stream {k : ℕ} (level : Fin k) (r : Registers k)
    (j n : ℕ) (h : (j+1)*10 ≤ n) :
    fieldBits baseFields r ++ levelStream level 0 j =
      ruleStream (amplifierData j (canonicalAmpIndex j n h)) := by
  induction j with
  | zero => simpa [levelStream, amplifierData] using baseFields_bits r n h
  | succ j ih =>
    have h' : (j+1)*10 ≤ n := by omega
    have hco : canonicalAmpIndex (j+1) n h ∘ Amplifier.taggedLower j =
        canonicalAmpIndex j n h' := by
      funext a
      apply Fin.ext
      rfl
    have ht : levelStream level 0 (j+1) = levelStream level 0 j ++ levelBits level j := by
      simp [levelStream, List.range'_1_concat]
    rw [ht, ← List.append_assoc, ih h', levelBits_eq level j n h]
    rw [amplifierData, hco]
    exact List.flatMap_append.symm

theorem printAmplifier_records {k : ℕ} (x : Bits) {fuel level dst scratch : Fin k}
    (hfl : fuel ≠ level) (hfd : fuel ≠ dst) (hfs : fuel ≠ scratch)
    (hld : level ≠ dst) (hls : level ≠ scratch) (hds : dst ≠ scratch)
    (j n : ℕ) (h : (j+1)*10 ≤ n) (r : Registers k)
    (hf : r.stack fuel = List.replicate j true)
    (hl : r.stack level = []) (hd : r.stack dst = []) (hs : r.stack scratch = []) :
    ∃ t ≤ fieldCost baseFields r + j*(fieldCost (topFields level) (levelRegisters level j) + 3)+1,
      ∃ s, (printAmplifier fuel level dst scratch).Executes x r s t ∧
        s.stack fuel = [] ∧ s.stack level = List.replicate j true ∧ s.head = r.head ∧
        (∀ i, i ≠ fuel → i ≠ level → s.stack i = r.stack i) ∧
        s.reversed = (ruleStream (amplifierData j (canonicalAmpIndex j n h))).reverse ++ r.reversed := by
  rw [← amplifier_stream level r]
  exact printAmplifier_executes x hfl hfd hfs hld hls hds j r hf hl hd hs


private theorem sumLengths_scale {k : ℕ} (terms : List (Fin k)) (r s : Registers k) (N : ℕ)
    (h : ∀ i ∈ terms, (r.stack i).length ≤ N*(s.stack i).length) :
    (terms.map fun i => (r.stack i).length).sum ≤ N*(terms.map fun i => (s.stack i).length).sum := by
  induction terms with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem fieldCost_scale {k : ℕ} (as : List (Affine k)) (r s : Registers k) (N : ℕ)
    (hN : 1 ≤ N) (h : ∀ i, (r.stack i).length ≤ N*(s.stack i).length) :
    fieldCost as r ≤ N*fieldCost as s := by
  have hv (a : Affine k) : a.eval r ≤ N*a.eval s := by
    simp only [Affine.eval, Nat.mul_add]
    exact Nat.add_le_add
      (by simpa using Nat.mul_le_mul_right a.offset hN)
      (sumLengths_scale _ _ _ _ (fun i _ => h i))
  unfold fieldCost
  rw [Nat.mul_add]
  refine Nat.add_le_add ?_ (by simpa using hN)
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have ha := Nat.mul_le_mul_left 16 (hv a)
    have hc := Nat.mul_le_mul_right (2*a.terms.length+3) hN
    have h' := Nat.add_le_add (Nat.add_le_add ha hc) ih
    rw [Nat.one_mul, Nat.mul_left_comm 16 N, Nat.mul_add] at h'
    simpa only [Nat.add_assoc] using h' 

private def amplifierOutput (x : Bits) : Bits :=
  ruleStream (amplifierData x.length (canonicalAmpIndex x.length ((x.length+1)*10) le_rfl))

theorem amplifierOutput_time : BinaryModel.PolyTimeComputable amplifierOutput := by
  let fuel : Fin 4 := 0
  let level : Fin 4 := 1
  let dst : Fin 4 := 2
  let scratch : Fin 4 := 3
  let topCost := fieldCost (topFields level) (levelRegisters level 1)
  let baseCost := fieldCost (baseFields (k := 4)) (Registers.empty 4)
  let bound := Polynomial.C (baseCost+topCost+10) * (Polynomial.X+1)^2
  apply JointGeometry.Transducers.polynomialPrograms
    (.seq (countInput fuel) (printAmplifier fuel level dst scratch)) amplifierOutput bound
  intro x
  let n := x.length
  let r₀ := Registers.empty 4
  let r : Registers 4 :=
    { r₀ with head := (n : ℤ), stack := update r₀.stack fuel (List.replicate n true) }
  have hcount : (countInput fuel).Executes x r₀ r (2*n+1) := by
    simpa [n, r, r₀, Registers.empty] using countInput_executes x fuel 0 r₀ rfl (Nat.zero_le _)
  obtain ⟨t, ht, s, hprint, _, _, _, _, hout⟩ := printAmplifier_records x
    (fuel := fuel) (level := level) (dst := dst) (scratch := scratch)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    n ((n+1)*10) le_rfl r (by simp [r])
    (by simp [r, r₀, Registers.empty, Function.update_of_ne (show level ≠ fuel by decide)])
    (by simp [r, r₀, Registers.empty, Function.update_of_ne (show dst ≠ fuel by decide)])
    (by simp [r, r₀, Registers.empty, Function.update_of_ne (show scratch ≠ fuel by decide)])
  have hc := fieldCost_scale (topFields level) (levelRegisters level n) (levelRegisters level 1)
    (n+1) (by omega) (fun i => by
      by_cases hi : i = level
      · subst i; simp [levelRegisters]
      · simp [levelRegisters, Function.update_of_ne hi, Registers.empty])
  change fieldCost (topFields level) (levelRegisters level n) ≤ (n+1)*topCost at hc
  have hd : fieldCost (baseFields (k := 4)) r ≤ baseCost := by
    have hbase (a : Affine 4) (ha : a ∈ baseFields) : a.terms = [] := by
      unfold baseFields ruleFields at ha
      obtain ⟨⟨u,v⟩, _, hv⟩ := List.mem_flatMap.mp ha
      rcases List.mem_append.mp hv with he | he
      all_goals
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · obtain ⟨⟨_,_⟩, _, hw⟩ := List.mem_flatMap.mp he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> rfl
    exact fieldCost_mono baseFields r r₀ (fun a ha i hi => by simp [hbase a ha] at hi)
  have htime := Nat.mul_le_mul_left n (Nat.add_le_add_right hc 3)
  refine ⟨s, 2*n+1+t, ?_, .seq hcount hprint, ?_⟩
  · have he : bound.eval x.length = (baseCost+topCost+10)*(n+1)^2 := by simp [bound, n]
    rw [he]
    have hb' : baseCost ≤ baseCost*(n+1)^2 := by
      simpa only [Nat.mul_one] using
        (Nat.mul_le_mul_left baseCost (show 1 ≤ (n+1)^2 by nlinarith))
    have hp : n*(n+1) ≤ (n+1)^2 := by nlinarith
    have hp' := Nat.mul_le_mul_left topCost hp
    have hg : 5*n+2 ≤ 10*(n+1)^2 := by nlinarith
    calc
      2*n+1+t ≤ baseCost + topCost*(n*(n+1)) + (5*n+2) := by
        nlinarith only [ht, hd, htime]
      _ ≤ baseCost*(n+1)^2 + topCost*(n+1)^2 + 10*(n+1)^2 :=
        Nat.add_le_add (Nat.add_le_add hb' hp') hg
      _ = (baseCost+topCost+10)*(n+1)^2 := by ring
  · simpa [r, r₀, Registers.empty, amplifierOutput, n] using congrArg List.reverse hout


open CounterMachine.Simulation (Base levelPolynomial)
open Specs.JointGeometry.BinaryModel (Machine)

private def headerFields {k : ℕ} (m : Machine 1) (inputSize level : Fin k) : List (Affine k) :=
  let P := Fintype.card (CounterMachine.Stack.PushState (Base m))
  let Q := Fintype.card (FixedControl m)
  [⟨31+3*P+3*Q, List.replicate 10 level ++ List.replicate (3*P) inputSize⟩,
   ⟨16+4*P+staticArity m, List.replicate 10 level ++ List.replicate (loadBlockArity m) inputSize⟩]

def printHeader {k : ℕ} (m : Machine 1) (inputSize level dst scratch : Fin k) : Program k :=
  emitFields dst scratch (headerFields m inputSize level)

private theorem headerFields_bits {k : ℕ} (m : Machine 1) (p : Polynomial ℕ) (x : Bits)
    (inputSize level : Fin k) (r : Registers k) (hi : (r.stack inputSize).length = x.length)
    (hl : (r.stack level).length = (levelPolynomial m p).eval x.length) :
    fieldBits (headerFields m inputSize level) r =
      encodeNat (compiledInput m p x).arity ++ encodeNat (compiledInput m p x).rules.length := by
  have harity :
      (compiledInput m p x).arity =
        ((levelPolynomial m p).eval x.length+1)*10 +
          (((x.length+1)*Fintype.card (CounterMachine.Stack.PushState (Base m)) +
            Fintype.card (FixedControl m) + 6) +
            ((x.length+1)*Fintype.card (CounterMachine.Stack.PushState (Base m)) +
            Fintype.card (FixedControl m) + 6)*2 + 3) := rfl
  rw [compiledInput_ruleCount, harity]
  simp only [headerFields, fieldBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply congrArg₂ List.append <;> apply congrArg encodeNat
  all_goals
    simp only [Affine.eval, List.map_append, List.sum_append, List.map_replicate,
      List.sum_const_nat, hi, hl]
    ring

theorem printHeader_executes {k : ℕ} (m : Machine 1) (p : Polynomial ℕ) (x : Bits)
    {inputSize level dst scratch : Fin k}
    (hid : inputSize ≠ dst) (his : inputSize ≠ scratch)
    (hld : level ≠ dst) (hls : level ≠ scratch) (hds : dst ≠ scratch)
    (r : Registers k) (hi : r.stack inputSize = List.replicate x.length true)
    (hl : r.stack level = List.replicate ((levelPolynomial m p).eval x.length) true)
    (hd : r.stack dst = []) (hs : r.stack scratch = []) :
    ∃ t ≤ fieldCost (headerFields m inputSize level) r,
      (printHeader m inputSize level dst scratch).Executes x r
        { r with reversed :=
          (encodeNat (compiledInput m p x).arity ++
            encodeNat (compiledInput m p x).rules.length).reverse ++ r.reversed } t := by
  rw [← headerFields_bits m p x inputSize level r (by simp [hi]) (by simp [hl])]
  apply emitFields_executes x hds _ r hd hs
  intro a ha i h
  simp only [headerFields, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  all_goals
    rcases List.mem_append.mp h with h | h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hld, hls, by simp [hl]⟩
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hid, his, by simp [hi]⟩


/-- Horner evaluation with unary registers for the parameter and accumulator.
The disposable register holds the preceding accumulator during multiplication. -/
def evalCoefficients {k : ℕ} (input acc temp scratch : Fin k) : List ℕ → Program k
  | [] => addConstant acc 0
  | c :: rest => .seq (evalCoefficients input acc temp scratch rest)
      (.seq (transferStack acc temp) (.seq (addProduct temp input acc scratch) (addConstant acc c)))

private def coefficientPolynomial : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: rest => Polynomial.C c + coefficientPolynomial rest * Polynomial.X

private def coefficientTime : List ℕ → Polynomial ℕ
  | [] => 1
  | c :: rest => coefficientTime rest + coefficientPolynomial rest *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) + Polynomial.C (c+3)

theorem evalCoefficients_executes {k : ℕ} (x : Bits) {input acc temp scratch : Fin k}
    (hia : input ≠ acc) (hit : input ≠ temp) (his : input ≠ scratch)
    (hat : acc ≠ temp) (has : acc ≠ scratch) (hts : temp ≠ scratch)
    (cs : List ℕ) (r : Registers k) (n : ℕ) (hi : r.stack input = List.replicate n true)
    (ha : r.stack acc = []) (ht : r.stack temp = []) (hs : r.stack scratch = []) :
    (evalCoefficients input acc temp scratch cs).Executes x r
      { r with stack := update r.stack acc (List.replicate ((coefficientPolynomial cs).eval n) true) }
      ((coefficientTime cs).eval n) := by
  induction cs with
  | nil =>
    simpa [evalCoefficients, coefficientTime, coefficientPolynomial, ha, Function.update_eq_self] using
      addConstant_executes x acc 0 r
  | cons c cs ih =>
    let v := (coefficientPolynomial cs).eval n
    let s : Registers k := { r with stack := update r.stack acc (List.replicate v true) }
    let u : Registers k := { r with stack := update (update r.stack acc []) temp (List.replicate v true) }
    let z : Registers k := { r with stack := update r.stack acc (List.replicate (v*n) true) }
    have hS : s.stack acc = List.replicate v true := by simp [s]
    have hT : s.stack temp = [] := by simp [s, Function.update_of_ne hat.symm, ht]
    have h₁ := JointGeometry.Transducers.transferStack_correct x acc temp s hat
    rw [hS, hT, List.reverse_replicate, List.append_nil, List.length_replicate] at h₁
    have hsu : { s with stack := update (update s.stack acc []) temp (List.replicate v true) } = u := by
      refine registers_ext rfl ?_ rfl
      simp [s, u, Function.update_idem]
    rw [hsu] at h₁
    have huI : u.stack input = List.replicate n true := by
      simp [u, Function.update_of_ne hit, Function.update_of_ne hia, hi]
    have huT : u.stack temp = List.replicate v true := by simp [u]
    have huS : u.stack scratch = [] := by
      simp [u, Function.update_of_ne has.symm, Function.update_of_ne hts.symm, hs]
    have h₂ := addProduct_executes x hit.symm hat.symm hts hia his has v n u huT huI huS
    have huz : productState u temp acc v n = z := by
      refine registers_ext rfl ?_ rfl
      funext j
      by_cases hja : j = acc
      · subst j; simp [productState, u, z, Function.update_of_ne hat]
      by_cases hjt : j = temp
      · subst j; simp [productState, u, z, Function.update_of_ne hat.symm, ht]
      · simp [productState, u, z, Function.update_of_ne hja, Function.update_of_ne hjt]
    rw [huz] at h₂
    have h₃ := addConstant_executes x acc c z
    have hz : { z with stack := update z.stack acc (List.replicate c true ++ z.stack acc) } =
        { r with stack := update r.stack acc (List.replicate (c+v*n) true) } := by
      refine registers_ext rfl ?_ rfl
      simp [z, Function.update_idem]
    rw [hz] at h₃
    have hc : (coefficientTime (c :: cs)).eval n =
        (coefficientTime cs).eval n + ((2*v+1)+(v*(4*n+4)+1+(c+1))) := by
      simp [coefficientTime, v]
      ring
    rw [evalCoefficients, hc]
    simp only [coefficientPolynomial, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]
    exact .seq ih (.seq h₁ (.seq h₂ h₃))


private theorem coefficientPolynomial_surjective (p : Polynomial ℕ) :
    ∃ cs, coefficientPolynomial cs = p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[], rfl⟩
  | MC p a _ _ ih =>
    obtain ⟨cs, rfl⟩ := ih
    cases cs with
    | nil => exact ⟨[a], by simp [coefficientPolynomial]⟩
    | cons c cs =>
      exact ⟨(c+a) :: cs, by simp only [coefficientPolynomial, Polynomial.C_add]; ac_rfl⟩
  | MX p _ ih =>
    obtain ⟨cs, rfl⟩ := ih
    exact ⟨0 :: cs, by simp [coefficientPolynomial]⟩

/-- A fixed polynomial admits a stack program with polynomial execution time
on unary parameters. Only the accumulator changes. -/
theorem evaluatePolynomial (p : Polynomial ℕ) {k : ℕ} {input acc temp scratch : Fin k}
    (hia : input ≠ acc) (hit : input ≠ temp) (his : input ≠ scratch)
    (hat : acc ≠ temp) (has : acc ≠ scratch) (hts : temp ≠ scratch) :
    ∃ program : Program k, ∃ bound : Polynomial ℕ, ∀ (x : Bits) (n : ℕ) (r : Registers k),
      r.stack input = List.replicate n true → r.stack acc = [] → r.stack temp = [] →
      r.stack scratch = [] →
      program.Executes x r { r with stack := update r.stack acc (List.replicate (p.eval n) true) }
        (bound.eval n) := by
  obtain ⟨cs, rfl⟩ := coefficientPolynomial_surjective p
  exact ⟨evalCoefficients input acc temp scratch cs, coefficientTime cs,
    fun x n r => evalCoefficients_executes x hia hit his hat has hts cs r n⟩


private def endpointFields {k : ℕ} (m : Machine 1) (inputSize level : Fin k) : List (Affine k) :=
  let P := Fintype.card (CounterMachine.Stack.PushState (Base m))
  let Q := Fintype.card (FixedControl m)
  let terms := List.replicate 10 level ++ List.replicate P inputSize
  let start := 10+P+Q
  [⟨1, []⟩, ⟨start, terms⟩, ⟨1, []⟩, ⟨1, []⟩, ⟨start+3, terms⟩, ⟨1, []⟩]

def printEndpoints {k : ℕ} (m : Machine 1) (inputSize level dst scratch : Fin k) : Program k :=
  emitFields dst scratch (endpointFields m inputSize level)

private theorem endpointFields_bits {k : ℕ} (m : Machine 1) (p : Polynomial ℕ) (x : Bits)
    (inputSize level : Fin k) (r : Registers k) (hi : (r.stack inputSize).length = x.length)
    (hl : (r.stack level).length = (levelPolynomial m p).eval x.length) :
    fieldBits (endpointFields m inputSize level) r =
      Specs.JointGeometry.BinaryModel.encodeWord (compiledInput m p x).left ++
      Specs.JointGeometry.BinaryModel.encodeWord (compiledInput m p x).right := by
  let R := (levelPolynomial m p).eval x.length
  let P := Fintype.card (CounterMachine.Stack.PushState (Base m))
  let Q := Fintype.card (FixedControl m)
  let offset := (R+1)*10 + ((x.length+1)*P+Q)
  change _ = encodeNat 1 ++ (encodeNat offset ++ encodeNat 1 ++ []) ++
    (encodeNat 1 ++ (encodeNat (offset+3) ++ encodeNat 1 ++ []))
  have h₁ : 10+P+Q + (10*R + P*x.length) = offset := by dsimp [offset]; ring
  have h₂ : 10+P+Q+3 + (10*R + P*x.length) = offset+3 := by dsimp [offset]; ring
  simp only [fieldBits, endpointFields, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Affine.eval, List.map_nil, List.sum_nil, Nat.add_zero, List.map_append, List.sum_append,
    List.map_replicate, List.sum_const_nat, hi, hl]
  change encodeNat 1 ++ (encodeNat (10+P+Q+(10*R+P*x.length)) ++
    (encodeNat 1 ++ (encodeNat 1 ++ (encodeNat (10+P+Q+3+(10*R+P*x.length)) ++ encodeNat 1)))) = _
  simp [h₁, h₂, List.append_assoc]

theorem printEndpoints_executes {k : ℕ} (m : Machine 1) (p : Polynomial ℕ) (x : Bits)
    {inputSize level dst scratch : Fin k}
    (hid : inputSize ≠ dst) (his : inputSize ≠ scratch)
    (hld : level ≠ dst) (hls : level ≠ scratch) (hds : dst ≠ scratch)
    (r : Registers k) (hi : r.stack inputSize = List.replicate x.length true)
    (hl : r.stack level = List.replicate ((levelPolynomial m p).eval x.length) true)
    (hd : r.stack dst = []) (hs : r.stack scratch = []) :
    ∃ t ≤ fieldCost (endpointFields m inputSize level) r,
      (printEndpoints m inputSize level dst scratch).Executes x r
        { r with reversed :=
          (Specs.JointGeometry.BinaryModel.encodeWord (compiledInput m p x).left ++
            Specs.JointGeometry.BinaryModel.encodeWord (compiledInput m p x).right).reverse ++ r.reversed } t := by
  rw [← endpointFields_bits m p x inputSize level r (by simp [hi]) (by simp [hl])]
  apply emitFields_executes x hds _ r hd hs
  intro a ha i h
  simp only [endpointFields, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try contradiction
  all_goals
    rcases List.mem_append.mp h with h | h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hld, hls, by simp [hl]⟩
    · rw [List.eq_of_mem_replicate h]
      exact ⟨hid, his, by simp [hi]⟩


section ControlPrinter

open CounterMachine.Simulation (Control TMState table initialSymbol initialIndex jump digit
  Side scratch lowerIndex loadDigit compile)
open CounterMachine.Stack (PushState pushProgram)
open Specs.JointGeometry.Amplifier (LevelLetter TaggedAlphabet taggedTop)
open Specs.JointGeometry.BinaryModel (bitSymbol)

private abbrev LocalControl (m : Machine 1) := (Fin 4 × PushState (Base m)) ⊕ FixedControl m

private def placeControl {m : Machine 1} {n : ℕ} (positions : Fin 4 → Fin (n+1)) :
    LocalControl m → Control m n
  | .inl (i, phase) => .load (positions i) phase
  | .inr q => fixedState m n q

private abbrev mapInstr := @CounterMachine.Simulation.Instruction.mapState

private def placeLetter {m : Machine 1} {n r : ℕ} (positions : Fin 4 → Fin (n+1)) :
    QueryAlphabet 0 (LocalControl m) → QueryAlphabet r (Control m n)
  | .inl a => .inl (taggedTop r a.2)
  | .inr (.inr i) => counterLetter i
  | .inr (.inl (.inl q)) => controlLetter (.inl (q.map (placeControl positions) id))
  | .inr (.inl (.inr (q,b))) => controlLetter (.inr (q.map (placeControl positions) id,b))

private def liftLocal {m : Machine 1} (i : Option (Instruction (LocalControl m))) :
    Option (Instruction (State (LocalControl m))) := i.map liftInstruction

private theorem instructionData_place {m : Machine 1} {n r z : ℕ}
    (atPos : Fin 4 → Fin (n+1)) (name : QueryAlphabet r (Control m n) → Fin z)
    (q : LocalControl m) (i : Option (Instruction (LocalControl m))) :
    instructionData (name ∘ placeLetter atPos) (.inl q) (liftLocal i) =
      instructionData name (.inl (placeControl atPos q))
        ((i.map (mapInstr (placeControl atPos))).map liftInstruction) := by
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

private def zeroLoadTable (m : Machine 1) (b : Option Bool) :
    Option (Instruction (LocalControl m)) :=
  let q : LocalControl m := .inr (.inl (m.start, (b.map bitSymbol).getD 0))
  some (.branch scratch q q)

private def loadTable (m : Machine 1) (b : Bool) (phase : PushState (Base m)) :
    Option (Instruction (LocalControl m)) :=
  (((pushProgram (digit m (bitSymbol b)) Side.right.counter scratch).instruction phase).map
    (mapInstr (fun ph => .inl (2,ph)))).orElse
      (fun _ => some (.branch scratch (.inl (1,.drain)) (.inl (1,.drain))))

private theorem mapInstr_comp {A B C : Type} (f : A → B) (g : B → C) (instr : Instruction A) :
    mapInstr g (mapInstr f instr) = mapInstr (g ∘ f) instr := by cases instr <;> rfl

private theorem loadTable_place (m : Machine 1) (x : Bits) (atPos : Fin 4 → Fin (x.length+1))
    (phase : PushState (Base m)) (h : (atPos 2).val ≠ 0)
    (hp : atPos 1 = lowerIndex (atPos 2)) :
    (loadTable m (x.tail[(atPos 2).val-1]?.getD false) phase).map (mapInstr (placeControl atPos)) =
      table m x (.load (atPos 2) phase) := by
  rw [show table m x (.load (atPos 2) phase) = _ from table.eq_1 .., ite_eq_right h]
  unfold loadTable loadDigit
  generalize ho : (pushProgram _ _ _).instruction phase = instr
  cases instr with
  | none => simp [placeControl, hp, jump, CounterMachine.Simulation.Instruction.mapState]
  | some i => cases i <;> rfl

private def fixedTable (m : Machine 1) (q : FixedControl m) :
    Option (Instruction (LocalControl m)) :=
  (table m [] (fixedState m 0 q)).map
    (mapInstr fun c =>
      match splitControls m 0 c with
      | .inl (_,ph) => .inl (0,ph)
      | .inr d => .inr d)

private theorem fixedTable_place (m : Machine 1) (x : Bits) (atPos : Fin 4 → Fin (x.length+1))
    (q : FixedControl m) :
    (fixedTable m q).map (mapInstr (placeControl atPos)) =
      table m x (fixedState m x.length q) := by
  rcases q with (⟨q,a⟩ | (⟨q,d,a,phase⟩ | (⟨q,d,phase⟩ | (i | (i | ⟨⟩)))))
  · simp only [fixedTable, fixedState, splitControls] 
    cases ht : m.transition q (fun _ => a) with
    | halt b => cases b <;> simp [table, ht, jump, CounterMachine.Simulation.Instruction.mapState, placeControl, fixedState, splitControls]
    | next q' write move =>
      cases hm : move 0 <;>
        simp [table, ht, hm, jump, CounterMachine.Simulation.Instruction.mapState, placeControl, fixedState, splitControls]
  · cases phase <;>
      simp [fixedTable, fixedState, splitControls, table, pushProgram, placeControl, jump, CounterMachine.Simulation.Instruction.mapState]
  · cases phase <;>
      simp [fixedTable, fixedState, splitControls, table, CounterMachine.Stack.popProgram,
        placeControl, jump, CounterMachine.Simulation.Instruction.mapState]
  · by_cases h : i.val + 1 < 3 <;>
      simp [fixedTable, fixedState, splitControls, table, CounterMachine.Simulation.afterDrain,
        placeControl, CounterMachine.Simulation.Instruction.mapState, h]
  · rfl
  · rfl


private abbrev constantField {k : ℕ} (v : ℕ) : Affine k := ⟨v,[]⟩
private abbrev registerField {k : ℕ} (s : Fin k) : Affine k := ⟨0,[s]⟩
private def plusField {k : ℕ} (a b : Affine k) : Affine k :=
  ⟨a.offset+b.offset,a.terms++b.terms⟩
private def scaleField {k : ℕ} (v : ℕ) (a : Affine k) : Affine k :=
  ⟨v*a.offset,(List.replicate v a.terms).flatten⟩

private theorem eval_constantField {k : ℕ} (v : ℕ) (r : Registers k) :
    (constantField v).eval r = v := by simp [Affine.eval]

private theorem eval_registerField {k : ℕ} (s : Fin k) (r : Registers k) :
    (registerField s).eval r = (r.stack s).length := by simp [Affine.eval]

private theorem eval_plusField {k : ℕ} (a b : Affine k) (r : Registers k) :
    (plusField a b).eval r = a.eval r + b.eval r := by
  simp [plusField, Affine.eval, List.sum_append]
  omega

private theorem eval_scaleField {k : ℕ} (v : ℕ) (a : Affine k) (r : Registers k) :
    (scaleField v a).eval r = v*a.eval r := by
  have h : (((List.replicate v a.terms).flatten).map fun i => (r.stack i).length).sum =
      v * (a.terms.map fun i => (r.stack i).length).sum := by
    induction v with
    | zero => simp
    | succ v ih => simp [List.replicate_succ, List.sum_append, Nat.succ_mul, Nat.add_comm]
  simp [scaleField, Affine.eval, Nat.mul_add]

private def loadingRank (m : Machine 1) (phase : PushState (Base m)) : ℕ :=
  (Fintype.equivFin _ phase).val

private def fixedRank (m : Machine 1) (q : FixedControl m) : ℕ :=
  (Fintype.equivFin _ q).val

private abbrev loadingCard (m : Machine 1) := Fintype.card (PushState (Base m))
private abbrev fixedCard (m : Machine 1) := Fintype.card (FixedControl m)
private abbrev concreteIndex (m : Machine 1) (n : ℕ) :=
  programIndex (Fintype.equivFin (PushState (Base m))) (Fintype.equivFin (FixedControl m)) n

private def controlBaseField {k : ℕ} (m : Machine 1) (inputSize : Fin k) : Affine k :=
  plusField (constantField (loadingCard m + fixedCard m))
    (scaleField (loadingCard m) (registerField inputSize))

private def stateField {k : ℕ} (m : Machine 1) (inputSize : Fin k) (slots : Fin 4 → Affine k) :
    State (LocalControl m) → Affine k
  | .inl (.inl (i,ph)) =>
      plusField (constantField (loadingRank m ph)) (scaleField (loadingCard m) (slots i))
  | .inl (.inr q) => plusField (constantField (loadingCard m + fixedRank m q))
      (scaleField (loadingCard m) (registerField inputSize))
  | .inr (b,i) => plusField (controlBaseField m inputSize)
      (constantField (i.val+3*(finTwoEquiv.symm b).val))

private def localLetterField {k : ℕ} (m : Machine 1) (inputSize level : Fin k)
    (slots : Fin 4 → Affine k) : QueryAlphabet 0 (LocalControl m) → Affine k
  | .inl a => plusField (constantField (levelIndex a.2).val) (scaleField 10 (registerField level))
  | .inr (.inl (.inl q)) => plusField (scaleField 10 (plusField (registerField level) (constantField 1)))
      (stateField m inputSize slots q)
  | .inr (.inl (.inr (q,b))) =>
    plusField (scaleField 10 (plusField (registerField level) (constantField 1)))
      (plusField (plusField (controlBaseField m inputSize) (constantField (6+(finTwoEquiv.symm b).val)))
        (scaleField 2 (stateField m inputSize slots q)))
  | .inr (.inr i) => plusField (scaleField 10 (plusField (registerField level) (constantField 1)))
      (plusField (scaleField 3 (controlBaseField m inputSize)) (constantField (18+i.val)))

private theorem eval_controlBase {k : ℕ} (m : Machine 1) (inputSize : Fin k)
    (s : Registers k) (n : ℕ) (hn : (s.stack inputSize).length = n) :
    (controlBaseField m inputSize).eval s = (n+1)*loadingCard m+fixedCard m := by
  simp only [controlBaseField, eval_plusField, eval_scaleField, eval_constantField, eval_registerField, hn]
  ring

private theorem eval_stateField {k n : ℕ} (m : Machine 1) (inputSize : Fin k)
    (slots : Fin 4 → Affine k) (atPos : Fin 4 → Fin (n+1)) (s : Registers k)
    (hn : (s.stack inputSize).length = n) (hs : ∀ i, (slots i).eval s = (atPos i).val)
    (q : State (LocalControl m)) :
    (stateField m inputSize slots q).eval s =
      queryStateRank (concreteIndex m n) (q.map (placeControl atPos) id) := by
  rcases q with (⟨i,ph⟩ | q) | ⟨b,i⟩
  · simp only [stateField, eval_plusField, eval_constantField, eval_scaleField, hs,
      Sum.map_inl, placeControl, queryStateRank, programIndex_load_val, loadingRank]
  · simp only [stateField, eval_plusField, eval_constantField, eval_scaleField, eval_registerField, hn,
      Sum.map_inl, placeControl, queryStateRank, fixedState, programIndex_fixed_val, fixedRank]
    ring
  · simp only [stateField, eval_plusField, eval_constantField, eval_controlBase _ _ _ _ hn,
      Sum.map_inr, id_eq, queryStateRank]

private theorem eval_localLetterField {k n r : ℕ} (m : Machine 1) (inputSize level : Fin k)
    (slots : Fin 4 → Affine k) (atPos : Fin 4 → Fin (n+1)) (s : Registers k)
    (hn : (s.stack inputSize).length = n) (hr : (s.stack level).length = r)
    (hs : ∀ i, (slots i).eval s = (atPos i).val) (a : QueryAlphabet 0 (LocalControl m)) :
    (localLetterField m inputSize level slots a).eval s =
      (queryIndex (concreteIndex m n) r (placeLetter atPos a)).val := by
  rcases a with a | ((q | ⟨q,b⟩) | i)
  · simp only [localLetterField, eval_plusField, eval_constantField, eval_scaleField, eval_registerField,
      hr, placeLetter, queryIndex_level_val]
    rfl
  · simp only [localLetterField, eval_plusField, eval_constantField, eval_scaleField, eval_registerField,
      hr, placeLetter, queryIndex_state_val, eval_stateField _ _ _ _ _ hn hs]
    ring
  · simp only [localLetterField, eval_plusField, eval_constantField, eval_scaleField, eval_registerField,
      hr, placeLetter, queryIndex_private_val, eval_stateField _ _ _ _ _ hn hs,
      eval_controlBase _ _ _ _ hn]
    ring
  · simp only [localLetterField, eval_plusField, eval_constantField, eval_scaleField, eval_registerField,
      hr, placeLetter, queryIndex_counter_val, eval_controlBase _ _ _ _ hn]
    ring


private def rows {m : Machine 1} (as : List (LocalControl m × Option (Instruction (LocalControl m)))) :
    List (RuleRecords (QueryAlphabet 0 (LocalControl m))) :=
  as.flatMap fun (q,i) => instructionData id (.inl q) (liftLocal i)

private def staticRows (m : Machine 1) :
    List (LocalControl m × Option (Instruction (LocalControl m))) :=
  (controls (Fintype.equivFin (FixedControl m))).map fun q => (.inr q, fixedTable m q)

private def firstRows (m : Machine 1) (b : Option Bool) :
    List (LocalControl m × Option (Instruction (LocalControl m))) :=
  (controls (Fintype.equivFin (PushState (Base m)))).map fun ph => (.inl (0,ph), zeroLoadTable m b)

private def laterRows (m : Machine 1) (b : Bool) :
    List (LocalControl m × Option (Instruction (LocalControl m))) :=
  (controls (Fintype.equivFin (PushState (Base m)))).map fun ph => (.inl (2,ph), loadTable m b ph)

private def acceptLocal (m : Machine 1) : LocalControl m :=
  .inr (.inr (.inr (.inr (.inr (.inr ())))))

private def chainProgram (m : Machine 1) : CounterMachine.Program (LocalControl m) where
  initial := .inl (3,.drain)
  accepting := acceptLocal m
  instruction := fun _ => none
  initial_ne_accepting := by intro h; cases h
  accepting_halts := rfl

private def chains (m : Machine 1) : List (RuleRecords (QueryAlphabet 0 (LocalControl m))) :=
  [false,true].flatMap fun b =>
    ([0,1,2] : List (Fin 3)).flatMap fun i => chainData id (chainProgram m) b i

private theorem mapRows {m : Machine 1} {n r z : ℕ}
    (atPos : Fin 4 → Fin (n+1)) (name : QueryAlphabet r (Control m n) → Fin z)
    (as : List (LocalControl m × Option (Instruction (LocalControl m)))) :
    (rows as).map (mapRuleData (name ∘ placeLetter atPos)) =
      as.flatMap (fun (q,i) => instructionData name (.inl (placeControl atPos q))
        ((i.map (mapInstr (placeControl atPos))).map liftInstruction)) := by
  unfold rows
  rw [List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨q, i⟩ _
  dsimp only
  rw [← instructionData_place]
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

private theorem chainData_place {m : Machine 1} {r z : ℕ} (x : Bits)
    (atPos : Fin 4 → Fin (x.length+1)) (h : atPos 3 = initialIndex x)
    (name : QueryAlphabet r (Control m x.length) → Fin z) (b : Bool) (i : Fin 3) :
    (chainData id (chainProgram m) b i).map (mapRuleData (name ∘ placeLetter atPos)) =
      chainData name (compile m x) b i := by
  have hl :
      (nextChainState (chainProgram m) b i).map (placeControl atPos) id =
        nextChainState (compile m x) b i := by
    unfold nextChainState
    split
    · rfl
    · cases b
      · simp only [endpointState, Bool.false_eq_true, ite_false, Sum.map_inl]
        change Sum.inl (Control.load (atPos 3) .drain) = Sum.inl (Control.load (initialIndex x) .drain)
        rw [h]
      · rfl
  have hc (q : State (LocalControl m)) :
      placeLetter (r := r) atPos (controlLetter (.inl q)) =
        controlLetter (.inl (q.map (placeControl atPos) id)) := rfl
  simp only [chainData, mapRuleData, controlData, privatePortData, List.map_cons, List.map_nil,
    Function.comp_apply, id_eq, hc, hl]
  rfl

private def compiledAmplifier (m : Machine 1) (x : Bits) (r : ℕ) :=
  amplifierData r (queryIndex (concreteIndex m x.length) r ∘ amp)

private def compiledBlock (m : Machine 1) (x : Bits) (r : ℕ) (i : Fin (x.length+1)) :=
  (controls (Fintype.equivFin (PushState (Base m)))).flatMap fun ph =>
    instructionData (queryIndex (concreteIndex m x.length) r) (.inl (.load i ph))
      ((table m x (.load i ph)).map liftInstruction)

private def compiledStatic (m : Machine 1) (x : Bits) (r : ℕ) :=
  (controls (Fintype.equivFin (FixedControl m))).flatMap fun q =>
    instructionData (queryIndex (concreteIndex m x.length) r) (.inl (fixedState m x.length q))
      ((table m x (fixedState m x.length q)).map liftInstruction)

private def compiledChains (m : Machine 1) (x : Bits) (r : ℕ) :=
  [false,true].flatMap fun b =>
    ([0,1,2] : List (Fin 3)).flatMap fun i =>
      chainData (queryIndex (concreteIndex m x.length) r) (compile m x) b i

private theorem mapStaticRows (m : Machine 1) (x : Bits) (r : ℕ)
    (atPos : Fin 4 → Fin (x.length+1)) :
    (rows (staticRows m)).map (mapRuleData (queryIndex (concreteIndex m x.length) r ∘ placeLetter atPos)) =
      compiledStatic m x r := by
  rw [mapRows]
  simp only [staticRows, List.flatMap_map, placeControl, fixedTable_place, compiledStatic]

private theorem mapFirstRows (m : Machine 1) (x : Bits) (r : ℕ)
    (atPos : Fin 4 → Fin (x.length+1)) (h : atPos 0 = 0) :
    (rows (firstRows m x.head?)).map
        (mapRuleData (queryIndex (concreteIndex m x.length) r ∘ placeLetter atPos)) =
      compiledBlock m x r 0 := by
  rw [mapRows]
  simp only [firstRows, compiledBlock, List.flatMap_map, placeControl, h]
  apply List.flatMap_congr
  intro phase _
  rw [show table m x (.load 0 phase) = _ from table.eq_1 ..]
  rfl

private theorem mapLaterRows (m : Machine 1) (x : Bits) (r : ℕ)
    (atPos : Fin 4 → Fin (x.length+1)) (h : (atPos 2).val ≠ 0)
    (hp : atPos 1 = lowerIndex (atPos 2)) :
    (rows (laterRows m (x.tail[(atPos 2).val-1]?.getD false))).map
        (mapRuleData (queryIndex (concreteIndex m x.length) r ∘ placeLetter atPos)) =
      compiledBlock m x r (atPos 2) := by
  rw [mapRows]
  simp only [laterRows, compiledBlock, List.flatMap_map, placeControl,
    loadTable_place m x atPos _ h hp]

private theorem mapChains (m : Machine 1) (x : Bits) (r : ℕ)
    (atPos : Fin 4 → Fin (x.length+1)) (h : atPos 3 = initialIndex x) :
    (chains m).map (mapRuleData (queryIndex (concreteIndex m x.length) r ∘ placeLetter atPos)) =
      compiledChains m x r := by
  simp only [chains, compiledChains, List.map_flatMap, chainData_place x atPos h]

private theorem map_ruleFields_bits {k n r : ℕ} (m : Machine 1)
    (inputSize level : Fin k) (slots : Fin 4 → Affine k) (atPos : Fin 4 → Fin (n+1))
    (s : Registers k) (hn : (s.stack inputSize).length = n) (hr : (s.stack level).length = r)
    (hs : ∀ i, (slots i).eval s = (atPos i).val)
    (rs : List (RuleRecords (QueryAlphabet 0 (LocalControl m)))) :
    fieldBits (ruleFields (localLetterField m inputSize level slots) rs) s =
      ruleStream (rs.map (mapRuleData (queryIndex (concreteIndex m n) r ∘ placeLetter atPos))) := by
  rw [ruleFields_bits _ _ _ (eval_localLetterField m inputSize level slots atPos s hn hr hs)]
  unfold ruleStream
  rw [List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨u,v⟩ _
  rfl

private theorem concreteControls (m : Machine 1) (n : ℕ) :
    controls (concreteIndex m n) =
      (List.ofFn fun i : Fin (n+1) =>
        (controls (Fintype.equivFin (PushState (Base m)))).map (Control.load i)).flatten ++
      (controls (Fintype.equivFin (FixedControl m))).map (fixedState m n) := by
  unfold controls
  rw [List.ofFn_add, List.ofFn_mul]
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  · congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    apply (concreteIndex m n).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [programIndex_load_val, Nat.add_comm, Nat.mul_comm]
  · apply congrArg List.ofFn
    funext j
    apply (concreteIndex m n).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [fixedState, programIndex_fixed_val]

private theorem compiledInput_rules (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    let r := (levelPolynomial m p).eval x.length
    (compiledInput m p x).rules = compiledAmplifier m x r ++
      ((List.ofFn (compiledBlock m x r)).flatten ++ compiledStatic m x r) ++ compiledChains m x r := by
  dsimp only [compiledInput, queryInput]
  rw [show programIndex (Fintype.equivFin _) (Fintype.equivFin _) x.length =
    concreteIndex m x.length from rfl, concreteControls]
  have flat {A B : Type} (f : A → List B) (ls : List (List A)) :
      ls.flatten.flatMap f = (ls.map (List.flatMap f)).flatten := by
    induction ls <;> simp_all
  simp only [List.flatMap_append, flat, List.map_ofFn,
    Function.comp_def, compiledAmplifier, compiledStatic, compiledChains,
    show (compile m x).instruction = table m x from rfl]
  set j := (levelPolynomial m p).eval x.length
  let f := fun (q : Control m x.length) => instructionData
    (queryIndex (concreteIndex m x.length) j) (.inl q) ((table m x q).map liftInstruction)
  have hb (i : Fin (x.length+1)) :
      (List.ofFn fun k => Control.load i ((Fintype.equivFin (PushState (Base m))).symm k)).flatMap f =
        compiledBlock m x j i := by
    unfold compiledBlock
    have hl : (List.ofFn fun k => Control.load i ((Fintype.equivFin (PushState (Base m))).symm k)) =
        (controls (Fintype.equivFin (PushState (Base m)))).map (Control.load i) := by
      simp only [List.map_ofFn, Function.comp_def]
    rw [hl, List.flatMap_map]
  have hs : (List.ofFn fun k => fixedState m x.length
      ((Fintype.equivFin (FixedControl m)).symm k)).flatMap f = compiledStatic m x j := by
    unfold compiledStatic
    have hl : (List.ofFn fun k => fixedState m x.length ((Fintype.equivFin (FixedControl m)).symm k)) =
        (controls (Fintype.equivFin (FixedControl m))).map (fixedState m x.length) := by
      simp only [List.map_ofFn, Function.comp_def]
    rw [hl, List.flatMap_map]
  dsimp only [f] at hb hs
  simp only [hb, hs, compiledStatic]


private abbrev InputSize : Fin 8 := 0
private abbrev LevelSize : Fin 8 := 1
private abbrev Fuel : Fin 8 := 2
private abbrev Position : Fin 8 := 3
private abbrev TailSize : Fin 8 := 4
private abbrev AmpLevel : Fin 8 := 5
private abbrev OutScratch : Fin 8 := 6
private abbrev Work : Fin 8 := 7

attribute [local simp] InputSize LevelSize Fuel Position TailSize AmpLevel OutScratch Work

private def zeroSlots : Fin 4 → Affine 8 := fun _ => constantField 0

private def movingSlots (i : Fin 4) : Affine 8 :=
  if i = 1 then registerField Position
  else if i = 2 then plusField (registerField Position) (constantField 1)
  else constantField 0

private def chainSlots (i : Fin 4) : Affine 8 :=
  if i = 3 then registerField TailSize else constantField 0

private def localFields (m : Machine 1) (slots : Fin 4 → Affine 8)
    (rules : List (RuleRecords (QueryAlphabet 0 (LocalControl m)))) : List (Affine 8) :=
  ruleFields (localLetterField m InputSize LevelSize slots) rules

private theorem termOf_scale {k : ℕ} {a : Affine k} {i : Fin k} {v : ℕ}
    (h : i ∈ (scaleField v a).terms) : i ∈ a.terms := by
  obtain ⟨w, hw, hi⟩ := List.mem_flatten.mp h
  exact List.eq_of_mem_replicate hw ▸ hi

private def Uses {k : ℕ} (S : Fin k → Prop) (a : Affine k) : Prop :=
  ∀ i ∈ a.terms, S i

private theorem uses_const {k : ℕ} (S : Fin k → Prop) (n : ℕ) :
    Uses S (constantField n) := by simp [Uses]

private theorem uses_reg {k : ℕ} {S : Fin k → Prop} {i : Fin k} (h : S i) :
    Uses S (registerField i) := by simpa [Uses] using h

private theorem uses_plus {k : ℕ} {S : Fin k → Prop} {a b : Affine k} (ha : Uses S a)
    (hb : Uses S b) : Uses S (plusField a b) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (ha i) (hb i)

private theorem uses_scale {k : ℕ} {S : Fin k → Prop} {a : Affine k} (ha : Uses S a) (v : ℕ) :
    Uses S (scaleField v a) := fun i hi => ha i (termOf_scale hi)

private theorem localLetterField_uses (m : Machine 1) (slots : Fin 4 → Affine 8)
    (S : Fin 8 → Prop) (hs : ∀ i, Uses S (slots i)) (hn : S InputSize) (hr : S LevelSize)
    (a : QueryAlphabet 0 (LocalControl m)) :
    Uses S (localLetterField m InputSize LevelSize slots a) := by
  have base : Uses S (controlBaseField m InputSize) :=
    uses_plus (uses_const _ _) (uses_scale (uses_reg hn) _)
  have state (a : State (LocalControl m)) : Uses S (stateField m InputSize slots a) := by
    rcases a with (⟨i,p⟩ | q) | ⟨b,i⟩
    · exact uses_plus (uses_const _ _) (uses_scale (hs i) _)
    · exact uses_plus (uses_const _ _) (uses_scale (uses_reg hn) _)
    · exact uses_plus base (uses_const _ _)
  have ampBase : Uses S (scaleField 10 (plusField (registerField LevelSize) (constantField 1))) :=
    uses_scale (uses_plus (uses_reg hr) (uses_const _ _)) _
  rcases a with a | ((q | ⟨q,b⟩) | i)
  · exact uses_plus (uses_const _ _) (uses_scale (uses_reg hr) _)
  · exact uses_plus ampBase (state q)
  · exact uses_plus ampBase (uses_plus (uses_plus base (uses_const _ _)) (uses_scale (state q) _))
  · exact uses_plus ampBase (uses_plus (uses_scale base _) (uses_const _ _))

private theorem localFields_uses (m : Machine 1) (slots : Fin 4 → Affine 8)
    (S : Fin 8 → Prop) (hs : ∀ i, Uses S (slots i)) (hn : S InputSize) (hr : S LevelSize)
    (rs : List (RuleRecords (QueryAlphabet 0 (LocalControl m)))) (a : Affine 8)
    (ha : a ∈ localFields m slots rs) : Uses S a := by
  obtain ⟨⟨u,v⟩, _, h⟩ := List.mem_flatMap.mp ha
  have word (w : LetterRecords (QueryAlphabet 0 (LocalControl m)))
      (hw : a ∈ wordFields (localLetterField m InputSize LevelSize slots) w) : Uses S a := by
    rcases List.mem_cons.mp hw with rfl | hh
    · exact uses_const _ _
    · obtain ⟨⟨j,e⟩, _, hk⟩ := List.mem_flatMap.mp hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact localLetterField_uses m slots S hs hn hr j
      · exact uses_const _ _
  rcases List.mem_append.mp h with hu | hv
  · exact word u hu
  · exact word v hv

private def printLocal (m : Machine 1) (slots : Fin 4 → Affine 8)
    (rules : List (RuleRecords (QueryAlphabet 0 (LocalControl m)))) : Program 8 :=
  emitFields OutScratch Work (localFields m slots rules)

private def FieldReady (s : Registers 8) (i : Fin 8) : Prop :=
  i ≠ OutScratch ∧ i ≠ Work ∧ s.stack i = List.replicate (s.stack i).length true

private theorem ready_unary {s : Registers 8} {i : Fin 8} (h₁ : i ≠ OutScratch) (h₂ : i ≠ Work)
    {n : ℕ} (h : s.stack i = List.replicate n true) : FieldReady s i :=
  ⟨h₁, h₂, by simp [h]⟩

private theorem printLocal_exec {n r : ℕ} (m : Machine 1) (x : Bits)
    (slots : Fin 4 → Affine 8) (atPos : Fin 4 → Fin (n+1)) (s : Registers 8)
    (hn : (s.stack InputSize).length = n) (hr : (s.stack LevelSize).length = r)
    (hs : ∀ i, (slots i).eval s = (atPos i).val)
    (hN : FieldReady s InputSize) (hR : FieldReady s LevelSize)
    (hSlots : ∀ i, Uses (FieldReady s) (slots i))
    (hd : s.stack OutScratch = []) (he : s.stack Work = [])
    (rules : List (RuleRecords (QueryAlphabet 0 (LocalControl m)))) :
    ∃ t ≤ fieldCost (localFields m slots rules) s, (printLocal m slots rules).Executes x s
      { s with reversed :=
        (ruleStream (rules.map (mapRuleData (queryIndex (concreteIndex m n) r ∘ placeLetter atPos)))).reverse ++
          s.reversed } t := by
  rw [← map_ruleFields_bits m InputSize LevelSize slots atPos s hn hr hs]
  exact emitFields_executes x (by decide) _ s hd he
    (localFields_uses m slots _ hSlots hN hR rules)


private def printerRegisters (n r fuel pos tail amp : ℕ) (head : ℤ) (out : Bits) : Registers 8 :=
  ⟨head, fun i => List.replicate ((![n,r,fuel,pos,tail,amp,0,0] : Fin 8 → ℕ) i) true, out⟩

private theorem printerRegisters_bound {n r f pos tail amp : ℕ} {h : ℤ} {out : Bits}
    (hf : f ≤ n+r) (hp : pos ≤ n+r) (ht : tail ≤ n+r) (ha : amp ≤ n+r) :
    ∀ i, ((printerRegisters n r f pos tail amp h out).stack i).length ≤ n+r := by
  intro i
  fin_cases i <;> simp [printerRegisters] <;> omega

private def unitRegisters : Registers 8 := ⟨0, fun _ => [true], []⟩

private def staticFields (m : Machine 1) := localFields m zeroSlots (rows (staticRows m))
private def firstFields (m : Machine 1) (b : Option Bool) := localFields m zeroSlots (rows (firstRows m b))
private def laterFields (m : Machine 1) (b : Bool) := localFields m movingSlots (rows (laterRows m b))
private def chainFields (m : Machine 1) := localFields m chainSlots (chains m)

private def rowsCoeff (m : Machine 1) :=
  fieldCost (staticFields m) unitRegisters + fieldCost (chainFields m) unitRegisters +
    (fieldCost (firstFields m none) unitRegisters + fieldCost (firstFields m (some false)) unitRegisters +
      fieldCost (firstFields m (some true)) unitRegisters) +
    (fieldCost (laterFields m false) unitRegisters + fieldCost (laterFields m true) unitRegisters)

private def rowsBound (m : Machine 1) (n r : ℕ) := (n+r+1)*rowsCoeff m

private theorem scaleCost_bound (fs : List (Affine 8)) (s : Registers 8) (N lim : ℕ)
    (h : ∀ i, (s.stack i).length ≤ N) (hc : fieldCost fs unitRegisters ≤ lim) :
    fieldCost fs s ≤ (N+1)*lim :=
  (fieldCost_scale fs s unitRegisters (N+1) (by omega)
    (fun i => by simpa [unitRegisters] using Nat.le_succ_of_le (h i))).trans (Nat.mul_le_mul_left _ hc)

private def printStatic (m : Machine 1) : Program 8 := printLocal m zeroSlots (rows (staticRows m))
private def printChainRules (m : Machine 1) : Program 8 := printLocal m chainSlots (chains m)

private theorem printStatic_exec (m : Machine 1) (x : Bits) (r : ℕ) (out : Bits)
    (f pos tail amp : ℕ) (head : ℤ)
    (hb : ∀ i, ((printerRegisters x.length r f pos tail amp head out).stack i).length ≤ x.length+r) :
    let s := printerRegisters x.length r f pos tail amp head out
    ∃ t ≤ rowsBound m x.length r, (printStatic m).Executes x s
      {s with reversed := (ruleStream (compiledStatic m x r)).reverse ++ out} t := by
  dsimp only
  let s := printerRegisters x.length r f pos tail amp head out
  let slots : Fin 4 → Fin (x.length+1) := fun _ => 0
  obtain ⟨t, ht, h⟩ := printLocal_exec (r := r) m x zeroSlots slots s
    (by simp [s, printerRegisters]) (by simp [s, printerRegisters])
    (by intro i; simp [zeroSlots, slots, eval_constantField])
    (ready_unary (by decide) (by decide) (rfl : s.stack InputSize = _))
    (ready_unary (by decide) (by decide) (rfl : s.stack LevelSize = _))
    (fun _ => uses_const _ _) rfl rfl (rows (staticRows m))
  rw [mapStaticRows] at h
  exact ⟨t, ht.trans (scaleCost_bound (staticFields m) s _ _ hb (by unfold rowsCoeff; omega)), h⟩

private theorem printChainRules_exec (m : Machine 1) (x : Bits) (r : ℕ) (out : Bits)
    (f pos amp : ℕ) (head : ℤ)
    (hb : ∀ i, ((printerRegisters x.length r f pos x.tail.length amp head out).stack i).length ≤ x.length+r) :
    let s := printerRegisters x.length r f pos x.tail.length amp head out
    ∃ t ≤ rowsBound m x.length r, (printChainRules m).Executes x s
      { s with reversed := (ruleStream (compiledChains m x r)).reverse ++ out } t := by
  dsimp only
  let s := printerRegisters x.length r f pos x.tail.length amp head out
  let slots : Fin 4 → Fin (x.length+1) := fun i => if i=3 then initialIndex x else 0
  have hslot (i : Fin 4) : (chainSlots i).eval s = (slots i).val := by
    by_cases hi : i=3 <;>
      simp [chainSlots, slots, hi, eval_constantField, eval_registerField, s, printerRegisters, initialIndex]
  have huse (i : Fin 4) : Uses (FieldReady s) (chainSlots i) := by
    by_cases hi : i=3
    · rw [chainSlots, ite_eq_left hi]
      exact uses_reg (ready_unary (by decide) (by decide) (rfl : s.stack TailSize = _))
    · rw [chainSlots, ite_eq_right hi]
      exact uses_const _ _
  obtain ⟨t, ht, h⟩ := printLocal_exec (r := r) m x chainSlots slots s
    (by simp [s, printerRegisters]) (by simp [s, printerRegisters]) hslot
    (ready_unary (by decide) (by decide) (rfl : s.stack InputSize = _))
    (ready_unary (by decide) (by decide) (rfl : s.stack LevelSize = _))
    huse rfl rfl (chains m)
  rw [mapChains m x r slots (by simp [slots])] at h
  exact ⟨t, ht.trans (scaleCost_bound (chainFields m) s _ _ hb (by unfold rowsCoeff; omega)), h⟩

private def firstBlock (m : Machine 1) : Program 8 :=
  .branch (fun v => v.1.getD false)
    (printLocal m zeroSlots (rows (firstRows m (some true))))
    (.branch (fun v => v.1.isSome)
      (printLocal m zeroSlots (rows (firstRows m (some false))))
      (printLocal m zeroSlots (rows (firstRows m none))))

private def laterBlock (m : Machine 1) : Program 8 :=
  .branch (fun v => v.1.getD false)
    (printLocal m movingSlots (rows (laterRows m true)))
    (printLocal m movingSlots (rows (laterRows m false)))

private theorem firstBlock_exec (m : Machine 1) (x : Bits) (r : ℕ) (out : Bits)
    (f pos tail amp : ℕ)
    (hb : ∀ i, ((printerRegisters x.length r f pos tail amp 0 out).stack i).length ≤ x.length+r) :
    let s := printerRegisters x.length r f pos tail amp 0 out
    ∃ t ≤ rowsBound m x.length r + 2, (firstBlock m).Executes x s
      {s with reversed := (ruleStream (compiledBlock m x r 0)).reverse ++ out} t := by
  dsimp only
  let s := printerRegisters x.length r f pos tail amp 0 out
  let slots : Fin 4 → Fin (x.length+1) := fun _ => 0
  obtain ⟨t, ht, h⟩ := printLocal_exec (r := r) m x zeroSlots slots s
    (by simp [s, printerRegisters]) (by simp [s, printerRegisters])
    (by intro i; simp [zeroSlots, slots, eval_constantField])
    (ready_unary (by decide) (by decide) (rfl : s.stack InputSize = _))
    (ready_unary (by decide) (by decide) (rfl : s.stack LevelSize = _))
    (fun _ => uses_const _ _) rfl rfl (rows (firstRows m x.head?))
  rw [mapFirstRows m x r slots rfl] at h
  have hv : (s.view x).1 = x.head? := by simp [s, Registers.view, printerRegisters, List.head?_eq_getElem?]
  have hc : fieldCost (firstFields m x.head?) unitRegisters ≤ rowsCoeff m := by
    cases h' : x.head? with
    | none => unfold rowsCoeff; omega
    | some b => cases b <;> unfold rowsCoeff <;> omega
  have htime : t ≤ rowsBound m x.length r := ht.trans (scaleCost_bound _ _ _ _ hb hc)
  cases hx : x.head? with
  | none =>
    rw [hx] at h
    exact ⟨1+(1+t), by omega, .no (by change (s.view x).1.getD false = _; simp [hv,hx]) (.no (by change (s.view x).1.isSome = _; simp [hv,hx]) h)⟩
  | some b =>
    cases b
    · rw [hx] at h
      exact ⟨1+(1+t), by omega, .no (by change (s.view x).1.getD false = _; simp [hv,hx]) (.yes (by change (s.view x).1.isSome = _; simp [hv,hx]) h)⟩
    · rw [hx] at h
      exact ⟨1+t, by omega, .yes (by change (s.view x).1.getD false = _; simp [hv,hx]) h⟩

private theorem laterBlock_exec (m : Machine 1) (x : Bits) (r : ℕ) (out : Bits)
    (f pos tail amp : ℕ) (hp : pos < x.length)
    (hb : ∀ i, ((printerRegisters x.length r f pos tail amp ((pos+1 : ℕ) : ℤ) out).stack i).length ≤ x.length+r) :
    let s := printerRegisters x.length r f pos tail amp ((pos+1 : ℕ) : ℤ) out
    ∃ t ≤ rowsBound m x.length r + 1, (laterBlock m).Executes x s
      {s with reversed := (ruleStream (compiledBlock m x r ⟨pos+1, by omega⟩)).reverse ++ out} t := by
  dsimp only
  let s := printerRegisters x.length r f pos tail amp ((pos+1 : ℕ) : ℤ) out
  let slots : Fin 4 → Fin (x.length+1) := fun i =>
    if i=1 then ⟨pos,by omega⟩ else if i=2 then ⟨pos+1,by omega⟩ else 0
  have hslot (i : Fin 4) : (movingSlots i).eval s = (slots i).val := by
    by_cases hi : i=1
    · simp [movingSlots, slots, hi, eval_registerField, s, printerRegisters]
    · by_cases hj : i=2 <;> simp [movingSlots, slots, hi, hj, eval_plusField, eval_constantField,
        eval_registerField, s, printerRegisters]
  have huse (i : Fin 4) : Uses (FieldReady s) (movingSlots i) := by
    have hP := ready_unary (show Position ≠ OutScratch by decide) (show Position ≠ Work by decide)
      (rfl : s.stack Position = _)
    by_cases hi : i=1
    · rw [movingSlots, ite_eq_left hi]
      exact uses_reg hP
    · by_cases hj : i=2
      · rw [movingSlots, ite_eq_right hi, ite_eq_left hj]
        exact uses_plus (uses_reg hP) (uses_const _ _)
      · rw [movingSlots, ite_eq_right hi, ite_eq_right hj]
        exact uses_const _ _
  let b := x[pos+1]?.getD false
  obtain ⟨t, ht, h⟩ := printLocal_exec (r := r) m x movingSlots slots s
    (by simp [s, printerRegisters]) (by simp [s, printerRegisters]) hslot
    (ready_unary (by decide) (by decide) (rfl : s.stack InputSize = _))
    (ready_unary (by decide) (by decide) (rfl : s.stack LevelSize = _))
    huse rfl rfl (rows (laterRows m b))
  have hbit : x.tail[(slots 2).val-1]?.getD false = b := by
    simp [slots, b, List.getElem?_tail]
  rw [← hbit, mapLaterRows m x r slots (by simp [slots]) (by apply Fin.ext; simp [slots, lowerIndex])] at h
  have hv : (s.view x).1.getD false = b := by
    have hn : ¬ ((pos : ℤ)+1) < 0 := by omega
    simp [s, Registers.view, printerRegisters, b, hn]
  have hc : fieldCost (laterFields m b) unitRegisters ≤ rowsCoeff m := by
    cases hb' : b <;> unfold rowsCoeff <;> omega
  have htime : t ≤ rowsBound m x.length r := ht.trans (scaleCost_bound _ _ _ _ hb hc)
  cases hx : b
  · rw [hbit, hx] at h
    exact ⟨1+t, by omega, .no (by change (s.view x).1.getD false = _; exact hv.trans hx) h⟩
  · rw [hbit, hx] at h
    exact ⟨1+t, by omega, .yes (by change (s.view x).1.getD false = _; exact hv.trans hx) h⟩


private def advanceInput (increase : Bool) : Program 8 :=
  scanEdit (fun i => if increase && decide (i = Position) then .push true else .keep) .right

private theorem advanceInput_exec (x : Bits) (b : Bool) (n r f pos tail amp head : ℕ) (out : Bits) :
    (advanceInput b).Executes x (printerRegisters n r f pos tail amp head out)
      (printerRegisters n r f (pos+b.toNat) tail amp ((head+1 : ℕ) : ℤ) out) 1 := by
  have he :
      (⟨fun i => if b && decide (i = Position) then .push true else .keep, .right, none⟩ : Edit 8).apply
          (printerRegisters n r f pos tail amp head out) =
        printerRegisters n r f (pos+b.toNat) tail amp ((head+1 : ℕ) : ℤ) out := by
    refine registers_ext (by simp [Edit.apply, Move.offset, printerRegisters]) ?_ rfl
    funext i
    cases b <;> fin_cases i <;>
      simp [Edit.apply, printerRegisters, StackChange.apply, List.replicate_succ]
  exact he ▸ .edit (fun _ => _) _

private theorem discardFuel_exec (x : Bits) (n r f pos tail amp head : ℕ) (out : Bits) :
    (discardTop Fuel).Executes x (printerRegisters n r (f+1) pos tail amp head out)
      (printerRegisters n r f pos tail amp head out) 1 := by
  have h := discardTop_executes x Fuel (printerRegisters n r (f+1) pos tail amp head out)
  have he : lowerFuel Fuel (printerRegisters n r (f+1) pos tail amp head out) =
      printerRegisters n r f pos tail amp head out := by
    refine registers_ext rfl ?_ rfl
    funext i
    fin_cases i <;> simp [lowerFuel, printerRegisters, Function.update_apply, List.replicate_succ]
  rwa [he] at h

private def blockBits (m : Machine 1) (x : Bits) (r i : ℕ) : Bits :=
  if hi : i < x.length+1 then ruleStream (compiledBlock m x r ⟨i,hi⟩) else []

private def blockStream (m : Machine 1) (x : Bits) (r start count : ℕ) : Bits :=
  (List.range' start count).flatMap (blockBits m x r)

private theorem blockStream_next (m : Machine 1) (x : Bits) (r j n : ℕ) :
    blockStream m x r j (n+1) = blockBits m x r j ++ blockStream m x r (j+1) n := by
  simp [blockStream, List.range'_succ]

private theorem blockStream_full (m : Machine 1) (x : Bits) (r : ℕ) :
    blockStream m x r 0 (x.length+1) =
      ruleStream ((List.ofFn (compiledBlock m x r)).flatten) := by
  have aux {A : Type} (f : A → List Bool) (ls : List (List A)) :
      ls.flatten.flatMap f = ls.flatMap (List.flatMap f) := by induction ls <;> simp_all
  unfold ruleStream blockStream
  rw [aux, List.ofFn_eq_map, List.flatMap_map, ← List.range_eq_range']
  have h : (List.finRange (x.length+1)).map Fin.val = List.range (x.length+1) :=
    by
      apply List.ext_getElem
      · simp
      · intro i h₁ h₂
        simp
  rw [← h, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  simp [blockBits, i.isLt, ruleStream]

private def laterLoop (m : Machine 1) : Program 8 :=
  repeatWithFuel Fuel (.seq (laterBlock m) (advanceInput true))

private theorem laterLoop_exec (m : Machine 1) (x : Bits) (r count pos tail amp : ℕ) (out : Bits)
    (hpos : pos + count = x.length) (htail : tail ≤ x.length) (hamp : amp ≤ r) :
    ∃ t ≤ count*(rowsBound m x.length r + 5)+1, (laterLoop m).Executes x
      (printerRegisters x.length r count pos tail amp ((pos+1 : ℕ) : ℤ) out)
      (printerRegisters x.length r 0 x.length tail amp ((x.length+1 : ℕ) : ℤ)
        ((blockStream m x r (pos+1) count).reverse ++ out)) t := by
  induction count generalizing pos out with
  | zero =>
    have he : pos = x.length := by omega
    subst pos
    refine ⟨1, by simp, ?_⟩
    simp only [laterLoop, repeatWithFuel, Nat.zero_mul, Nat.zero_add, blockStream,
      List.range'_zero, List.flatMap_nil, List.reverse_nil, List.nil_append]
    exact .done (nonempty_nil (by rfl))
  | succ j ih =>
    have hp : pos < x.length := by omega
    let chunk := blockBits m x r (pos+1)
    let out' := chunk.reverse ++ out
    have hd := discardFuel_exec x x.length r j pos tail amp (pos+1) out
    obtain ⟨t, ht, hb⟩ := laterBlock_exec m x r out j pos tail amp hp
      (printerRegisters_bound (by omega) (by omega) (by omega) (by omega))
    have he :
        { printerRegisters x.length r j pos tail amp ((pos+1 : ℕ) : ℤ) out with
          reversed := (ruleStream (compiledBlock m x r ⟨pos+1, by omega⟩)).reverse ++ out } =
        printerRegisters x.length r j pos tail amp ((pos+1 : ℕ) : ℤ) out' := by
      simp [out', chunk, blockBits, show pos+1 < x.length+1 by omega, printerRegisters]
    rw [he] at hb
    have ha := advanceInput_exec x true x.length r j pos tail amp (pos+1) out'
    obtain ⟨u, hu, hl⟩ := ih (pos+1) out' (by omega)
    have hfinal :
        (blockStream m x r (pos+1+1) j).reverse ++ out' =
          (blockStream m x r (pos+1) (j+1)).reverse ++ out := by
      simp [blockStream_next, out', chunk, List.reverse_append, List.append_assoc]
    rw [hfinal] at hl
    have hs : nonemptyStack Fuel
        ((printerRegisters x.length r (j+1) pos tail amp ((pos+1 : ℕ) : ℤ) out).view x) = true :=
      nonempty_cons (b := true) (bs := List.replicate j true) (by rfl)
    refine ⟨1+(1+(t+1))+u, ?_, .next hs (.seq hd (.seq hb ha)) hl⟩
    rw [Nat.succ_mul]
    omega

private def printLoader (m : Machine 1) : Program 8 :=
  .seq (firstBlock m) (.seq (advanceInput false) (laterLoop m))

private theorem printLoader_exec (m : Machine 1) (x : Bits) (r tail amp : ℕ) (out : Bits)
    (htail : tail ≤ x.length) (hamp : amp ≤ r) :
    ∃ t ≤ rowsBound m x.length r + 3 + (x.length*(rowsBound m x.length r+5)+1),
      (printLoader m).Executes x (printerRegisters x.length r x.length 0 tail amp 0 out)
        (printerRegisters x.length r 0 x.length tail amp ((x.length+1 : ℕ) : ℤ)
          ((ruleStream ((List.ofFn (compiledBlock m x r)).flatten)).reverse ++ out)) t := by
  let first := blockBits m x r 0
  let out' := first.reverse ++ out
  obtain ⟨t, ht, hb⟩ := firstBlock_exec m x r out x.length 0 tail amp
    (printerRegisters_bound (by omega) (by omega) (by omega) (by omega))
  have hh : ruleStream (compiledBlock m x r 0) = first := by simp [first, blockBits]
  rw [hh] at hb
  have ha := advanceInput_exec x false x.length r x.length 0 tail amp 0 out'
  obtain ⟨u, hu, hl⟩ := laterLoop_exec m x r x.length 0 tail amp out' (by omega) htail hamp
  have he : (blockStream m x r 1 x.length).reverse ++ out' =
    (ruleStream ((List.ofFn (compiledBlock m x r)).flatten)).reverse ++ out := by
    rw [← blockStream_full, blockStream_next]
    simp [out', first, List.reverse_append, List.append_assoc]
  rw [he] at hl
  exact ⟨t+(1+u), by omega, .seq hb (.seq ha hl)⟩


private def initializeInput : Program 8 :=
  .seq (countInput InputSize)
    (.seq (addUnary InputSize Fuel Work)
      (.seq (walkInput Fuel .left) (.seq (addUnary InputSize TailSize Work) (discardTop TailSize))))

private theorem initializeInput_exec (x : Bits) :
    initializeInput.Executes x (Registers.empty 8)
      (printerRegisters x.length 0 0 0 x.tail.length 0 0 []) (12*x.length+7) := by
  let n := x.length
  let a := printerRegisters n 0 0 0 0 0 n []
  let b := printerRegisters n 0 n 0 0 0 n []
  let c := printerRegisters n 0 0 0 0 0 0 []
  let d := printerRegisters n 0 0 0 n 0 0 []
  have ha : (countInput InputSize).Executes x (Registers.empty 8) a (2*n+1) := by
    have h := countInput_executes x InputSize 0 (Registers.empty 8) rfl (by omega)
    have he : { Registers.empty 8 with
        head := (x.length : ℤ)
        stack := update (Registers.empty 8).stack InputSize (List.replicate x.length true) } = a := by
      refine registers_ext rfl ?_ rfl
      funext i; fin_cases i <;> rfl
    simpa only [Nat.sub_zero, Registers.empty, List.append_nil] using
      (show (countInput InputSize).Executes x (Registers.empty 8) a (2*n+1) from by
        convert h using 1 <;> try rw [← he] <;> simp [n, Registers.empty])
  have hb := addUnary_executes x (src := InputSize) (dst := Fuel) (scratch := Work)
    (by decide) (by decide) (by decide) n a rfl rfl
  have hb' : { a with stack := update a.stack Fuel (List.replicate n true ++ a.stack Fuel) } = b := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> simp [a,b,printerRegisters, Function.update_apply]
  rw [hb'] at hb
  have hc := JointGeometry.Transducers.walkInput_correct x Fuel .left b
  have hc' : { b with
      stack := update b.stack Fuel []
      head := b.head + ((b.stack Fuel).length : ℤ) * Move.left.offset } = c := by
    refine registers_ext (by simp [b,c,printerRegisters, Move.offset]) ?_ rfl
    funext i; fin_cases i <;> rfl
  rw [hc'] at hc
  change (walkInput Fuel .left).Executes x b c (2 * (List.replicate n true).length+1) at hc
  rw [List.length_replicate] at hc
  have hd := addUnary_executes x (src := InputSize) (dst := TailSize) (scratch := Work)
    (by decide) (by decide) (by decide) n c rfl rfl
  have hd' : { c with stack := update c.stack TailSize (List.replicate n true ++ c.stack TailSize) } = d := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> simp [c,d,printerRegisters, Function.update_apply]
  rw [hd'] at hd
  have he := discardTop_executes x TailSize d
  have he' : lowerFuel TailSize d = printerRegisters n 0 0 0 x.tail.length 0 0 [] := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> simp [lowerFuel, d, printerRegisters, Function.update_apply, List.length_tail, n]
  rw [he'] at he
  have htime : 12*x.length+7 = (2*n+1)+((4*n+2)+((2*n+1)+((4*n+2)+1))) := by dsimp [n]; omega
  rw [htime]
  exact .seq ha (.seq hb (.seq hc (.seq hd he)))

private theorem copyLevel_exec (x : Bits) (r : ℕ) (out : Bits) :
    (addUnary LevelSize Fuel Work).Executes x (printerRegisters x.length r 0 0 x.tail.length 0 0 out)
      (printerRegisters x.length r r 0 x.tail.length 0 0 out) (4*r+2) := by
  let s := printerRegisters x.length r 0 0 x.tail.length 0 0 out
  have h := addUnary_executes x (src := LevelSize) (dst := Fuel) (scratch := Work)
    (by decide) (by decide) (by decide) r s rfl rfl
  have he : { s with stack := update s.stack Fuel (List.replicate r true ++ s.stack Fuel) } =
      printerRegisters x.length r r 0 x.tail.length 0 0 out := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> simp [s, printerRegisters, Function.update_apply]
  rwa [he] at h

private theorem copySize_exec (x : Bits) (r : ℕ) (out : Bits) :
    (addUnary InputSize Fuel Work).Executes x (printerRegisters x.length r 0 0 x.tail.length r 0 out)
      (printerRegisters x.length r x.length 0 x.tail.length r 0 out) (4*x.length+2) := by
  let s := printerRegisters x.length r 0 0 x.tail.length r 0 out
  have h := addUnary_executes x (src := InputSize) (dst := Fuel) (scratch := Work)
    (by decide) (by decide) (by decide) x.length s rfl rfl
  have he : { s with stack := update s.stack Fuel (List.replicate x.length true ++ s.stack Fuel) } =
      printerRegisters x.length r x.length 0 x.tail.length r 0 out := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> simp [s, printerRegisters, Function.update_apply]
  rwa [he] at h

private theorem tail_bound (x : Bits) : x.tail.length ≤ x.length := by simp

private theorem printAmplifier_stage (m : Machine 1) (x : Bits) (r : ℕ) (out : Bits) :
    let base := fieldCost baseFields unitRegisters
    let top := fieldCost (topFields AmpLevel) unitRegisters
    ∃ t ≤ (x.length+r+1)*base + r*((x.length+r+1)*top+3)+1,
      (printAmplifier Fuel AmpLevel OutScratch Work).Executes x
        (printerRegisters x.length r r 0 x.tail.length 0 0 out)
        (printerRegisters x.length r 0 0 x.tail.length r 0
          ((ruleStream (compiledAmplifier m x r)).reverse ++ out)) t := by
  dsimp only
  let s := printerRegisters x.length r r 0 x.tail.length 0 0 out
  obtain ⟨t, ht, z, hz, hf, hl, hh, hkeep, hout⟩ := printAmplifier_records x
    (fuel := Fuel) (level := AmpLevel) (dst := OutScratch) (scratch := Work)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    r ((r+1)*10 + (((x.length+1)*loadingCard m+fixedCard m+6)+
      ((x.length+1)*loadingCard m+fixedCard m+6)*2+3)) (Nat.le_add_right _ _) s rfl rfl rfl rfl
  have he : canonicalAmpIndex r _ (by omega) =
      queryIndex (concreteIndex m x.length) r ∘ amp := by
    funext a
    apply Fin.ext
    rfl
  rw [he] at hout
  have he' : z = printerRegisters x.length r 0 0 x.tail.length r 0
      ((ruleStream (compiledAmplifier m x r)).reverse ++ out) := by
    refine registers_ext hh ?_ hout
    funext i
    by_cases h₁ : i = Fuel
    · subst i; exact hf
    by_cases h₂ : i = AmpLevel
    · subst i; exact hl
    rw [hkeep i h₁ h₂]
    fin_cases i <;> first | contradiction | rfl
  rw [he'] at hz
  have hcbase := scaleCost_bound baseFields s _ (fieldCost baseFields unitRegisters)
    (printerRegisters_bound (by omega) (by omega) (by have := tail_bound x; omega) (by omega)) le_rfl
  have hctop := scaleCost_bound (topFields AmpLevel) (levelRegisters AmpLevel r) (x.length+r)
    (fieldCost (topFields AmpLevel) unitRegisters) (fun i => by
      by_cases h : i=AmpLevel
      · subst i; simp [levelRegisters]
      · simp [levelRegisters, Function.update_of_ne h, Registers.empty]) le_rfl
  have hmt := Nat.mul_le_mul_left r (Nat.add_le_add_right hctop 3)
  exact ⟨t, by omega, hz⟩


private theorem encodedStream (m : Machine 1) (p : Polynomial ℕ) (x : Bits) :
    let r := (levelPolynomial m p).eval x.length
    let a := compiledInput m p x
    BinaryModel.encodeReplacement a =
      (encodeNat a.arity ++ encodeNat a.rules.length) ++
      ruleStream (compiledAmplifier m x r) ++
      ruleStream ((List.ofFn (compiledBlock m x r)).flatten) ++
      ruleStream (compiledStatic m x r) ++ ruleStream (compiledChains m x r) ++
      (Specs.JointGeometry.BinaryModel.encodeWord a.left ++
        Specs.JointGeometry.BinaryModel.encodeWord a.right) := by
  let r := (levelPolynomial m p).eval x.length
  let a := compiledInput m p x
  let header := encodeNat a.arity ++ encodeNat a.rules.length
  let endpoints := Specs.JointGeometry.BinaryModel.encodeWord a.left ++
    Specs.JointGeometry.BinaryModel.encodeWord a.right
  have hs : ruleStream a.rules =
      ruleStream (compiledAmplifier m x r) ++ ruleStream ((List.ofFn (compiledBlock m x r)).flatten) ++
        ruleStream (compiledStatic m x r) ++ ruleStream (compiledChains m x r) := by
    have ha {n : ℕ} (u v : List (RuleData n)) :
        ruleStream (u ++ v) = ruleStream u ++ ruleStream v := List.flatMap_append
    calc
      ruleStream a.rules =
          ruleStream (compiledAmplifier m x r ++
            ((List.ofFn (compiledBlock m x r)).flatten ++ compiledStatic m x r) ++
            compiledChains m x r) := congrArg ruleStream (compiledInput_rules m p x)
      _ = _ := by simp only [ha, List.append_assoc]
  calc
    BinaryModel.encodeReplacement a = header ++ ruleStream a.rules ++ endpoints := by
      simp only [BinaryModel.encodeReplacement, Specs.JointGeometry.BinaryModel.encodeReplacement,
        Specs.JointGeometry.BinaryModel.encodeList, header, endpoints, ruleStream, List.append_assoc]
    _ = _ := by rw [hs]; simp only [header, endpoints, List.append_assoc, a, r]

private def finishEncoding (m : Machine 1) (evaluate : Program 8) : Program 8 :=
  .seq initializeInput
    (.seq evaluate
      (.seq (printHeader m InputSize LevelSize OutScratch Work)
        (.seq (addUnary LevelSize Fuel Work)
          (.seq (printAmplifier Fuel AmpLevel OutScratch Work)
            (.seq (addUnary InputSize Fuel Work)
              (.seq (printLoader m)
                (.seq (printStatic m)
                  (.seq (printChainRules m) (printEndpoints m InputSize LevelSize OutScratch Work)))))))))

private theorem compiledInput_time (m : Machine 1) (p : Polynomial ℕ) :
    BinaryModel.PolyTimeComputable (fun x => BinaryModel.encodeReplacement (compiledInput m p x)) := by
  let R := levelPolynomial m p
  obtain ⟨evaluate, evaluationTime, hEval⟩ :=
    evaluatePolynomial R (input := InputSize) (acc := LevelSize) (temp := Fuel) (scratch := Work)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let H := fieldCost (headerFields m InputSize LevelSize) unitRegisters
  let B := fieldCost (baseFields (k := 8)) unitRegisters
  let T := fieldCost (topFields AmpLevel) unitRegisters
  let D := fieldCost (endpointFields m InputSize LevelSize) unitRegisters
  let M := rowsCoeff m
  let S := Polynomial.X + R + 1
  let U := S * Polynomial.C M
  let bound := evaluationTime + Polynomial.C 16 * Polynomial.X + Polynomial.C 4 * R +
    S * Polynomial.C (H+B+D) + R * (S * Polynomial.C T + Polynomial.C 3) +
    Polynomial.X * (U + Polynomial.C 5) + Polynomial.C 3 * U + Polynomial.C 16
  apply JointGeometry.Transducers.polynomialPrograms (finishEncoding m evaluate) _ bound
  intro x
  let n := x.length
  let r := R.eval n
  let tail := x.tail.length
  let a := compiledInput m p x
  let w₀ := encodeNat a.arity ++ encodeNat a.rules.length
  let w₁ := ruleStream (compiledAmplifier m x r)
  let w₂ := ruleStream ((List.ofFn (compiledBlock m x r)).flatten)
  let w₃ := ruleStream (compiledStatic m x r)
  let w₄ := ruleStream (compiledChains m x r)
  let w₅ := Specs.JointGeometry.BinaryModel.encodeWord a.left ++
    Specs.JointGeometry.BinaryModel.encodeWord a.right
  let o₀ := w₀.reverse ++ []
  let o₁ := w₁.reverse ++ o₀
  let o₂ := w₂.reverse ++ o₁
  let o₃ := w₃.reverse ++ o₂
  let o₄ := w₄.reverse ++ o₃
  let o₅ := w₅.reverse ++ o₄
  have ht : tail ≤ n := tail_bound x
  have h₀ := initializeInput_exec x
  have h₁ := hEval x n (printerRegisters n 0 0 0 tail 0 0 []) rfl rfl rfl rfl
  have hE : { printerRegisters n 0 0 0 tail 0 0 [] with
      stack := update (printerRegisters n 0 0 0 tail 0 0 []).stack LevelSize (List.replicate r true) } =
      printerRegisters n r 0 0 tail 0 0 [] := by
    refine registers_ext rfl ?_ rfl
    funext i; fin_cases i <;> rfl
  rw [hE] at h₁
  let s := printerRegisters n r 0 0 tail 0 0 []
  obtain ⟨h, hh, h₂⟩ := printHeader_executes m p x
    (inputSize := InputSize) (level := LevelSize) (dst := OutScratch) (scratch := Work)
    (by decide) (by decide) (by decide) (by decide) (by decide) s rfl rfl rfl rfl
  have hcH := scaleCost_bound (headerFields m InputSize LevelSize) s (n+r) H
    (printerRegisters_bound (by omega) (by omega) (by omega) (by omega)) le_rfl
  have h₃ := copyLevel_exec x r o₀
  obtain ⟨amp, hamp, h₄⟩ := printAmplifier_stage m x r o₀
  have h₅ := copySize_exec x r o₁
  obtain ⟨load, hload, h₆⟩ := printLoader_exec m x r tail r o₁ ht le_rfl
  obtain ⟨stat, hstat, h₇⟩ := printStatic_exec m x r o₂ 0 n tail r ((n+1 : ℕ) : ℤ)
    (printerRegisters_bound (by omega) (by omega) (by omega) (by omega))
  obtain ⟨chain, hchain, h₈⟩ := printChainRules_exec m x r o₃ 0 n r ((n+1 : ℕ) : ℤ)
    (printerRegisters_bound (by omega) (by omega) (by omega) (by omega))
  let z := printerRegisters n r 0 n tail r ((n+1 : ℕ) : ℤ) o₄
  obtain ⟨last, hlast, h₉⟩ := printEndpoints_executes m p x
    (inputSize := InputSize) (level := LevelSize) (dst := OutScratch) (scratch := Work)
    (by decide) (by decide) (by decide) (by decide) (by decide) z rfl rfl rfl rfl
  have hcD := scaleCost_bound (endpointFields m InputSize LevelSize) z (n+r) D
    (printerRegisters_bound (by omega) (by omega) (by omega) (by omega)) le_rfl
  refine ⟨printerRegisters n r 0 n tail r ((n+1 : ℕ) : ℤ) o₅, _, ?_,
    .seq h₀ (.seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ (.seq h₇ (.seq h₈ h₉)))))))), ?_⟩
  · have hh' : h ≤ (n+r+1)*H := hh.trans hcH
    have hlast' : last ≤ (n+r+1)*D := hlast.trans hcD
    change amp ≤ (n+r+1)*B+r*((n+r+1)*T+3)+1 at hamp
    change load ≤ (n+r+1)*M+3+(n*((n+r+1)*M+5)+1) at hload
    change stat ≤ (n+r+1)*M at hstat
    change chain ≤ (n+r+1)*M at hchain
    have hb : bound.eval x.length = evaluationTime.eval n + 16*n + 4*r +
        (n+r+1)*H + (n+r+1)*B + (n+r+1)*D + r*((n+r+1)*T+3) +
        n*((n+r+1)*M+5) + 3*((n+r+1)*M) + 16 := by
      simp only [bound, S, U, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, ← show n = x.length from rfl, ← show r = R.eval n from rfl]
      ring
    rw [hb]
    change (12*n+7)+(_+(_+((4*r+2)+(_+((4*n+2)+(_+(_+(_+_)))))))) ≤ _
    omega
  · rw [encodedStream]
    simp [printerRegisters, o₅, o₄, o₃, o₂, o₁, o₀, w₅, w₄, w₃, w₂, w₁, w₀, r, R, n, a,
      List.reverse_append, List.append_assoc]

end ControlPrinter

/-- Emit the complete sparse replacement instance in polynomial bit time. -/
theorem polynomialEncoding : Specs.JointGeometry.CounterEncoding.PolynomialEncoding :=
  polynomialEncoding_of_computability compiledInput_time

end UnaryPrinter
end
end JointGeometry.CounterEncoding
