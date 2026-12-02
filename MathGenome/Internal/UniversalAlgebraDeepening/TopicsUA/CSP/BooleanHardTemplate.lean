import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BooleanHardTemplate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Certificates
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeComposition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.VerifierCircuits

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ThreeCNF
namespace TopicsUA.CSP.BooleanHardTemplate

open TimeModelSpec (Word)
open ThreeCNF (Formula Literal Clause)

private theorem gadgetSize : BooleanHardTemplateSpec.GadgetSize := by
  intro F
  refine ⟨rfl, ?_⟩
  simp [ofFormula, List.length_flatten, List.map_ofFn, Function.comp_def, clauseConstraints, Nat.mul_comm]

private abbrev One (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

private theorem diseq_iff_not (a b : Bool) : a ≠ b ↔ b = !a := by
  cases a <;> cases b <;> decide

private theorem one_implication (a b c : Bool) :
    One a (!b) c → a = true → b = true := by
  cases a <;> cases b <;> cases c <;> decide

private def chooseSelectors (a b c : Bool) : Fin 3 → Bool :=
  ![a, !a && b, !a && !b && c]

private theorem chooseSelectors_valid (a b c : Bool) (h : (a || b || c) = true) :
    One (chooseSelectors a b c 0) (chooseSelectors a b c 1) (chooseSelectors a b c 2) := by
  cases a <;> cases b <;> cases c <;> revert h <;> decide

private theorem chooseSelectors_implies (x : Fin 3 → Bool) (i : Fin 3) :
    let u := chooseSelectors (x 0) (x 1) (x 2) i
    One u (!(x i)) (!u && x i) := by
  fin_cases i <;> cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
    simp [chooseSelectors, One, h₀, h₁, h₂]

private theorem clause_eval {n : Nat} (a : Fin n → Bool)
    (c : Clause n) :
    c.eval a = ((clauseLiteral c 0).eval a || (clauseLiteral c 1).eval a ||
      (clauseLiteral c 2).eval a) := rfl

private theorem eval_opposite {n : Nat} (a : Fin n → Bool) (l : Literal n) :
    (opposite l).eval a = !(l.eval a) := by
  rcases l with ⟨i, p⟩
  cases p <;> simp [opposite, ThreeCNF.Literal.eval]

private def Fresh (F : Formula) := Fin F.clauses.length × Fin 3
private def Slot (F : Formula) := Literal F.numVars ⊕ (Fresh F ⊕ Fresh F)

private def slotIndex (F : Formula) : Slot F → Fin (variableCount F)
  | .inl l => literalVar F l
  | .inr (.inl (j, i)) => selector F j i
  | .inr (.inr (j, i)) => slack F j i

private theorem slotIndex_injective (F : Formula) : Function.Injective (slotIndex F) := by
  rintro (⟨x, p⟩ | (⟨j, i⟩ | ⟨j, i⟩)) (⟨y, q⟩ | (⟨k, h⟩ | ⟨k, h⟩)) heq <;>
    have hv := congrArg Fin.val heq <;>
    simp only [slotIndex, literalVar, selector, slack] at hv
  · cases p <;> cases q <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hv
    all_goals
      first
      | exfalso; omega
      | have he : x = y := Fin.ext (by omega)
        subst y
        rfl
  · have := x.isLt
    cases p <;> simp at hv <;> omega
  · have := x.isLt
    cases p <;> simp at hv <;> omega
  · have := y.isLt
    cases q <;> simp at hv <;> omega
  · have := i.isLt
    have := h.isLt
    have hj : j = k := Fin.ext (by omega)
    have hi : i = h := Fin.ext (by omega)
    subst k
    subst h
    rfl
  · have := i.isLt
    have := h.isLt
    omega
  · have := y.isLt
    cases q <;> simp at hv <;> omega
  · have := i.isLt
    have := h.isLt
    omega
  · have := i.isLt
    have := h.isLt
    have hj : j = k := Fin.ext (by omega)
    have hi : i = h := Fin.ext (by omega)
    subst k
    subst h
    rfl

private def SatisfiesGadget (F : Formula) (b : Fin (variableCount F) → Bool) : Prop :=
  (∀ i, b (literalVar F ⟨i, true⟩) ≠ b (literalVar F ⟨i, false⟩)) ∧
  ∀ j,
    One (b (selector F j 0)) (b (selector F j 1)) (b (selector F j 2)) ∧
    ∀ i, One (b (selector F j i)) (b (literalVar F (opposite (clauseLiteral F.clauses[j] i))))
      (b (slack F j i))

private theorem satisfies_iff (F : Formula) (b : Fin (variableCount F) → Bool) :
    Specs.satisfies (ofFormula F) template b ↔ SatisfiesGadget F b := by
  constructor
  · intro h
    constructor
    · intro i
      exact h (complementConstraint F i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro j
      have mem (c) (hc : c ∈ clauseConstraints F j) :
          c ∈ (ofFormula F).constraints :=
        List.mem_append_right _ (List.mem_flatten.mpr
          ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, hc⟩)
      refine ⟨h (selectorConstraint F j) (mem _ (by simp [clauseConstraints])), ?_⟩
      intro i
      exact h (slackConstraint F j i) (mem _ (by fin_cases i <;> simp [clauseConstraints]))
  · rintro ⟨he, hq⟩ c hc
    change c ∈ List.ofFn (complementConstraint F) ++
      (List.ofFn (clauseConstraints F)).flatten at hc
    rcases List.mem_append.mp hc with he' | hq'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he'
      exact he i
    · obtain ⟨cs, hcs, hc⟩ := List.mem_flatten.mp hq'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hcs
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hq j).1
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hq j).2 0
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hq j).2 1
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hq j).2 2
      exact False.elim (List.not_mem_nil hc)

private theorem gadgetCorrect : BooleanHardTemplateSpec.GadgetCorrect := by
  intro F
  constructor
  · rintro ⟨a, ha⟩
    change Fin F.numVars → Bool at a
    let x (j : Fin F.clauses.length) (i : Fin 3) := (clauseLiteral F.clauses[j] i).eval a
    let u (j : Fin F.clauses.length) := chooseSelectors (x j 0) (x j 1) (x j 2)
    let desired : Slot F → Bool
      | .inl l => l.eval a
      | .inr (.inl (j, i)) => u j i
      | .inr (.inr (j, i)) => !(u j i) && x j i
    let b := Function.extend (slotIndex F) desired (fun _ => false)
    have hl (l : Literal F.numVars) : b (literalVar F l) = l.eval a :=
      (slotIndex_injective F).extend_apply desired _ (.inl l)
    have hu (j : Fin F.clauses.length) (i : Fin 3) : b (selector F j i) = u j i :=
      (slotIndex_injective F).extend_apply desired _ (.inr (.inl (j, i)))
    have hv (j : Fin F.clauses.length) (i : Fin 3) : b (slack F j i) = (!(u j i) && x j i) :=
      (slotIndex_injective F).extend_apply desired _ (.inr (.inr (j, i)))
    refine ⟨b, (satisfies_iff F b).mpr ⟨?_, ?_⟩⟩
    · intro i
      rw [hl, hl, diseq_iff_not]
      rfl
    · intro j
      refine ⟨?_, ?_⟩
      · rw [hu, hu, hu]
        exact chooseSelectors_valid _ _ _ (ha _ (List.getElem_mem _))
      · intro i
        rw [hu, hv, hl, eval_opposite]
        exact chooseSelectors_implies (x j) i
  · rintro ⟨b, hb⟩
    obtain ⟨he, hq⟩ := (satisfies_iff F b).mp hb
    change Fin (variableCount F) → Bool at b
    let a : Fin F.numVars → Bool := fun i => b (literalVar F ⟨i, true⟩)
    have hl (l : Literal F.numVars) : b (literalVar F l) = l.eval a := by
      rcases l with ⟨i, p⟩
      cases p
      · exact (diseq_iff_not _ _).mp (he i)
      · rfl
    refine ⟨a, ?_⟩
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    let j : Fin F.clauses.length := ⟨k, hk⟩
    have h := (hq j).1
    have himp (i : Fin 3) (hi : b (selector F j i) = true) :
        (clauseLiteral F.clauses[j] i).eval a = true := by
      have hslack := (hq j).2 i
      rw [hl, eval_opposite] at hslack
      exact one_implication _ _ _ hslack hi
    change F.clauses[j].eval a = true
    rw [clause_eval]
    by_cases h₀ : b (selector F j 0) = true
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl (himp 0 h₀))))
    by_cases h₁ : b (selector F j 1) = true
    · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr (himp 1 h₁))))
    have h₂ : b (selector F j 2) = true := by
      simp only [Bool.not_eq_true] at h₀ h₁
      simpa [One, h₀, h₁, Bool.toNat_eq_one] using h
    exact Bool.or_eq_true_iff.mpr (Or.inr (himp 2 h₂))

private theorem cnfCorrect : BooleanHardTemplateSpec.CNFToCspCorrect := by
  intro w
  cases h : ThreeCNF.decodeFormula w with
  | none => simp [ThreeCNF.language, cnfToCsp, h, TimeModelSpec.cspLanguage,
      TimeModelSpec.decodeInstance]
  | some F =>
    change (∃ G, ThreeCNF.decodeFormula w = some G ∧ ThreeCNF.Satisfiable G) ↔ _
    rw [h]
    simpa [cnfToCsp, h, TimeModelSpec.cspLanguage] using gadgetCorrect F

private theorem reductionOfTime (ht : BooleanHardTemplateSpec.CNFToCspTime) :
    BooleanHardTemplateSpec.CNFReduction :=
  ⟨cnfToCsp, ht, cnfCorrect⟩

private theorem completeOfTime (hCircuit : ThreeCNFSpec.Reduction)
    (ht : BooleanHardTemplateSpec.CNFToCspTime) : BooleanHardTemplateSpec.NPComplete := by
  refine ⟨cspLanguage_inNP enumeration template, ?_⟩
  intro A hA
  exact ManyOneReduction.trans (Circuits.reduceVerifierLanguage A hA)
    (ManyOneReduction.trans hCircuit (reductionOfTime ht))

namespace WordCompiler

open TimeModelSpec (unary readUnary encodeConstraint encodeInstance)
open ThreeCNF (readClause readClauses decodeFormula)

private def disequalityWord (i : Nat) : Word :=
  unary 0 ++ unary (2 * i) ++ unary (2 * i + 1)

private def exactlyOneWord (i j k : Nat) : Word :=
  unary 1 ++ unary i ++ unary j ++ unary k

private def oppositeIndex {n : Nat} (l : Literal n) : Nat :=
  2 * l.var.val + (if l.positive then 1 else 0)

private def gadgetWord {n : Nat} (base : Nat) (c : Clause n) : Word :=
  exactlyOneWord base (base + 1) (base + 2) ++
    exactlyOneWord base (oppositeIndex c.first) (base + 3) ++
    exactlyOneWord (base + 1) (oppositeIndex c.second) (base + 4) ++
    exactlyOneWord (base + 2) (oppositeIndex c.third) (base + 5)

private def pairWords (start : Nat) : Nat → Word
  | 0 => []
  | n + 1 => disequalityWord start ++ pairWords (start + 1) n

private def gadgetWords {n : Nat} (base : Nat) : List (Clause n) → Word
  | [] => []
  | c :: cs => gadgetWord base c ++ gadgetWords (base + 6) cs

private def assemble (n m : Nat) (pairs gadgets : Word) : Word :=
  [true] ++ unary (2 * n + 6 * m) ++ unary (n + 4 * m) ++ pairs ++ gadgets

private theorem encoded_complement (F : Formula) (i : Fin F.numVars) :
    encodeConstraint enumeration (complementConstraint F i) = disequalityWord i.val := by
  unfold encodeConstraint complementConstraint
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [disequalityWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem encoded_selector (F : Formula) (j : Fin F.clauses.length) :
    encodeConstraint enumeration (selectorConstraint F j) =
      exactlyOneWord (2 * F.numVars + 6 * j.val) (2 * F.numVars + 6 * j.val + 1)
        (2 * F.numVars + 6 * j.val + 2) := by
  unfold encodeConstraint selectorConstraint
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [exactlyOneWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

private theorem encoded_slack (F : Formula) (j : Fin F.clauses.length) (i : Fin 3) :
    encodeConstraint enumeration (slackConstraint F j i) =
      exactlyOneWord (2 * F.numVars + 6 * j.val + i.val)
        (oppositeIndex (clauseLiteral F.clauses[j] i))
        (2 * F.numVars + 6 * j.val + 3 + i.val) := by
  have hop (l : Literal F.numVars) : (literalVar F (opposite l)).val = oppositeIndex l := by
    rcases l with ⟨i, p⟩
    cases p <;> rfl
  unfold encodeConstraint slackConstraint
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [exactlyOneWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  change unary 1 ++ (unary (selector F j i).val ++
    (unary (literalVar F (opposite (clauseLiteral F.clauses[j] i))).val ++
      unary (slack F j i).val)) = _
  rw [hop]
  rfl

private theorem encoded_gadget (F : Formula) (j : Fin F.clauses.length) :
    (clauseConstraints F j).flatMap (encodeConstraint enumeration) =
      gadgetWord (2 * F.numVars + 6 * j.val) F.clauses[j] := by
  simp only [clauseConstraints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    encoded_selector, encoded_slack, gadgetWord, List.append_assoc]
  have h₀ : (clauseLiteral F.clauses[j] 0) = F.clauses[j].first := rfl
  have h₁ : (clauseLiteral F.clauses[j] 1) = F.clauses[j].second := rfl
  have h₂ : (clauseLiteral F.clauses[j] 2) = F.clauses[j].third := rfl
  rw [h₀, h₁, h₂]
  simp only [show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
    show (2 : Fin 3).val = 2 from rfl, Nat.add_zero]

private theorem pairWords_eq (start n : Nat) :
    pairWords start n = (List.ofFn fun i : Fin n => disequalityWord (start + i.val)).flatten := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, pairWords, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.add_right_comm start 1,
      ← Nat.add_assoc]

private theorem gadgetWords_eq {n : Nat} (base : Nat) (cs : List (Clause n)) :
    gadgetWords base cs =
      (List.ofFn fun j : Fin cs.length => gadgetWord (base + 6 * j.val) cs[j]).flatten := by
  induction cs generalizing base with
  | nil => rfl
  | cons c cs ih =>
    rw [List.ofFn_succ, List.flatten_cons, gadgetWords, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    apply congrArg List.flatten
    congr 1
    funext j
    congr 1
    omega

private theorem assemble_eq (F : Formula) :
    assemble F.numVars F.clauses.length (pairWords 0 F.numVars)
      (gadgetWords (2 * F.numVars) F.clauses) = encodeInstance enumeration (ofFormula F) := by
  let write : Constraint signature (variableCount F) → Word := encodeConstraint enumeration
  have hp : (List.ofFn (complementConstraint F)).flatMap write = pairWords 0 F.numVars := by
    rw [pairWords_eq, List.flatMap_def, List.map_ofFn]
    simp only [Nat.zero_add, Function.comp_def]
    congr 1
    apply congrArg List.ofFn
    funext i
    exact encoded_complement F i
  have hg : (List.ofFn (clauseConstraints F)).flatten.flatMap write =
      gadgetWords (2 * F.numVars) F.clauses := by
    rw [← List.flatMap_id, List.flatMap_assoc, gadgetWords_eq,
      List.flatMap_def, List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext j
    exact encoded_gadget F j
  have hsize := (gadgetSize F).2
  change _ = [true] ++ unary (variableCount F) ++ unary (ofFormula F).constraints.length ++
    (List.ofFn (complementConstraint F) ++ (List.ofFn (clauseConstraints F)).flatten).flatMap write
  rw [hsize, List.flatMap_append, hp, hg]
  simp only [assemble, variableCount, List.append_assoc]

/-- The proof-facing scan emits constraint payloads while counting tagged clauses. -/
private def scanClauses (n : Nat) : Nat → Nat → Word → Option (Nat × Word)
  | _, _, [false] => some (0, [])
  | fuel + 1, base, true :: w => do
    let (c, rest) ← readClause n w
    let (count, payload) ← scanClauses n fuel (base + 6) rest
    pure (count + 1, gadgetWord base c ++ payload)
  | _, _, _ => none

private theorem scanClauses_eq (n fuel base : Nat) (w : Word) :
    scanClauses n fuel base w =
      (readClauses n fuel w).map (fun cs => (cs.length, gadgetWords base cs)) := by
  induction fuel generalizing base w with
  | zero =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> cases w <;> rfl
  | succ fuel ih =>
    rcases w with _ | ⟨b, w⟩
    · rfl
    cases b
    · cases w <;> rfl
    · simp only [scanClauses, readClauses]
      cases h : readClause n w with
      | none => rfl
      | some result =>
        obtain ⟨c, rest⟩ := result
        change (scanClauses n fuel (base + 6) rest).bind _ =
          ((readClauses n fuel rest).bind _).map _
        rw [ih]
        cases readClauses n fuel rest <;> rfl

private def compile : Word → Word
  | true :: w =>
    match readUnary w with
    | none => []
    | some (n, rest) =>
      match scanClauses n rest.length (2 * n) rest with
      | none => []
      | some (m, payload) => assemble n m (pairWords 0 n) payload
  | _ => []

private theorem compile_eq (w : Word) : compile w = cnfToCsp w := by
  rcases w with _ | ⟨b, w⟩
  · rfl
  cases b
  · rfl
  cases hr : readUnary w with
  | none => simp [compile, cnfToCsp, decodeFormula, hr]
  | some result =>
    obtain ⟨n, rest⟩ := result
    cases h : readClauses n rest.length rest with
    | none => simp [compile, hr, scanClauses_eq, cnfToCsp, decodeFormula, h, Option.bind]
    | some cs =>
      simpa [compile, hr, scanClauses_eq, cnfToCsp, decodeFormula, h, Option.bind] using
        assemble_eq ⟨n, cs⟩

end WordCompiler

namespace ReductionMachine

open EmitterSpec
open EmitterSpec.Routine
open EmitterSpec.Register (user)
open TimeModelSpec (readUnary unary)
open Function (update)

private inductive Cell where
  | input | variables | available | literalIndex | selectorIndex | slackIndex | base
  | constraintCount | pairFuel | pairIndex | gadgets | prefix | output
  deriving DecidableEq

private instance : Fintype Cell :=
  Fintype.ofList [.input, .variables, .available, .literalIndex, .selectorIndex, .slackIndex,
    .base, .constraintCount, .pairFuel, .pairIndex, .gadgets, .prefix, .output]
    (by intro x; cases x <;> simp)

private abbrev Store := Registers (Register Cell)

private inductive Place where
  | first | second | third
  deriving DecidableEq

private instance : Fintype Place :=
  Fintype.ofList [.first, .second, .third] (by intro x; cases x <;> simp)

private inductive Control where
  | start | variableCount | clauseTag | finalTag
  | sign (i : Place) | index (i : Place) | consume (i : Place) | bound (i : Place)
  | pairs | halt
  deriving Fintype

private inductive Macro where
  | addVariable | prepare | beginClause
  | beginLiteral (i : Place) (positive : Bool) | addIndex (i : Place) | endLiteral (i : Place)
  | header | pair | finish
  deriving Fintype

private def marks (n : Nat) : Word := List.replicate n true

private def increment (r : Cell) (n : Nat) : Code Cell := emitBits r (marks n)

private def macroCode : Macro → Code Cell
  | .addVariable => increment .variables 1
  | .prepare =>
    copy .variables .constraintCount ++ copy .variables .pairFuel ++ [clear (user .base)] ++
    add .variables .base ++ add .variables .base
  | .beginClause =>
    copy .base .selectorIndex ++ copy .base .slackIndex ++
    emitBits .gadgets (unary 1) ++ emitUnary .selectorIndex .gadgets ++
    increment .selectorIndex 1 ++ emitUnary .selectorIndex .gadgets ++
    increment .selectorIndex 1 ++ emitUnary .selectorIndex .gadgets ++
    copy .base .selectorIndex ++ increment .slackIndex 3 ++ increment .constraintCount 4
  | .beginLiteral _ positive =>
    copy .variables .available ++ [clear (user .literalIndex)] ++
    increment .literalIndex (if positive then 1 else 0)
  | .addIndex _ => increment .literalIndex 2
  | .endLiteral i =>
    emitBits .gadgets (unary 1) ++ emitUnary .selectorIndex .gadgets ++
    emitUnary .literalIndex .gadgets ++ emitUnary .slackIndex .gadgets ++
    increment .selectorIndex 1 ++ increment .slackIndex 1 ++
    (match i with | .third => copy .slackIndex .base | _ => [])
  | .header => emitBits .prefix [true] ++ emitUnary .base .prefix ++
    emitUnary .constraintCount .prefix
  | .pair =>
    emitBits .prefix (unary 0) ++ emitUnary .pairIndex .prefix ++ increment .pairIndex 1 ++
    emitUnary .pairIndex .prefix ++ increment .pairIndex 1
  | .finish => [move (user .gadgets) (user .output), move (user .prefix) (user .output)]

private def after : Macro → Control
  | .addVariable => .variableCount
  | .prepare => .clauseTag
  | .beginClause => .sign .first
  | .beginLiteral i _ | .addIndex i => .index i
  | .endLiteral .first => .sign .second
  | .endLiteral .second => .sign .third
  | .endLiteral .third => .clauseTag
  | .header | .pair => .pairs
  | .finish => .halt

private def block (m : Macro) : Circuits.Emitter.Block (Register Cell) :=
  Circuits.Emitter.Block.actions (macroCode m)

private abbrev Label := Control ⊕ (Σ m : Macro, (block m).Label)

private def enter (m : Macro) : Label := .inr ⟨m, (block m).entry⟩

private abbrev stop : Label := .inl .halt

private def controlCode : Control → Instruction (Register Cell) Label
  | .start => .inspect (user .input) true stop stop (.inl .variableCount)
  | .variableCount => .inspect (user .input) true stop (enter .prepare) (enter .addVariable)
  | .clauseTag => .inspect (user .input) true stop (.inl .finalTag) (enter .beginClause)
  | .finalTag => .inspect (user .input) false (enter .header) stop stop
  | .sign i => .inspect (user .input) true stop (enter (.beginLiteral i false))
      (enter (.beginLiteral i true))
  | .index i => .inspect (user .input) true stop (.inl (.bound i)) (.inl (.consume i))
  | .consume i => .inspect (user .available) true stop (enter (.addIndex i)) (enter (.addIndex i))
  | .bound i => .inspect (user .available) false stop (enter (.endLiteral i)) (enter (.endLiteral i))
  | .pairs => .inspect (user .pairFuel) true (enter .finish) (enter .pair) (enter .pair)
  | .halt => .halt

private def program : Program (Register Cell) Label where
  entry := .inl .start
  input := user .input
  output := user .output
  code
    | .inl p => controlCode p
    | .inr ⟨m, k⟩ => (block m).code (fun pc => .inr ⟨m, pc⟩) (.inl (after m)) k

private theorem macro_path (m : Macro) (s : Store) :
    Path program ⟨enter m, s⟩ ⟨.inl (after m), runActions s (macroCode m)⟩
      (actionsCost s (macroCode m) + 1) :=
  (Circuits.Emitter.Block.runs_actions s (macroCode m)).sound program
    (fun pc => .inr ⟨m, pc⟩) (.inl (after m)) (fun _ => rfl)

private theorem inspect_path {p : Control} {r : Register Cell} {remove : Bool} {e z o : Label}
    (h : controlCode p = .inspect r remove e z o) (s : Store) :
    Path program ⟨.inl p, s⟩
      ⟨select e z o (s r).head?, if remove then update s r (s r).tail else s⟩ 1 :=
  .step (by simp [transition, program, h]) (.refl _)

private abbrev View := Cell → Word

private def view (s : Store) : View := fun r => s (user r)

private def pushMarks (s : View) (r : Cell) (n : Nat) : View :=
  update s r (marks n ++ s r)

private def copyView (s : View) (r d : Cell) : View := update s d (s r)

private def pushWord (s : View) (d : Cell) (w : Word) : View :=
  update s d (w.reverse ++ s d)

private def transfer (s : View) (r d : Cell) : View :=
  update (pushWord s d (s r)) r []

private def writeUnary (s : View) (r d : Cell) : View := pushWord s d (unary (s r).length)

private def initializeView (s : View) : View :=
  let t := copyView (copyView s .variables .constraintCount) .variables .pairFuel
  update t .base (marks (2 * (s .variables).length))

private def beginClauseView (s : View) : View :=
  let b := (s .base).length
  let t := copyView (copyView s .base .selectorIndex) .base .slackIndex
  let t := pushWord t .gadgets (WordCompiler.exactlyOneWord b (b + 1) (b + 2))
  pushMarks (pushMarks t .slackIndex 3) .constraintCount 4

private def beginLiteralView (s : View) (positive : Bool) : View :=
  update (copyView s .variables .available) .literalIndex (marks (if positive then 1 else 0))

private def endLiteralView (s : View) (i : Place) : View :=
  let p := (s .selectorIndex).length
  let q := (s .literalIndex).length
  let r := (s .slackIndex).length
  let t := pushWord s .gadgets (WordCompiler.exactlyOneWord p q r)
  let t := pushMarks (pushMarks t .selectorIndex 1) .slackIndex 1
  match i with
  | .third => copyView t .slackIndex .base
  | _ => t

private def headerView (s : View) : View :=
  pushWord s .prefix ([true] ++ unary (s .base).length ++ unary (s .constraintCount).length)

private def pairView (s : View) : View :=
  let i := (s .pairIndex).length
  let t := pushWord s .prefix (unary 0 ++ unary i ++ unary (i + 1))
  pushMarks t .pairIndex 2

private def macroEffect : Macro → View → View
  | .addVariable, s => pushMarks s .variables 1
  | .prepare, s => initializeView s
  | .beginClause, s => beginClauseView s
  | .beginLiteral _ b, s => beginLiteralView s b
  | .addIndex _, s => pushMarks s .literalIndex 2
  | .endLiteral i, s => endLiteralView s i
  | .header, s => headerView s
  | .pair, s => pairView s
  | .finish, s => transfer (transfer s .gadgets .output) .prefix .output

private theorem copy_effect (s : Store) (r d : Cell) :
    view (runActions s (copy r d)) = copyView (view s) r d := by
  obtain ⟨hd, hk, _, _⟩ := CircuitEmitterMachine.copies_correct s r d
  funext k
  by_cases h : k = d
  · subst k
    simpa only [view, copyView, Function.update_self] using hd
  · simpa only [view, copyView, Function.update_of_ne h] using hk k h

private theorem add_effect (s : Store) (r d : Cell) :
    view (runActions s (add r d)) = pushMarks (view s) d (s (user r)).length := by
  obtain ⟨hd, hk⟩ := CircuitEmitterMachine.add_correct s r d
  funext k
  by_cases h : k = d
  · subst k
    simpa only [view, pushMarks, marks, Function.update_self] using hd
  · simpa only [view, pushMarks, marks, Function.update_of_ne h] using hk k h

private theorem emitBits_effect (s : Store) (r : Cell) (w : Word) :
    view (runActions s (emitBits r w)) = pushWord (view s) r w := by
  obtain ⟨hd, hk, _, _, _, _⟩ := CircuitEmitterMachine.writes_correct s r r w
  funext k
  by_cases h : k = r
  · subst k
    simpa only [view, pushWord, Function.update_self] using hd
  · simpa only [view, pushWord, Function.update_of_ne h] using hk k h

private theorem increment_effect (s : Store) (r : Cell) (n : Nat) :
    view (runActions s (increment r n)) = pushMarks (view s) r n := by
  rw [increment, emitBits_effect]
  simp only [pushWord, pushMarks, marks, List.reverse_replicate]

private theorem emitUnary_effect (s : Store) (r d : Cell) :
    view (runActions s (emitUnary r d)) = writeUnary (view s) r d := by
  obtain ⟨_, _, hd, hk, _, _⟩ := CircuitEmitterMachine.writes_correct s r d []
  funext k
  by_cases h : k = d
  · subst k
    simpa only [view, writeUnary, pushWord, Function.update_self] using hd
  · simpa only [view, writeUnary, pushWord, Function.update_of_ne h] using hk k h

private theorem clear_view (s : Store) (r : Cell) :
    view ((clear (user r)).apply s) = update (view s) r [] := by
  rw [CircuitEmitterMachine.clear_apply]
  funext k
  by_cases h : k = r
  · subst k; simp [view]
  · simp [view, h, Function.update_of_ne]

private theorem move_view (s : Store) (r d : Cell) (h : r ≠ d) :
    view ((move (user r) (user d)).apply s) = transfer (view s) r d := by
  funext k
  by_cases hd : k = d
  · subst k
    simp [view, move, Action.apply, disjoint, Sink.target, Sink.write, BitMap.apply,
      transfer, pushWord, Ne.symm h]
  by_cases hr : k = r
  · subst k
    simp [view, move, Action.apply, disjoint, Sink.target, Sink.write, BitMap.apply,
      transfer, pushWord, h, Ne.symm h]
  simp [view, move, Action.apply, disjoint, Sink.target, Sink.write, BitMap.apply,
    transfer, pushWord, Ne.symm h, hd, hr]

private theorem pushMarks_pushMarks (s : View) (d : Cell) (u v : Nat) :
    pushMarks (pushMarks s d u) d v = pushMarks s d (u + v) := by
  funext r
  by_cases h : r = d
  · subst r
    simp [pushMarks, marks, ← List.append_assoc, Nat.add_comm]
  · simp [pushMarks, h]

private theorem view_update (s : Store) (r : Cell) (w : Word) :
    view (update s (user r) w) = update (view s) r w := by
  funext k
  by_cases h : k = r
  · subst k; simp [view]
  · simp [view, h, Function.update_of_ne]

private theorem view_apply (s : Store) (r : Cell) : s (user r) = view s r := rfl

private theorem macro_effect (m : Macro) (s : Store) :
    view (runActions s (macroCode m)) = macroEffect m (view s) := by
  cases m with
  | addVariable => exact increment_effect _ _ _
  | prepare =>
    simp only [macroCode, CircuitEmitterMachine.runActions_append,
      CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.runActions_nil, clear_view,
      add_effect, view_apply, copy_effect, macroEffect, initializeView, copyView]
    rw [pushMarks_pushMarks]
    funext r
    by_cases hr : r = .base
    · subst r; simp [pushMarks, two_mul]
    · simp [pushMarks, Function.update_of_ne hr]
  | beginClause =>
    simp only [macroCode, CircuitEmitterMachine.runActions_append, copy_effect, emitBits_effect,
      emitUnary_effect, increment_effect, macroEffect, beginClauseView]
    funext r
    cases r <;> simp [copyView, pushWord, writeUnary, pushMarks, marks,
      WordCompiler.exactlyOneWord, List.reverse_append, List.append_assoc, Nat.add_comm,
      ← Nat.add_assoc]
  | beginLiteral i b =>
    simp only [macroCode, CircuitEmitterMachine.runActions_append,
      CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.runActions_nil,
      increment_effect, clear_view, copy_effect, macroEffect, beginLiteralView]
    funext r
    by_cases hr : r = .literalIndex
    · subst r; simp [pushMarks]
    · simp [pushMarks, Function.update_of_ne hr]
  | addIndex i => exact increment_effect _ _ _
  | endLiteral i =>
    cases i <;>
      simp only [macroCode, CircuitEmitterMachine.runActions_append,
        CircuitEmitterMachine.runActions_nil, copy_effect, emitBits_effect,
        emitUnary_effect, increment_effect, macroEffect, endLiteralView] <;>
      funext r <;> cases r <;>
      simp [copyView, pushWord, writeUnary, pushMarks, marks, WordCompiler.exactlyOneWord,
        List.reverse_append, List.append_assoc]
  | header =>
    simp only [macroCode, CircuitEmitterMachine.runActions_append, emitBits_effect,
      emitUnary_effect, macroEffect, headerView, writeUnary, pushWord, Function.update_of_ne
        (show Cell.base ≠ Cell.prefix by decide),
      Function.update_of_ne (show Cell.constraintCount ≠ Cell.prefix by decide)]
    funext r
    by_cases hr : r = .prefix
    · subst r; simp [List.reverse_append, List.append_assoc]
    · simp [Function.update_of_ne hr]
  | pair =>
    simp only [macroCode, CircuitEmitterMachine.runActions_append, emitBits_effect,
      emitUnary_effect, increment_effect, macroEffect, pairView]
    funext r
    cases r <;> simp [pushWord, writeUnary, pushMarks, marks,
      List.reverse_append, List.append_assoc, Nat.add_comm]
  | finish =>
    simp only [macroCode, CircuitEmitterMachine.runActions_cons,
      CircuitEmitterMachine.runActions_nil, macroEffect]
    rw [move_view _ _ _ (by decide), move_view _ _ _ (by decide)]

private inductive Edge : Label → View → Label → View → Prop
  | scan {p : Control} {r : Cell} {remove : Bool} {e z o : Label}
      (h : controlCode p = .inspect (user r) remove e z o) (s : View) :
      Edge (.inl p) s (select e z o (s r).head?)
        (if remove then update s r (s r).tail else s)
  | run (m : Macro) (s : View) :
      Edge (enter m) s (.inl (after m)) (macroEffect m s)

private inductive Trace : Label → View → Label → View → Nat → Prop
  | refl (l : Label) (s : View) : Trace l s l s 0
  | step {l m r : Label} {s t u : View} {k : Nat} (e : Edge l s m t)
      (tail : Trace m t r u k) : Trace l s r u (1 + k)

private theorem Trace.append {l m r : Label} {s t u : View} {n k : Nat}
    (a : Trace l s m t n) (b : Trace m t r u k) : Trace l s r u (n + k) := by
  induction a with
  | refl => simpa using b
  | step he _ ih => simpa only [Nat.add_assoc] using Trace.step he (ih b)

private abbrev TraceWithin (l : Label) (s : View) (m : Label) (t : View) (k : Nat) : Prop :=
  ∃ n ≤ k, Trace l s m t n

private theorem TraceWithin.weaken {l m : Label} {s t : View} {k k' : Nat}
    (h : TraceWithin l s m t k) (hle : k ≤ k') : TraceWithin l s m t k' := by
  obtain ⟨n, hn, ht⟩ := h
  exact ⟨n, hn.trans hle, ht⟩

private theorem TraceWithin.append {l m r : Label} {s t u : View} {k k' : Nat}
    (a : TraceWithin l s m t k) (b : TraceWithin m t r u k') :
    TraceWithin l s r u (k + k') := by
  obtain ⟨n, hn, ht⟩ := a
  obtain ⟨n', hn', hu⟩ := b
  exact ⟨n + n', Nat.add_le_add hn hn', ht.append hu⟩

private theorem Edge.trace {l m : Label} {s t : View} (e : Edge l s m t) :
    TraceWithin l s m t 1 :=
  ⟨1, le_rfl, .step e (.refl _ _)⟩

private abbrev goto (p : Control) : Label := .inl p

private theorem scan_one {p : Control} {r : Cell} {e z o : Label} {s : View} {w : Word}
    (code : controlCode p = .inspect (user r) true e z o) (hs : s r = true :: w) :
    TraceWithin (goto p) s o (update s r w) 1 := by
  simpa only [hs, select, List.head?_cons, List.tail_cons, ite_true] using
    (Edge.scan code s).trace

private theorem scan_zero {p : Control} {r : Cell} {e z o : Label} {s : View} {w : Word}
    (code : controlCode p = .inspect (user r) true e z o) (hs : s r = false :: w) :
    TraceWithin (goto p) s z (update s r w) 1 := by
  simpa only [hs, select, List.head?_cons, List.tail_cons, ite_true] using
    (Edge.scan code s).trace

private theorem scan_empty {p : Control} {r : Cell} {e z o : Label} {remove : Bool} {s : View}
    (code : controlCode p = .inspect (user r) remove e z o) (hs : s r = []) :
    TraceWithin (goto p) s e s 1 := by
  have hu : update s r [] = s := by rw [← hs, Function.update_eq_self]
  cases remove <;>
    simpa only [Bool.false_eq_true, ite_false, ite_true, hs, List.head?_nil,
      List.tail_nil, hu, select] using (Edge.scan code s).trace

private theorem scan_bit {p : Control} {r : Cell} {e z o : Label} {s : View} {w : Word}
    (code : controlCode p = .inspect (user r) true e z o) {b : Bool} (hs : s r = b :: w) :
    TraceWithin (goto p) s (if b then o else z) (update s r w) 1 := by
  cases b
  · exact scan_zero code hs
  · exact scan_one code hs

private theorem peek_present {p : Control} {r : Cell} {e o : Label} {s : View} {w : Word} {b : Bool}
    (code : controlCode p = .inspect (user r) false e o o) (hs : s r = b :: w) :
    TraceWithin (goto p) s o s 1 := by
  cases b <;>
    simpa only [Bool.false_eq_true, ite_false, hs, List.head?_cons, select] using
      (Edge.scan code s).trace

private theorem run_macro (m : Macro) (s : View) :
    TraceWithin (enter m) s (goto (after m)) (macroEffect m s) 1 :=
  (Edge.run m s).trace

private def afterUnary (s : View) (k : Nat) (tail : Word) : View :=
  pushMarks (update s .input tail) .variables k

private theorem afterUnary_step (s : View) (k : Nat) (w tail : Word) :
    afterUnary (afterUnary s 1 w) k tail = afterUnary s (k + 1) tail := by
  funext r
  cases r <;> simp [afterUnary, pushMarks, marks, List.replicate_add, List.append_assoc]

private theorem afterUnary_zero (s : View) (tail : Word) :
    afterUnary s 0 tail = update s .input tail := by
  funext r
  cases r <;> simp [afterUnary, pushMarks, marks]

private theorem variable_trace (w : Word) (s : View) (hw : s .input = w) :
    match readUnary w with
    | none => ∃ t, TraceWithin (goto .variableCount) s stop t (2 * w.length + 2) ∧
        t .output = s .output
    | some (n, rest) => TraceWithin (goto .variableCount) s (goto .clauseTag)
        (initializeView (afterUnary s n rest)) (2 * w.length + 2) := by
  induction w generalizing s with
  | nil =>
    exact ⟨s, (scan_empty rfl hw).weaken (by decide), rfl⟩
  | cons b w ih =>
    cases b
    · have ha : TraceWithin (goto .variableCount) s (enter .prepare) (update s .input w) 1 :=
        scan_zero rfl hw
      have ht := ha.append (run_macro .prepare (update s .input w))
      simpa only [readUnary, afterUnary_zero, macroEffect, after] using
        ht.weaken (show 1 + 1 ≤ 2 * (false :: w).length + 2 by simp)
    · have ha : TraceWithin (goto .variableCount) s (enter .addVariable) (update s .input w) 1 :=
        scan_one rfl hw
      have ht : TraceWithin (goto .variableCount) s (goto .variableCount) (afterUnary s 1 w) 2 :=
        ha.append (run_macro .addVariable (update s .input w))
      have hi := ih (afterUnary s 1 w) (by simp [afterUnary, pushMarks])
      cases h : readUnary w with
      | none =>
        simp only [h, readUnary, Option.map_none] at hi ⊢
        obtain ⟨t, hr, he⟩ := hi
        refine ⟨t, (ht.append hr).weaken (by simp; omega), ?_⟩
        simpa [afterUnary, pushMarks] using he
      | some result =>
        obtain ⟨n, rest⟩ := result
        simp only [h, readUnary, Option.map_some] at hi ⊢
        rw [← afterUnary_step s n w rest]
        exact (ht.append hi).weaken (by simp; omega)

/-- A successful bounded scan retains the unread word and the unconsumed index allowance. -/
private def afterIndex (s : View) (n start read : Nat) (rest : Word) : View :=
  update (update (update s .input rest) .available (marks (n - read)))
    .literalIndex (marks (start + 2 * read))

private def readBounded (n : Nat) (w : Word) : Option (Nat × Word) := do
  let (i, rest) ← readUnary w
  if i < n then some (i, rest) else none

private theorem readBounded_step (n : Nat) (w : Word) :
    readBounded (n + 1) (true :: w) =
      (readBounded n w).map (fun (i, tail) => (i + 1, tail)) := by
  unfold readBounded
  cases h : readUnary w with
  | none => simp [readUnary, h, Option.bind]
  | some result =>
    obtain ⟨i, t⟩ := result
    by_cases hi : i < n
    · have hj : i + 1 < n + 1 := by omega
      simp [readUnary, h, Option.bind, hi, hj]
    · have hj : ¬ i + 1 < n + 1 := by omega
      simp [readUnary, h, Option.bind, hi, hj]

private theorem afterIndex_step (s : View) (n a k : Nat) (w rest : Word) :
    afterIndex (afterIndex s (n + 1) a 1 w) n (a + 2) k rest =
      afterIndex s (n + 1) a (k + 1) rest := by
  have ha : a + 2 + 2 * k = a + 2 * (k + 1) := by omega
  funext r
  cases r <;> simp [afterIndex, ha]

private theorem index_trace (i : Place) (w : Word) (n a : Nat) (s : View)
    (hw : s .input = w) (hn : s .available = marks n) (ha : s .literalIndex = marks a) :
    match readBounded n w with
    | none => ∃ t, TraceWithin (goto (.index i)) s stop t (3 * w.length + 2) ∧
        t .output = s .output
    | some (k, tail) => TraceWithin (goto (.index i)) s (enter (.endLiteral i))
        (afterIndex s n a k tail) (3 * w.length + 2) := by
  induction w generalizing n a s with
  | nil =>
    exact ⟨s, (scan_empty rfl hw).weaken (by decide), rfl⟩
  | cons b w ih =>
    cases b
    · have h : TraceWithin (goto (.index i)) s (goto (.bound i)) (update s .input w) 1 :=
        scan_zero rfl hw
      cases n with
      | zero =>
        have he : (update s Cell.input w) .available = [] := by simp [hn, marks]
        have ht : TraceWithin (goto (.bound i)) (update s .input w) stop (update s .input w) 1 :=
          scan_empty rfl he
        exact ⟨_, (h.append ht).weaken (by simp), by simp⟩
      | succ n =>
        have he : (update s Cell.input w) .available = true :: marks n := by
          simp [hn, marks, List.replicate_succ]
        have ht : TraceWithin (goto (.bound i)) (update s .input w) (enter (.endLiteral i))
            (update s .input w) 1 := peek_present rfl he
        have hp : afterIndex s (n + 1) a 0 w = update s .input w := by
          funext r
          cases r <;> simp [afterIndex, hn, ha]
        simpa [readBounded, readUnary, hp] using
          (h.append ht).weaken (show 1 + 1 ≤ 3 * (false :: w).length + 2 by simp)
    · have h : TraceWithin (goto (.index i)) s (goto (.consume i)) (update s .input w) 1 :=
        scan_one rfl hw
      cases n with
      | zero =>
        have he : (update s Cell.input w) .available = [] := by simp [hn, marks]
        have ht : TraceWithin (goto (.consume i)) (update s .input w) stop (update s .input w) 1 :=
          scan_empty rfl he
        have hf : readBounded 0 (true :: w) = none := by
          unfold readBounded
          cases readUnary (true :: w) <;> simp
        rw [hf]
        exact ⟨_, (h.append ht).weaken (by simp), by simp⟩
      | succ n =>
        have he : (update s Cell.input w) .available = true :: marks n := by
          simp [hn, marks, List.replicate_succ]
        let t := update (update s .input w) .available (marks n)
        have ht : TraceWithin (goto (.consume i)) (update s .input w) (enter (.addIndex i)) t 1 :=
          scan_one rfl he
        have hm := run_macro (.addIndex i) t
        have hpost : macroEffect (.addIndex i) t = afterIndex s (n + 1) a 1 w := by
          funext r
          cases r <;> simp [macroEffect, t, afterIndex, pushMarks, ha, marks, List.replicate_succ]
        rw [hpost] at hm
        have hall := (h.append ht).append hm
        have hi := ih n (a + 2) (afterIndex s (n + 1) a 1 w)
          (by simp [afterIndex]) (by simp [afterIndex]) (by simp [afterIndex])
        rw [readBounded_step]
        cases hr : readBounded n w with
        | none =>
          simp only [hr, Option.map_none] at hi ⊢
          obtain ⟨u, hu, hp⟩ := hi
          exact ⟨u, (hall.append hu).weaken (by simp; omega),
            hp.trans (by simp [afterIndex])⟩
        | some result =>
          obtain ⟨k, tail⟩ := result
          simp only [hr, Option.map_some] at hi ⊢
          rw [← afterIndex_step s n a k w tail]
          exact (hall.append hi).weaken (by simp; omega)

private theorem readBounded_none {n : Nat} {w : Word} (h : readBounded n w = none)
    (b : Bool) : ThreeCNF.readLiteral n (b :: w) = none := by
  unfold readBounded at h
  unfold ThreeCNF.readLiteral TimeModelSpec.readIndex
  cases hu : readUnary w with
  | none => simp [hu, Option.bind]
  | some p =>
    obtain ⟨i, t⟩ := p
    by_cases hi : i < n <;> simp [hi, hu, Option.bind] at h ⊢

private theorem readBounded_data {n k : Nat} {w t : Word} (h : readBounded n w = some (k, t)) :
    k < n ∧ readUnary w = some (k, t) := by
  unfold readBounded at h
  cases hu : readUnary w with
  | none => simp [hu, Option.bind] at h
  | some p =>
    obtain ⟨j, r⟩ := p
    by_cases hj : j < n
    · simp only [hu, bind, Option.bind, hj, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hj, rfl⟩
    · simp [hu, Option.bind, hj] at h

private def literalView (s : View) (i : Place) {n : Nat} (l : Literal n) (tail : Word) : View :=
  let a := if l.positive then 1 else 0
  endLiteralView (afterIndex (beginLiteralView s l.positive) n a l.var.val tail) i

private theorem literal_trace (i : Place) (n : Nat) (w : Word) (s : View)
    (hw : s .input = w) (hn : s .variables = marks n) :
    match ThreeCNF.readLiteral n w with
    | none => ∃ t, TraceWithin (goto (.sign i)) s stop t (3 * w.length + 4) ∧
        t .output = s .output
    | some (l, tail) => TraceWithin (goto (.sign i)) s (goto (after (.endLiteral i)))
        (literalView s i l tail) (3 * w.length + 4) := by
  cases w with
  | nil =>
    exact ⟨s, (scan_empty rfl hw).weaken (by decide), rfl⟩
  | cons b w =>
    have hfirst : TraceWithin (goto (.sign i)) s (enter (.beginLiteral i b))
        (update s .input w) 1 := by
      cases b
      · exact scan_zero rfl hw
      · exact scan_one rfl hw
    let a : Nat := if b then 1 else 0
    let t := beginLiteralView (update s .input w) b
    have hprep : TraceWithin (goto (.sign i)) s (goto (.index i)) t 2 :=
      hfirst.append (run_macro (.beginLiteral i b) (update s .input w))
    have hi := index_trace i w n a t (by simp [t, beginLiteralView, copyView])
      (by simp [t, beginLiteralView, copyView, hn]) (by simp [t, beginLiteralView, a])
    cases hv : readBounded n w with
    | none =>
      rw [readBounded_none hv]
      simp only [hv] at hi
      obtain ⟨u, hu, he⟩ := hi
      exact ⟨u, (hprep.append hu).weaken (by simp; omega),
        he.trans (by simp [t, beginLiteralView, copyView])⟩
    | some p =>
      obtain ⟨k, tail⟩ := p
      obtain ⟨hk, hr⟩ := readBounded_data hv
      let l : Literal n := ⟨⟨k, hk⟩, b⟩
      have hr' : ThreeCNF.readLiteral n (b :: w) = some (l, tail) := by
        simp [ThreeCNF.readLiteral, TimeModelSpec.readIndex, hr, hk, l, Option.bind, pure]
      simp only [hv] at hi
      rw [hr']
      have he : afterIndex t n a k tail = afterIndex (beginLiteralView s b) n a k tail := by
        funext r
        cases r <;> simp [t, beginLiteralView, afterIndex, copyView]
      have hall := (hprep.append hi).append (run_macro (.endLiteral i) (afterIndex t n a k tail))
      simpa only [macroEffect, he, literalView] using
        hall.weaken (show 2 + (3 * w.length + 2) + 1 ≤ 3 * (b :: w).length + 4 by simp; omega)

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem literal_shorter {n : Nat} {w t : Word} {l : Literal n}
    (h : ThreeCNF.readLiteral n w = some (l, t)) : t.length < w.length := by
  cases w with
  | nil => simp [ThreeCNF.readLiteral] at h
  | cons b w =>
    simp only [ThreeCNF.readLiteral, TimeModelSpec.readIndex] at h
    cases hi : readUnary w with
    | none => simp [hi, Option.bind] at h
    | some p =>
      obtain ⟨k, rest⟩ := p
      by_cases hk : k < n
      · simp [hi, Option.bind, hk, pure] at h
        obtain ⟨_, rfl⟩ := h
        rw [readUnary_exact.mp hi]
        simp [unary]
        omega
      · simp [hi, Option.bind, hk] at h

private theorem literal_frame (s : View) (i : Place) {n : Nat} (l : Literal n) (w : Word) :
    let t := literalView s i l w
    t .input = w ∧ t .variables = s .variables ∧ t .output = s .output := by
  cases i <;>
    simp [literalView, endLiteralView, afterIndex, beginLiteralView, pushMarks, pushWord, copyView]

private structure ClauseEffect (s t : View) {n : Nat} (c : Clause n) (tail : Word) : Prop where
  input : t .input = tail
  sameVariables : t .variables = s .variables
  base : (t .base).length = (s .base).length + 6
  count : (t .constraintCount).length = (s .constraintCount).length + 4
  gadgets : t .gadgets = (WordCompiler.gadgetWord (s .base).length c).reverse ++ s .gadgets
  pairFuel : t .pairFuel = s .pairFuel
  pairIndex : t .pairIndex = s .pairIndex
  samePrefix : t .prefix = s .prefix
  output : t .output = s .output

private theorem completeClause_effect (s : View) {n : Nat} (a b c : Literal n) (x y z : Word) :
    ClauseEffect s
      (literalView (literalView (literalView (beginClauseView s) .first a x) .second b y) .third c z)
      ⟨a, b, c⟩ z := by
  constructor <;>
    simp [literalView, endLiteralView, afterIndex, beginLiteralView, beginClauseView, pushMarks,
      pushWord, marks, copyView, WordCompiler.gadgetWord, WordCompiler.oppositeIndex,
      List.reverse_append, List.append_assoc]
  simp only [Nat.add_assoc, Nat.reduceAdd,
    Nat.add_comm (if a.positive then 1 else 0) (2 * a.var.val),
    Nat.add_comm (if b.positive then 1 else 0) (2 * b.var.val),
    Nat.add_comm (if c.positive then 1 else 0) (2 * c.var.val)]

private theorem clause_body_trace (n : Nat) (s : View) (w : Word)
    (hw : s .input = w) (hn : s .variables = marks n) :
    match ThreeCNF.readClause n w with
    | none => ∃ t, TraceWithin (enter .beginClause) s stop t (9 * w.length + 13) ∧
        t .output = s .output
    | some (c, tail) => ∃ t, TraceWithin (enter .beginClause) s (goto .clauseTag) t
        (9 * w.length + 13) ∧ ClauseEffect s t c tail := by
  let s₀ := beginClauseView s
  have h₀ : TraceWithin (enter .beginClause) s (goto (.sign .first)) s₀ 1 :=
    run_macro .beginClause s
  have hi := literal_trace .first n w s₀
    (by simpa [s₀, beginClauseView, copyView, pushWord, pushMarks] using hw)
    (by simpa [s₀, beginClauseView, copyView, pushWord, pushMarks] using hn)
  have hout : s₀ .output = s .output := by
    simp [s₀, beginClauseView, copyView, pushWord, pushMarks]
  unfold ThreeCNF.readClause
  cases h₁ : ThreeCNF.readLiteral n w with
  | none =>
    simp [h₁, Option.bind] at hi ⊢
    obtain ⟨t, ht, ho⟩ := hi
    exact ⟨t, (h₀.append ht).weaken (by omega), ho.trans hout⟩
  | some p =>
    obtain ⟨a, x⟩ := p
    have hx := literal_shorter h₁
    simp only [h₁] at hi
    let s₁ := literalView s₀ .first a x
    have hframe₁ := literal_frame s₀ .first a x
    have hseq₁ : TraceWithin (enter .beginClause) s (goto (.sign .second)) s₁
        (1 + (3 * w.length + 4)) := h₀.append hi
    have hnext := literal_trace .second n x s₁ hframe₁.1 (by
      exact hframe₁.2.1.trans (by simpa [s₀, beginClauseView, copyView, pushWord, pushMarks] using hn))
    cases h₂ : ThreeCNF.readLiteral n x with
    | none =>
      simp [h₂, Option.bind] at hnext ⊢
      obtain ⟨t, ht, ho⟩ := hnext
      exact ⟨t, (hseq₁.append ht).weaken (by omega), (ho.trans hframe₁.2.2).trans hout⟩
    | some p =>
      obtain ⟨b, y⟩ := p
      have hy := literal_shorter h₂
      simp only [h₂] at hnext
      let s₂ := literalView s₁ .second b y
      have hframe₂ := literal_frame s₁ .second b y
      have hseq₂ : TraceWithin (enter .beginClause) s (goto (.sign .third)) s₂
          (1 + (3 * w.length + 4) + (3 * x.length + 4)) := hseq₁.append hnext
      have hlast := literal_trace .third n y s₂ hframe₂.1 (by
        exact hframe₂.2.1.trans (hframe₁.2.1.trans (by
          simpa [s₀, beginClauseView, copyView, pushWord, pushMarks] using hn)))
      cases h₃ : ThreeCNF.readLiteral n y with
      | none =>
        simp [h₂, h₃, Option.bind] at hlast ⊢
        obtain ⟨t, ht, ho⟩ := hlast
        exact ⟨t, (hseq₂.append ht).weaken (by omega),
          ((ho.trans hframe₂.2.2).trans hframe₁.2.2).trans hout⟩
      | some p =>
        obtain ⟨c, z⟩ := p
        simp only [h₃] at hlast
        simp only [h₂, h₃, bind, Option.bind, pure]
        exact ⟨_, (hseq₂.append hlast).weaken (by omega), completeClause_effect s a b c x y z⟩

private theorem pair_trace (n i : Nat) (s : View)
    (hn : s .pairFuel = marks n) (hi : (s .pairIndex).length = 2 * i) :
    ∃ t, TraceWithin (goto .pairs) s stop t (2 * n + 2) ∧
      t .output = (s .prefix).reverse ++ WordCompiler.pairWords i n ++
        (s .gadgets).reverse ++ s .output := by
  induction n generalizing i s with
  | zero =>
    have hr : TraceWithin (goto .pairs) s (enter .finish) s 1 := scan_empty rfl hn
    refine ⟨_, hr.append (run_macro .finish s), ?_⟩
    simp [macroEffect, transfer, pushWord, WordCompiler.pairWords, List.append_assoc]
  | succ n ih =>
    have hf : s .pairFuel = true :: marks n := by
      rw [hn]
      rfl
    let q := update s Cell.pairFuel (marks n)
    let r := pairView q
    have h₁ : TraceWithin (goto .pairs) s (enter .pair) q 1 := scan_one rfl hf
    have hr := h₁.append (run_macro .pair q)
    have hfuel : r .pairFuel = marks n := by simp [r, q, pairView, pushMarks, pushWord]
    have hid : (r .pairIndex).length = 2 * (i + 1) := by
      simp [r, q, pairView, pushMarks, pushWord, marks, hi]
      omega
    obtain ⟨t, ht, ho⟩ := ih (i + 1) r hfuel hid
    refine ⟨t, (hr.append ht).weaken (by omega), ?_⟩
    rw [ho]
    simp [r, q, pairView, pushMarks, pushWord, hi, WordCompiler.pairWords,
      WordCompiler.disequalityWord, List.reverse_append, List.append_assoc]

private theorem clause_shorter {n : Nat} {w t : Word} {c : Clause n}
    (h : ThreeCNF.readClause n w = some (c, t)) : t.length < w.length := by
  unfold ThreeCNF.readClause at h
  cases h₁ : ThreeCNF.readLiteral n w with
  | none => simp [h₁, Option.bind] at h
  | some p =>
    obtain ⟨a, x⟩ := p
    cases h₂ : ThreeCNF.readLiteral n x with
    | none => simp [h₁, h₂, Option.bind] at h
    | some q =>
      obtain ⟨b, y⟩ := q
      cases h₃ : ThreeCNF.readLiteral n y with
      | none => simp [h₁, h₂, h₃, Option.bind] at h
      | some r =>
        obtain ⟨d, z⟩ := r
        simp [h₁, h₂, h₃, Option.bind, pure] at h
        obtain ⟨_, rfl⟩ := h
        exact (literal_shorter h₃).trans ((literal_shorter h₂).trans (literal_shorter h₁))

private def finishWord (s : View) (i pairs m : Nat) (body : Word) : Word :=
  (s .prefix).reverse ++ [true] ++ unary ((s .base).length + 6 * m) ++
    unary ((s .constraintCount).length + 4 * m) ++ WordCompiler.pairWords i pairs ++
    (s .gadgets).reverse ++ body ++ s .output

private theorem final_tag_trace (s : View) (i n : Nat)
    (hz : s .input = []) (hn : s .pairFuel = marks n) (hi : (s .pairIndex).length = 2 * i) :
    ∃ t, TraceWithin (goto .finalTag) s stop t (2 * n + 4) ∧
      t .output = finishWord s i n 0 [] := by
  have h₁ : TraceWithin (goto .finalTag) s (enter .header) s 1 := scan_empty rfl hz
  have h₂ := h₁.append (run_macro .header s)
  have hn' : headerView s .pairFuel = marks n := by simpa [headerView, pushWord] using hn
  have hi' : (headerView s .pairIndex).length = 2 * i := by simpa [headerView, pushWord] using hi
  obtain ⟨t, ht, ho⟩ := pair_trace n i (headerView s) hn' hi'
  refine ⟨t, (h₂.append ht).weaken (by omega), ?_⟩
  rw [ho]
  simp [headerView, pushWord, finishWord, List.reverse_append, List.append_assoc]

private theorem finishWord_after_clause {s t : View} {n : Nat} {c : Clause n} {tail : Word}
    (h : ClauseEffect s t c tail) (i pairs m : Nat) (body : Word) :
    finishWord t i pairs m body =
      finishWord s i pairs (m + 1) (WordCompiler.gadgetWord (s .base).length c ++ body) := by
  simp only [finishWord, h.samePrefix, h.base, h.count, h.gadgets, h.output,
    List.reverse_append, List.reverse_reverse, List.append_assoc]
  congr 1
  simp only [Nat.mul_add, Nat.mul_one]
  ac_rfl

private theorem clauses_trace (n fuel limit i pairs : Nat) (w : Word) (s : View)
    (hw : s .input = w) (hn : s .variables = marks n) (hf : s .pairFuel = marks pairs)
    (hi : (s .pairIndex).length = 2 * i) (hwfuel : w.length ≤ fuel) (hlim : w.length ≤ limit) :
    ∃ t, TraceWithin (goto .clauseTag) s stop t (fuel * (9 * limit + 15) + (2 * pairs + 5)) ∧
      match WordCompiler.scanClauses n fuel (s .base).length w with
      | none => t .output = s .output
      | some (m, body) => t .output = finishWord s i pairs m body := by
  induction fuel generalizing s w with
  | zero =>
    have hw' : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hwfuel)
    rw [hw'] at hw ⊢
    have h := scan_empty (p := .clauseTag) rfl hw
    exact ⟨s, h.weaken (by simp), rfl⟩
  | succ fuel ih =>
    cases w with
    | nil =>
      have h := scan_empty (p := .clauseTag) rfl hw
      exact ⟨s, h.weaken (by omega), rfl⟩
    | cons b w =>
      let p := update s .input w
      cases b
      · have h : TraceWithin (goto .clauseTag) s (goto .finalTag) p 1 := scan_zero rfl hw
        cases w with
        | nil =>
          obtain ⟨t, ht, ho⟩ := final_tag_trace p i pairs (by simp [p])
            (by simpa [p] using hf) (by simpa [p] using hi)
          refine ⟨t, (h.append ht).weaken (by omega), ?_⟩
          simpa [p, finishWord, WordCompiler.scanClauses] using ho
        | cons b w =>
          have ht : TraceWithin (goto .finalTag) p stop p 1 :=
            peek_present (w := w) (b := b) rfl (by simp [p])
          exact ⟨p, (h.append ht).weaken (by omega), by simp [p, WordCompiler.scanClauses]⟩
      · have h : TraceWithin (goto .clauseTag) s (enter .beginClause) p 1 := scan_one rfl hw
        have hc := clause_body_trace n p w (by simp [p]) (by simpa [p] using hn)
        cases hc' : ThreeCNF.readClause n w with
        | none =>
          simp only [hc'] at hc
          obtain ⟨t, ht, ho⟩ := hc
          have hcost : 1 + (9 * w.length + 13) ≤
              (fuel + 1) * (9 * limit + 15) + (2 * pairs + 5) := by
            rw [Nat.succ_mul fuel (9 * limit + 15)]
            simp only [List.length_cons] at hlim
            omega
          refine ⟨t, (h.append ht).weaken hcost, ?_⟩
          simpa [p, WordCompiler.scanClauses, hc', Option.bind] using ho
        | some q =>
          obtain ⟨c, tail⟩ := q
          simp only [hc'] at hc
          obtain ⟨r, hr, he⟩ := hc
          have hs := clause_shorter hc'
          have hp : (p .base).length = (s .base).length := by simp [p]
          have hf' : r .pairFuel = marks pairs := he.pairFuel.trans (by simpa [p] using hf)
          have hi' : (r .pairIndex).length = 2 * i := by
            rw [he.pairIndex]
            simpa [p] using hi
          have hn' : r .variables = marks n := he.sameVariables.trans (by simpa [p] using hn)
          obtain ⟨t, ht, ho⟩ := ih tail r he.input hn' hf' hi'
            (by simp only [List.length_cons] at hwfuel; omega)
            (by simp only [List.length_cons] at hlim; omega)
          have hcost : 1 + (9 * w.length + 13) + (fuel * (9 * limit + 15) + (2 * pairs + 5)) ≤
              (fuel + 1) * (9 * limit + 15) + (2 * pairs + 5) := by
            rw [Nat.succ_mul fuel (9 * limit + 15)]
            simp only [List.length_cons] at hlim
            omega
          refine ⟨t, ((h.append hr).append ht).weaken hcost, ?_⟩
          · have hb : (r .base).length = (s .base).length + 6 := he.base.trans (congrArg (· + 6) hp)
            rw [hb] at ho
            cases hh : WordCompiler.scanClauses n fuel ((s .base).length + 6) tail with
            | none =>
              simp only [hh] at ho
              simpa [p, WordCompiler.scanClauses, hc', hh, Option.bind] using ho.trans he.output
            | some q =>
              obtain ⟨m, body⟩ := q
              simp only [hh] at ho
              have ho' := ho.trans (finishWord_after_clause he i pairs m body)
              simpa [p, finishWord, WordCompiler.scanClauses, hc', hh, Option.bind, pure] using ho'

private def traceBudget (n : Nat) : Nat := n * (9 * n + 15) + 4 * n + 8

private theorem initial_view (w : Word) :
    view (initial program w).regs = update (fun _ => []) .input w := by
  funext r
  cases r <;> rfl

private theorem program_trace (w : Word) :
    ∃ t, TraceWithin (goto .start) (view (initial program w).regs) stop t (traceBudget w.length) ∧
      t .output = WordCompiler.compile w := by
  let s : View := update (fun _ => []) .input w
  rw [initial_view]
  change ∃ t, TraceWithin (goto .start) s stop t (traceBudget w.length) ∧ _
  cases w with
  | nil =>
    exact ⟨s, (scan_empty (p := .start) rfl rfl).weaken (by decide), rfl⟩
  | cons b w =>
    let p := update s .input w
    cases b
    · exact ⟨p, (scan_zero (p := .start) rfl rfl).weaken (by simp [traceBudget]), rfl⟩
    have h : TraceWithin (goto .start) s (goto .variableCount) p 1 := scan_one rfl rfl
    have hr := variable_trace w p (by simp [p])
    cases hv : readUnary w with
    | none =>
      simp only [hv] at hr
      obtain ⟨t, ht, ho⟩ := hr
      refine ⟨t, (h.append ht).weaken (by simp [traceBudget]; omega), ?_⟩
      simpa [p, s, WordCompiler.compile, hv] using ho
    | some q =>
      obtain ⟨n, tail⟩ := q
      simp only [hv] at hr
      let r := initializeView (afterUnary p n tail)
      have hvar : r .variables = marks n := by
        simp [r, initializeView, copyView, afterUnary, pushMarks, p, s]
      have hin : r .input = tail := by
        simp [r, initializeView, copyView, afterUnary, pushMarks]
      have hf : r .pairFuel = marks n := by
        simp [r, initializeView, copyView, afterUnary, pushMarks, p, s]
      have hi : (r .pairIndex).length = 2 * 0 := by
        simp [r, initializeView, copyView, afterUnary, pushMarks, p, s]
      have hlen : w.length = n + 1 + tail.length := by
        rw [readUnary_exact.mp hv]
        simp [unary]
        omega
      let limit := (true :: w).length
      have hl : tail.length ≤ limit := by simp [limit]; omega
      obtain ⟨t, ht, ho⟩ := clauses_trace n tail.length limit 0 n tail r hin hvar hf hi le_rfl hl
      refine ⟨t, (h.append (hr.append ht)).weaken ?_, ?_⟩
      · have hm := Nat.mul_le_mul_right (9 * limit + 15) hl
        change 1 + (2 * w.length + 2 + (tail.length * (9 * limit + 15) + (2 * n + 5))) ≤
          traceBudget limit
        unfold traceBudget
        have he : limit = w.length + 1 := rfl
        omega
      · have hb : (r .base).length = 2 * n := by
          simp [r, initializeView, copyView, afterUnary, pushMarks, p, s, marks]
        rw [hb] at ho
        cases hc : WordCompiler.scanClauses n tail.length (2 * n) tail with
        | none =>
          simp only [hc] at ho
          simpa [WordCompiler.compile, hv, hc, r, initializeView, copyView,
            afterUnary, pushMarks, p, s] using ho
        | some q =>
          obtain ⟨m, body⟩ := q
          simp only [hc] at ho
          simpa [WordCompiler.compile, hv, hc, finishWord, hb, r, initializeView,
            copyView, afterUnary, pushMarks, p, s, marks, WordCompiler.assemble, List.append_assoc] using ho

open private clone_false emitBits_run from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CircuitEmitterMachine

private def ScratchClear (s : Store) : Prop :=
  s .first = [] ∧ s .second = [] ∧ s .third = []

private def SafeCode (c : Code Cell) : Prop :=
  ∀ s, ScratchClear s → ScratchClear (runActions s c)

private theorem SafeCode.append {a b : Code Cell} (ha : SafeCode a) (hb : SafeCode b) :
    SafeCode (a ++ b) := by
  intro s hs
  rw [CircuitEmitterMachine.runActions_append]
  exact hb _ (ha _ hs)

private theorem safe_nil : SafeCode [] := fun _ h => h

private theorem safe_clear (r : Cell) : SafeCode [clear (user r)] := by
  intro s hs
  simpa [ScratchClear, CircuitEmitterMachine.clear_apply, CircuitEmitterMachine.runActions_cons]
    using hs

private theorem safe_copy (r d : Cell) : SafeCode (copy r d) := by
  intro s hs
  simp only [copy, CircuitEmitterMachine.runActions_append, clone_false,
    CircuitEmitterMachine.runActions_cons, CircuitEmitterMachine.runActions_nil,
    CircuitEmitterMachine.clear_apply]
  simpa [ScratchClear, restore, move, Action.apply, disjoint, Sink.target, Sink.write] using hs.2.2

private theorem safe_add (r d : Cell) : SafeCode (add r d) := by
  intro s hs
  simpa [ScratchClear, add, clone_false, restore, move, Action.apply,
    disjoint, Sink.target, Sink.write] using hs.2.2

private theorem safe_emitBits (r : Cell) (w : Word) : SafeCode (emitBits r w) := by
  intro s hs
  simpa [ScratchClear, emitBits_run] using hs

private theorem safe_increment (r : Cell) (n : Nat) : SafeCode (increment r n) :=
  safe_emitBits r (marks n)

private theorem safe_emitUnary (r d : Cell) : SafeCode (emitUnary r d) := by
  apply SafeCode.append (safe_add r d)
  intro s hs
  simpa [ScratchClear, Action.apply] using hs

private theorem safe_move (r d : Cell) (h : r ≠ d) : SafeCode [move (user r) (user d)] := by
  intro s hs
  simpa [ScratchClear, move, Action.apply, disjoint, Sink.target, Sink.write, h, Ne.symm h] using hs

private theorem safe_macro (m : Macro) : SafeCode (macroCode m) := by
  cases m with
  | addVariable => exact safe_increment .variables 1
  | prepare =>
    have h := (safe_copy .variables .constraintCount).append (safe_copy .variables .pairFuel)
    have h := (h.append (safe_clear .base)).append (safe_add .variables .base)
    exact h.append (safe_add .variables .base)
  | beginClause =>
    have h := (safe_copy .base .selectorIndex).append (safe_copy .base .slackIndex)
    have h := (h.append (safe_emitBits .gadgets (unary 1))).append
      (safe_emitUnary .selectorIndex .gadgets)
    have h := (h.append (safe_increment .selectorIndex 1)).append
      (safe_emitUnary .selectorIndex .gadgets)
    have h := (h.append (safe_increment .selectorIndex 1)).append
      (safe_emitUnary .selectorIndex .gadgets)
    have h := (h.append (safe_copy .base .selectorIndex)).append (safe_increment .slackIndex 3)
    exact h.append (safe_increment .constraintCount 4)
  | beginLiteral i b =>
    have h := (safe_copy .variables .available).append (safe_clear .literalIndex)
    exact h.append (safe_increment .literalIndex (if b then 1 else 0))
  | addIndex i => exact safe_increment .literalIndex 2
  | endLiteral i =>
    have h₁ := (safe_emitBits .gadgets (unary 1)).append (safe_emitUnary .selectorIndex .gadgets)
    have h₁ := (h₁.append (safe_emitUnary .literalIndex .gadgets)).append
      (safe_emitUnary .slackIndex .gadgets)
    have h₂ := (h₁.append (safe_increment .selectorIndex 1)).append (safe_increment .slackIndex 1)
    cases i
    · exact h₂.append safe_nil
    · exact h₂.append safe_nil
    · exact h₂.append (safe_copy .slackIndex .base)
  | header =>
    have h := (safe_emitBits .prefix [true]).append (safe_emitUnary .base .prefix)
    exact h.append (safe_emitUnary .constraintCount .prefix)
  | pair =>
    have h := (safe_emitBits .prefix (unary 0)).append (safe_emitUnary .pairIndex .prefix)
    have h := (h.append (safe_increment .pairIndex 1)).append (safe_emitUnary .pairIndex .prefix)
    exact h.append (safe_increment .pairIndex 1)
  | finish =>
    exact (safe_move .gadgets .output (by decide)).append (safe_move .prefix .output (by decide))

private def isCounter : Cell → Prop
  | .input | .prefix | .gadgets | .output => False
  | _ => True

private def payloadSize (s : View) : Nat :=
  (s .prefix).length + (s .gadgets).length + (s .output).length

private def payloadBudget (k : Nat) : Nat := 20 * k * (k + 1)

private theorem payloadBudget_step (k : Nat) :
    payloadBudget (k + 1) = payloadBudget k + 40 * (k + 1) := by
  unfold payloadBudget
  ring

private structure ViewBound (N k : Nat) (s : View) : Prop where
  word : (s .input).length ≤ N
  vars : (s .variables).length ≤ k
  counter : ∀ r, isCounter r → (s r).length ≤ 4 * k
  payload : payloadSize s ≤ payloadBudget k

private def capacity (N k : Nat) : Nat := N + 4 * k + payloadBudget k + 1

private theorem capacity_mono (N : Nat) {i j : Nat} (h : i ≤ j) :
    capacity N i ≤ capacity N j := by
  unfold capacity payloadBudget
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) N)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 20 h) (Nat.add_le_add_right h 1))) 1

private theorem store_bound {N k : Nat} {s : Store} (hs : ViewBound N k (view s))
    (hc : ScratchClear s) : Circuits.Emitter.RegisterBound s (capacity N k) := by
  intro r
  have h₁ := hs.word
  have h₂ := hs.payload
  unfold payloadSize at h₂
  cases r with
  | first => rw [hc.1]; simp [capacity]
  | second => rw [hc.2.1]; simp [capacity]
  | third => rw [hc.2.2]; simp [capacity]
  | user r =>
    change (view s r).length + 1 ≤ capacity N k
    unfold capacity
    by_cases h : isCounter r
    · have ht := hs.counter r h
      omega
    · cases r <;> simp [isCounter] at h <;> omega

private theorem viewBound_of_decrease {N k : Nat} {s t : View} (h : ViewBound N k s)
    (h' : ∀ r, (t r).length ≤ (s r).length) : ViewBound N (k + 1) t := by
  refine ⟨(h' _).trans h.word, (h' _).trans (Nat.le_succ_of_le h.vars), ?_, ?_⟩
  · intro r hr
    exact (h' r).trans ((h.counter r hr).trans (by omega))
  · have ha := h' .prefix
    have hb := h' .gadgets
    have hc := h' .output
    have hp := h.payload
    rw [payloadBudget_step]
    unfold payloadSize at hp ⊢
    omega

set_option maxHeartbeats 1500000 in
private theorem macro_bound {N k : Nat} {s : View} (h : ViewBound N k s) (m : Macro) :
    ViewBound N (k + 1) (macroEffect m s) := by
  have hw := h.word
  have hv := h.vars
  have hb := h.counter .base trivial
  have ha := h.counter .available trivial
  have hl := h.counter .literalIndex trivial
  have hu := h.counter .selectorIndex trivial
  have hz := h.counter .slackIndex trivial
  have hc := h.counter .constraintCount trivial
  have hf := h.counter .pairFuel trivial
  have hi := h.counter .pairIndex trivial
  have hp := h.payload
  unfold payloadSize at hp
  cases m
  case' beginLiteral i b => cases b
  case' endLiteral i => cases i
  all_goals
    constructor
    · simpa [macroEffect, initializeView, beginClauseView, beginLiteralView, endLiteralView,
        headerView, pairView, pushMarks, pushWord, copyView, transfer] using hw
    · simp [macroEffect, initializeView, beginClauseView, beginLiteralView, endLiteralView,
        headerView, pairView, pushMarks, pushWord, copyView, transfer, marks]
      omega
    · intro r hr
      cases r <;> simp [isCounter] at hr <;>
        simp [macroEffect, initializeView, beginClauseView, beginLiteralView, endLiteralView,
          headerView, pairView, pushMarks, pushWord, copyView, transfer, marks] <;> omega
    · rw [payloadBudget_step]
      simp [payloadSize, macroEffect, initializeView, beginClauseView, beginLiteralView,
        endLiteralView, headerView, pairView, pushMarks, pushWord, copyView, transfer, marks,
        WordCompiler.exactlyOneWord, unary]
      omega

private theorem Edge.viewBound {l m : Label} {s t : View} (he : Edge l s m t)
    {N k : Nat} (hs : ViewBound N k s) : ViewBound N (k + 1) t := by
  cases he with
  | @scan p r remove e z o code s =>
    apply viewBound_of_decrease hs
    intro j
    cases remove
    · simp
    · by_cases h : j = r
      · subst j
        simp [List.length_tail]
      · simp [Function.update_of_ne h]
  | run mac => exact macro_bound hs mac

private noncomputable def maxCodeLength : Nat :=
  Finset.univ.sup (fun m : Macro => (macroCode m).length)

private noncomputable def charge : Nat := maxCodeLength * 3 ^ maxCodeLength + 1

private theorem macro_cost {s : Store} {cap : Nat} (hs : Circuits.Emitter.RegisterBound s cap)
    (m : Macro) : actionsCost s (macroCode m) + 1 ≤ charge * cap := by
  have hlen : (macroCode m).length ≤ maxCodeLength :=
    Finset.le_sup (f := fun i : Macro => (macroCode i).length) (Finset.mem_univ m)
  have hpow : 3 ^ (macroCode m).length ≤ (3 : Nat) ^ maxCodeLength :=
    Nat.pow_le_pow_right (by decide) hlen
  have hc := (Circuits.Emitter.actions_resource (macroCode m) s cap hs).1
  have hmult := Nat.mul_le_mul (Nat.mul_le_mul hlen hpow) (show cap ≤ cap from le_rfl)
  have hcap : 1 ≤ cap := (Nat.le_add_left _ _).trans (hs (user .input))
  simp only [← Nat.mul_assoc] at hc
  have h₁ : actionsCost s (macroCode m) ≤ (maxCodeLength * 3 ^ maxCodeLength) * cap :=
    hc.trans hmult
  rw [charge, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add h₁ hcap

private theorem Edge.liftBounded {l m : Label} {s t : View} (e : Edge l s m t)
    (a : Store) (ha : view a = s) (hclean : ScratchClear a) {cap : Nat}
    (hs : Circuits.Emitter.RegisterBound a cap) :
    ∃ b n, Path program ⟨l, a⟩ ⟨m, b⟩ n ∧ n ≤ charge * cap ∧ view b = t ∧ ScratchClear b := by
  subst s
  cases e with
  | @scan p r remove empty zero one code _ =>
    refine ⟨_, 1, inspect_path code a, ?_, ?_, ?_⟩
    · have hcap : 1 ≤ cap := (Nat.le_add_left _ _).trans (hs (user .input))
      have hcharge : 1 ≤ charge := by unfold charge; omega
      simpa using Nat.mul_le_mul hcharge hcap
    · cases remove <;> simp [view_update, view_apply]
    · cases remove <;> simpa [ScratchClear] using hclean
  | run m =>
    exact ⟨_, _, macro_path m a, macro_cost hs m, macro_effect m a, safe_macro m _ hclean⟩

private theorem Trace.liftBounded {l m : Label} {s t : View} {n : Nat} (h : Trace l s m t n)
    {N total : Nat} (a : Store) (ha : view a = s) (hclean : ScratchClear a)
    (used : Nat) (hs : ViewBound N used s) (htot : used + n ≤ total) :
    ∃ b cost, Path program ⟨l, a⟩ ⟨m, b⟩ cost ∧ cost ≤ n * (charge * capacity N total) ∧
      view b = t ∧ ScratchClear b ∧ ViewBound N (used + n) t := by
  induction h generalizing a used with
  | refl => exact ⟨a, 0, .refl _, by simp, ha, hclean, by simpa using hs⟩
  | @step l middle m s u t n e _ ih =>
    have hs' : ViewBound N used (view a) := ha ▸ hs
    have hcap := (store_bound hs' hclean).mono (capacity_mono N (by omega : used ≤ total))
    obtain ⟨b, p, hab, hp, hb, hclean'⟩ := e.liftBounded a ha hclean hcap
    obtain ⟨c, q, hbc, hq, hc, hclean'', hbound⟩ :=
      ih b hb hclean' (used + 1) (e.viewBound hs) (by omega)
    refine ⟨c, p + q, CircuitEmitterMachine.path_trans hab hbc, ?_, hc, hclean'', ?_⟩
    · simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add hp hq
    · simpa only [Nat.add_assoc] using hbound

private theorem initial_bound (w : Word) : ViewBound w.length 0 (view (initial program w).regs) := by
  rw [initial_view]
  constructor
  · simp
  · simp
  · intro r hr
    cases r <;> simp_all [isCounter]
  · simp [payloadSize, payloadBudget]

private theorem cleanup_le {s : Store} {cap : Nat} (hs : Circuits.Emitter.RegisterBound s cap) :
    cleanupCost (user .output) s ≤ 2 + Fintype.card (Register Cell) * cap := by
  unfold cleanupCost
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _r ∈ Finset.univ.erase (user Cell.output), cap := Finset.sum_le_sum (fun r _ => hs r)
    _ = (Finset.univ.erase (user Cell.output)).card * cap := by simp
    _ ≤ _ := Nat.mul_le_mul_right cap
      (by simp)

private noncomputable def tracePolynomial : Polynomial Nat :=
  Polynomial.X * (9 * Polynomial.X + 15) + 4 * Polynomial.X + 8

private noncomputable def capacityPolynomial : Polynomial Nat :=
  Polynomial.X + 4 * tracePolynomial + 20 * tracePolynomial * (tracePolynomial + 1) + 1

private theorem tracePolynomial_eval (n : Nat) : tracePolynomial.eval n = traceBudget n := by
  simp [tracePolynomial, traceBudget]

private theorem capacityPolynomial_eval (n : Nat) :
    capacityPolynomial.eval n = capacity n (traceBudget n) := by
  simp [capacityPolynomial, capacity, payloadBudget, tracePolynomial_eval]

private theorem polyTime : BooleanHardTemplateSpec.CNFToCspTime := by
  let time := tracePolynomial * (Polynomial.C charge * capacityPolynomial) +
    (2 + Polynomial.C (Fintype.card (Register Cell)) * capacityPolynomial)
  apply CircuitEmitterMachine.polyTime_of_execution program cnfToCsp time
  intro w
  obtain ⟨t, ⟨n, hn, ht⟩, hw⟩ := program_trace w
  have hinit : ScratchClear (initial program w).regs := ⟨rfl, rfl, rfl⟩
  obtain ⟨s, k, hs, hk, hview, hclean, hbound⟩ := ht.liftBounded (initial program w).regs
    rfl hinit 0 (initial_bound w) (by simpa using hn)
  have hsized : Circuits.Emitter.RegisterBound s (capacity w.length (traceBudget w.length)) := by
    have h : ViewBound w.length n (view s) := by simpa [hview] using hbound
    exact (store_bound h hclean).mono (capacity_mono w.length hn)
  have hout : s (user .output) = cnfToCsp w :=
    (congrFun hview .output).trans (hw.trans (WordCompiler.compile_eq w))
  have hhalt : Execution program ⟨stop, s⟩ (cnfToCsp w) (cleanupCost (user .output) s) := by
    rw [← hout]
    exact .halt rfl
  refine ⟨_, ?_, CircuitEmitterMachine.path_execution hs hhalt⟩
  simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat,
    tracePolynomial_eval, capacityPolynomial_eval]
  exact Nat.add_le_add (hk.trans (Nat.mul_le_mul_right _ hn)) (cleanup_le hsized)

end ReductionMachine

section Conditional
variable (_circuitReduction : ThreeCNFSpec.Reduction)
  (_circuitCorrect : ThreeCNFSpec.CircuitToCNFCorrect)
  (_circuitTime : ThreeCNFSpec.CircuitToCNFTime)
  (_circuitSize : ThreeCNFSpec.CircuitToCNFSize)
  (_circuitClauseBound : ThreeCNFSpec.CircuitClauseBound)
  (_circuitExtension : ThreeCNFSpec.CircuitExtension)
  (_decodeEncode : ThreeCNFSpec.DecodeEncode)
  (_decodeExact : ThreeCNFSpec.DecodeExact)
  (_emptyRejected : ThreeCNFSpec.EmptyRejected)
  (_encodingSize : ThreeCNFSpec.FormulaEncodingSize)
  (_languageEncode : ThreeCNFSpec.LanguageEncode)

include _circuitReduction _circuitCorrect _circuitTime _circuitSize _circuitClauseBound
  _circuitExtension _decodeEncode _decodeExact _emptyRejected _encodingSize _languageEncode

set_option linter.unusedSectionVars false

theorem gadget_size_conditional : BooleanHardTemplateSpec.GadgetSize := gadgetSize

theorem gadget_correct_conditional : BooleanHardTemplateSpec.GadgetCorrect := gadgetCorrect

theorem cnfToCsp_correct_conditional : BooleanHardTemplateSpec.CNFToCspCorrect := cnfCorrect

theorem cnfToCsp_polyTime_conditional : BooleanHardTemplateSpec.CNFToCspTime :=
  ReductionMachine.polyTime

theorem cnfLanguage_reduces_conditional : BooleanHardTemplateSpec.CNFReduction :=
  reductionOfTime ReductionMachine.polyTime

theorem npComplete_conditional : BooleanHardTemplateSpec.NPComplete :=
  completeOfTime _circuitReduction ReductionMachine.polyTime

end Conditional
end TopicsUA.CSP.BooleanHardTemplate

theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfLanguage_reduces» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«CNFReduction» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfLanguage_reduces_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_correct» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«CNFToCspCorrect» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_correct_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_polyTime» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«CNFToCspTime» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_polyTime_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_correct» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«GadgetCorrect» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_correct_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_size» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«GadgetSize» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_size_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
theorem _root_.«TopicsUA».«CSP».«BooleanHardTemplate».«npComplete» : _root_.«TopicsUA».«CSP».«BooleanHardTemplateSpec».«NPComplete» :=
  @_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«npComplete_conditional» (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitLanguage_reduces») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_correct») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_polyTime») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuitToCNF_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_clause_bound») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«circuit_extension») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_encode») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«decodeFormula_exact») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«empty_rejected») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«encodeFormula_size») (@_root_.«TopicsUA».«CSP».«ThreeCNF».«language_encode»)
