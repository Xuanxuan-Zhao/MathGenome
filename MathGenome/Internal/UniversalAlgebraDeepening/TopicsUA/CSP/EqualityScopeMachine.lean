import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.UnaryStackPrograms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.EqualityWordSemantics
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityScopeMachine

/-!
# Scope rewriting after equality identification

The class stage supplies the label table and the numbered representative list.
The scope stage preserves these tables while scanning the ordinary constraint
stream, accumulating the encoded output in reverse order for one final transfer.
-/

namespace TopicsUA.CSP.EqualityScopeMachine

open StackProgram
open scoped StackProgram

private abbrev unary := TimeModelSpec.unary
private abbrev ones (n : Nat) : Word := List.replicate n true
private abbrev put := @Function.update Register (fun _ => Word) inferInstance

abbrev initialMemory : EqualityScopeMachineSpec.InitialMemoryType :=
  EqualityScopeMachineSpec.initialMemory

abbrev program : EqualityScopeMachineSpec.ProgramType :=
  EqualityScopeMachineSpec.program

open EqualityScopeMachineSpec (writeCoordinate writeConstraint)

private def withTables (w : Word) (labels reps : List Nat) : Memory :=
  put (put (input w) table (StackProgram.numerals labels))
    representativesTape (StackProgram.numerals reps)

/-- Between iterations, only the tables, unread source, two counters, and
reversed output can contain data. All scratch stacks are empty. -/
private def scanning (labels reps : List Nat) (w : Word) (m a : Nat) (rev : Word) : Memory :=
  put (put (put (withTables w labels reps) relationCount (ones m))
    coordinateCount (ones a)) reverseResult rev

private theorem update_in_order {i j : Register} (h : i.val < j.val)
    (s : Memory) (x y : Word) :
    put (put s j y) i x = put (put s i x) j y :=
  (Function.update_comm (fun e => (Nat.ne_of_lt h) (congrArg Fin.val e)) x y s).symm

private theorem tableLookup_le (labels : List Nat) (i B : Nat)
    (h : ∀ x ∈ labels, x ≤ B) : labels[i]?.getD 0 ≤ B := by
  cases hi : labels[i]? with
  | none => simp
  | some a => exact h a (List.mem_of_getElem? hi)

private theorem tape_length_le (xs : List Nat) (B : Nat) (hlen : xs.length ≤ B)
    (hval : ∀ x ∈ xs, x ≤ B) :
    (StackProgram.numerals xs).length ≤ (B + 1) * B :=
  (numerals_length_le xs B hval).trans (Nat.mul_le_mul_left _ hlen)

/-- Charge both table scans, the unary position read and write, and scratch
cleanup. Each table contains at most `B` unary numerals of width at most `B + 1`. -/
private def coordinateCost {R : Type*} [Semiring R] (B : R) : R :=
  20 * ((B + 1) * B) + (9 * B + 20) * B + 10 * B + 20

private theorem writeCoordinate_exec (labels reps : List Nat) (B m a : Nat) (w rev : Word)
    (hl : labels.length ≤ B) (hr : reps.length ≤ B)
    (hlv : ∀ x ∈ labels, x ≤ B) (hrv : ∀ x ∈ reps, x ≤ B) (hw : w.length ≤ B) :
    let (i, rest) := EqualityWordSemantics.takeNumber w
    let j := reps.idxOf (labels[i]?.getD 0)
    ExecutesWithin writeCoordinate (scanning labels reps w m (a + 1) rev)
      (scanning labels reps rest m a ((unary j).reverse ++ rev)) (coordinateCost B) := by
  have hsize := EqualityWordSemantics.takeNumber_length w
  generalize he : EqualityWordSemanticsSpec.takeNumber w = p at hsize ⊢
  obtain ⟨i, rest⟩ := p
  dsimp only at hsize ⊢
  rw [he]
  dsimp only
  let key := labels[i]?.getD 0
  let j := reps.idxOf key
  let flag : Word := if key ∈ reps then [true] else []
  let s := scanning labels reps w m (a + 1) rev
  let t := scanning labels reps w m a rev
  let u := put (put t source rest) label (ones key)
  let v := put (put u found flag) lookupIndex (ones j)
  let x := put (put v lookupIndex []) reverseResult ((unary j).reverse ++ rev)
  let y := put x found []
  have r₁ : Executes (popBit coordinateCount) s t 1 := by
    have hs : s coordinateCount = true :: ones a := rfl
    have r := popBit_exec coordinateCount s
    rw [hs, List.tail_cons] at r
    have e : put s coordinateCount (ones a) = t := by
      simp (disch := decide) only [s, t, scanning, update_in_order, Function.update_idem]
    exact e ▸ r
  have hi : StackProgram.takeNumber (t source) = (i, rest) :=
    (takeNumber_eq_readUnary w).trans he
  have r₂ : ExecutesWithin (readLabel source label) t u
      (11 * (StackProgram.numerals labels).length + 6 * i + 8) := by
    simpa only [u, show t label = [] from rfl, List.append_nil] using
      (readLabel_exec (src := source) (dst := label)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        t labels i rest hi rfl rfl rfl rfl)
  have r₃ : ExecutesWithin (findLabel representativesTape) u v
      ((9 * key + 20) * reps.length + 9 * (StackProgram.numerals reps).length + 5) := by
    simpa only [v, flag, j, show u lookupIndex = [] from rfl, List.append_nil] using
      (findLabel_exec representativesTape (by decide) (by decide) u key reps rfl rfl
        rfl rfl rfl rfl rfl rfl rfl)
  have r₄ : Executes (emitUnary lookupIndex reverseResult) v x (2 * j + 2) :=
    emitUnary_exec (by decide) v j rfl
  have r₅ : Executes (clear found) x y (2 * flag.length + 1) :=
    clear_exec found x
  have r₆ : Executes (clear label) y (put y label []) (2 * key + 1) := by
    simpa only [show y label = ones key from rfl, List.length_replicate] using clear_exec label y
  have ef : put y label [] = scanning labels reps rest m a ((unary j).reverse ++ rev) := by
    simp (disch := first | rfl | decide) only [y, x, v, u, t, scanning, withTables, input,
      update_in_order, Function.update_idem]
    funext k
    simp only [put, Function.update_apply]
    by_cases h₁ : k = lookupIndex
    · subst k
      rfl
    by_cases h₂ : k = label
    · subst k
      rfl
    by_cases h₃ : k = found
    · subst k
      rfl
    simp only [h₁, h₂, h₃, ite_false]
  have run := r₁.within.seq (r₂.seq (r₃.seq (r₄.within.seq (r₅.within.seq r₆.within))))
  rw [ef] at run
  refine run.weaken ?_
  have hkey := tableLookup_le labels i B hlv
  have hj : j ≤ B := (List.idxOf_le_length (l := reps) (a := key)).trans hr
  have hflag : flag.length ≤ 1 := by simp only [flag]; split <;> decide
  have hscan := Nat.mul_le_mul (show 9 * key + 20 ≤ 9 * B + 20 by omega) hr
  have ht := Nat.mul_le_mul_left 11 (tape_length_le labels B hl hlv)
  have hp := Nat.mul_le_mul_left 9 (tape_length_le reps B hr hrv)
  dsimp only [coordinateCost]
  have hsum : 11 * ((B + 1) * B) + 9 * ((B + 1) * B) = 20 * ((B + 1) * B) := by omega
  omega


private theorem nonempty_ones {s : Memory} {k : Register} {n : Nat} (h : s k = ones n) :
    (Test.nonempty k).run s = (n != 0) := by
  cases n <;> simp [Test.run, Test.reg, Test.accept, h, List.replicate_succ]

private theorem writeCoordinates_exec (labels reps : List Nat) (B m a : Nat) (w rev : Word)
    (hl : labels.length ≤ B) (hr : reps.length ≤ B)
    (hlv : ∀ x ∈ labels, x ≤ B) (hrv : ∀ x ∈ reps, x ≤ B) (hw : w.length ≤ B) :
    let parsed := EqualityWordSemantics.readMany EqualityWordSemantics.takeNumber a w
    let positions := parsed.1.map (fun i => reps.idxOf (labels[i]?.getD 0))
    ExecutesWithin (.loop (.nonempty coordinateCount) writeCoordinate)
      (scanning labels reps w m a rev)
      (scanning labels reps parsed.2 m 0 ((StackProgram.numerals positions).reverse ++ rev))
      ((1 + coordinateCost B) * a + 1) := by
  induction a generalizing w rev with
  | zero =>
    exact (Executes.done (nonempty_ones (n := 0) rfl)).within
  | succ a ih =>
    let parsed := EqualityWordSemantics.takeNumber w
    let j := reps.idxOf (labels[parsed.1]?.getD 0)
    have hrem : parsed.2.length ≤ B := by
      have h := EqualityWordSemantics.takeNumber_length w
      change parsed.1 + parsed.2.length ≤ w.length at h
      omega
    have r₁ : ExecutesWithin writeCoordinate (scanning labels reps w m (a + 1) rev)
        (scanning labels reps parsed.2 m a ((unary j).reverse ++ rev)) (coordinateCost B) := by
      have r := writeCoordinate_exec labels reps B m a w rev hl hr hlv hrv hw
      cases h : EqualityWordSemanticsSpec.takeNumber w; simpa [parsed, j, h] using r
    have r₂ := ih parsed.2 ((unary j).reverse ++ rev) hrem
    have htest : (Test.nonempty coordinateCount).run
        (scanning labels reps w m (a + 1) rev) = true :=
      nonempty_ones (n := a + 1) rfl
    have run := ExecutesWithin.next htest r₁ r₂
    simp only [EqualityWordSemantics.readMany_cons, List.map_cons, numerals_cons, List.reverse_append,
      List.append_assoc]
    refine run.weaken ?_
    rw [Nat.mul_succ]
    omega

private theorem arity_le_sum (arities : List Nat) (j : Nat) :
    EqualityWordSemantics.arity arities j ≤ arities.sum := by
  induction arities generalizing j with
  | nil => rfl
  | cons a arities ih =>
    cases j with
    | zero => simp [EqualityWordSemantics.arity, EqualityWordSemanticsSpec.arity]
    | succ j =>
      exact (ih j).trans (Nat.le_add_left _ _)

private def constraintCost {R : Type*} [Semiring R] (A B : R) : R :=
  11 * B + A + 10 + (1 + coordinateCost B) * A

private theorem writeConstraint_exec (arities labels reps : List Nat) (B m : Nat) (w rev : Word)
    (hl : labels.length ≤ B) (hr : reps.length ≤ B)
    (hlv : ∀ x ∈ labels, x ≤ B) (hrv : ∀ x ∈ reps, x ≤ B) (hw : w.length ≤ B) :
    let parsed := EqualityWordSemantics.readScope arities w
    let mapped := EqualityWordSemantics.remap labels reps parsed.1
    ExecutesWithin (writeConstraint arities) (scanning labels reps w (m + 1) 0 rev)
      (scanning labels reps parsed.2 m 0 ((EqualityWordSemantics.scopeWord mapped).reverse ++ rev))
      (constraintCost arities.sum B) := by
  let field := EqualityWordSemantics.takeNumber w
  let tag := field.1
  let rest := field.2
  let a := EqualityWordSemantics.arity arities tag
  let rev' := (unary tag).reverse ++ rev
  let s := scanning labels reps w (m + 1) 0 rev
  let t := scanning labels reps w m 0 rev
  let u := put (scanning labels reps rest m 0 rev) numeral (ones tag)
  let v := put u preservedCopy (ones tag)
  let x := put (scanning labels reps rest m 0 rev') numeral (ones tag)
  let y := scanning labels reps rest m a rev'
  have hfield : StackProgram.takeNumber (t source) = (tag, rest) :=
    (takeNumber_eq_readUnary w).trans (Prod.eta _).symm
  have r₁ : Executes (popBit relationCount) s t 1 := by
    have r := popBit_exec relationCount s
    rw [show s relationCount = true :: ones m from rfl, List.tail_cons] at r
    have e : put s relationCount (ones m) = t := by
      simp (disch := decide) only [s, t, scanning, update_in_order, Function.update_idem]
    exact e ▸ r
  have r₂ : Executes (readUnary source numeral) t u (2 * tag + 2) := by
    have r := readUnary_any_exec (src := source) (dst := numeral) (by decide) t
    rw [hfield] at r
    have e : put (put t source rest) numeral (ones tag ++ t numeral) = u := by
      rw [show t numeral = [] from rfl, List.append_nil]
      simp (disch := decide) only [t, u, scanning, withTables, input, update_in_order, Function.update_idem]
    exact e ▸ r
  have r₃ : Executes (copy numeral preservedCopy) u v (5 * tag + 2) := by
    simpa only [copy, v, show u numeral = ones tag from rfl, show u preservedCopy = [] from rfl,
      List.append_nil, List.length_replicate] using
      (copyOnto_exec (src := numeral) (dst := preservedCopy) (scratch := copyBuffer)
        (by decide) (by decide) (by decide) u rfl)
  have r₄ : Executes (emitUnary preservedCopy reverseResult) v x (2 * tag + 2) := by
    have r := emitUnary_exec (src := preservedCopy) (dst := reverseResult) (by decide) v tag rfl
    have e : put (put v preservedCopy []) reverseResult ((unary tag).reverse ++ v reverseResult) =
        x := by
      change put (put v preservedCopy []) reverseResult rev' = x
      simp (disch := decide) only [v, u, x, scanning, update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = preservedCopy
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, ite_false]
    exact e ▸ r
  have r₅ : ExecutesWithin (selectArity arities) x y (2 * tag + a + 2) := by
    have r := selectArity_exec arities x tag rfl rfl
    have e : put (put x numeral []) coordinateCount (ones a ++ x coordinateCount) = y := by
      rw [show x coordinateCount = [] from rfl, List.append_nil]
      simp (disch := decide) only [x, y, scanning, update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = numeral
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, ite_false]
    exact e ▸ r
  have hread : tag + rest.length ≤ w.length := EqualityWordSemantics.takeNumber_length w
  have r₆ := writeCoordinates_exec labels reps B m a rest rev' hl hr hlv hrv (by omega)
  have run := r₁.within.seq (r₂.within.seq (r₃.within.seq (r₄.within.seq (r₅.seq r₆))))
  simp only [EqualityWordSemantics.readScope, EqualityWordSemanticsSpec.readScope]
  change ExecutesWithin (writeConstraint arities) s
    (scanning labels reps (EqualityWordSemantics.readMany EqualityWordSemantics.takeNumber a rest).2
      m 0 ((EqualityWordSemantics.scopeWord
        (EqualityWordSemantics.remap labels reps
          (tag, (EqualityWordSemantics.readMany EqualityWordSemantics.takeNumber a rest).1))).reverse ++ rev))
    (constraintCost arities.sum B)
  simp only [EqualityWordSemantics.scopeWord, EqualityWordSemanticsSpec.scopeWord,
    EqualityWordSemantics.remap, EqualityWordSemanticsSpec.remap, List.reverse_append, List.append_assoc]
  refine run.weaken ?_
  have ha : a ≤ arities.sum := arity_le_sum arities tag
  have hloop := Nat.mul_le_mul_left (1 + coordinateCost B) ha
  dsimp only [constraintCost]
  omega


private theorem writeConstraints_exec (arities labels reps : List Nat) (B m : Nat) (w rev : Word)
    (hl : labels.length ≤ B) (hr : reps.length ≤ B)
    (hlv : ∀ x ∈ labels, x ≤ B) (hrv : ∀ x ∈ reps, x ≤ B) (hw : w.length ≤ B) :
    let parsed := EqualityWordSemantics.readMany (EqualityWordSemantics.readScope arities) m w
    let body := (parsed.1.map (EqualityWordSemantics.remap labels reps)).flatMap
      EqualityWordSemantics.scopeWord
    ExecutesWithin (.loop (.nonempty relationCount) (writeConstraint arities))
      (scanning labels reps w m 0 rev) (scanning labels reps parsed.2 0 0 (body.reverse ++ rev))
      ((1 + constraintCost arities.sum B) * m + 1) := by
  induction m generalizing w rev with
  | zero =>
    exact (Executes.done (nonempty_ones (n := 0) rfl)).within
  | succ m ih =>
    let parsed := EqualityWordSemantics.readScope arities w
    let word := EqualityWordSemantics.scopeWord (EqualityWordSemantics.remap labels reps parsed.1)
    have hr' : parsed.2.length ≤ B := (EqualityWordSemantics.readScope_bounds arities B w hw).1
    have r₁ := writeConstraint_exec arities labels reps B m w rev hl hr hlv hrv hw
    have r₂ := ih parsed.2 (word.reverse ++ rev) hr'
    have htest : (Test.nonempty relationCount).run
        (scanning labels reps w (m + 1) 0 rev) = true :=
      nonempty_ones (n := m + 1) rfl
    have run := ExecutesWithin.next htest r₁ r₂
    simp only [EqualityWordSemantics.readMany_cons, List.map_cons, List.flatMap_cons,
      List.reverse_append, List.append_assoc]
    refine run.weaken ?_
    rw [Nat.mul_succ]
    omega

private theorem cleanup_exec (labels reps : List Nat) (w rev : Word) :
    Executes (clear source ;;ₛ clear table ;;ₛ clear representativesTape ;;ₛ
      reverseOnto reverseResult destination)
      (scanning labels reps w 0 0 rev) (output rev.reverse)
      ((2 * w.length + 1) + ((2 * (StackProgram.numerals labels).length + 1) +
        ((2 * (StackProgram.numerals reps).length + 1) + (2 * rev.length + 1)))) := by
  let s := scanning labels reps w 0 0 rev
  let t := put s source []
  let u := put t table []
  let v := put u representativesTape []
  have r₁ : Executes (clear source) s t (2 * w.length + 1) := clear_exec source s
  have r₂ : Executes (clear table) t u (2 * (StackProgram.numerals labels).length + 1) :=
    clear_exec table t
  have r₃ : Executes (clear representativesTape) u v (2 * (StackProgram.numerals reps).length + 1) :=
    clear_exec representativesTape u
  have r₄ : Executes (reverseOnto reverseResult destination) v (output rev.reverse)
      (2 * rev.length + 1) := by
    have r := reverseOnto_exec (src := reverseResult) (dst := destination) (by decide) v
    have e : put (put v reverseResult []) destination (rev.reverse ++ v destination) =
        output rev.reverse := by
      rw [show v destination = [] from rfl, List.append_nil]
      simp (disch := decide) only [v, u, t, s, scanning, withTables, input, output,
        update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = reverseResult
      · subst k
        rfl
      by_cases hd : k = destination
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, hd, ite_false, List.replicate_zero, ite_self]
    exact e ▸ r
  exact r₁.seq (r₂.seq (r₃.seq r₄))

private def outputSize {R : Type*} [Semiring R] (A B : R) : R :=
  3 + 2 * B + B * ((A + 1) * (B + 1))

private theorem output_length_le (arities labels reps : List Nat) (B : Nat) (w : Word)
    (hw : w.length ≤ B) (hr : reps.length ≤ B) :
    (EqualityWordSemantics.scopeOutput arities labels reps w).length ≤ outputSize arities.sum B := by
  let parsed := EqualityWordSemantics.readScopes arities w
  let mapped := parsed.1.map (EqualityWordSemantics.remap labels reps)
  have hp : parsed.1.length ≤ w.length ∧ parsed.2.length ≤ w.length ∧
      ∀ c ∈ parsed.1, c.1 ≤ w.length ∧ c.2.length = EqualityWordSemantics.arity arities c.1 ∧
        ∀ i ∈ c.2, i ≤ w.length := by
    have h := EqualityWordSemantics.readScopes_bounds arities w
    cases h' : EqualityWordSemanticsSpec.readScopes arities w
    simpa [parsed, h'] using h
  have hn : mapped.length ≤ B := by
    rw [show mapped.length = parsed.1.length from List.length_map _]
    exact hp.1.trans hw
  have hsc := EqualityWordSemantics.scopes_length_bound B arities.sum mapped (by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hs, ha, _⟩ := hp.2.2 d hd
    obtain ⟨ht, hn, hv⟩ := EqualityWordSemantics.remap_bounds labels reps d
    exact ⟨ht ▸ hs.trans hw, hn ▸ ha ▸ arity_le_sum arities d.1,
      fun i hi => (hv i hi).trans hr⟩)
  have hm := Nat.mul_le_mul_right ((arities.sum + 1) * (B + 1)) hn
  change (true :: (unary reps.length ++ EqualityWordSemanticsSpec.scopesWord mapped)).length ≤ _
  simp only [List.length_cons, List.length_append, TimeModelSpec.unary, List.length_replicate,
    List.length_nil, outputSize]
  omega

/-- Header assembly, the counted constraint loop, and the final stack cleanup. -/
private def stageCost {R : Type*} [Semiring R] (A B : R) : R :=
  (11 * B + 9) + ((1 + constraintCost A B) * B + 1) +
    (2 * B + 4 * ((B + 1) * B) + 2 * outputSize A B + 4)

private theorem stageCost_eval (A B : Nat) :
    (stageCost (Polynomial.C A) Polynomial.X).eval B = stageCost A B := by
  simp only [stageCost, constraintCost, coordinateCost, outputSize, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]

theorem executes : EqualityScopeMachineSpec.Correct := by
  intro arities
  refine ⟨stageCost (Polynomial.C arities.sum) Polynomial.X, ?_⟩
  intro B w labels reps hw hl hr hlv hrv
  let field := EqualityWordSemantics.takeNumber w
  let m := field.1
  let rest := field.2
  let revHeader := (unary reps.length).reverse ++ [true]
  let rev := (unary m).reverse ++ revHeader
  let parsed := EqualityWordSemantics.readScopes arities w
  let result := EqualityWordSemantics.scopeOutput arities labels reps w
  let s := initialMemory w labels reps
  let t := put s reverseResult [true]
  let u := put (withTables w labels reps) reverseResult revHeader
  let v := scanning labels reps rest m 0 revHeader
  let x := put v numeral (ones m)
  let y := scanning labels reps rest m 0 rev
  have hfield : StackProgram.takeNumber (u source) = (m, rest) :=
    (takeNumber_eq_readUnary w).trans (Prod.eta _).symm
  have r₁ : Executes (pushBit reverseResult true) s t 1 := pushBit_exec reverseResult true s
  have r₂ : Executes (emitUnary repCount reverseResult) t u (2 * reps.length + 2) := by
    have r := emitUnary_exec (src := repCount) (dst := reverseResult) (by decide) t reps.length rfl
    have e : put (put t repCount []) reverseResult revHeader = u := by
      simp (disch := decide) only [u, t, s, EqualityScopeMachineSpec.initialMemory,
        withTables, update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = repCount
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, ite_false]
      rfl
    exact e ▸ r
  have r₃ : Executes (readUnary source relationCount) u v (2 * m + 2) := by
    have r := readUnary_any_exec (src := source) (dst := relationCount) (by decide) u
    rw [hfield] at r
    have e : put (put u source rest) relationCount (ones m ++ u relationCount) = v := by
      rw [show u relationCount = [] from rfl, List.append_nil]
      simp (disch := decide) only [u, v, scanning, withTables, input, update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = coordinateCount
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, ite_false]
    exact e ▸ r
  have r₄ : Executes (copy relationCount numeral) v x (5 * m + 2) := by
    simpa only [copy, x, show v relationCount = ones m from rfl, show v numeral = [] from rfl,
      List.append_nil, List.length_replicate] using
      (copyOnto_exec (src := relationCount) (dst := numeral) (scratch := copyBuffer)
        (by decide) (by decide) (by decide) v rfl)
  have r₅ : Executes (emitUnary numeral reverseResult) x y (2 * m + 2) := by
    have r := emitUnary_exec (src := numeral) (dst := reverseResult) (by decide) x m rfl
    have e : put (put x numeral []) reverseResult rev = y := by
      simp (disch := decide) only [x, v, y, scanning, update_in_order, Function.update_idem]
      funext k
      by_cases hk : k = numeral
      · subst k
        rfl
      simp only [put, Function.update_apply, hk, ite_false]
    exact e ▸ r
  have hp : m + rest.length ≤ w.length := EqualityWordSemantics.takeNumber_length w
  have r₆ : ExecutesWithin (.loop (.nonempty relationCount) (writeConstraint arities)) y
      (scanning labels reps parsed.2 0 0 result.reverse)
      ((1 + constraintCost arities.sum B) * m + 1) := by
    have r := writeConstraints_exec arities labels reps B m rest rev hl hr hlv hrv (by omega)
    have e : result.reverse =
        ((parsed.1.map (EqualityWordSemantics.remap labels reps)).flatMap
          EqualityWordSemantics.scopeWord).reverse ++ rev := by
      have hm : parsed.1.length = m := EqualityWordSemantics.readScopes_length arities w
      simp only [result, EqualityWordSemanticsSpec.scopeOutput,
        EqualityWordSemanticsSpec.outputWord, EqualityWordSemanticsSpec.scopesWord, List.length_map,
        show (EqualityWordSemanticsSpec.readScopes arities w).1.length = m from hm,
        List.reverse_cons, List.reverse_append, List.append_assoc, rev, revHeader]
      rfl
    exact e.symm ▸ r
  have r₇ := cleanup_exec labels reps parsed.2 result.reverse
  rw [List.reverse_reverse, List.length_reverse] at r₇
  have r := r₁.within.seq (r₂.within.seq
    (r₃.within.seq (r₄.within.seq (r₅.within.seq (r₆.seq r₇.within)))))
  refine r.weaken ?_
  have hrem : parsed.2.length ≤ B := by
    have h := EqualityWordSemantics.readScopes_bounds arities w
    cases h' : EqualityWordSemanticsSpec.readScopes arities w with
    | mk cs tail =>
      simp only [h', parsed] at h ⊢
      exact h.2.1.trans hw
  have hm := Nat.mul_le_mul_left (1 + constraintCost arities.sum B) (show m ≤ B by omega)
  have ht := tape_length_le labels B hl hlv
  have hq := tape_length_le reps B hr hrv
  have ho : result.length ≤ outputSize arities.sum B := output_length_le arities labels reps B w hw hr
  rw [stageCost_eval]
  unfold stageCost
  omega

end TopicsUA.CSP.EqualityScopeMachine
