import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

namespace TopicsUA.CSP.OracleDriver

open TimeModelSpec (Word)
open OracleDriverSpec
open Turing TM2.Stmt
open Function (update)

theorem interpreter_correct : InterpreterCorrect := by
  intro depth p size allowance l fuel state b events run
  induction run with
  | «return» step _ _ =>
    rw [interpret.eq_def, step]
  | «continue» step _ _ _ next =>
    rw [interpret.eq_def]
    simp [step, next]
  | direct step route _ _ _ _ _ _ next =>
    rw [interpret.eq_def]
    simp [step, route, next]
  | child step route _ _ _ _ _ _ _ child next =>
    rw [interpret.eq_def]
    simp [step, route, child, next]

namespace Replay

variable {atTime : Nat → Word → Prop} {entryAt : Nat → Nat → Word → Prop}
  {exitAt : Nat → Nat → Bool → Prop} {localBound : Nat}

theorem ordered {events a b cost}
    (run : OracleDriverSpec.Replay atTime entryAt exitAt localBound events a b cost) : a ≤ b := by
  induction run <;> omega

/-- The elapsed time includes local work and every recursive interval exactly once. -/
theorem elapsed_le {events a b cost}
    (run : OracleDriverSpec.Replay atTime entryAt exitAt localBound events a b cost)
    (childTotal : Nat)
    (childWork : ∀ raw level entry e reply, Event.child raw level entry e reply ∈ events →
      ∀ enter leave c, OracleDriverSpec.Replay atTime entryAt exitAt localBound e enter leave c →
        c ≤ localBound → leave - enter ≤ childTotal) :
    b - a ≤ cost + events.length * childTotal := by
  induction run with
  | done => simp
  | observe prepare observed wait rest ih =>
    have := ordered rest
    specialize ih (fun raw level entry e reply h => childWork raw level entry e reply (by simp [h]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  | direct prepare query beforeReply answer beforeNext rest ih =>
    have := ordered rest
    specialize ih (fun raw level entry e reply h => childWork raw level entry e reply (by simp [h]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  | @child raw level entry events reply tail begin queryCut enter leave replyCut next finish cost childCost
      prepare query beforeChild duringChild entered returned invocation childBound afterChild answer beforeNext rest _ ih =>
    have hb := childWork raw level entry events reply (by simp) enter leave childCost invocation childBound
    have := ordered rest
    specialize ih (fun raw level entry e reply h => childWork raw level entry e reply (by simp [h]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Replay

theorem Replay.transfer {showWord showWord' : Nat → Word → Prop}
    {enter enter' : Nat → Nat → Word → Prop} {leave leave' : Nat → Nat → Bool → Prop}
    {bound bound' : Nat} {events a b cost}
    (replay : OracleDriverSpec.Replay showWord enter leave bound events a b cost)
    (boundLe : bound ≤ bound')
    (ho : ∀ t ≤ b, ∀ w, showWord t w → showWord' t w)
    (he : ∀ t ≤ b, ∀ l w, enter t l w → enter' t l w)
    (hl : ∀ t ≤ b, ∀ l r, leave t l r → leave' t l r) :
    OracleDriverSpec.Replay showWord' enter' leave' bound' events a b cost := by
  induction replay with
  | done order => exact .done order
  | observe prepare observed wait rest ih =>
    have boundRest := Replay.ordered rest
    exact .observe prepare (ho _ (by omega) _ observed) wait (ih ho he hl)
  | direct prepare query beforeReply answer beforeNext rest ih =>
    have boundRest := Replay.ordered rest
    exact .direct prepare (ho _ (by omega) _ query) beforeReply
      (ho _ (by omega) _ answer) beforeNext (ih ho he hl)
  | child prepare query beforeChild duringChild entered returned invocation childBound
      afterChild answer beforeNext rest ihChild ihRest =>
    have boundRest := Replay.ordered rest
    have toFinish : _ ≤ _ := Nat.le_trans (Nat.le_of_lt beforeNext) boundRest
    have leaveLe := Nat.le_trans afterChild toFinish
    exact .child prepare (ho _ (by omega) _ query) beforeChild duringChild
      (he _ (by omega) _ _ entered) (hl _ leaveLe _ _ returned)
      (ihChild (fun t ht => ho t (ht.trans leaveLe)) (fun t ht => he t (ht.trans leaveLe))
        (fun t ht => hl t (ht.trans leaveLe))) (childBound.trans boundLe) afterChild
      (ho _ toFinish _ answer) beforeNext (ihRest ho he hl)

private theorem observationFields_length_ge (os : List Observation) :
    os.length ≤ (observationFields os).length := by
  induction os with
  | nil => simp [observationFields]
  | cons o os ih =>
    simp only [observationFields, List.length_cons, List.length_append]
    omega

theorem eventCount_le {depth size allowance fuel : Nat} {p : Program depth}
    {l state b events} (run : Executes p size allowance l fuel state b events) :
    events.length ≤ fuel * (size + 1) := by
  induction run with
  | «return» => simp
  | @«continue» l fuel state os saved b tail step hi ho next ih =>
    have h := observationFields_length_ge os
    simp only [transitionWord, List.length_cons, List.length_append] at ho
    simp only [List.length_append, List.length_map, Nat.add_mul, Nat.one_mul]
    omega
  | direct _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega
  | child _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem child_executes {depth size allowance fuel : Nat} {p : Program depth}
    {l state b events} (run : Executes p size allowance l fuel state b events)
    {raw level entry e reply} (mem : Event.child raw level entry e reply ∈ events) :
    ∃ lower : Level depth, lower.val = level ∧ lower.val < l.val ∧
      Executes p size allowance lower allowance entry reply e := by
  induction run with
  | «return» => simp at mem
  | «continue» _ _ _ _ ih =>
    simp only [List.mem_append, List.mem_map] at mem
    obtain ⟨o, _, bad⟩ | ht := mem
    · cases bad
    · exact ih ht
  | direct _ _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons] at mem
    rcases mem with bad | ht
    · cases bad
    · exact ih ht
  | @child l fuel state raw' saved lower entry' childEvents reply' b tail
      step route hi ho hq hr ha invoke next ihInvoke ihNext =>
    simp only [List.mem_cons] at mem
    rcases mem with same | ht
    · cases same
      exact ⟨⟨lower.val, by omega⟩, rfl, lower.isLt, invoke⟩
    · exact ihNext ht

/-- A uniform bound for the number of local events and the elapsed
time of one invocation, including the time of all its descendants. -/
theorem elapsed_of_execution {depth size allowance localBound fuel : Nat} {p : Program depth}
    {atTime : Nat → Word → Prop} {entryAt : Nat → Nat → Word → Prop}
    {exitAt : Nat → Nat → Bool → Prop}
    {l state b events} (run : Executes p size allowance l fuel state b events)
    {a z cost} (replay : OracleDriverSpec.Replay atTime entryAt exitAt localBound events a z cost)
    (fuelBound : fuel ≤ allowance) (localCost : cost ≤ localBound) :
    z - a ≤ localBound * (allowance * (size + 1) + 1) ^ (l.val + 1) := by
  let factor := allowance * (size + 1) + 1
  have factor_pos : 0 < factor := Nat.zero_lt_succ _
  generalize nEq : l.val = n
  induction n using Nat.strong_induction_on generalizing l fuel state b events a z cost with
  | h n ih =>
    have hcount : events.length ≤ allowance * (size + 1) :=
      (eventCount_le run).trans (Nat.mul_le_mul_right _ fuelBound)
    have subbound :
        ∀ raw level entry e reply, Event.child raw level entry e reply ∈ events →
          ∀ enter leave c, OracleDriverSpec.Replay atTime entryAt exitAt localBound e enter leave c →
            c ≤ localBound → leave - enter ≤ localBound * factor ^ n := by
      intro raw level entry e reply mem enter leave childCost childReplay childLocal
      obtain ⟨lower, _, hlt, childRun⟩ := child_executes run mem
      have hn : lower.val < n := nEq ▸ hlt
      exact (ih lower.val hn childRun childReplay le_rfl childLocal rfl).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right factor_pos (Nat.succ_le_of_lt hn)))
    have hwhole := Replay.elapsed_le replay (localBound * factor ^ n) subbound
    calc
      z - a ≤ cost + events.length * (localBound * factor ^ n) := hwhole
      _ ≤ localBound + (allowance * (size + 1)) * (localBound * factor ^ n) :=
        Nat.add_le_add localCost (Nat.mul_le_mul_right _ hcount)
      _ ≤ localBound * factor ^ n + (allowance * (size + 1)) * (localBound * factor ^ n) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos factor_pos)) _
      _ = localBound * factor ^ (n + 1) := by
        simp only [Nat.pow_succ, factor]
        ring

namespace ExactRun

theorem one {C : Type} {step : C → Option C} {a b : C} (h : step a = some b) :
    ExactRun step a b 1 := h

theorem refl {C : Type} {step : C → Option C} (a : C) : ExactRun step a a 0 := rfl

theorem append {C : Type} {step : C → Option C} {a b c : C} {n m : Nat}
    (first : ExactRun step a b n) (rest : ExactRun step b c m) :
    ExactRun step a c (n + m) := by
  unfold ExactRun at *
  rw [Nat.add_comm, Function.iterate_add_apply, first, rest]

theorem simulate {C C' : Type} {f : C → Option C} {g : C' → Option C'} (embed : C → C')
    (step : ∀ a b, f a = some b → g (embed a) = some (embed b))
    {a b : C} {n : Nat} (run : ExactRun f a b n) :
    ExactRun g (embed a) (embed b) n := by
  induction n generalizing b with
  | zero =>
    have h : a = b := Option.some.inj run
    subst b
    rfl
  | succ n ih =>
    unfold ExactRun at run
    rw [Nat.add_comm n 1, Function.iterate_add_apply] at run
    cases h : (flip Option.bind f)^[n] (some a) with
    | none =>
      rw [h] at run
      cases (show none = some b from run)
    | some c =>
      rw [h] at run
      have segment := (ih h).append (one (step c b run))
      exact segment

end ExactRun

section Banks

variable {I K L : Type} (banks : I → Routine) [DecidableEq I]

theorem withBank_at (i : I) (dst : K) (next : L) (base : Config (K := K) (L := L) banks)
    (c : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ) (k : (banks i).tm.K) :
    (withBank banks i dst next base c).stk (bankStack banks i k) = c.stk k := by
  simp [withBank, bankStack]

private theorem withBank_update [DecidableEq K] (i : I) (dst : K) (next : L)
    (base : Config (K := K) (L := L) banks) (lab : Option (banks i).tm.Λ)
    (v : (banks i).tm.σ) (s : ∀ k, List ((banks i).tm.Γ k))
    (k : (banks i).tm.K) (a : List ((banks i).tm.Γ k)) :
    (withBank banks i dst next base ⟨lab, v, update s k a⟩).stk =
      update (withBank banks i dst next base ⟨lab, v, s⟩).stk (bankStack banks i k) a := by
  funext t
  cases t with
  | inl x =>
    rw [Function.update_of_ne (show Sum.inl x ≠ bankStack banks i k from Sum.inl_ne_inr)]
    rfl
  | inr t =>
    obtain ⟨j, x⟩ := t
    by_cases h : j = i
    · subst j
      by_cases hx : x = k
      · subst x
        simp [withBank, bankStack]
      · have hn : bankStack (K := K) banks i x ≠ bankStack banks i k := by
          simp [bankStack, hx]
        simp [withBank, bankStack, Function.update_of_ne hx, Function.update_of_ne hn]
    · simp [withBank, h]

private theorem withBank_replace [DecidableEq K] (i : I) (dst : K) (next : L)
    (base : Config (K := K) (L := L) banks)
    (lab lab' : Option (banks i).tm.Λ) (v v' : (banks i).tm.σ) (s : ∀ k, List ((banks i).tm.Γ k)) :
    (withBank banks i dst next base ⟨lab', v', s⟩).var =
      setBankState banks i (withBank banks i dst next base ⟨lab, v, s⟩).var v' := by
  simp [withBank, setBankState]

theorem liftStmt_correct [DecidableEq K] (i : I) (dst : K) (next : L)
    (base : Config (K := K) (L := L) banks) (code : TM2.Stmt (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ)
    (c : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ) :
    let cfg := withBank banks i dst next base c
    TM2.stepAux (liftStmt banks i dst next code) cfg.var cfg.stk =
      withBank banks i dst next base (TM2.stepAux code c.var c.stk) := by
  obtain ⟨lab, v, s⟩ := c
  change TM2.stepAux (liftStmt banks i dst next code)
    (withBank banks i dst next base ⟨lab, v, s⟩).var
    (withBank banks i dst next base ⟨lab, v, s⟩).stk = _
  induction code generalizing v s with
  | push k f code ih =>
    simp only [liftStmt, TM2.stepAux]
    have hv : (withBank banks i dst next base ⟨lab, v, s⟩).var.2 i = v := by
      simp [withBank, setBankState]
    rw [hv, withBank_at, ← withBank_update]
    exact ih v (update s k (f v :: s k))
  | peek k f code ih =>
    simp only [liftStmt, TM2.stepAux]
    have hv : (withBank banks i dst next base ⟨lab, v, s⟩).var.2 i = v := by
      simp [withBank, setBankState]
    rw [hv, withBank_at, ← withBank_replace banks i dst next base lab lab v]
    exact ih (f v (s k).head?) s
  | pop k f code ih =>
    simp only [liftStmt, TM2.stepAux]
    have hv : (withBank banks i dst next base ⟨lab, v, s⟩).var.2 i = v := by
      simp [withBank, setBankState]
    rw [hv, withBank_at, ← withBank_replace banks i dst next base lab lab v, ← withBank_update]
    exact ih (f v (s k).head?) (update s k (s k).tail)
  | load f code ih =>
    simp only [liftStmt, TM2.stepAux]
    have hv : (withBank banks i dst next base ⟨lab, v, s⟩).var.2 i = v := by
      simp [withBank, setBankState]
    rw [hv, ← withBank_replace banks i dst next base lab lab v]
    exact ih (f v) s
  | branch f code other ih jh =>
    simp only [liftStmt, TM2.stepAux]
    have hv : (withBank banks i dst next base ⟨lab, v, s⟩).var.2 i = v := by
      simp [withBank, setBankState]
    rw [hv, ih, jh]
    cases f v <;> rfl
  | goto f => simp [liftStmt, withBank, setBankState]
  | halt => rfl

variable [DecidableEq K]

variable {banks}

theorem move_exact (code : Label (K := K) (L := L) banks → Stmt (K := K) (L := L) banks)
    (src dst : Stack (K := K) banks) (distinct : src ≠ dst)
    (read : Alphabet banks src → Bool) (write : Bool → Alphabet banks dst)
    (here next : Label (K := K) (L := L) banks)
    (hcode : code here = moveStmt banks src dst read write here next)
    (st : Store banks) (s : ∀ k, List (Alphabet banks k)) :
    ExactRun (TM2.step code) ⟨some here, st, s⟩
      ⟨some next, remember banks st none,
        update (update s src []) dst (((s src).reverse.map (write ∘ read)) ++ s dst)⟩
      ((s src).length + 1) := by
  generalize hlen : (s src).length = n
  induction n generalizing st s with
  | zero =>
    have hs : s src = [] := List.length_eq_zero_iff.mp hlen
    have hd : update s src ([] : List (Alphabet banks src)) dst = s dst :=
      Function.update_of_ne distinct.symm _ _
    have hu : update (update s src []) dst (s dst) = update s src [] := by
      rw [← hd]
      exact Function.update_eq_self _ _
    exact ExactRun.one (by simp [hcode, moveStmt, hs, remember, hu])
  | succ n ih =>
    cases hs : s src with
    | nil => simp [hs] at hlen
    | cons bit tail =>
      let mid := update (update s src tail) dst (write (read bit) :: s dst)
      have midSrc : mid src = tail := by simp [mid, Function.update_of_ne distinct]
      have midDst : mid dst = write (read bit) :: s dst := by simp [mid]
      have first : ExactRun (TM2.step code) ⟨some here, st, s⟩
          ⟨some here, remember banks st (some (read bit)), mid⟩ 1 := ExactRun.one (by
        simp [hcode, moveStmt, remember, hs, mid, Function.update_of_ne distinct.symm])
      have rest := ih (remember banks st (some (read bit))) mid (by simpa [hs, midSrc] using hlen)
      have out : update (update mid src []) dst (((mid src).reverse.map (write ∘ read)) ++ mid dst) =
          update (update s src []) dst (((bit :: tail).reverse.map (write ∘ read)) ++ s dst) := by
        funext k
        rcases eq_or_ne k dst with rfl | hkd
        · simp [midSrc, midDst, List.reverse_cons, List.append_assoc]
        rcases eq_or_ne k src with rfl | hks
        · simp [Function.update_of_ne hkd]
        · simp [mid, Function.update_of_ne hkd, Function.update_of_ne hks]
      rw [out] at rest
      simpa [remember, Nat.add_comm 1] using first.append rest

theorem clear_exact (code : Label (K := K) (L := L) banks → Stmt (K := K) (L := L) banks)
    (stack : Stack (K := K) banks) (here next : Label (K := K) (L := L) banks)
    (hcode : code here = clearStmt banks stack here next)
    (st : Store banks) (s : ∀ k, List (Alphabet banks k)) :
    ExactRun (TM2.step code) ⟨some here, st, s⟩
      ⟨some next, remember banks st none, update s stack []⟩ ((s stack).length + 1) := by
  generalize hlen : (s stack).length = n
  induction n generalizing st s with
  | zero =>
    have hs : s stack = [] := List.length_eq_zero_iff.mp hlen
    exact ExactRun.one (by simp [hcode, clearStmt, hs, remember])
  | succ n ih =>
    cases hs : s stack with
    | nil => simp [hs] at hlen
    | cons bit tail =>
      have first : ExactRun (TM2.step code) ⟨some here, st, s⟩
          ⟨some here, remember banks st (some true), update s stack tail⟩ 1 := ExactRun.one (by
        simp [hcode, clearStmt, hs, remember])
      have rest := ih (remember banks st (some true)) (update s stack tail) (by simpa [hs] using hlen)
      simpa [remember, Nat.add_comm 1] using first.append rest

variable (banks)

theorem lifted_run (driver : L → Stmt (K := K) (L := L) banks)
    (i : I) (dst : K) (next : L) (base : Config (K := K) (L := L) banks)
    {a b : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ} {steps : Nat}
    (run : ExactRun (banks i).tm.step a b steps) :
    ExactRun (TM2.step (link banks driver))
      (withBank banks i dst next base a) (withBank banks i dst next base b) steps := by
  apply run.simulate (withBank banks i dst next base)
  intro source destination step
  obtain ⟨label, v, s⟩ := source
  cases label with
  | none => simp at step
  | some l =>
    change some (TM2.stepAux ((banks i).tm.m l) v s) = some destination at step
    obtain rfl := Option.some.inj step
    change some (TM2.stepAux (liftStmt banks i dst next ((banks i).tm.m l))
      (withBank banks i dst next base ⟨some l, v, s⟩).var
      (withBank banks i dst next base ⟨some l, v, s⟩).stk) = _
    exact congrArg some (liftStmt_correct banks i dst next base _ _)

omit [DecidableEq I] [DecidableEq K] in
@[simp] theorem joinedWords_word (banks : I → Routine) (words : Option K → Word)
    (k : Option K) : joinedWords banks words (.inl k) = words k := rfl

private theorem update_joinedWords (banks : I → Routine)
    (words : Option K → Word) (k : Option K) (w : Word) :
    joinedWords banks (update words k w) = update (joinedWords banks words) (.inl k) w := by
  funext key
  cases key with
  | inl x =>
    by_cases h : x = k
    · subst x
      simp [joinedWords]
    · have hn : (Sum.inl x : Stack (K := K) banks) ≠ .inl k := fun e => h (Sum.inl.inj e)
      simp [Function.update_of_ne h, Function.update_of_ne hn]
  | inr ik => simp [joinedWords]

private theorem withBank_update_word (banks : I → Routine)
    (i : I) (dst : K) (next : L) (base : Config (K := K) (L := L) banks)
    (c : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ)
    (k : Option K) (w : Word) :
    (withBank banks i dst next { base with stk := update base.stk (.inl k) w } c).stk =
      update (withBank banks i dst next base c).stk (.inl k) w := by
  funext key
  cases key with
  | inl x =>
    by_cases h : x = k
    · subst x
      simp [withBank]
    · have hn : (Sum.inl x : Stack (K := K) banks) ≠ .inl k := fun e => h (Sum.inl.inj e)
      simp [withBank, Function.update_of_ne h, Function.update_of_ne hn]
  | inr ik =>
    obtain ⟨j,x⟩ := ik
    simp [withBank]

omit [DecidableEq K] in
private theorem quiet_empty_bank (banks : I → Routine) (i : I) (dst : K) (label : L)
    (words : Option K → Word) (lab : Option (banks i).tm.Λ) :
    withBank banks i dst label (quiet banks label words)
        ⟨lab, (banks i).tm.initialState, fun _ => []⟩ =
      { quiet banks label words with
        l := some (callLabel banks i dst label (lab.elim (.inl 2) Sum.inr)) } := by
  let base := quiet banks label words
  let c : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ :=
    ⟨lab, (banks i).tm.initialState, fun _ => []⟩
  have hs : (withBank banks i dst label base c).stk = base.stk := by
    funext key
    cases key with
    | inl => rfl
    | inr ik =>
      obtain ⟨j,x⟩ := ik
      by_cases h : j = i
      · subst j
        simp [withBank, joinedWords, base, c]
      · simp [withBank, joinedWords, base, c, h]
  change TM2.Cfg.mk _ (setBankState banks i (initialStore banks) (banks i).tm.initialState)
    (withBank banks i dst label base c).stk = _
  rw [hs]
  simp [initialStore, setBankState, Function.update_eq_self, base]

private theorem initList_stack (tm : FinTM2) (w : List (tm.Γ tm.k₀)) :
    (initList tm w).stk = update (fun _ => []) tm.k₀ w := by
  funext k
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

private theorem haltList_stack (tm : FinTM2) (w : List (tm.Γ tm.k₁)) :
    (haltList tm w).stk = update (fun _ => []) tm.k₁ w := by
  funext k
  by_cases h : k = tm.k₁
  · subst k
    simp [haltList]
  · simp [haltList, h]

private theorem setBankState_initial (banks : I → Routine) (i : I) :
    setBankState banks i (initialStore banks) (banks i).tm.initialState = initialStore banks := by
  simp [setBankState, initialStore, Function.update_eq_self]

private theorem withBank_enter (banks : I → Routine) (i : I) (dst : K) (label : L)
    (words : Option K → Word) (w : List ((banks i).tm.Γ (banks i).tm.k₀)) :
    withBank banks i dst label (quiet banks label words) (initList (banks i).tm w) =
      { quiet banks label words with
        l := some (callLabel banks i dst label (.inr (banks i).tm.main))
        stk := update (quiet banks label words).stk (bankStack banks i (banks i).tm.k₀) w } := by
  have hs := withBank_update banks i dst label (quiet banks label words)
    (some (banks i).tm.main) (banks i).tm.initialState (fun _ => []) (banks i).tm.k₀ w
  rw [quiet_empty_bank] at hs
  have hstk : (withBank banks i dst label (quiet banks label words) (initList (banks i).tm w)).stk =
      update (quiet banks label words).stk (bankStack banks i (banks i).tm.k₀) w := by
    simpa only [withBank, initList_stack] using hs
  change TM2.Cfg.mk _ (setBankState banks i (initialStore banks) (banks i).tm.initialState)
    (withBank banks i dst label (quiet banks label words) (initList (banks i).tm w)).stk = _
  rw [setBankState_initial, hstk]
  rfl

private theorem withBank_exit (banks : I → Routine) (i : I) (dst : K) (label : L)
    (words : Option K → Word) (w : List ((banks i).tm.Γ (banks i).tm.k₁)) :
    withBank banks i dst label (quiet banks label words) (haltList (banks i).tm w) =
      { quiet banks label words with
        l := some (callLabel banks i dst label (.inl 2))
        stk := update (quiet banks label words).stk (bankStack banks i (banks i).tm.k₁) w } := by
  have hs := withBank_update banks i dst label (quiet banks label words)
    none (banks i).tm.initialState (fun _ => []) (banks i).tm.k₁ w
  rw [quiet_empty_bank] at hs
  have hstk : (withBank banks i dst label (quiet banks label words) (haltList (banks i).tm w)).stk =
      update (quiet banks label words).stk (bankStack banks i (banks i).tm.k₁) w := by
    simpa only [withBank, haltList_stack] using hs
  change TM2.Cfg.mk _ (setBankState banks i (initialStore banks) (banks i).tm.initialState)
    (withBank banks i dst label (quiet banks label words) (haltList (banks i).tm w)).stk = _
  rw [setBankState_initial, hstk]
  rfl

/-- Running a verified machine as a subroutine preserves every other ordinary
stack, consumes the argument, and prepends the result to the destination.
The caller pays for two linear passes over each word. -/
theorem call_exact (banks : I → Routine)
    (driver : L → Stmt (K := K) (L := L) banks) (i : I) (src dst : K) (here next : L)
    (hcode : driver here = enterCall banks here i src dst next)
    (words : Option K → Word) (scratch : words none = [])
    (result : Word) {steps : Nat}
    (routine : ExactRun (banks i).tm.step
      (initList (banks i).tm ((words (some src)).map (banks i).inputAlphabet.symm))
      (haltList (banks i).tm (result.map (banks i).outputAlphabet.symm)) steps) :
    ExactRun (TM2.step (link banks driver)) (quiet banks here words)
      (quiet banks next (update (update words (some src) []) (some dst)
        (result ++ update words (some src) [] (some dst))))
      (2 * ((words (some src)).length + 1) + steps + 2 * (result.length + 1)) := by
  let arg := words (some src)
  let saved := update words (some src) []
  let waiting := update saved none arg.reverse
  let delivered := update saved none result.reverse
  let a := quiet banks next saved
  have scratchSaved : saved none = [] := by simp [saved, scratch]
  have first : ExactRun (TM2.step (link banks driver)) (quiet banks here words)
      { quiet banks next waiting with l := some (callLabel banks i dst next (.inl 1)) }
      (arg.length + 1) := by
    have h := move_exact (link banks driver) (wordStack banks src) (copyStack banks)
      (by simp) id id (.inl here) (callLabel banks i dst next (.inl 1)) hcode
      (initialStore banks) (quiet banks here words).stk
    change ExactRun (TM2.step (link banks driver)) _ ⟨_, _, update (update (quiet banks here words).stk (.inl (some src)) [])
      (.inl none) (((words (some src)).reverse.map (id ∘ id)) ++ words none)⟩ _ at h
    simp only [← update_joinedWords, scratch, Function.comp_id, List.map_id_fun,
      List.append_nil, id_eq, joinedWords_word] at h
    exact h
  have second :
      ExactRun (TM2.step (link banks driver))
        { quiet banks next waiting with l := some (callLabel banks i dst next (.inl 1)) }
        (withBank banks i dst next a (initList (banks i).tm
          (arg.map (banks i).inputAlphabet.symm))) (arg.length + 1) := by
    have h := move_exact (link banks driver) (copyStack banks)
      (bankStack banks i (banks i).tm.k₀) (by simp) id (banks i).inputAlphabet.symm
      (callLabel banks i dst next (.inl 1)) (callLabel banks i dst next (.inr (banks i).tm.main))
      rfl (initialStore banks) (quiet banks next waiting).stk
    have sempty : update waiting none [] = saved := by
      rw [show waiting = update saved none arg.reverse from rfl, Function.update_idem, ← scratchSaved,
        Function.update_eq_self]
    rw [withBank_enter]
    change ExactRun (TM2.step (link banks driver)) _ ⟨_, _, update (update (quiet banks next waiting).stk (.inl none) [])
      (bankStack banks i (banks i).tm.k₀)
      (((update saved none arg.reverse none).reverse.map ((banks i).inputAlphabet.symm ∘ id)) ++ [])⟩
      ((update saved none arg.reverse none).length + 1) at h
    simp only [← update_joinedWords, sempty, Function.update_self, Function.comp_id,
      List.reverse_reverse, List.length_reverse, List.append_nil] at h
    exact h
  have third := lifted_run banks driver i dst next a routine
  have fourth :
      ExactRun (TM2.step (link banks driver))
        (withBank banks i dst next a (haltList (banks i).tm
          (result.map (banks i).outputAlphabet.symm)))
        { quiet banks next delivered with l := some (callLabel banks i dst next (.inl 3)) }
        (result.length + 1) := by
    rw [withBank_exit]
    have h := move_exact (link banks driver) (bankStack banks i (banks i).tm.k₁)
      (copyStack banks) (by simp) (banks i).outputAlphabet id (callLabel banks i dst next (.inl 2))
      (callLabel banks i dst next (.inl 3)) rfl (initialStore banks)
      (update a.stk (bankStack banks i (banks i).tm.k₁)
        (result.map (banks i).outputAlphabet.symm))
    have hz : update a.stk (bankStack banks i (banks i).tm.k₁)
        ([] : List ((banks i).tm.Γ (banks i).tm.k₁)) = a.stk := by
      exact Function.update_eq_self _ _
    have hd : (update a.stk (bankStack banks i (banks i).tm.k₁)
        (result.map (banks i).outputAlphabet.symm)) (copyStack banks) = [] := by
      rw [Function.update_of_ne (by simp)]
      exact scratchSaved
    rw [hd, Function.update_idem, hz] at h
    change ExactRun (TM2.step (link banks driver)) _ ⟨_, _, update (quiet banks next saved).stk (.inl none) _⟩ _ at h
    simp only [← update_joinedWords, List.map_reverse, List.map_map,
      Function.id_comp, Equiv.self_comp_symm, List.map_id_fun, List.append_nil,
      Function.update_self, List.length_map, id_eq] at h
    exact h
  have fifth :
      ExactRun (TM2.step (link banks driver))
        { quiet banks next delivered with l := some (callLabel banks i dst next (.inl 3)) }
        (quiet banks next (update saved (some dst) (result ++ saved (some dst)))) (result.length + 1) := by
    have h := move_exact (link banks driver) (copyStack banks) (wordStack banks dst) (by simp) id id
      (callLabel banks i dst next (.inl 3)) (.inl next)
      rfl (initialStore banks) (quiet banks next delivered).stk
    have sempty : update delivered none [] = saved := by
      rw [show delivered = update saved none result.reverse from rfl, Function.update_idem,
        ← scratchSaved, Function.update_eq_self]
    change ExactRun (TM2.step (link banks driver)) _ ⟨_, _, update (update (quiet banks next delivered).stk (.inl none) [])
      (.inl (some dst)) (((update saved none result.reverse none).reverse.map (id ∘ id)) ++
        update saved none result.reverse (some dst))⟩ ((update saved none result.reverse none).length + 1) at h
    simp only [← update_joinedWords, sempty, Function.update_self, Function.comp_id,
      Function.update_of_ne (Option.some_ne_none dst), List.map_id_fun, List.reverse_reverse,
      List.length_reverse, id_eq] at h
    exact h
  have run := (((first.append second).append third).append fourth).append fifth
  convert run using 1
  dsimp only [arg]
  omega

section Finite

variable [Fintype I] [Fintype K] [Fintype L]

theorem machine_finiteAlphabet
    (driver : L → Stmt (K := K) (L := L) banks) (input output : K) (entry : L) :
    Nonempty (∀ k, Fintype ((machine banks driver input output entry).Γ k)) := by
  constructor
  intro k
  change Fintype (Alphabet banks k)
  cases k with
  | inl k => exact inferInstanceAs (Fintype Bool)
  | inr ik => exact (banks ik.1).finiteAlphabet ik.2

end Finite

end Banks

section Scheduler

variable {depth : Nat}

variable (banks : RoutineId depth → Routine)

private theorem running_step (callers : Callers depth) (level : Level depth)
    (phase : Phase depth) (words : DriverWords depth) :
    (driverMachine banks).step (running banks callers level phase words) =
      some (TM2.stepAux (scheduler banks ⟨callers, level, phase⟩)
        (initialStore banks) (joinedWords banks words)) := rfl

private theorem unary_succ (n : Nat) (tail : Word) :
    TimeModelSpec.unary (n + 1) ++ tail = true :: (TimeModelSpec.unary n ++ tail) := by
  simp [TimeModelSpec.unary, List.replicate_succ]

/-- A delay marker keeps the observation intact while its unary delay is read. -/
theorem wait_exact (callers : Callers depth) (l : Level depth) (n : Nat)
    (tail : Word) (words : DriverWords depth)
    (h : words (some (.saved l)) = TimeModelSpec.unary n ++ tail) :
    ExactRun (driverMachine banks).step
      (running banks callers l .observationCut words)
      (running banks callers l .clearObservation (update words (some (.saved l)) tail))
      (n + 1) := by
  induction n generalizing words with
  | zero =>
    apply ExactRun.one
    change words (some (.saved l)) = false :: tail at h
    rw [running_step banks callers l .observationCut words]
    simp [scheduler, readBit, h, ← update_joinedWords]
    rfl
  | succ n ih =>
    rw [unary_succ] at h
    let mid := update words (some (.saved l)) (TimeModelSpec.unary n ++ tail)
    have first : ExactRun (driverMachine banks).step
        (running banks callers l .observationCut words)
        (running banks callers l .observationCut mid) 1 := by
      apply ExactRun.one
      rw [running_step banks callers l .observationCut words]
      simp [scheduler, readBit, h, mid, ← update_joinedWords]
      rfl
    have rest := ih mid (by simp [mid])
    simpa [mid, Nat.add_comm 1] using first.append rest

/-- Dispatch through a self-delimiting unary level field. The strict
level comparison is checked before moving the child's argument. -/
theorem routeLevel_exact (callers : Callers depth) (l current : Level depth) (n : Nat)
    (hlevel : current.val + n < l.val) (entry : Word) (words : DriverWords depth)
    (h : words (some .argument) = TimeModelSpec.unary n ++ entry) :
    ExactRun (driverMachine banks).step
      (running banks callers l (.routeLevel current) words)
      (running banks callers l (.childArgument ⟨current.val + n, by omega⟩)
        (update words (some .argument) entry)) (n + 1) := by
  induction n generalizing current words with
  | zero =>
    apply ExactRun.one
    change words (some .argument) = false :: entry at h
    have hc : current.val < l.val := by omega
    rw [running_step banks callers l (.routeLevel current) words]
    simp [scheduler, readBit, h, hc, ← update_joinedWords]
    rfl
  | succ n ih =>
    rw [unary_succ] at h
    have hn : current.val + 1 < depth + 1 := by omega
    let next : Level depth := ⟨current.val + 1, hn⟩
    let mid := update words (some .argument) (TimeModelSpec.unary n ++ entry)
    have first : ExactRun (driverMachine banks).step
        (running banks callers l (.routeLevel current) words)
        (running banks callers l (.routeLevel next) mid) 1 := by
      apply ExactRun.one
      rw [running_step banks callers l (.routeLevel current) words]
      simp [scheduler, readBit, h, hn, next, mid, ← update_joinedWords]
      rfl
    have rest := ih next (by dsimp [next]; omega) mid (by simp [mid])
    have heq : current.val + 1 + n = current.val + (n + 1) := by omega
    simpa [next, mid, heq, Nat.add_comm 1] using first.append rest

def fieldWords (l : Level depth) (query : Bool) (bits tail : Word) (words : DriverWords depth) :
    DriverWords depth :=
  let retained := update words (some (.saved l)) tail
  let copied := if query then
    update retained (some .argument) (bits.reverse ++ words (some .argument))
  else retained
  update copied (some .buffer) (bits.reverse ++ words (some .buffer))

/-- Traverse a tagged field and retain the unprocessed suffix. Query fields
also make a separate copy for the route routine. -/
theorem field_exact (callers : Callers depth) (l : Level depth) (query : Bool)
    (bits tail : Word) (words : DriverWords depth)
    (h : words (some (.saved l)) = field bits ++ tail) :
    ExactRun (driverMachine banks).step
      (running banks callers l (.field query) words)
      (running banks callers l (.deliver query) (fieldWords l query bits tail words))
      (bits.length + 1) := by
  induction bits generalizing words with
  | nil =>
    apply ExactRun.one
    change words (some (.saved l)) = false :: tail at h
    have heq : fieldWords l query [] tail words = update words (some (.saved l)) tail := by
      funext k
      by_cases ha : k = some .argument
      · subst k
        cases query <;> simp [fieldWords]
      by_cases hb : k = some .buffer
      · subst k
        cases query <;> simp [fieldWords]
      · cases query <;> simp [fieldWords, ha, hb]
    rw [running_step banks callers l (.field query) words]
    simp [scheduler, readBit, h, heq, ← update_joinedWords]
    rfl
  | cons bit bits ih =>
    have hh : words (some (.saved l)) = true :: bit :: (field bits ++ tail) := by
      simpa [field, List.append_assoc] using h
    let mid := fieldWords l query [bit] (field bits ++ tail) words
    have hmid : mid (some (.saved l)) = field bits ++ tail := by
      cases query <;> simp [mid, fieldWords]
    have first : ExactRun (driverMachine banks).step
        (running banks callers l (.field query) words)
        (running banks callers l (.field query) mid) 1 := by
      apply ExactRun.one
      rw [running_step banks callers l (.field query) words]
      cases query <;> cases bit <;>
        simp [scheduler, readBit, hh, mid, fieldWords, ← update_joinedWords] <;> rfl
    have rest := ih mid hmid
    have heq : fieldWords l query bits tail mid = fieldWords l query (bit :: bits) tail words := by
      funext k
      by_cases hs : k = some (.saved l)
      · subst k
        cases query <;> simp [mid, fieldWords]
      by_cases hb : k = some .buffer
      · subst k
        cases query <;> simp [mid, fieldWords, List.reverse_cons, List.append_assoc]
      by_cases ha : k = some .argument
      · subst k
        cases query <;> simp [mid, fieldWords, List.reverse_cons, List.append_assoc]
      · cases query <;> simp [mid, fieldWords, hs, hb, ha]
    rw [heq] at rest
    simpa [Nat.add_comm 1] using first.append rest

theorem driver_move_exact (src dst : Key depth) (distinct : src ≠ dst)
    (here next : Control depth)
    (code : scheduler banks here =
      moveStmt banks (wordStack banks src) (wordStack banks dst) id id (.inl here) (.inl next))
    (words : DriverWords depth) :
    ExactRun (driverMachine banks).step (quiet banks here words)
      (quiet banks next (update (update words (some src) []) (some dst)
        ((words (some src)).reverse ++ words (some dst)))) ((words (some src)).length + 1) := by
  have h := move_exact (link banks (scheduler banks)) (wordStack banks src) (wordStack banks dst)
    (by simpa) id id (.inl here) (.inl next) code (initialStore banks) (joinedWords banks words)
  simp only [joinedWords_word, Function.comp_id, List.map_id_fun, id_eq, ← update_joinedWords] at h
  exact h

theorem driver_clear_exact (k : Key depth) (here next : Control depth)
    (code : scheduler banks here =
      clearStmt banks (wordStack banks k) (.inl here) (.inl next))
    (words : DriverWords depth) :
    ExactRun (driverMachine banks).step (quiet banks here words)
      (quiet banks next (update words (some k) [])) ((words (some k)).length + 1) := by
  have h := clear_exact (link banks (scheduler banks)) (wordStack banks k)
    (.inl here) (.inl next) code (initialStore banks) (joinedWords banks words)
  simp only [joinedWords_word, ← update_joinedWords] at h
  exact h

/-- Producing the fixed reply record at the observation port is itself an
actual transition. Clearing it and restoring the saved word are separate. -/
theorem showReply_exact (callers : Callers depth) (l : Level depth) (reply : Bool)
    (words : DriverWords depth) (empty : words (some .observation) = []) :
    ExactRun (driverMachine banks).step
      (running banks callers l (.showReply reply) words)
      (running banks callers l (.replyCut reply) (update words (some .observation) (replyWord reply))) 1 := by
  apply ExactRun.one
  rw [running_step banks callers l (.showReply reply) words]
  simp only [scheduler, TM2.stepAux, Function.update_self, joinedWords_word, empty, replyWord,
    ← update_joinedWords, Function.update_idem]
  rfl

theorem prependReply_exact (callers : Callers depth) (l : Level depth) (reply : Bool)
    (words : DriverWords depth) :
    ExactRun (driverMachine banks).step
      (running banks callers l (.prependReply reply) words)
      (running banks callers l .resume (update words (some (.saved l))
        (replyArgument (reply, words (some (.saved l)))))) 1 := by
  apply ExactRun.one
  rw [running_step banks callers l (.prependReply reply) words]
  simp only [scheduler, TM2.stepAux, joinedWords_word, replyArgument, ← update_joinedWords]
  rfl

/-- Finish handing off a child argument in its original orientation.
The parent's saved word is outside the two stacks consumed by the transfer. -/
theorem childArgument_exact (callers : Callers depth) (parent child : Level depth)
    (words : DriverWords depth) (entry : Word)
    (arg : words (some .argument) = entry) (bufferEmpty : words (some .buffer) = [])
    (childEmpty : words (some (.saved child)) = []) :
    ExactRun (driverMachine banks).step
      (running banks callers parent (.childArgument child) words)
      (running banks (update callers child (some parent)) child .entry
        (update (update words (some .argument) []) (some (.saved child)) entry))
      (2 * (entry.length + 1)) := by
  let waiting := update words (some .argument) []
  let mid := update waiting (some .buffer) entry.reverse
  have first := driver_move_exact banks .argument .buffer (by simp)
    ⟨callers, parent, .childArgument child⟩ ⟨callers, parent, .childReady child⟩ rfl words
  rw [arg, bufferEmpty, List.append_nil] at first
  have second := driver_move_exact banks .buffer (.saved child) (by simp)
    ⟨callers, parent, .childReady child⟩ ⟨update callers child (some parent), child, .entry⟩ rfl mid
  have clearBuffer : update mid (some .buffer) [] = waiting := by
    have h : waiting (some .buffer) = [] := by simp [waiting, bufferEmpty]
    rw [show mid = update waiting (some .buffer) entry.reverse from rfl, Function.update_idem,
      ← h, Function.update_eq_self]
  have hbuf : mid (some .buffer) = entry.reverse := by simp [mid]
  have hchild : mid (some (.saved child)) = [] := by simp [mid, waiting, childEmpty]
  rw [hbuf, hchild, List.reverse_reverse, List.length_reverse, List.append_nil, clearBuffer] at second
  have run := first.append second
  convert run using 1
  omega

theorem childReturn_exact (callers : Callers depth) (l parent : Level depth) (reply : Bool)
    (words : DriverWords depth) (h : callers l = some parent) :
    ExactRun (driverMachine banks).step
      (running banks callers l (.exit reply) words)
      (running banks (update callers l none) parent (.showReply reply) words) 1 := by
  apply ExactRun.one
  rw [running_step banks callers l (.exit reply) words]
  simp [scheduler, h]
  rfl

theorem returnTag_exact (callers : Callers depth) (l : Level depth) (b : Bool)
    (words : DriverWords depth) (encoded : words (some (.saved l)) = [true, b]) :
    ExactRun (driverMachine banks).step
      (running banks callers l .stepTag words)
      (running banks callers l (.exit b) (update words (some (.saved l)) [])) 2 := by
  let mid := update words (some (.saved l)) [b]
  have first : ExactRun (driverMachine banks).step
      (running banks callers l .stepTag words)
      (running banks callers l .stepAnswer mid) 1 := by
    apply ExactRun.one
    rw [running_step banks callers l .stepTag words]
    simp [scheduler, readBit, encoded, mid, ← update_joinedWords]
    rfl
  have second : ExactRun (driverMachine banks).step
      (running banks callers l .stepAnswer mid)
      (running banks callers l (.exit b) (update words (some (.saved l)) [])) 1 := by
    apply ExactRun.one
    rw [running_step banks callers l .stepAnswer mid]
    cases b <;> simp [scheduler, readBit, mid, ← update_joinedWords, Function.update_idem] <;> rfl
  exact first.append second

/-- Visit the observation cut with the entire word on the port, then consume
its delay and clear the port before proceeding with the next record. -/
theorem observation_exact (callers : Callers depth) (l : Level depth)
    (o : Observation) (remaining : Word) (words : DriverWords depth)
    (bufferEmpty : words (some .buffer) = []) (portEmpty : words (some .observation) = [])
    (encoded : words (some (.saved l)) =
      true :: (field o.word ++ TimeModelSpec.unary o.delay ++ remaining)) :
    let cutWords := update (update words (some (.saved l))
      (TimeModelSpec.unary o.delay ++ remaining)) (some .observation) o.word
    ExactRun (driverMachine banks).step
      (running banks callers l .observationTag words)
      (running banks callers l .observationCut cutWords) (2 * o.word.length + 3) ∧
    ExactRun (driverMachine banks).step
      (running banks callers l .observationCut cutWords)
      (running banks callers l .observationTag (update words (some (.saved l)) remaining))
      (o.delay + o.word.length + 2) := by
  dsimp only
  let delayWord := TimeModelSpec.unary o.delay ++ remaining
  let fields := update words (some (.saved l)) (field o.word ++ delayWord)
  let reversed := update (update words (some (.saved l)) delayWord) (some .buffer) o.word.reverse
  let cutWords := update (update words (some (.saved l)) delayWord) (some .observation) o.word
  let afterDelay := update cutWords (some (.saved l)) remaining
  have first : ExactRun (driverMachine banks).step
      (running banks callers l .observationTag words) (running banks callers l (.field false) fields) 1 := by
    apply ExactRun.one
    rw [running_step banks callers l .observationTag words]
    simp [scheduler, readBit, encoded, fields, delayWord, ← update_joinedWords, List.append_assoc]
    rfl
  have second := field_exact banks callers l false o.word delayWord fields (by simp [fields])
  have produced : fieldWords l false o.word delayWord fields = reversed := by
    simp [fieldWords, fields, reversed, bufferEmpty, Function.update_idem]
  rw [produced] at second
  have third := driver_move_exact banks .buffer .observation (by simp)
    ⟨callers, l, .deliver false⟩ ⟨callers, l, .observationCut⟩ rfl reversed
  have cleaned : update reversed (some .buffer) [] = update words (some (.saved l)) delayWord := by
    have h : (update words (some (.saved l)) delayWord) (some .buffer) = [] :=
      by simp [bufferEmpty]
    dsimp only [reversed]
    rw [Function.update_idem, ← h, Function.update_eq_self]
  have valBuffer : reversed (some .buffer) = o.word.reverse := by simp [reversed]
  have valPort : reversed (some .observation) = [] := by simp [reversed, portEmpty]
  rw [valBuffer, valPort, List.reverse_reverse, List.length_reverse, List.append_nil, cleaned] at third
  have fourth := wait_exact banks callers l o.delay remaining cutWords (by simp [cutWords, delayWord])
  have fifth := driver_clear_exact banks .observation
    ⟨callers, l, .clearObservation⟩ ⟨callers, l, .observationTag⟩ rfl afterDelay
  have valAfter : afterDelay (some .observation) = o.word := by simp [afterDelay, cutWords]
  have clearPort : update afterDelay (some .observation) [] = update words (some (.saved l)) remaining := by
    funext k
    by_cases hs : k = some (.saved l)
    · subst k
      simp [afterDelay]
    by_cases ho : k = some .observation
    · subst k
      simp [portEmpty]
    · simp [afterDelay, cutWords, hs, ho]
  rw [valAfter, clearPort] at fifth
  constructor
  · have run := (first.append second).append third
    convert run using 1
    omega
  · have run := fourth.append fifth
    convert run using 1
    omega

def observationCost : List Observation → Nat
  | [] => 1
  | o :: os => (2 * o.word.length + 3) + (o.delay + o.word.length + 2) + observationCost os

private theorem field_length (bits : Word) : (field bits).length = 2 * bits.length + 1 := by
  induction bits with
  | nil => simp [field]
  | cons bit bits ih =>
    simp [field] at ih ⊢
    omega

theorem observationCost_le (os : List Observation) :
    observationCost os ≤ 3 * (observationFields os).length := by
  induction os with
  | nil => simp [observationCost, observationFields]
  | cons o os ih =>
    simp only [observationCost, observationFields, List.length_cons, List.length_append, field_length,
      TimeModelSpec.unary, List.length_replicate, List.length_nil]
    omega

theorem observations_exact (callers : Callers depth) (l : Level depth)
    (os : List Observation) (saved : Word) (words : DriverWords depth)
    (bufferEmpty : words (some .buffer) = []) (portEmpty : words (some .observation) = [])
    (encoded : words (some (.saved l)) = observationFields os ++ saved) :
    ExactRun (driverMachine banks).step
      (running banks callers l .observationTag words)
      (running banks callers l .step (update words (some (.saved l)) saved))
      (observationCost os) := by
  induction os generalizing words with
  | nil =>
    change words (some (.saved l)) = false :: saved at encoded
    apply ExactRun.one
    rw [running_step banks callers l .observationTag words]
    simp [scheduler, readBit, encoded, ← update_joinedWords]
    rfl
  | cons o os ih =>
    let remaining := observationFields os ++ saved
    let mid := update words (some (.saved l)) remaining
    have eq : words (some (.saved l)) =
        true :: (field o.word ++ TimeModelSpec.unary o.delay ++ remaining) := by
      simpa [observationFields, remaining, List.append_assoc] using encoded
    obtain ⟨first, delay⟩ := observation_exact banks callers l o remaining words bufferEmpty portEmpty eq
    have rest := ih mid (by simp [mid, bufferEmpty]) (by simp [mid, portEmpty]) (by simp [mid, remaining])
    have run := (first.append delay).append rest
    simpa only [mid, Function.update_idem, observationCost] using run

@[simp] theorem frames_saved (slots : Level depth → Word) (l : Level depth) :
    frames slots (some (.saved l)) = slots l := rfl

@[simp] theorem frames_update (slots : Level depth → Word) (l : Level depth) (w : Word) :
    update (frames slots) (some (.saved l)) w = frames (update slots l w) := by
  funext k
  rcases k with _ | k
  · rfl
  cases k with
  | saved j =>
    by_cases h : j = l
    · subst j; simp
    · simp [h]
  | _ => rfl

private theorem restore_update {α β : Type} [DecidableEq α] (f : α → β) (k : α) (x y : β)
    (h : f k = y) : update (update f k x) k y = f := by
  rw [Function.update_idem, ← h, Function.update_eq_self]

theorem stepBranch_exact (c : Callers depth) (l : Level depth)
    (query : Bool) (payload : Word) (words : DriverWords depth)
    (encoded : words (some (.saved l)) = false :: query :: payload) :
    ExactRun (driverMachine banks).step
      (running banks c l .stepTag words)
      (running banks c l (if query then .field true else .observationTag)
        (update words (some (.saved l)) payload)) 2 := by
  let mid := update words (some (.saved l)) (query :: payload)
  have first : ExactRun (driverMachine banks).step
      (running banks c l .stepTag words) (running banks c l .stepBranch mid) 1 := by
    apply ExactRun.one
    rw [running_step banks c l .stepTag words]
    simp [scheduler, readBit, encoded, mid, ← update_joinedWords]
    rfl
  have second : ExactRun (driverMachine banks).step
      (running banks c l .stepBranch mid)
      (running banks c l (if query then .field true else .observationTag)
        (update words (some (.saved l)) payload)) 1 := by
    apply ExactRun.one
    rw [running_step banks c l .stepBranch mid]
    cases query <;> simp [scheduler, readBit, mid, ← update_joinedWords, Function.update_idem] <;> rfl
  exact first.append second

theorem queryToRoute_exact (c : Callers depth) (l : Level depth) (slots : Level depth → Word)
    (raw saved : Word) :
    let savedWords := frames (update slots l saved)
    let atQuery := update (update savedWords (some .argument) raw.reverse) (some .observation) raw
    ExactRun (driverMachine banks).step
      (running banks c l .stepTag (frames (update slots l (transitionWord (.query raw saved)))))
      (running banks c l .queryCut atQuery) (2 * raw.length + 4) ∧
    ExactRun (driverMachine banks).step
      (running banks c l .queryCut atQuery)
      (running banks c l .route (update savedWords (some .buffer) raw)) (2 * (raw.length + 1)) := by
  dsimp only
  let savedWords := frames (update slots l saved)
  let reversed := update (update savedWords (some .argument) raw.reverse) (some .buffer) raw.reverse
  let atQuery := update (update savedWords (some .argument) raw.reverse) (some .observation) raw
  let waiting := update (update savedWords (some .buffer) raw) (some .observation) raw
  let words := frames (update slots l (transitionWord (.query raw saved)))
  have first := stepBranch_exact banks c l true (field raw ++ saved) words (by simp [words, transitionWord])
  rw [frames_update, Function.update_idem] at first
  let mid := frames (update slots l (field raw ++ saved))
  have second := field_exact banks c l true raw saved mid (by simp [mid])
  have midEq : fieldWords l true raw saved mid = reversed := by
    dsimp [fieldWords, mid, reversed, savedWords]
    rw [frames_update, Function.update_idem]
    simp [frames]
  rw [midEq] at second
  have emit := driver_move_exact banks .buffer .observation (by simp)
    ⟨c, l, .deliver true⟩ ⟨c, l, .queryCut⟩ rfl reversed
  have clearBuf : update reversed (some .buffer) [] =
      update savedWords (some .argument) raw.reverse :=
    restore_update _ _ _ _ (by rfl)
  have reverseBuffer : reversed (some .buffer) = raw.reverse := by simp [reversed]
  have emptyPort : reversed (some .observation) = [] := by simp [reversed, savedWords, frames]
  rw [reverseBuffer, emptyPort, List.length_reverse, List.reverse_reverse, List.append_nil, clearBuf] at emit
  have move := driver_move_exact banks .argument .buffer (by simp)
    ⟨c, l, .queryCut⟩ ⟨c, l, .queryArgument⟩ rfl atQuery
  have arg : atQuery (some .argument) = raw.reverse := by simp [atQuery]
  have buf : atQuery (some .buffer) = [] := by simp [atQuery, savedWords, frames]
  have waitWords : update (update atQuery (some .argument) []) (some .buffer) raw = waiting := by
    funext k
    by_cases ho : k = some .observation
    · subst k; simp [atQuery, waiting]
    by_cases hb : k = some .buffer
    · subst k; simp [waiting]
    by_cases ha : k = some .argument
    · subst k; simp [waiting, savedWords, frames]
    · simp [atQuery, waiting, ho, hb, ha]
  rw [arg, buf, List.length_reverse, List.reverse_reverse, List.append_nil, waitWords] at move
  have cleared := driver_clear_exact banks .observation
    ⟨c, l, .queryArgument⟩ ⟨c, l, .route⟩ rfl waiting
  have clearPort : update waiting (some .observation) [] = update savedWords (some .buffer) raw :=
    restore_update _ _ _ _ (by rfl)
  have obs : waiting (some .observation) = raw := by simp [waiting]
  rw [obs, clearPort] at cleared
  constructor
  · have run := (first.append second).append emit
    convert run using 1
    omega
  · have run := move.append cleared
    convert run using 1
    omega

theorem routeDirect_exact (c : Callers depth) (l : Level depth) (slots : Level depth → Word)
    (b : Bool) :
    ExactRun (driverMachine banks).step
      (running banks c l .routeTag (update (frames slots) (some .argument) [false, b]))
      (running banks c l (.showReply b) (frames slots)) 2 := by
  let words := update (frames slots) (some .argument) [false, b]
  let mid := update (frames slots) (some .argument) [b]
  have first : ExactRun (driverMachine banks).step
      (running banks c l .routeTag words) (running banks c l .routeAnswer mid) 1 := by
    apply ExactRun.one
    rw [running_step banks c l .routeTag words]
    simp [scheduler, readBit, words, mid, ← update_joinedWords, Function.update_idem]
    rfl
  have second : ExactRun (driverMachine banks).step
      (running banks c l .routeAnswer mid) (running banks c l (.showReply b) (frames slots)) 1 := by
    have h : update mid (some .argument) [] = frames slots := restore_update _ _ _ _ rfl
    apply ExactRun.one
    rw [running_step banks c l .routeAnswer mid]
    have ht : mid (some .argument) = [b] := by simp [mid]
    cases b <;> simp [scheduler, readBit, ht, ← update_joinedWords, h] <;> rfl
  exact first.append second

theorem routeChild_exact (c : Callers depth) (l child : Level depth) (hlt : child.val < l.val)
    (slots : Level depth → Word) (empty : slots child = []) (entry : Word) :
    ExactRun (driverMachine banks).step
      (running banks c l .routeTag
        (update (frames slots) (some .argument) (true :: (TimeModelSpec.unary child.val ++ entry))))
      (running banks (update c child (some l)) child .entry (frames (update slots child entry)))
      (1 + (child.val + 1) + 2 * (entry.length + 1)) := by
  let words := update (frames slots) (some .argument) (true :: (TimeModelSpec.unary child.val ++ entry))
  let mid := update (frames slots) (some .argument) (TimeModelSpec.unary child.val ++ entry)
  have first : ExactRun (driverMachine banks).step
      (running banks c l .routeTag words) (running banks c l (.routeLevel 0) mid) 1 := by
    apply ExactRun.one
    rw [running_step banks c l .routeTag words]
    simp [scheduler, readBit, words, mid, ← update_joinedWords, Function.update_idem]
    rfl
  have hz : (0 : Level depth).val = 0 := rfl
  have second := routeLevel_exact banks c l 0 child.val (by rwa [hz, Nat.zero_add]) entry mid (by simp [mid])
  have hctl : (⟨(0 : Level depth).val + child.val, by omega⟩ : Level depth) = child :=
    Fin.ext (by simp)
  have mid' : update mid (some .argument) entry = update (frames slots) (some .argument) entry := by
    simp [mid, Function.update_idem]
  rw [hctl, mid'] at second
  let withArg := update (frames slots) (some .argument) entry
  have third := childArgument_exact banks c l child withArg entry (by simp [withArg])
    (by simp [withArg, frames]) (by simp [withArg, empty])
  have cleared : update withArg (some .argument) [] = frames slots := restore_update _ _ _ _ rfl
  rw [cleared, frames_update] at third
  exact (first.append second).append third

theorem replyReady_exact (c : Callers depth) (l : Level depth) (reply : Bool)
    (slots : Level depth → Word) (saved : Word) :
    let words := frames (update slots l saved)
    let visible := update words (some .observation) (replyWord reply)
    ExactRun (driverMachine banks).step
      (running banks c l (.showReply reply) words) (running banks c l (.replyCut reply) visible) 1 ∧
    ExactRun (driverMachine banks).step
      (running banks c l (.replyCut reply) visible)
      (running banks c l .resume (frames (update slots l (replyArgument (reply, saved))))) 6 := by
  dsimp only
  let words := frames (update slots l saved)
  let visible := update words (some .observation) (replyWord reply)
  refine ⟨showReply_exact banks c l reply words rfl, ?_⟩
  have clear := driver_clear_exact banks .observation
    ⟨c, l, .replyCut reply⟩ ⟨c, l, .prependReply reply⟩ rfl visible
  have cleared : update visible (some .observation) [] = words := restore_update _ _ _ _ rfl
  have len : (visible (some .observation)).length = 4 := by simp [visible, replyWord]
  rw [cleared, len] at clear
  have put := prependReply_exact banks c l reply words
  have w : words (some (.saved l)) = saved := by simp [words]
  rw [w] at put
  change ExactRun _ _ (running banks c l .resume
    (update (frames (update slots l saved)) (some (.saved l)) (replyArgument (reply, saved)))) 1 at put
  rw [frames_update, Function.update_idem] at put
  exact clear.append put

theorem entered_of_run (input : Word) (runLength tick : Nat) (cut : tick ≤ runLength)
    (callers : Callers depth) (l : Level depth) (words : DriverWords depth)
    (run : ExactRun (driverMachine banks).step (initList (driverMachine banks) input)
      (running banks callers l .entry words) tick) :
    (ports banks).entered input runLength tick l.val (words (some (.saved l))) := by
  refine ⟨cut, _, run, rfl, ?_⟩
  have h : l.val < depth + 1 := l.isLt
  change (joinedWords banks words
    (wordStack banks (.saved (if h : l.val < depth + 1 then ⟨l.val, h⟩ else root depth)))).map
    (Equiv.refl Bool) = _
  simp [h]

theorem returned_of_run (input : Word) (runLength tick : Nat) (cut : tick ≤ runLength)
    (callers : Callers depth) (l : Level depth) (answer : Bool) (words : DriverWords depth)
    (run : ExactRun (driverMachine banks).step (initList (driverMachine banks) input)
      (running banks callers l (.exit answer) words) tick) :
    (ports banks).returned input runLength tick l.val answer :=
  ⟨cut, _, run, rfl⟩

theorem observed_of_run (input : Word) (runLength tick : Nat) (cut : tick ≤ runLength)
    (callers : Callers depth) (l : Level depth) (phase : Phase depth) (words : DriverWords depth)
    (run : ExactRun (driverMachine banks).step (initList (driverMachine banks) input)
      (running banks callers l phase words) tick) :
    (ports banks).observed input runLength tick (words (some .observation)) := by
  refine ⟨cut, _, run, ?_⟩
  change (joinedWords banks words (wordStack banks .observation)).map (Equiv.refl Bool) = _
  simp

namespace WordRoutine

variable {X Y : Type} {source : X → Word} {target : Y → Word} {f : X → Y}

theorem of_polyTime (h : TimeModelSpec.polyTime source target f) :
    Nonempty (WordRoutine source target f) := by
  obtain ⟨m, ⟨finite⟩⟩ := h
  exact ⟨⟨m, finite⟩⟩

theorem exact_run (r : WordRoutine source target f) (x : X) :
    ∃ t ≤ r.code.time.eval (source x).length, ExactRun r.bank.tm.step
      (initList r.bank.tm ((source x).map r.bank.inputAlphabet.symm))
      (haltList r.bank.tm ((target (f x)).map r.bank.outputAlphabet.symm)) t := by
  let proof := r.code.outputsFun x
  exact ⟨proof.steps, proof.steps_le_m, proof.evals_in_steps⟩

end WordRoutine

namespace Installed

variable {p : Program depth}

noncomputable def ofVerified (h : Verified p) : Installed p where
  start := Classical.choice (WordRoutine.of_polyTime h.start)
  step l := Classical.choice (WordRoutine.of_polyTime (h.step l))
  route l := Classical.choice (WordRoutine.of_polyTime (h.route l))
  resume l := Classical.choice (WordRoutine.of_polyTime (h.resume l))

def time (r : Installed p) : RoutineId depth → Polynomial Nat
  | none => r.start.code.time
  | some (l, op) =>
    match op.val with
    | 0 => (r.step l).code.time
    | 1 => (r.route l).code.time
    | _ => (r.resume l).code.time

noncomputable def uniformTime (r : Installed p) : Polynomial Nat :=
  ∑ i, r.time i

private theorem monotone_nat_eval (poly : Polynomial Nat) : Monotone poly.eval := by
  induction poly using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro n m h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (ihp h) (ihq h)
  | monomial n a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

theorem time_le (r : Installed p) (i : RoutineId depth) {n m : Nat} (h : n ≤ m) :
    (r.time i).eval n ≤ r.uniformTime.eval m := by
  refine (monotone_nat_eval _ h).trans ?_
  simp only [uniformTime, Polynomial.eval_finsetSum]
  exact Finset.single_le_sum (f := fun j => (r.time j).eval m)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

end Installed

abbrev onlyWord (k : Key depth) (word : Word) : DriverWords depth :=
  update (fun _ => []) (some k) word

theorem init_eq (input : Word) :
    initList (driverMachine banks) input =
      quiet banks (startControl depth) (onlyWord .input input) := by
  have h := initList_stack (driverMachine banks) input
  change (initList (driverMachine banks) input).stk =
    update (fun k : Stack (K := Key depth) banks => ([] : List (Alphabet banks k)))
      (wordStack banks Key.input) input at h
  change TM2.Cfg.mk _ _ (initList (driverMachine banks) input).stk = _
  rw [h, show (fun _ => []) = joinedWords banks (fun _ => []) by
    funext k
    cases k <;> rfl, ← update_joinedWords]

theorem halt_eq (words : DriverWords depth) (callers : Callers depth) (l : Level depth) (b : Bool)
    (h : words = onlyWord .output [b]) :
    ExactRun (driverMachine banks).step
      (running banks callers l .finish words)
      (haltList (driverMachine banks) [b]) 1 := by
  subst words
  apply ExactRun.one
  rw [running_step banks callers l .finish (onlyWord .output [b])]
  have h := haltList_stack (driverMachine banks) [b]
  change (haltList (driverMachine banks) [b]).stk =
    update (fun k : Stack (K := Key depth) banks => ([] : List (Alphabet banks k)))
      (wordStack banks Key.output) [b] at h
  change some (TM2.Cfg.mk none (initialStore banks) (joinedWords banks (onlyWord .output [b]))) =
    some (TM2.Cfg.mk none (initialStore banks) (haltList (driverMachine banks) [b]).stk)
  rw [h, show (fun _ => []) = joinedWords banks (fun _ => []) by
    funext k
    cases k <;> rfl, ← update_joinedWords]

namespace Installed

variable {p : Program depth} (r : Installed p)

theorem start_exact (input : Word) :
    ∃ t ≤ (r.time none).eval input.length + 2 * (input.length + (startWord (p.start input)).length + 2),
      t = startCost r input ∧
      ExactRun (driverMachine r.bankFamily).step (initList (driverMachine r.bankFamily) input)
        (running r.bankFamily (fun _ => none) (root depth) .startTag
          (onlyWord (.saved (root depth)) (startWord (p.start input)))) t := by
  let work := r.start.work input
  have leWork := (r.start.code.outputsFun input).steps_le_m
  have run := (r.start.code.outputsFun input).evals_in_steps
  let words : DriverWords depth := onlyWord .input input
  have out := call_exact r.bankFamily (scheduler r.bankFamily) none .input (.saved (root depth))
    (startControl depth) ⟨fun _ => none, root depth, .startTag⟩ rfl words (by simp [words])
    (startWord (p.start input)) (by
      simp only [words, Function.update_self, bankFamily]
      exact run)
  have inputCleared : update words (some .input) [] = fun _ => [] := by
    simp [words, Function.update_idem]
  simp only [words, Function.update_self, inputCleared, List.append_nil] at out
  have bound' : work ≤ (r.time none).eval input.length := leWork
  refine ⟨2 * (input.length + 1) + work + 2 * ((startWord (p.start input)).length + 1),
    by omega, rfl, ?_⟩
  rw [init_eq]
  exact out

end Installed

theorem rootEntry_exact (entry : Word) :
    ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) .startTag (onlyWord (.saved (root depth)) (true :: entry)))
      (running banks (fun _ => none) (root depth) .entry (onlyWord (.saved (root depth)) entry)) 1 := by
  apply ExactRun.one
  rw [running_step banks (fun _ => none) (root depth) .startTag]
  simp [scheduler, readBit, onlyWord, ← update_joinedWords, Function.update_idem]
  rfl

theorem invocationEntry_exact (callers : Callers depth) (l : Level depth) (words : DriverWords depth) :
    ExactRun (driverMachine banks).step
      (running banks callers l .entry words) (running banks callers l .step words) 1 := by
  apply ExactRun.one
  rw [running_step banks callers l .entry words]
  rfl

theorem rootExit_exact (b : Bool) :
    ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) (.exit b) (fun _ => []))
      (haltList (driverMachine banks) [b]) 2 := by
  have first : ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) (.exit b) (fun _ => []))
      (running banks (fun _ => none) (root depth) .finish (onlyWord .output [b])) 1 := by
    apply ExactRun.one
    rw [running_step banks (fun _ => none) (root depth) (.exit b)]
    simp [scheduler, onlyWord, ← update_joinedWords]
    rfl
  exact first.append (halt_eq banks _ _ _ _ rfl)

theorem directStart_exact (b : Bool) :
    ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) .startTag (onlyWord (.saved (root depth)) [false, b]))
      (haltList (driverMachine banks) [b]) 3 := by
  have first : ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) .startTag (onlyWord (.saved (root depth)) [false, b]))
      (running banks (fun _ => none) (root depth) .startAnswer (onlyWord (.saved (root depth)) [b])) 1 := by
    apply ExactRun.one
    rw [running_step banks (fun _ => none) (root depth) .startTag]
    simp [scheduler, readBit, onlyWord, ← update_joinedWords, Function.update_idem]
    rfl
  have second : ExactRun (driverMachine banks).step
      (running banks (fun _ => none) (root depth) .startAnswer (onlyWord (.saved (root depth)) [b]))
      (running banks (fun _ => none) (root depth) .finish (onlyWord .output [b])) 1 := by
    apply ExactRun.one
    rw [running_step banks (fun _ => none) (root depth) .startAnswer]
    cases b <;> simp [scheduler, readBit, onlyWord, ← update_joinedWords, Function.update_idem] <;> rfl
  exact (first.append second).append (halt_eq banks _ _ _ _ rfl)

namespace Installed

variable {p : Program depth} (r : Installed p)

theorem invoke_prefix (input entry : Word) (start : p.start input = .invoke entry) :
    ∃ t ≤ (r.time none).eval input.length + 2 * (input.length + entry.length + 3) + 1,
      t = startCost r input + 1 ∧
      ExactRun (driverMachine r.bankFamily).step (initList (driverMachine r.bankFamily) input)
        (running r.bankFamily (fun _ => none) (root depth) .entry
          (onlyWord (.saved (root depth)) entry)) t := by
  obtain ⟨t, ht, clock, run⟩ := r.start_exact input
  simp only [start, startWord, List.length_cons] at ht run
  exact ⟨t + 1, by omega, congrArg (· + 1) clock, run.append (rootEntry_exact r.bankFamily entry)⟩

theorem direct_execution (calls : Polynomial Nat) (input : Word) (b : Bool)
    (start : p.start input = .direct b) :
    ∃ t ≤ (r.time none).eval input.length + 2 * (input.length + 4) + 3,
      t = startCost r input + 3 ∧
      ExactRun (driverMachine r.bankFamily).step
        (initList (driverMachine r.bankFamily) input)
        (haltList (driverMachine r.bankFamily) [decide p calls input]) t := by
  obtain ⟨t, ht, clock, run⟩ := r.start_exact input
  simp only [start, startWord, List.length_cons, List.length_nil] at ht run
  have result : decide p calls input = b := by simp [OracleDriverSpec.decide, interpretInput, start]
  rw [result]
  exact ⟨t + 3, by omega, congrArg (· + 3) clock, run.append (directStart_exact r.bankFamily b)⟩

theorem step_exact (callers : Callers depth) (l : Level depth) (words : DriverWords depth)
    (scratch : words none = []) :
    let state := words (some (.saved l))
    let outcome := transitionWord (p.step l state)
    ∃ t ≤ (r.step l).code.time.eval state.length + 2 * (state.length + outcome.length + 2),
      t = callCost state outcome ((r.step l).work state) ∧
      ExactRun (driverMachine r.bankFamily).step
        (running r.bankFamily callers l .step words)
        (running r.bankFamily callers l .stepTag (update words (some (.saved l)) outcome)) t := by
  dsimp only
  let state := words (some (.saved l))
  let outcome := transitionWord (p.step l state)
  let work := (r.step l).work state
  have leWork := ((r.step l).code.outputsFun state).steps_le_m
  have run := ((r.step l).code.outputsFun state).evals_in_steps
  have out := call_exact r.bankFamily (scheduler r.bankFamily) (some (l, 0)) (.saved l) (.saved l)
    ⟨callers, l, .step⟩ ⟨callers, l, .stepTag⟩ rfl words scratch outcome run
  simp only [Function.update_self, List.append_nil, Function.update_idem] at out
  refine ⟨2 * (state.length + 1) + work + 2 * (outcome.length + 1), ?_, rfl, out⟩
  change work ≤ (r.step l).code.time.eval state.length at leWork
  change 2 * (state.length + 1) + work + 2 * (outcome.length + 1) ≤
    (r.step l).code.time.eval state.length + 2 * (state.length + outcome.length + 2)
  omega

theorem route_exact (callers : Callers depth) (l : Level depth) (words : DriverWords depth)
    (scratch : words none = []) (argEmpty : words (some .argument) = []) :
    let raw := words (some .buffer)
    let outcome := routeWord (p.route l raw)
    ∃ t ≤ (r.route l).code.time.eval raw.length + 2 * (raw.length + outcome.length + 2),
      t = callCost raw outcome ((r.route l).work raw) ∧
      ExactRun (driverMachine r.bankFamily).step
        (running r.bankFamily callers l .route words)
        (running r.bankFamily callers l .routeTag
          (update (update words (some .buffer) []) (some .argument) outcome)) t := by
  dsimp only
  let raw := words (some .buffer)
  let outcome := routeWord (p.route l raw)
  let work := (r.route l).work raw
  have leWork := ((r.route l).code.outputsFun raw).steps_le_m
  have run := ((r.route l).code.outputsFun raw).evals_in_steps
  have out := call_exact r.bankFamily (scheduler r.bankFamily) (some (l, 1)) .buffer .argument
    ⟨callers, l, .route⟩ ⟨callers, l, .routeTag⟩ rfl words scratch outcome run
  have empty : update words (some .buffer) [] (some .argument) = [] := by simp [argEmpty]
  rw [empty, List.append_nil] at out
  refine ⟨2 * (raw.length + 1) + work + 2 * (outcome.length + 1), ?_, rfl, out⟩
  change work ≤ (r.route l).code.time.eval raw.length at leWork
  change 2 * (raw.length + 1) + work + 2 * (outcome.length + 1) ≤
    (r.route l).code.time.eval raw.length + 2 * (raw.length + outcome.length + 2)
  omega

theorem resume_exact (callers : Callers depth) (l : Level depth) (words : DriverWords depth)
    (scratch : words none = []) (reply : Bool) (saved : Word)
    (encoded : words (some (.saved l)) = replyArgument (reply, saved)) :
    let state := words (some (.saved l))
    let outcome := p.resume l (reply, saved)
    ∃ t ≤ (r.resume l).code.time.eval state.length + 2 * (state.length + outcome.length + 2),
      t = callCost state outcome ((r.resume l).work (reply, saved)) ∧
      ExactRun (driverMachine r.bankFamily).step
        (running r.bankFamily callers l .resume words)
        (running r.bankFamily callers l .step (update words (some (.saved l)) outcome)) t := by
  dsimp only
  let state := words (some (.saved l))
  let outcome := p.resume l (reply, saved)
  let work := (r.resume l).work (reply, saved)
  have leWork := ((r.resume l).code.outputsFun (reply, saved)).steps_le_m
  have run := ((r.resume l).code.outputsFun (reply, saved)).evals_in_steps
  have out := call_exact r.bankFamily (scheduler r.bankFamily) (some (l, 2)) (.saved l) (.saved l)
    ⟨callers, l, .resume⟩ ⟨callers, l, .step⟩ rfl words scratch outcome (by
      rw [encoded]
      exact run)
  simp only [Function.update_self, List.append_nil, Function.update_idem] at out
  refine ⟨2 * (state.length + 1) + work + 2 * (outcome.length + 1), ?_, rfl, out⟩
  have h : work ≤ (r.resume l).code.time.eval state.length := by
    change work ≤ (r.resume l).code.time.eval (words (some (.saved l))).length
    rwa [encoded]
  change 2 * (state.length + 1) + work + 2 * (outcome.length + 1) ≤
    (r.resume l).code.time.eval state.length + 2 * (state.length + outcome.length + 2)
  omega

end Installed

namespace Replay

variable {seen : Nat → Word → Prop} {entered : Nat → Nat → Word → Prop}
  {exited : Nat → Nat → Bool → Prop} {limit : Nat}

theorem prependLocal {log a b z cost}
    (run : OracleDriverSpec.Replay seen entered exited limit log b z cost) (order : a ≤ b) :
    OracleDriverSpec.Replay seen entered exited limit log a z (b - a + cost) := by
  cases run with
  | done h =>
    convert OracleDriverSpec.Replay.done (order.trans h) using 1
    omega
  | observe prepare obs wait rest =>
    convert OracleDriverSpec.Replay.observe (order.trans prepare) obs wait rest using 1
    omega
  | direct prepare q before answer after rest =>
    convert OracleDriverSpec.Replay.direct (order.trans prepare) q before answer after rest using 1
    omega
  | child prepare q before during start stop invoke work after answer resume rest =>
    convert OracleDriverSpec.Replay.child (order.trans prepare) q before during start stop
      invoke work after answer resume rest using 1
    omega

theorem append {left right a b z c₁ c₂}
    (run : OracleDriverSpec.Replay seen entered exited limit left a b c₁)
    (tail : OracleDriverSpec.Replay seen entered exited limit right b z c₂) :
    OracleDriverSpec.Replay seen entered exited limit (left ++ right) a z (c₁ + c₂) := by
  induction run with
  | done h => exact prependLocal tail h
  | observe prepare obs wait rest ih =>
    exact (Nat.add_assoc ..).symm ▸ OracleDriverSpec.Replay.observe prepare obs wait (ih tail)
  | direct prepare q before answer after rest ih =>
    exact (Nat.add_assoc ..).symm ▸ OracleDriverSpec.Replay.direct prepare q before answer after (ih tail)
  | child prepare q before during start stop invoke work after answer resume rest _ ih =>
    exact (Nat.add_assoc ..).symm ▸ OracleDriverSpec.Replay.child prepare q before during start stop
      invoke work after answer resume (ih tail)

end Replay

variable {p : Program depth}

theorem observations_replay (r : Installed p) (input : Word) (bound : Nat)
    (c : Callers depth) (l : Level depth) (os : List Observation) (saved : Word)
    (words : DriverWords depth) (buf : words (some .buffer) = []) (port : words (some .observation) = [])
    (encoded : words (some (.saved l)) = observationFields os ++ saved)
    (a : Nat) (start : atCut r input a (running r.bankFamily c l .observationTag words)) :
    OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input) bound
      (os.map Event.observe) a (a + observationCost os) (observationCost os) := by
  induction os generalizing a words with
  | nil =>
    have h : OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input) bound
        [] a (a + 1) (a + 1 - a) := .done (by omega)
    simpa [observationCost] using h
  | cons o os ih =>
    let remain := observationFields os ++ saved
    let next := update words (some (.saved l)) remain
    let cutWords := update (update words (some (.saved l)) (TimeModelSpec.unary o.delay ++ remain))
      (some .observation) o.word
    let t₁ := 2 * o.word.length + 3
    let t₂ := o.delay + o.word.length + 2
    have h : words (some (.saved l)) =
        true :: (field o.word ++ TimeModelSpec.unary o.delay ++ remain) := by
      simpa [observationFields, remain, List.append_assoc] using encoded
    obtain ⟨first, second⟩ := observation_exact r.bankFamily c l o remain words buf port h
    have atObs : atCut r input (a + t₁) (running r.bankFamily c l .observationCut cutWords) :=
      ExactRun.append start first
    have seen : sees r input (a + t₁) o.word := by
      have observed := observed_of_run r.bankFamily input (a + t₁) (a + t₁) le_rfl
        c l .observationCut cutWords atObs
      simpa only [sees, cutWords, Function.update_self] using observed
    have nextAt : atCut r input (a + t₁ + t₂) (running r.bankFamily c l .observationTag next) :=
      ExactRun.append atObs second
    have rest := ih next (by simp [next, buf]) (by simp [next, port]) (by simp [next, remain]) _ nextAt
    have obsRun := OracleDriverSpec.Replay.observe
      (begin := a) (cut := a + t₁) (next := a + t₁ + t₂) (by omega) seen
      (by dsimp [t₂]; omega) rest
    change OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input) bound
      (.observe o :: os.map Event.observe) a (a + (t₁ + t₂ + observationCost os))
      (t₁ + t₂ + observationCost os)
    have tickEq : a + t₁ + t₂ + observationCost os = a + (t₁ + t₂ + observationCost os) := by omega
    have costEq : a + t₁ + t₂ - a + observationCost os = t₁ + t₂ + observationCost os := by omega
    rw [← tickEq, ← costEq]
    exact obsRun

namespace Scheduled

variable {r : Installed p} {input : Word} {limit : Nat}
  {c : Callers depth} {l : Level depth} {outer : Level depth → Word}
  {state : Word} {b : Bool} {events : List Event} {a z cost : Nat}

theorem atExit (run : OracleDriverSpec.Scheduled r input limit c l outer state b events a z cost) :
    atCut r input z (running r.bankFamily c l (.exit b) (frames (update outer l []))) := by
  induction run with
  | «return» _ _ h => exact h
  | «continue» _ _ _ _ ih => exact ih
  | direct _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem positive (run : OracleDriverSpec.Scheduled r input limit c l outer state b events a z cost) :
    a < z := by
  induction run with
  | «return» step stop _ =>
    have he := step.2.2.2
    unfold callCost at he
    omega
  | «continue» step order _ _ ih =>
    have he := step.2.2.2
    unfold callCost at he
    omega
  | direct step queryOrder _ routeOrder route resultOrder _ resumeOrder resume _ ih =>
    have h₁ := step.2.2.2
    have h₂ := route.2.2.2
    have h₃ := resume.2.2
    unfold callCost at h₁ h₂ h₃
    omega
  | child step queryOrder _ routeOrder route childOrder _ _ _ replyOrder _ resumeOrder resume _ childPos ih =>
    have h₁ := step.2.2.2
    have h₂ := route.2.2.2
    have h₃ := resume.2.2
    unfold callCost at h₁ h₂ h₃
    omega

theorem replay (run : OracleDriverSpec.Scheduled r input limit c l outer state b events a z cost) :
    OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input) limit events a z cost := by
  induction run with
  | «return» work finish atEnd =>
    have h := work.2.2.2
    unfold callCost at h
    exact .done (by omega)
  | @«continue» c l outer state os saved b tail begin stepped next finish cost step order observed rest ih =>
    have h := step.2.2.2
    unfold callCost at h
    have hle : begin ≤ stepped := by omega
    have whole := Replay.prependLocal (Replay.append observed ih) hle
    convert whole using 1
    omega
  | direct step queryOrder query routeOrder route resultOrder answer resumeOrder resume rest ih =>
    have hs := step.2.2.2
    have hr := route.2.2.2
    have ht := resume.2.2
    unfold callCost at hs hr ht
    exact .direct (by omega) query (by omega) answer (by omega) ih
  | @child c l outer state raw saved lower entry childEvents reply b tail begin stepped queryCut ra rz enter
      leave replyCut sa next finish cost childCost step queryOrder query routeOrder route childOrder
      entered invocation childBound replyOrder answer resumeOrder resume rest ihChild ih =>
    have hs := step.2.2.2
    have hr := route.2.2.2
    have ht := resume.2.2
    unfold callCost at hs hr ht
    let child : Level depth := ⟨lower.val, by omega⟩
    have wasEntered : enters r input enter lower.val entry := by
      have seen := entered_of_run r.bankFamily input enter enter le_rfl
        (update c child (some l)) child (frames (update (update outer l saved) child entry)) entered
      simpa only [enters, child, frames_saved, Function.update_self] using seen
    have returned : exits r input leave lower.val reply :=
      returned_of_run r.bankFamily input leave leave le_rfl (update c child (some l)) child reply
        (frames (update (update outer l saved) child [])) (atExit invocation)
    have whole := Replay.prependLocal ihChild (Nat.le_succ enter)
    have inv : OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input) limit
        childEvents enter leave (1 + childCost) := by
      simpa only [Nat.add_sub_cancel_left] using whole
    have duration := positive invocation
    exact .child (by omega) query (by omega) (by omega) wasEntered returned inv
      childBound (by omega) answer (by omega) ih

end Scheduled

namespace Installed

variable {p : Program depth} (r : Installed p)

private theorem step_window (input : Word) (c : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (state : Word) (outcome : Transition) (a size : Nat)
    (beginAt : atCut r input a (running r.bankFamily c l .step (frames (update outer l state))))
    (step : p.step l state = outcome) (stateBound : state.length ≤ size)
    (resultBound : (transitionWord outcome).length ≤ size) :
    ∃ z, a < z ∧ z - a ≤ r.uniformTime.eval size + 4 * (size + 1) ∧
      StepWindow r input c l outer state outcome a z := by
  obtain ⟨t, ht, clock, work⟩ := r.step_exact c l (frames (update outer l state)) rfl
  simp only [frames_saved, Function.update_self, step, frames_update, Function.update_idem] at ht clock work
  have charge := r.time_le (some (l, 0)) stateBound
  change (r.step l).code.time.eval state.length ≤ r.uniformTime.eval size at charge
  have elapsed := clock
  unfold callCost at elapsed
  exact ⟨a + t, by omega, by omega, step, beginAt, ExactRun.append beginAt work, congrArg (a + ·) clock⟩

private theorem query_window (input : Word) (c : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (raw saved : Word) (outcome : Route l) (a size : Nat)
    (beginAt : atCut r input a
      (running r.bankFamily c l .stepTag (frames (update outer l (transitionWord (.query raw saved))))))
    (route : p.route l raw = outcome) (rawBound : raw.length ≤ size)
    (resultBound : (routeWord outcome).length ≤ size) :
    ∃ q i z, a ≤ q ∧ q < i ∧ i < z ∧ z - a ≤ r.uniformTime.eval size + 10 * (size + 1) ∧
      sees r input q raw ∧ RouteWindow r input c l outer raw saved outcome i z := by
  let q := a + (2 * raw.length + 4)
  let i := q + 2 * (raw.length + 1)
  let savedWords := frames (update outer l saved)
  let queried := update (update savedWords (some .argument) raw.reverse) (some .observation) raw
  let routed := update savedWords (some .buffer) raw
  obtain ⟨first, second⟩ := queryToRoute_exact r.bankFamily c l outer raw saved
  have atQuery : atCut r input q (running r.bankFamily c l .queryCut queried) := ExactRun.append beginAt first
  have atRoute : atCut r input i (running r.bankFamily c l .route routed) := ExactRun.append atQuery second
  have seen : sees r input q raw := by
    have h := observed_of_run r.bankFamily input q q le_rfl c l .queryCut queried atQuery
    simp only [queried, Function.update_self] at h
    exact h
  have emptyArg : routed (some .argument) = [] := by simp [routed, savedWords, frames]
  have emptyScratch : routed none = [] := by simp [routed, savedWords, frames]
  obtain ⟨t, ht, clock, work⟩ := r.route_exact c l routed emptyScratch emptyArg
  have rawValue : routed (some .buffer) = raw := by simp [routed]
  have reset : update routed (some .buffer) [] = savedWords := restore_update _ _ _ _ rfl
  rw [rawValue, route] at ht clock work
  rw [reset] at work
  have charge := r.time_le (some (l, 1)) rawBound
  change (r.route l).code.time.eval raw.length ≤ r.uniformTime.eval size at charge
  have elapsed := clock
  unfold callCost at elapsed
  refine ⟨q, i, i+t, ?_, ?_, by omega, ?_, seen, route, atRoute,
    ExactRun.append atRoute work, congrArg (i + ·) clock⟩
  all_goals dsimp only [i, q]; omega

private theorem reply_window (input : Word) (c : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (reply : Bool) (saved : Word) (a size : Nat)
    (beginAt : atCut r input a (running r.bankFamily c l (.showReply reply) (frames (update outer l saved))))
    (inBound : (replyArgument (reply, saved)).length ≤ size)
    (outBound : (p.resume l (reply, saved)).length ≤ size) :
    ∃ q i z, q = a + 1 ∧ q < i ∧ i < z ∧ z - a ≤ r.uniformTime.eval size + 11 * (size + 1) ∧
      sees r input q (replyWord reply) ∧ ResumeWindow r input c l outer reply saved i z := by
  let q := a + 1
  let i := q + 6
  let visible := update (frames (update outer l saved)) (some .observation) (replyWord reply)
  let words := frames (update outer l (replyArgument (reply, saved)))
  obtain ⟨first, second⟩ := replyReady_exact r.bankFamily c l reply outer saved
  have atReply : atCut r input q (running r.bankFamily c l (.replyCut reply) visible) :=
    ExactRun.append beginAt first
  have atResume : atCut r input i (running r.bankFamily c l .resume words) :=
    ExactRun.append atReply second
  have seen : sees r input q (replyWord reply) := by
    have h := observed_of_run r.bankFamily input q q le_rfl c l (.replyCut reply) visible atReply
    simp only [visible, Function.update_self] at h
    exact h
  have arg : words (some (.saved l)) = replyArgument (reply, saved) := by simp [words]
  obtain ⟨t, ht, clock, work⟩ := r.resume_exact c l words rfl reply saved arg
  simp only [words, frames_saved, Function.update_self, frames_update, Function.update_idem] at ht clock work
  have charge := r.time_le (some (l, 2)) inBound
  change (r.resume l).code.time.eval (replyArgument (reply, saved)).length ≤ r.uniformTime.eval size at charge
  have elapsed := clock
  unfold callCost at elapsed
  refine ⟨q, i, i+t, rfl, ?_, by omega, ?_, seen, atResume,
    ExactRun.append atResume work, congrArg (i + ·) clock⟩
  all_goals dsimp only [i, q]; omega

end Installed

namespace Executes

theorem input_le {p : Program depth} {size allowance fuel l state b events}
    (run : OracleDriverSpec.Executes p size allowance l fuel state b events) :
    state.length ≤ size := by
  cases run <;> assumption

end Executes

namespace Installed

variable {p : Program depth} (r : Installed p)

/-- One step, and when requested one route and one resume call, plus
their record scans, cuts, stack transfers and cleanup. -/
private noncomputable def transitionLimit (size : Nat) : Nat :=
  3 * r.uniformTime.eval size + 40 * (size + 1)

set_option maxHeartbeats 1000000 in
theorem schedule {size allowance fuel l state b events}
    (run : OracleDriverSpec.Executes p size allowance l fuel state b events) (input : Word)
    (c : Callers depth) (outer : Level depth → Word) (a : Nat)
    (freeCallers : ∀ j : Level depth, j.val < l.val → c j = none)
    (freeWords : ∀ j : Level depth, j.val < l.val → outer j = [])
    (beginAt : atCut r input a (running r.bankFamily c l .step (frames (update outer l state)))) :
    ∃ z cost, OracleDriverSpec.Scheduled r input (1 + allowance * r.transitionLimit size)
        c l outer state b events a z cost ∧ cost ≤ fuel * r.transitionLimit size := by
  induction run generalizing c outer a with
  | @«return» l fuel state b step inBound outBound =>
    obtain ⟨stepped, tookStep, workBound, stepCut⟩ :=
      r.step_window input c l outer state (.return b) a size beginAt step inBound outBound
    have out := returnTag_exact r.bankFamily c l b (frames (update outer l (transitionWord (.return b))))
      (by simp [transitionWord])
    rw [frames_update, Function.update_idem] at out
    refine ⟨stepped + 2, stepped + 2 - a,
      .return stepCut rfl (ExactRun.append stepCut.2.2.1 out), ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    unfold transitionLimit
    omega
  | @«continue» l fuel state os saved b tail step inBound outBound next ih =>
    obtain ⟨stepped, tookStep, workBound, stepCut⟩ :=
      r.step_window input c l outer state (.continue os saved) a size beginAt step inBound outBound
    let words := frames (update outer l (observationFields os ++ saved))
    let tick := stepped + 2 + observationCost os
    have tags := stepBranch_exact r.bankFamily c l false (observationFields os ++ saved)
      (frames (update outer l (transitionWord (.continue os saved)))) (by simp [transitionWord])
    rw [frames_update, Function.update_idem] at tags
    have afterTags : atCut r input (stepped + 2) (running r.bankFamily c l .observationTag words) :=
      ExactRun.append stepCut.2.2.1 tags
    have encoded : words (some (.saved l)) = observationFields os ++ saved := by simp [words]
    have scan := observations_exact r.bankFamily c l os saved words rfl rfl encoded
    have last : atCut r input tick
        (running r.bankFamily c l .step (frames (update outer l saved))) := by
      simp only [words, frames_update, Function.update_idem] at scan
      exact ExactRun.append afterTags scan
    obtain ⟨z, cost, rest, restBound⟩ := ih c outer tick freeCallers freeWords last
    have positive : 0 < observationCost os := by cases os <;> simp [observationCost]
    have obs := observations_replay r input (1 + allowance * r.transitionLimit size) c l os saved
      words rfl rfl encoded (stepped + 2) afterTags
    have observed : OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input)
        (1 + allowance * r.transitionLimit size) (os.map Event.observe)
        stepped tick (tick - stepped) := by
      have pad := Replay.prependLocal obs (show stepped ≤ stepped + 2 by omega)
      convert pad using 1
      dsimp only [tick]
      omega
    refine ⟨z, tick - a + cost, .continue stepCut (by dsimp only [tick]; omega) observed rest, ?_⟩
    have scanBound := observationCost_le os
    simp only [transitionWord, List.length_cons, List.length_append] at outBound
    rw [Nat.add_mul, Nat.one_mul]
    unfold transitionLimit at restBound ⊢
    dsimp only [tick]
    omega
  | @direct l fuel state raw saved reply b tail step route inBound outBound queryBound routeBound
      replyBound next ih =>
    obtain ⟨stepped, tookStep, workBound, stepCut⟩ :=
      r.step_window input c l outer state (.query raw saved) a size beginAt step inBound outBound
    obtain ⟨q, ra, rz, queryOrder, routeOrder, routePositive, routeWork, queryCut, routeCut⟩ :=
      r.query_window input c l outer raw saved (.direct reply) stepped size
        stepCut.2.2.1 route queryBound routeBound
    have direct := routeDirect_exact r.bankFamily c l (update outer l saved) reply
    have directAt : atCut r input (rz + 2)
        (running r.bankFamily c l (.showReply reply) (frames (update outer l saved))) :=
      ExactRun.append routeCut.2.2.1 direct
    obtain ⟨rep, si, sz, repEq, repOrder, resumePositive, resumeWork, answerCut, resumeCut⟩ :=
      r.reply_window input c l outer reply saved (rz + 2) size directAt replyBound (Executes.input_le next)
    obtain ⟨z, cost, rest, restBound⟩ := ih c outer sz freeCallers freeWords resumeCut.2.1
    refine ⟨z, sz - a + cost,
      .direct stepCut queryOrder queryCut routeOrder routeCut (by omega) answerCut repOrder resumeCut rest, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    unfold transitionLimit at restBound ⊢
    omega
  | @child l fuel state raw saved lower entry childEvents reply b tail step route inBound outBound
      queryBound routeBound replyBound childRun next ihChild ih =>
    let child : Level depth := ⟨lower.val, by omega⟩
    have lowerlt : child.val < l.val := lower.isLt
    have different : child ≠ l := fun e => (Nat.ne_of_lt lowerlt) (congrArg Fin.val e)
    let suspended := update outer l saved
    let childCallers := update c child (some l)
    have vacant : suspended child = [] := by simp [suspended, different, freeWords child lowerlt]
    obtain ⟨stepped, tookStep, workBound, stepCut⟩ :=
      r.step_window input c l outer state (.query raw saved) a size beginAt step inBound outBound
    obtain ⟨q, ra, rz, queryOrder, routeOrder, routePositive, routeWork, queryCut, routeCut⟩ :=
      r.query_window input c l outer raw saved (.child lower entry) stepped size
        stepCut.2.2.1 route queryBound routeBound
    let handoff := 1 + (child.val + 1) + 2 * (entry.length + 1)
    let entryTick := rz + handoff
    have handoffBound : handoff ≤ 3 * (size + 1) := by
      simp only [routeWord, List.length_cons, List.length_append, TimeModelSpec.unary,
        List.length_replicate, List.length_nil] at routeBound
      dsimp only [handoff, child]
      omega
    have enter := routeChild_exact r.bankFamily c l child lowerlt suspended vacant entry
    have atEntry : atCut r input entryTick
        (running r.bankFamily childCallers child .entry (frames (update suspended child entry))) :=
      ExactRun.append routeCut.2.2.1 enter
    have atStep : atCut r input (entryTick + 1)
        (running r.bankFamily childCallers child .step (frames (update suspended child entry))) :=
      ExactRun.append atEntry (invocationEntry_exact ..)
    have lowerFree : ∀ j : Level depth, j.val < child.val → childCallers j = none := by
      intro j hj
      have h : j ≠ child := fun e => (Nat.ne_of_lt hj) (congrArg Fin.val e)
      simp [childCallers, h, freeCallers j (hj.trans lowerlt)]
    have lowerEmpty : ∀ j : Level depth, j.val < child.val → suspended j = [] := by
      intro j hj
      have h : j ≠ l := fun e => (Nat.ne_of_lt (hj.trans lowerlt)) (congrArg Fin.val e)
      simp [suspended, h, freeWords j (hj.trans lowerlt)]
    obtain ⟨leave, childCost, invocation, childBound⟩ :=
      ihChild childCallers suspended (entryTick + 1) lowerFree lowerEmpty atStep
    have completed := Scheduled.atExit invocation
    have slotReset : update suspended child [] = suspended := by
      rw [← vacant, Function.update_eq_self]
    rw [slotReset] at completed
    have ret := childReturn_exact r.bankFamily childCallers child l reply (frames suspended)
      (by simp [childCallers])
    have callersReset : update childCallers child none = c :=
      restore_update _ _ _ _ (freeCallers child lowerlt)
    rw [callersReset] at ret
    have atReply : atCut r input (leave + 1)
        (running r.bankFamily c l (.showReply reply) (frames suspended)) :=
      ExactRun.append completed ret
    obtain ⟨rep, si, sz, repEq, repOrder, resumePositive, resumeWork, answerCut, resumeCut⟩ :=
      r.reply_window input c l outer reply saved (leave + 1) size atReply replyBound (Executes.input_le next)
    obtain ⟨z, cost, rest, restBound⟩ := ih c outer sz freeCallers freeWords resumeCut.2.1
    have enterOrder : rz < entryTick := by dsimp only [entryTick, handoff]; omega
    refine ⟨z, entryTick - a + (sz - leave) + cost, .child stepCut queryOrder queryCut routeOrder
      routeCut enterOrder atEntry invocation (Nat.add_le_add_left childBound 1)
      (by omega) answerCut repOrder resumeCut rest, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    unfold transitionLimit at restBound ⊢
    dsimp only [entryTick] at *
    omega

end Installed

private theorem frames_empty : frames (fun _ : Level depth => []) = fun _ => [] := by
  funext k
  rcases k with _ | k
  · rfl
  cases k <;> rfl

private theorem frames_root (l : Level depth) (w : Word) :
    frames (update (fun _ => []) l w) = onlyWord (.saved l) w := by
  rw [← frames_update, frames_empty]

private theorem reset_empty (l : Level depth) :
    update (fun _ : Level depth => ([] : Word)) l [] = fun _ => [] :=
  Function.update_eq_self _ _

end Scheduler

set_option maxHeartbeats 1000000 in
theorem driver_time : DriverTime := by
  classical
  intro depth p sizes calls verified bounded
  let r := Installed.ofVerified verified
  let tm := driverMachine r.bankFamily
  let setupTime := r.uniformTime.comp sizes + 4 * (sizes + 1) + 3
  let localTime := 1 + calls * (3 * r.uniformTime.comp sizes + 40 * (sizes + 1))
  let totalTime := setupTime + localTime * (calls * (sizes + 1) + 1) ^ (depth + 1)
  have setup_eval (n : Nat) :
      setupTime.eval n = r.uniformTime.eval (sizes.eval n) + 4 * (sizes.eval n + 1) + 3 := by
    simp [setupTime, Polynomial.eval_comp]
  have local_eval (n : Nat) :
      localTime.eval n = 1 + calls.eval n * r.transitionLimit (sizes.eval n) := by
    simp [localTime, Installed.transitionLimit, Polynomial.eval_comp]
  have total_eval (n : Nat) :
      totalTime.eval n = setupTime.eval n +
        localTime.eval n * (calls.eval n * (sizes.eval n + 1) + 1) ^ (depth + 1) := by
    simp [totalTime]
  have traces : ∀ input : Word, ∃ t ≤ totalTime.eval input.length,
      ExactRun tm.step (initList tm input) (haltList tm [decide p calls input]) t ∧
      History r calls setupTime localTime input t := by
    intro input
    have inputBound := bounded input
    dsimp only at inputBound
    obtain ⟨inSize, outSize, body⟩ := inputBound
    have envelope := r.time_le none inSize
    cases hs : p.start input with
    | direct b =>
      obtain ⟨t, ht, clock, run⟩ := r.direct_execution calls input b hs
      simp only [hs, startWord, List.length_cons, List.length_nil] at outSize
      have setup : t ≤ setupTime.eval input.length := by
        rw [setup_eval]
        omega
      refine ⟨t, ?_, run, ?_⟩
      · rw [total_eval]
        exact setup.trans (Nat.le_add_right ..)
      · simpa only [History, hs] using And.intro clock setup
    | invoke entry =>
      rw [hs] at body
      obtain ⟨b, events, exec⟩ := body
      have agrees : interpretInput p (calls.eval input.length) input = some (b, events) := by
        rw [interpretInput, hs]
        exact interpreter_correct exec
      have result : decide p calls input = b := by
        simp [OracleDriverSpec.decide, agrees]
      obtain ⟨begin, hsetup, startEq, initial⟩ := r.invoke_prefix input entry hs
      rw [← frames_root] at initial
      have stateAt : atCut r input (begin + 1)
          (running r.bankFamily (fun _ => none) (root depth) .step
            (frames (update (fun _ => []) (root depth) entry))) :=
        ExactRun.append initial (invocationEntry_exact ..)
      obtain ⟨finish, cost, run, localBound⟩ := r.schedule exec input (fun _ => none) (fun _ => [])
        (begin + 1) (fun _ _ => rfl) (fun _ _ => rfl) stateAt
      have finishOrder := Scheduled.positive run
      have returned := Scheduled.atExit run
      rw [reset_empty, frames_empty] at returned
      have halted : ExactRun tm.step (initList tm input) (haltList tm [b]) (finish + 2) :=
        ExactRun.append returned (rootExit_exact r.bankFamily b)
      have replay := Scheduled.replay run
      have whole := Replay.prependLocal replay (show begin ≤ begin + 1 by omega)
      have whole' : OracleDriverSpec.Replay (sees r input) (enters r input) (exits r input)
          (localTime.eval input.length) events begin finish (1 + cost) := by
        rw [local_eval]
        simpa only [Nat.add_sub_cancel_left] using whole
      let ps := ports r.bankFamily
      have elapsed := elapsed_of_execution exec whole' le_rfl (by
        rw [local_eval]
        exact Nat.add_le_add_left localBound 1)
      have setup : begin + (finish + 2 - finish) ≤ setupTime.eval input.length := by
        simp only [hs, startWord, List.length_cons] at outSize
        rw [setup_eval]
        omega
      have entered : ps.entered input (finish + 2) begin depth entry := by
        have he := entered_of_run r.bankFamily input (finish + 2) begin (by omega)
          (fun _ => none) (root depth) (frames (update (fun _ => []) (root depth) entry)) initial
        simpa only [root, frames_saved, Function.update_self] using he
      have exited : ps.returned input (finish + 2) finish depth b :=
        returned_of_run r.bankFamily input (finish + 2) finish (by omega)
          (fun _ => none) (root depth) b (fun _ => []) returned
      have sameReplay : OracleDriverSpec.Replay (ps.observed input (finish + 2))
          (ps.entered input (finish + 2)) (ps.returned input (finish + 2))
          (localTime.eval input.length) events begin finish (1 + cost) :=
        Replay.transfer whole' le_rfl
          (fun t ht w h => ⟨by omega, h.2⟩)
          (fun t ht l w h => ⟨by omega, h.2⟩)
          (fun t ht l b h => ⟨by omega, h.2⟩)
      refine ⟨finish + 2, ?_, ?_, ?_⟩
      · rw [total_eval]
        change finish - begin ≤ localTime.eval input.length *
          (calls.eval input.length * (sizes.eval input.length + 1) + 1) ^ (depth + 1) at elapsed
        omega
      · rwa [result]
      · simp only [History, hs, result]
        refine ⟨events, begin, finish, cost, agrees, startEq, rfl, by omega, entered, exited, setup, ?_, ?_, sameReplay⟩
        · rw [local_eval]
          exact Nat.add_le_add_left localBound 1
        · rw [local_eval]
          exact run
  choose t ht run history using traces
  refine ⟨r, totalTime, setupTime, localTime,
    machine_finiteAlphabet r.bankFamily (scheduler r.bankFamily) .input .output (startControl depth),
    (fun input => ⟨⟨t input, run input⟩, ht input⟩), history⟩

/-- Convert runs in the scheduler's native Boolean alphabet into the
TimeModel witness, retaining the same machine and the same step counts. -/
def Installed.toPolyTime {depth : Nat} {p : Program depth} (r : Installed p)
    (calls time : Polynomial Nat) (run : ∀ input : Word,
      TM2OutputsInTime (driverMachine r.bankFamily) input
        (some [decide p calls input]) (time.eval input.length)) :
    Turing.TM2ComputableInPolyTime id TimeModelSpec.decisionBit (decide p calls) where
  tm := driverMachine r.bankFamily
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := time
  outputsFun input :=
    ⟨⟨(run input).steps, by
      change ExactRun (driverMachine r.bankFamily).step
        (initList (driverMachine r.bankFamily) (input.map id))
        (haltList (driverMachine r.bankFamily) ([decide p calls input].map id)) (run input).steps
      simp only [List.map_id_fun, id_eq]
      exact (run input).evals_in_steps⟩, (run input).steps_le_m⟩

/-- The verified, bounded nested interpreter is polynomial in the accepted
Boolean-word time model. -/
theorem polyTime_of_driver {depth : Nat} (p : Program depth) (sizes calls : Polynomial Nat)
    (hv : Verified p) (hb : Bounded p sizes calls) :
    TimeModelSpec.polyTime id TimeModelSpec.decisionBit (decide p calls) := by
  obtain ⟨r, time, _, _, hfinite, run, _⟩ := driver_time p sizes calls hv hb
  exact ⟨r.toPolyTime calls time run, hfinite⟩

end TopicsUA.CSP.OracleDriver
