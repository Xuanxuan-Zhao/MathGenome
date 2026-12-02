import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CircuitEmitterMachine
import Mathlib.Data.Fintype.Option

namespace TopicsUA.CSP.CircuitEmitterMachine

open EmitterSpec
open TimeModelSpec (Word)
open Function (update)
open Turing.TM2.Stmt

private abbrev Stmt (R Q : Type) := Turing.TM2.Stmt (fun _ : R => Bool) Q (Option Bool)
private abbrev Cfg (R Q : Type) := Turing.TM2.Cfg (fun _ : R => Bool) Q (Option Bool)

private def atLabel (q : Q) (s : Registers R) : Cfg R Q := ⟨some q, none, s⟩
private def halted (s : Registers R) : Cfg R Q := ⟨none, none, s⟩

private def go (q : Q) : Stmt R Q := load (fun _ => none) (goto fun _ => q)
private def finish : Stmt R Q := halt

private def captured (remove : Bool) (r : R) (next : Stmt R Q) : Stmt R Q :=
  if remove then pop r (fun _ b => b) next else peek r (fun _ b => b) next

private def deposit (dest : Sink R) (next : Stmt R Q) : Stmt R Q :=
  match dest with
  | none => next
  | some (r, f) => push r (fun b => f.apply (b.getD false)) next

private def sweepStmt (r : R) (a b : Sink R) (again : Q) (done : Stmt R Q) : Stmt R Q :=
  captured true r (branch Option.isSome (deposit a (deposit b (go again))) done)

private def cancelStmt (r u : R) (again done : Q) : Stmt R Q :=
  captured false r
    (branch Option.isSome
      (captured false u
        (branch Option.isSome (captured true r (captured true u (go again))) (go done)))
      (go done))

private def Run [DecidableEq R] (M : Q → Stmt R Q) (a b : Cfg R Q) (t : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step M) a b t)

private theorem Run.one [DecidableEq R] {M : Q → Stmt R Q} {a b : Cfg R Q}
    (h : Turing.TM2.step M a = some b) : Run M a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem Run.trans [DecidableEq R] {M : Q → Stmt R Q}
    {a b c : Cfg R Q} {m n : Nat} (h : Run M a b m) (h' : Run M b c n) :
    Run M a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

private theorem Run.weaken [DecidableEq R] {M : Q → Stmt R Q}
    {a b : Cfg R Q} {m n : Nat} (h : Run M a b m) (hmn : m ≤ n) : Run M a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩⟩

private theorem deposit_step [DecidableEq R] (d : Sink R) (x : Bool) (s : Registers R)
    (next : Stmt R Q) :
    Turing.TM2.stepAux (deposit d next) (some x) s =
      Turing.TM2.stepAux next (some x) (d.write [x] s) := by
  cases d with
  | none => rfl
  | some d => rcases d with ⟨r, f⟩; rfl

private def swept [DecidableEq R] (r : R) (a b : Sink R) (w : Word)
    (s : Registers R) : Registers R :=
  b.write w.reverse (a.write w.reverse (update s r []))

private theorem swept_cons [DecidableEq R] (s : Registers R) (r : R)
    (a b : Sink R) (x : Bool) (w : Word) (h : disjoint r a b = true) :
    swept r a b w (b.write [x] (a.write [x] (update s r w))) = swept r a b (x :: w) s := by
  rcases a with _ | ⟨i, f⟩ <;> rcases b with _ | ⟨j, g⟩ <;>
    simp [disjoint, Sink.target] at h <;>
    funext k <;> simp_all [swept, Sink.write, Function.update_apply, List.reverse_cons]
  all_goals split <;> simp_all [eq_comm]

private theorem sweep_run [DecidableEq R] (M : Q → Stmt R Q) (q : Q) (r : R)
    (a b : Sink R) (done : Stmt R Q) (hM : M q = sweepStmt r a b q done)
    (hab : disjoint r a b = true) (s : Registers R) :
    Run M (atLabel q s) (Turing.TM2.stepAux done none (swept r a b (s r) s))
      ((s r).length + 1) := by
  generalize hw : s r = w
  induction w generalizing s with
  | nil =>
    apply Run.one
    have hu : update s r [] = s := by rw [← hw, Function.update_eq_self]
    simp [atLabel, hM, sweepStmt, captured, hw, swept, hu]
    have empty_write (d : Sink R) : d.write [] s = s := by
      rcases d with _ | ⟨j, f⟩
      · rfl
      · exact Function.update_eq_self j s
    rw [empty_write, empty_write]
  | cons x w ih =>
    let s' := b.write [x] (a.write [x] (update s r w))
    have hs' : s' r = w := by
      rcases a with _ | ⟨i, f⟩ <;> rcases b with _ | ⟨j, g⟩ <;>
        simp [disjoint, Sink.target] at hab <;>
        simp_all [s', Sink.write, eq_comm]
    have hfirst : Run M (atLabel q s) (atLabel q s') 1 := by
      apply Run.one
      simp [atLabel, hM, sweepStmt, captured, hw, deposit_step, go, s']
    have hlast := ih s' hs'
    rw [swept_cons s r a b x w hab] at hlast
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hfirst.trans hlast

private def cancelled [DecidableEq R] (r u : R) (a b : Word) (s : Registers R) : Registers R :=
  let n := min a.length b.length
  update (update s r (a.drop n)) u (b.drop n)

private theorem cancel_run [DecidableEq R] (M : Q → Stmt R Q) (q done : Q) (r u : R)
    (hM : M q = cancelStmt r u q done) (hru : r ≠ u) (s : Registers R) :
    Run M (atLabel q s) (atLabel done (cancelled r u (s r) (s u) s))
      (min (s r).length (s u).length + 1) := by
  generalize ha : s r = a
  generalize hb : s u = b
  induction a generalizing b s with
  | nil =>
    apply Run.one
    have he : cancelled r u [] b s = s := by
      simp only [cancelled, List.length_nil, Nat.zero_min, List.drop_zero]
      rw [← ha, Function.update_eq_self, ← hb, Function.update_eq_self]
    simp [atLabel, hM, cancelStmt, captured, go, ha, he]
  | cons x a ih =>
    cases b with
    | nil =>
      apply Run.one
      have he : cancelled r u (x :: a) [] s = s := by
        simp only [cancelled, List.length_nil, Nat.min_zero, List.drop_zero]
        rw [← ha, Function.update_eq_self, ← hb, Function.update_eq_self]
      simp [atLabel, hM, cancelStmt, captured, go, ha, hb, he]
    | cons y b =>
      let s' := update (update s r a) u b
      have ha' : s' r = a := by simp [s', hru]
      have hb' : s' u = b := by simp [s']
      have hfirst : Run M (atLabel q s) (atLabel q s') 1 := by
        apply Run.one
        simp [atLabel, hM, cancelStmt, captured, go, ha, hb, s', Ne.symm hru]
      have hlast := ih s' ha' b hb'
      have he : cancelled r u a b s' = cancelled r u (x :: a) (y :: b) s := by
        funext k
        by_cases hu : k = u
        · subst k
          simp [cancelled, List.drop_succ_cons, Nat.succ_min_succ]
        by_cases hr : k = r
        · subst k
          simp [cancelled, hru, List.drop_succ_cons, Nat.succ_min_succ]
        simp [cancelled, s', hu, hr]
      rw [he] at hlast
      simpa [Nat.succ_min_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfirst.trans hlast

private abbrev Label (R L : Type) := L ⊕ Finset R

private noncomputable def compiled [Fintype R] [DecidableEq R] (p : Program R L) :
    Label R L → Stmt R (Label R L)
  | .inl l =>
    match p.code l with
    | .jump next => go (.inl next)
    | .act (.push r b) next => push r (fun _ => b) (go (.inl next))
    | .act (.sweep r a b) next =>
      if disjoint r a b then sweepStmt r a b (.inl l) (go (.inl next)) else go (.inl next)
    | .act (.cancel r u) next =>
      if r = u then go (.inl next) else cancelStmt r u (.inl l) (.inl next)
    | .inspect r remove empty zero one =>
      captured remove r
        (branch Option.isSome
          (branch (fun v => v.getD false) (go (.inl one)) (go (.inl zero)))
          (go (.inl empty)))
    | .halt => go (.inr (Finset.univ.erase p.output))
  | .inr remaining =>
    if h : remaining.Nonempty then
      sweepStmt h.choose none none (.inr remaining) (go (.inr (remaining.erase h.choose)))
    else finish

private theorem transition_run [Fintype R] [DecidableEq R] (p : Program R L)
    {c c' : Configuration R L} {k : Nat} (h : transition p c = some (c', k)) :
    Run (compiled p) (atLabel (.inl c.label) c.regs) (atLabel (.inl c'.label) c'.regs) k := by
  cases c with
  | mk l s =>
    cases hp : p.code l with
    | halt => simp [transition, hp] at h
    | jump next =>
      simp [transition, hp] at h
      obtain ⟨rfl, rfl⟩ := h
      apply Run.one
      simp [atLabel, compiled, hp, go]
    | inspect r remove empty zero one =>
      simp only [transition, hp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      apply Run.one
      cases remove <;> cases hw : s r with
      | nil => simp [atLabel, compiled, hp, captured, hw, select, go]
      | cons x w => cases x <;> simp [atLabel, compiled, hp, captured, hw, select, go]
    | act op next =>
      simp only [transition, hp, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases op with
      | push r b =>
        apply Run.one
        simp [atLabel, compiled, hp, go, Action.apply]
      | sweep r a b =>
        by_cases hab : disjoint r a b = true
        · have hr := sweep_run (compiled p) (.inl l) r a b (go (.inl next))
            (by simp [compiled, hp, hab]) hab s
          simpa [Action.apply, Action.cost, hab, swept, go, atLabel] using hr
        · simp only [Action.apply, Action.cost, ite_eq_right hab]
          apply Run.one
          simp [compiled, hp, hab, go, atLabel]
      | cancel r u =>
        by_cases hru : r = u
        · simp only [Action.apply, Action.cost, ite_eq_left hru]
          apply Run.one
          simp [compiled, hp, hru, go, atLabel]
        · have hr := cancel_run (compiled p) (.inl l) (.inl next) r u
            (by simp [compiled, hp, hru]) hru s
          simpa [Action.apply, Action.cost, hru, cancelled] using hr

private def erased [DecidableEq R] (remaining : Finset R) (s : Registers R) : Registers R :=
  fun r => if r ∈ remaining then [] else s r

private theorem cleanup_run [Fintype R] [DecidableEq R] (p : Program R L)
    (remaining : Finset R) (s : Registers R) :
    Run (compiled p) (atLabel (.inr remaining) s) (halted (erased remaining s))
      (1 + ∑ r ∈ remaining, ((s r).length + 1)) := by
  induction remaining using Finset.strongInductionOn generalizing s with
  | _ remaining ih =>
    by_cases h : remaining.Nonempty
    · let r := h.choose
      have hr : r ∈ remaining := h.choose_spec
      have hfirst := sweep_run (compiled p) (.inr remaining) r none none
        (go (.inr (remaining.erase r))) (by simp [compiled, h, r]) (by rfl) s
      simp only [swept, Sink.write, go, Turing.TM2.stepAux.eq_4, Turing.TM2.stepAux.eq_6] at hfirst
      change Run (compiled p) (atLabel (.inr remaining) s)
        (atLabel (.inr (remaining.erase r)) (update s r [])) ((s r).length + 1) at hfirst
      have hlast := ih (remaining.erase r) (Finset.erase_ssubset hr) (update s r [])
      have herase : erased (remaining.erase r) (update s r []) = erased remaining s := by
        funext k
        by_cases he : k = r
        · subst k
          simp [erased, hr]
        · simp [erased, he, Finset.mem_erase]
      have hsum : ∑ k ∈ remaining.erase r, ((update s r [] k).length + 1) =
          ∑ k ∈ remaining.erase r, ((s k).length + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [(Finset.mem_erase.mp hk).1]
      rw [herase, hsum] at hlast
      have ht := hfirst.trans hlast
      rw [← Finset.add_sum_erase _ _ hr]
      exact ht.weaken (by omega)
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst remaining
      simp only [Finset.sum_empty, Nat.add_zero]
      apply Run.one
      have hz : erased (∅ : Finset R) s = s := by
        funext k
        simp [erased]
      simp [atLabel, halted, compiled, finish, hz]

private theorem halt_run [Fintype R] [DecidableEq R] (p : Program R L)
    (c : Configuration R L) (hh : p.code c.label = .halt) :
    Run (compiled p) (atLabel (.inl c.label) c.regs)
      (halted (update (fun _ => []) p.output (c.regs p.output))) (cleanupCost p.output c.regs) := by
  have hstart : Run (compiled p) (atLabel (.inl c.label) c.regs)
      (atLabel (.inr (Finset.univ.erase p.output)) c.regs) 1 := by
    apply Run.one
    simp [atLabel, compiled, hh, go]
  have hfinish := cleanup_run p (Finset.univ.erase p.output) c.regs
  have heq : erased (Finset.univ.erase p.output) c.regs =
      update (fun _ => []) p.output (c.regs p.output) := by
    funext k
    by_cases hk : k = p.output
    · subst k
      simp [erased]
    · simp [erased, hk]
  simpa [heq, cleanupCost, ← Nat.add_assoc] using hstart.trans hfinish

private theorem execution_run [Fintype R] [DecidableEq R] (p : Program R L)
    {c : Configuration R L} {w : Word} {t : Nat} (h : Execution p c w t) :
    Run (compiled p) (atLabel (.inl c.label) c.regs)
      (halted (update (fun _ => []) p.output w)) t := by
  induction h with
  | halt hh => exact halt_run p _ hh
  | step hs _ ih => exact (transition_run p hs).trans ih

private noncomputable abbrev machine [Fintype R] [DecidableEq R] [Fintype L] (p : Program R L) :
    Turing.FinTM2 where
  K := R
  k₀ := p.input
  k₁ := p.output
  Γ := fun _ => Bool
  Λ := Label R L
  main := .inl p.entry
  σ := Option Bool
  initialState := none
  m := compiled p

private theorem init_eq [Fintype R] [DecidableEq R] [Fintype L] (p : Program R L) (w : Word) :
    Turing.initList (machine p) w = atLabel (.inl p.entry) (initial p w).regs := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  by_cases hk : k = p.input
  · subst k
    rfl
  · simp [initial, hk]

private theorem halt_eq [Fintype R] [DecidableEq R] [Fintype L] (p : Program R L) (w : Word) :
    Turing.haltList (machine p) w = halted (update (fun _ => []) p.output w) := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  by_cases hk : k = p.output
  · subst k
    rfl
  · simp [hk]

/-- Interpret a bounded-cost register program by a finite-alphabet TM2. -/
theorem polyTime_of_execution : Simulation := by
  intro R L _ _ _ p f bound h
  let m : Turing.TM2ComputableInPolyTime id id f := {
    tm := machine p
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun w => by
      change StateTransition.EvalsToInTime (Turing.TM2.step (compiled p))
        (Turing.initList (machine p) (w.map id))
        (some (Turing.haltList (machine p) ((f w).map id))) _
      simp only [List.map_id_fun, id_eq]
      rw [init_eq, halt_eq]
      apply Classical.choice
      obtain ⟨t, ht, hexec⟩ := h w
      exact (execution_run p hexec).weaken ht
  }
  refine ⟨m, ⟨?_⟩⟩
  change R → Fintype Bool
  exact fun _ => inferInstance

private theorem transition_cost_le [DecidableEq R] (p : Program R L)
    {c c' : Configuration R L} {t b : Nat} (h : transition p c = some (c', t))
    (hb : ∀ r, (c.regs r).length ≤ b) : t ≤ b + 1 := by
  cases hp : p.code c.label with
  | halt => simp [transition, hp] at h
  | jump next => simp [transition, hp] at h; omega
  | inspect r remove empty zero one => simp [transition, hp] at h; omega
  | act a next =>
    simp only [transition, hp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    cases a with
    | push => simp [Action.cost]
    | sweep r first second =>
      have hr := hb r
      simp only [Action.cost]
      split <;> omega
    | cancel r u =>
      have hr := hb r
      have hmin := Nat.min_le_left (c.regs r).length (c.regs u).length
      simp only [Action.cost]
      split <;> omega

private theorem cleanupCost_le [Fintype R] [DecidableEq R] (output : R)
    (s : Registers R) (b : Nat) (hb : ∀ r, (s r).length ≤ b) :
    cleanupCost output s ≤ 2 + Fintype.card R * (b + 1) := by
  have hsum : ∑ r ∈ Finset.univ.erase output, ((s r).length + 1) ≤
      ∑ _r ∈ Finset.univ.erase output, (b + 1) := by
    exact Finset.sum_le_sum fun r _ => Nat.add_le_add_right (hb r) 1
  have hc : (Finset.univ.erase output).card ≤ Fintype.card R := by
    simp
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hc)) 2

private theorem execution_of_bounded [Fintype R] [DecidableEq R] (p : Program R L)
    {c : Configuration R L} {w : Word} {b k : Nat} (h : BoundedExecution p b c w k) :
    ∃ t ≤ 2 + (k + Fintype.card R) * (b + 1), Execution p c w t := by
  induction h with
  | @halt c h hh =>
    refine ⟨cleanupCost p.output c.regs, ?_, .halt h⟩
    simp only [Nat.zero_add]
    exact cleanupCost_le p.output c.regs b hh
  | @step c c' w k t hs hb _ ih =>
    obtain ⟨time, htime, hrun⟩ := ih
    refine ⟨k + time, ?_, .step hs hrun⟩
    have hk := transition_cost_le p hs hb
    rw [show t + 1 + Fintype.card R = t + Fintype.card R + 1 by omega, Nat.add_mul]
    omega

theorem polyTime_of_bounded_execution : BoundedSimulation := by
  intro R L _ _ _ p f steps size h
  apply polyTime_of_execution p f (2 + (steps + Polynomial.C (Fintype.card R)) * (size + 1))
  intro w
  obtain ⟨k, hk, hexec⟩ := h w
  obtain ⟨t, ht, hrun⟩ := execution_of_bounded p hexec
  refine ⟨t, ht.trans ?_, hrun⟩
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _)) 2

theorem path_trans [DecidableEq R] {p : Program R L}
    {a b c : Configuration R L} {m n : Nat} (h : Path p a b m) (h' : Path p b c n) :
    Path p a c (m + n) := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih => simpa [Nat.add_assoc] using Path.step hs (ih h')

theorem path_execution [Fintype R] [DecidableEq R] {p : Program R L}
    {a b : Configuration R L} {w : Word} {m n : Nat} (h : Path p a b m)
    (h' : Execution p b w n) : Execution p a w (m + n) := by
  induction h with
  | refl => simpa using h'
  | step hs _ ih => simpa [Nat.add_assoc] using Execution.step hs (ih h')

theorem path_of_actions : ActionsAtCorrect := by
  intro R L _ p l done code h
  induction h with
  | nil => intro s; exact .refl _
  | cons ha _ ih =>
    intro s
    exact .step (by simp [transition, ha]) (ih _)

section Routines

open EmitterSpec.Routine Register

@[simp] theorem runActions_nil [DecidableEq R] (s : Registers R) : runActions s [] = s :=
  rfl

@[simp] theorem runActions_cons [DecidableEq R] (s : Registers R) (a : Action R)
    (code : List (Action R)) : runActions s (a :: code) = runActions (a.apply s) code :=
  rfl

@[simp] theorem runActions_append [DecidableEq R] (s : Registers R) (a b : List (Action R)) :
    runActions s (a ++ b) = runActions (runActions s a) b :=
  List.foldl_append

private theorem clone_false [DecidableEq R] (s : Registers (Register R)) (r : R) :
    runActions s (clone r false) = update (update s first []) second (s (user r)) := by
  funext k
  cases k with
  | user k =>
    by_cases h : k = r <;>
      simp [clone, clear, move, Action.apply, disjoint, Sink.target, Sink.write,
        BitMap.apply, h]
  | first | second | third =>
    simp [clone, clear, move, Action.apply, disjoint, Sink.target, Sink.write,
      BitMap.apply]

private theorem clone_true [DecidableEq R] (s : Registers (Register R)) (r : R) :
    runActions s (clone r true) = update (update s first []) third (s (user r)) := by
  funext k
  cases k with
  | user k =>
    by_cases h : k = r <;>
      simp [clone, clear, move, Action.apply, disjoint, Sink.target, Sink.write,
        BitMap.apply, h]
  | first | second | third =>
    simp [clone, clear, move, Action.apply, disjoint, Sink.target, Sink.write,
      BitMap.apply]

private theorem restore_user [DecidableEq R] (s : Registers (Register R)) (d k : R)
    (f : BitMap) (h : s first = []) :
    runActions s (restore d f) (user k) =
      if k = d then (s second).map f.apply ++ s (user d) else s (user k) := by
  by_cases hk : k = d <;>
    simp [restore, move, Action.apply, disjoint, Sink.target, Sink.write, BitMap.apply,
      h, hk]

theorem clear_apply [DecidableEq R] (r : Register R) (s : Registers (Register R)) :
    (clear r).apply s = update s r [] := by
  simp [clear, Action.apply, disjoint, Sink.target, Sink.write]

theorem copies_correct : CopiesCorrect := by
  intro R _ s r d
  simp only [copy, length, runActions_append, runActions_cons, runActions_nil, clone_false,
    clear_apply]
  constructor
  · rw [restore_user] <;> simp [BitMap.apply]
  constructor
  · intro k hk
    rw [restore_user] <;> simp [hk]
  constructor
  · rw [restore_user] <;> simp [BitMap.apply, List.map_const']
  · intro k hk
    rw [restore_user] <;> simp [hk]

theorem add_correct : AddCorrect := by
  intro R _ s r d
  simp only [add, runActions_append, clone_false]
  constructor
  · rw [restore_user] <;> simp [BitMap.apply, List.map_const']
  · intro k hk
    rw [restore_user] <;> simp [hk]

theorem add_cost : AddCost := by
  intro R _ s r d
  simp [add, clone, restore, actionsCost, clear, move, disjoint, Sink.target, Action.cost,
    Action.apply, Sink.write, BitMap.apply]
  omega

private theorem add_clears_temporaries [DecidableEq R] (s : Registers (Register R)) (r d : R) :
    let out := runActions s (add r d)
    out first = [] ∧ out second = [] := by
  simp [add, clone_false, restore, move, Action.apply, disjoint, Sink.target, Sink.write]

private theorem emitBits_run [DecidableEq R] (s : Registers (Register R)) (d : R) (b : Word) :
    runActions s (emitBits d b) = update s (user d) (b.reverse ++ s (user d)) := by
  induction b generalizing s with
  | nil => simp [emitBits, Function.update_eq_self]
  | cons x b ih =>
    change runActions (update s (user d) (x :: s (user d))) (emitBits d b) = _
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

private theorem reverse_run [DecidableEq R] (s : Registers (Register R)) (r k : R) :
    runActions s (reverse r) (user k) =
      if k = r then (s (user r)).reverse else s (user k) := by
  by_cases h : k = r <;>
    simp [reverse, clear, move, Action.apply, disjoint, Sink.target, Sink.write,
      BitMap.apply, h]

theorem writes_correct : WritesCorrect := by
  intro R _ s r d bits
  dsimp only
  obtain ⟨hadd, hpres⟩ := add_correct s r d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [emitBits_run]
  · intro k hk
    simp [emitBits_run, hk]
  · simp [emitUnary, runActions_append, Action.apply, hadd, TimeModelSpec.unary]
  · intro k hk
    simpa [emitUnary, Action.apply, hk] using hpres k hk
  · simp [reverse_run]
  · intro k hk
    simp [reverse_run, hk]

private theorem drop_min_length (a b : Word) :
    a.drop (min a.length b.length) = a.drop b.length := by
  rcases le_total a.length b.length with h | h
  · rw [Nat.min_eq_left h, List.drop_length, List.drop_eq_nil_of_le h]
  · rw [Nat.min_eq_right h]

private theorem cancelCopies_run [DecidableEq R] (s : Registers (Register R)) (r n : R) :
    runActions s (cancelCopies r n) =
      update
        (update (update s first []) second ((s (user r)).drop (s (user n)).length))
        third ((s (user n)).drop (s (user r)).length) := by
  simp [cancelCopies, clone_false, clone_true, Action.apply, drop_min_length,
    min_comm (List.length (s (user r))) (List.length (s (user n)))]
  funext k
  cases k <;> simp

theorem cancel_correct : CancelCorrect := by
  intro R _ s r n
  simp [cancelCopies_run]

theorem subtract_correct : SubtractCorrect := by
  intro R _ s r n d
  simp only [subtract, runActions_append, runActions_cons, runActions_nil, cancelCopies_run,
    clear_apply]
  constructor
  · rw [restore_user] <;> simp [BitMap.apply]
  · intro k hk
    rw [restore_user] <;> simp [hk]

theorem indexed_read : IndexedRead := by
  intro R _ s r n
  rw [(cancel_correct s r n).1, List.head?_drop]

theorem compare_correct : Comparison := by
  intro R _ s r n
  obtain ⟨h₁, h₂, _⟩ := cancel_correct s r n
  dsimp only
  simp only [h₁, h₂, List.drop_eq_nil_iff, iff_self, and_self]

theorem product_correct : ProductCorrect := by
  intro R L _ p loop work done left counter out hlc hlo hco hp s
  generalize hbits : s (user counter) = bits
  induction bits generalizing s with
  | nil =>
    refine ⟨s, 1, .step ?_ (.refl _), by simp, ?_, hbits, fun _ _ _ => rfl⟩
    · have hsame : update s (user counter) [] = s := by
        rw [← hbits, Function.update_eq_self]
      simp [transition, hp.test, hbits, select, hsame]
    · simp
  | cons x bits ih =>
    let popped := update s (user counter) bits
    let added := runActions popped (add left out)
    have hpop : Path p ⟨loop, s⟩ ⟨work, popped⟩ 1 := by
      simpa using
        (Path.step (p := p) (c := ⟨loop, s⟩) (c' := ⟨work, popped⟩) (k := 1)
          (by cases x <;> simp [transition, hp.test, select, hbits, popped]) (Path.refl _))
    have hadd := path_of_actions hp.body popped
    obtain ⟨hout, hpres⟩ := add_correct popped left out
    have hleft : added (user left) = s (user left) := by
      simpa [popped, hlc] using hpres left hlo
    have hcounter : added (user counter) = bits := by
      simpa [popped] using hpres counter hco
    have hadded : added (user out) =
        List.replicate (s (user left)).length true ++ s (user out) := by
      simpa [popped, hlc, Ne.symm hco] using hout
    obtain ⟨u, t, hu, htime, hprod, hnil, hother⟩ := ih added hcounter
    refine ⟨u, (1 + actionsCost popped (add left out)) + t,
      path_trans (path_trans hpop hadd) hu, ?_, ?_, hnil, ?_⟩
    · obtain ⟨hfirst, hsecond⟩ := add_clears_temporaries popped left out
      have hfirst' : added first = [] := hfirst
      have hsecond' : added second = [] := hsecond
      rw [hfirst', hsecond', hleft] at htime
      rw [add_cost]
      have hfactor : List.length (popped (user left)) = List.length (s (user left)) := by
        simp [popped, hlc]
      have hfp : popped first = s first := by simp [popped]
      have hsp : popped second = s second := by simp [popped]
      rw [hfp, hsp]
      rw [hfactor, List.length_cons, Nat.succ_mul bits.length _]
      have hb := Nat.mul_le_mul_left bits.length
        (show 4 * (s (user left)).length + 7 ≤
          (s first).length + (s second).length + 4 * (s (user left)).length + 7 by omega)
      simp only [List.length_nil, Nat.zero_add] at htime
      omega
    · rw [hprod, hleft, hadded, List.length_cons, Nat.mul_succ, List.replicate_add,
        List.append_assoc]
    · intro k hkc hko
      rw [hother k hkc hko]
      calc
        added (user k) = popped (user k) := hpres k hko
        _ = s (user k) := by simp [popped, hkc]

end Routines
end TopicsUA.CSP.CircuitEmitterMachine
