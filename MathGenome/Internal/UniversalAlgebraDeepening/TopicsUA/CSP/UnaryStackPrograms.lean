import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.UnaryStackPrograms

namespace TopicsUA.CSP.StackProgram

open Turing.TM2

private theorem Runs.one {Λ : Type} {M : Λ → Statement Λ} {a b : Configuration Λ}
    (h : step M a = some b) : Runs M a b 1 := by
  simpa [Runs] using h

private theorem Runs.trans {Λ : Type} {M : Λ → Statement Λ} {a b c : Configuration Λ}
    {i j : Nat} (h : Runs M a b i) (h' : Runs M b c j) : Runs M a c (i + j) := by
  unfold Runs at *
  rw [Nat.add_comm i j, Function.iterate_add_apply, h, h']

private theorem jump_step {Λ : Type} (a : Option Λ) (s : Memory) :
    stepAux (jump a) none s = ⟨a, none, s⟩ := by
  cases a <;> rfl

private theorem operation_step {Λ : Type} (op : Operation) (exit : Option Λ) (s : Memory) :
    stepAux (op.compile exit) none s = ⟨exit, none, op.run s⟩ := by
  cases op with
  | push | pop => simp [Operation.compile, Operation.run, jump_step]
  | move a b =>
    cases h : s a with
    | nil =>
      simp only [Operation.compile, stepAux.eq_3, h, List.head?_nil, List.tail_nil,
        stepAux.eq_5, Option.isSome_none, Bool.cond_false, jump_step, Operation.run]
      rw [← h, Function.update_eq_self]
    | cons x xs =>
      simp [Operation.compile, Operation.run, h, jump_step]
  | copyTop a b =>
    cases h : s a <;> simp [Operation.compile, Operation.run, h, jump_step]

private theorem test_step {Λ : Type} (t : Test) (yes : Λ) (no : Option Λ) (s : Memory) :
    stepAux (loopTest t yes no) none s =
      ⟨bif t.run s then some yes else no, none, s⟩ := by
  simp only [loopTest, Test.run, stepAux.eq_2, stepAux.eq_5, stepAux.eq_4, jump_step]
  cases t.accept (s t.reg).head? <;> rfl

theorem Executes.compiled {p s w n} (h : Executes p s w n) {Λ : Type}
    (M : Λ → Statement Λ) (inject : p.Address → Λ) (exit : Option Λ)
    (hM : ∀ a, M (inject a) = p.compile inject exit a) :
    Runs M ⟨some (inject p.entry), none, s⟩ ⟨exit, none, w⟩ n := by
  induction h generalizing exit with
  | operation op s =>
    apply Runs.one
    rw [step.eq_2, hM]
    exact congrArg some (operation_step op exit s)
  | @seq p q s t w i j _ _ ihp ihq =>
    exact (ihp (inject ∘ Sum.inl) (some (inject (.inr q.entry)))
      (fun a => hM (.inl a))).trans
      (ihq (inject ∘ Sum.inr) exit (fun a => hM (.inr a)))
  | @yes test p q s w i ht _ ih =>
    refine Runs.trans (b := ⟨some (inject (.inr (.inl p.entry))), none, s⟩) ?_
      (ih (fun a => inject (.inr (.inl a))) exit (fun a => hM (.inr (.inl a))))
    apply Runs.one
    change some (stepAux (M (inject (.inl ()))) none s) = _
    rw [hM (.inl ())]
    change some (stepAux (loopTest test _ (some _)) none s) = _
    simp only [test_step, ht, Bool.cond_true]
  | @no test p q s w i ht _ ih =>
    refine Runs.trans (b := ⟨some (inject (.inr (.inr q.entry))), none, s⟩) ?_
      (ih (fun a => inject (.inr (.inr a))) exit (fun a => hM (.inr (.inr a))))
    apply Runs.one
    change some (stepAux (M (inject (.inl ()))) none s) = _
    rw [hM (.inl ())]
    change some (stepAux (loopTest test _ (some _)) none s) = _
    simp only [test_step, ht, Bool.cond_false]
  | @done test p s ht =>
    apply Runs.one
    change some (stepAux (M (inject (.inl ()))) none s) = _
    rw [hM (.inl ())]
    change some (stepAux (loopTest test _ exit) none s) = _
    simp only [test_step, ht, Bool.cond_false]
  | @next test p s t w i j ht _ _ ihp ihloop =>
    refine (Runs.trans (b := ⟨some (inject (.inr p.entry)), none, s⟩) ?_
      (ihp (inject ∘ Sum.inr) (some (inject (.inl ()))) (fun a => hM (.inr a)))).trans
      (ihloop inject exit hM)
    apply Runs.one
    change some (stepAux (M (inject (.inl ()))) none s) = _
    rw [hM (.inl ())]
    change some (stepAux (loopTest test _ exit) none s) = _
    simp only [test_step, ht, Bool.cond_true]

theorem polyTime_of_execution (program : Program) (f : Word → Word)
    (bound : Polynomial Nat)
    (h : HasPolynomialExecution program f bound) : TimeModelSpec.polyTime id id f := by
  let m : Turing.TM2ComputableInPolyTime id id f := {
    tm := program.machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun w => by
      apply Classical.choice
      obtain ⟨n, hn, run⟩ := h w
      have tr := run.compiled (program.compile id none) id none (fun _ => rfl)
      have i : Turing.initList program.machine w = ⟨some program.entry, none, input w⟩ := by
        change Cfg.mk _ _ _ = Cfg.mk _ _ _
        congr 1
        funext k
        by_cases h : k = 0 <;> simp [Program.machine, input, Function.update, h]
      have o : Turing.haltList program.machine (f w) = ⟨none, none, output (f w)⟩ := by
        change Cfg.mk _ _ _ = Cfg.mk _ _ _
        congr 1
        funext k
        by_cases h : k = 1 <;> simp [Program.machine, output, Function.update, h]
      change Nonempty (StateTransition.EvalsToInTime _ (Turing.initList program.machine (w.map id))
        (some (Turing.haltList program.machine ((f w).map id))) _)
      simp only [List.map_id_fun, id_eq]
      rw [i, o]
      exact ⟨⟨⟨n, tr⟩, hn⟩⟩
  }
  have finiteStacks : Nonempty (∀ k, Fintype (m.tm.Γ k)) := by
    change Nonempty (Register → Fintype Bool)
    exact ⟨fun _ => inferInstance⟩
  exact ⟨m, finiteStacks⟩

theorem Executes.within {p s t i} (h : Executes p s t i) : ExecutesWithin p s t i :=
  ⟨i, le_rfl, h⟩

theorem ExecutesWithin.weaken {p s t i j} (h : ExecutesWithin p s t i) (hij : i ≤ j) :
    ExecutesWithin p s t j := by
  obtain ⟨k, hk, h⟩ := h
  exact ⟨k, hk.trans hij, h⟩

theorem ExecutesWithin.seq {p q s t w i j} (h : ExecutesWithin p s t i)
    (h' : ExecutesWithin q t w j) : ExecutesWithin (.seq p q) s w (i + j) := by
  obtain ⟨k, hk, r⟩ := h
  obtain ⟨l, hl, r'⟩ := h'
  exact ⟨k + l, Nat.add_le_add hk hl, .seq r r'⟩

theorem ExecutesWithin.loop {body : Program} {test : Test} {P : Memory → Prop}
    {rank : Memory → Nat} {c : Nat} {s : Memory} (hs : P s)
    (runBody : ∀ x, P x → test.run x = true →
      ∃ y, P y ∧ rank y < rank x ∧ ExecutesWithin body x y c) :
    ∃ t, P t ∧ test.run t = false ∧
      ExecutesWithin (.loop test body) s t ((1 + c) * rank s + 1) := by
  generalize e : rank s = r
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    cases ht : test.run s with
    | false =>
      exact ⟨s, hs, ht, (Executes.done ht).within.weaken (by omega)⟩
    | true =>
      obtain ⟨x, hx, hxlt, k, hk, hr⟩ := runBody s hs ht
      obtain ⟨t, ht', ht'', l, hl, hr'⟩ := ih (rank x) (e ▸ hxlt) hx rfl
      refine ⟨t, ht', ht'', (1 + k) + l, ?_, .next ht hr hr'⟩
      have hmul := Nat.mul_le_mul_left (1 + c) (show rank x + 1 ≤ rank s by omega)
      rw [e, Nat.mul_add, Nat.mul_one] at hmul
      omega

theorem ExecutesWithin.yes {p q : Program} {test : Test} {s t : Memory} {n : Nat}
    (h : test.run s = true) (hr : ExecutesWithin p s t n) :
    ExecutesWithin (.branch test p q) s t (1 + n) := by
  obtain ⟨i, hi, hr⟩ := hr
  exact ⟨1 + i, Nat.add_le_add_left hi 1, .yes h hr⟩

theorem ExecutesWithin.no {p q : Program} {test : Test} {s t : Memory} {n : Nat}
    (h : test.run s = false) (hr : ExecutesWithin q s t n) :
    ExecutesWithin (.branch test p q) s t (1 + n) := by
  obtain ⟨i, hi, hr⟩ := hr
  exact ⟨1 + i, Nat.add_le_add_left hi 1, .no h hr⟩

theorem ExecutesWithin.next {p : Program} {test : Test} {s t w : Memory} {i j : Nat}
    (h : test.run s = true) (hr : ExecutesWithin p s t i) (ht : ExecutesWithin (.loop test p) t w j) :
    ExecutesWithin (.loop test p) s w (1 + i + j) := by
  obtain ⟨k, hk, hr⟩ := hr
  obtain ⟨l, hl, ht⟩ := ht
  exact ⟨1 + k + l, Nat.add_le_add (Nat.add_le_add_left hk 1) hl, .next h hr ht⟩


/-- An action preserves every register outside its footprint. -/
theorem Operation.run_frame (op : Operation) (s : Memory) {k : Register}
    (hk : k ∉ op.registers) : op.run s k = s k := by
  cases op with
  | push a b =>
    have hka : k ≠ a := by simpa [Operation.registers] using hk
    simp [Operation.run, Function.update_of_ne hka]
  | pop a =>
    have hka : k ≠ a := by simpa [Operation.registers] using hk
    simp [Operation.run, Function.update_of_ne hka]
  | move a b =>
    have hka : k ≠ a := fun h => hk (by simp [Operation.registers, h])
    have hkb : k ≠ b := fun h => hk (by simp [Operation.registers, h])
    cases h : s a <;> simp [Operation.run, h, Function.update_of_ne hka, Function.update_of_ne hkb]
  | copyTop a b =>
    have hkb : k ≠ b := fun h => hk (by simp [Operation.registers, h])
    cases h : s a <;> simp [Operation.run, h, Function.update_of_ne hkb]

/-- Registers outside the program's footprint retain their original contents. -/
theorem Executes.frame {p s w n} (run : Executes p s w n) {k : Register}
    (hk : k ∉ p.registers) : w k = s k := by
  induction run with
  | operation op s => exact op.run_frame s hk
  | seq _ _ first second =>
    simp only [Program.registers, List.mem_append, not_or] at hk
    exact (second hk.2).trans (first hk.1)
  | yes _ _ ih =>
    simp only [Program.registers, List.mem_cons, List.mem_append, not_or] at hk
    exact ih hk.2.1
  | no _ _ ih =>
    simp only [Program.registers, List.mem_cons, List.mem_append, not_or] at hk
    exact ih hk.2.2
  | done => rfl
  | next _ _ _ first rest =>
    have hbody := fun h => hk (List.mem_cons_of_mem _ h)
    exact (rest hk).trans (first hbody)

theorem ExecutesWithin.frame {p s w n} (run : ExecutesWithin p s w n) {k : Register}
    (hk : k ∉ p.registers) : w k = s k :=
  let ⟨_, _, r⟩ := run
  r.frame hk

theorem pushBit_exec (k : Register) (b : Bool) (s : Memory) :
    Executes (pushBit k b) s (Function.update s k (b :: s k)) 1 :=
  .operation _ _

theorem popBit_exec (k : Register) (s : Memory) :
    Executes (popBit k) s (Function.update s k (s k).tail) 1 :=
  .operation _ _

theorem moveBit_exec (a b : Register) (s : Memory) :
    let t := match s a with
      | [] => s
      | x :: xs =>
        let u := Function.update s a xs
        Function.update u b (x :: u b)
    Executes (moveBit a b) s t 1 :=
  .operation _ _

theorem copyBit_exec (a b : Register) (s : Memory) :
    let t := match s a with
      | [] => s
      | x :: _ => Function.update s b (x :: s b)
    Executes (copyBit a b) s t 1 :=
  .operation _ _

theorem clear_exec (k : Register) (s : Memory) :
    Executes (clear k) s (Function.update s k []) (2 * (s k).length + 1) := by
  generalize e : s k = w
  induction w generalizing s with
  | nil =>
    have h : (Test.nonempty k).run s = false := by
      simp [Test.run, Test.reg, Test.accept, e]
    have hmem : Function.update s k [] = s := by rw [← e, Function.update_eq_self]
    rw [hmem]
    exact Executes.done h
  | cons b w ih =>
    have h : (Test.nonempty k).run s = true := by
      simp [Test.run, Test.reg, Test.accept, e]
    have e' : (Operation.pop k).run s k = w := by simp [Operation.run, e]
    have step := Executes.next h (.operation (.pop k) s) (ih ((Operation.pop k).run s) e')
    have htime : (1 + 1) + (2 * w.length + 1) = 2 * (b :: w).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [htime] at step
    simpa only [clear, Operation.run, Function.update_idem] using step

/-- Consume the part accepted by a top test, moving its symbols in reverse order. -/
theorem transfer_exec (test : Test) (dst : Register) (hreg : test.reg ≠ dst)
    (s : Memory) (front rest : Word) (hs : s test.reg = front ++ rest)
    (run : ∀ b ∈ front, test.accept (some b) = true)
    (stop : test.accept rest.head? = false) :
    Executes (transfer test dst) s
      (Function.update (Function.update s test.reg rest) dst (front.reverse ++ s dst))
      (2 * front.length + 1) := by
  induction front generalizing s with
  | nil =>
    have e : s test.reg = rest := hs
    have ht : test.run s = false := by simpa only [Test.run, e] using stop
    simpa only [transfer, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero,
      Nat.zero_add, ← e, Function.update_eq_self] using
      (Executes.done (p := .operation (.move test.reg dst)) ht)
  | cons b front ih =>
    have ht : test.run s = true := by
      simpa only [Test.run, hs, List.cons_append, List.head?_cons] using run b (by simp)
    let t := (Operation.move test.reg dst).run s
    have ht' : t test.reg = front ++ rest := by
      simp [t, Operation.run, hs, Function.update_of_ne hreg]
    have hdst : t dst = b :: s dst := by
      simp [t, Operation.run, hs, Function.update_of_ne hreg.symm]
    have e :=
      Executes.next ht (.operation (.move test.reg dst) s)
        (ih t ht' (fun a ha => run a (List.mem_cons_of_mem _ ha)))
    have he :
        Function.update (Function.update t test.reg rest) dst (front.reverse ++ t dst) =
          Function.update (Function.update s test.reg rest) dst ((b :: front).reverse ++ s dst) := by
      rw [hdst, List.reverse_cons, List.append_assoc]
      simp only [List.singleton_append]
      funext k
      by_cases ha : k = dst
      · subst k
        simp
      · rw [Function.update_of_ne ha, Function.update_of_ne ha]
        by_cases hb : k = test.reg
        · subst k
          simp
        · simp [Function.update_of_ne hb, Function.update_of_ne ha, t, Operation.run, hs]
    rw [he] at e
    have time : (1 + 1) + (2 * front.length + 1) = 2 * (b :: front).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [time] at e
    exact e

theorem reverseOnto_exec {src dst : Register} (hne : src ≠ dst) (s : Memory) :
    Executes (reverseOnto src dst) s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst))
      (2 * (s src).length + 1) :=
  transfer_exec (.nonempty src) dst hne s (s src) [] (by simp [Test.reg])
    (fun _ _ => rfl) rfl

theorem readUnary_exec {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (rest : Word) (hs : s src = TimeModelSpec.unary n ++ rest) :
    Executes (readUnary src dst) s
      (Function.update (Function.update s src rest) dst (List.replicate n true ++ s dst))
      (2 * n + 2) := by
  have h := transfer_exec (.bit src true) dst hne s (List.replicate n true)
    (false :: rest) (by simpa only [Test.reg, TimeModelSpec.unary, List.append_assoc, List.singleton_append] using hs)
    (fun a ha => by rw [(List.mem_replicate.mp ha).2]; rfl) rfl
  simp only [Test.reg, List.reverse_replicate, List.length_replicate] at h
  have e := h.seq (.operation (.pop src) _)
  simp only [Operation.run, Function.update_of_ne hne, Function.update_self, List.tail_cons] at e
  rw [Function.update_comm hne.symm, Function.update_idem] at e
  exact e

theorem pushUnary_exec {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (h : s src = List.replicate n true) :
    Executes (pushUnary src dst) s
      (Function.update (Function.update s src []) dst (TimeModelSpec.unary n ++ s dst))
      (2 * n + 2) := by
  have e := (Executes.operation (.push dst false) s).seq
    (reverseOnto_exec hne ((Operation.push dst false).run s))
  simp only [Operation.run, Function.update_of_ne hne, Function.update_self,
    h, List.reverse_replicate, List.length_replicate] at e
  rw [Function.update_comm hne.symm, Function.update_idem] at e
  simpa only [pushUnary, TimeModelSpec.unary, List.append_assoc, List.singleton_append,
    Nat.add_comm 1 (2 * n + 1), Nat.add_assoc, Nat.reduceAdd] using e

private theorem copyBack_exec {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) :
    Executes (Program.loop (.nonempty scratch) (copyBit scratch dst ;;ₛ moveBit scratch src)) s
      (Function.update (Function.update (Function.update s scratch []) dst
        ((s scratch).reverse ++ s dst)) src ((s scratch).reverse ++ s src))
      (3 * (s scratch).length + 1) := by
  generalize e : s scratch = w
  induction w generalizing s with
  | nil =>
    have h : (Test.nonempty scratch).run s = false := by
      simp [Test.run, Test.reg, Test.accept, e]
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    rw [← e, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
    exact .done h
  | cons b w ih =>
    let t := (Operation.copyTop scratch dst).run s
    let u := (Operation.move scratch src).run t
    have ht : t = Function.update s dst (b :: s dst) := by simp [t, Operation.run, e]
    have ht' : t scratch = b :: w := by simp [ht, Function.update_of_ne hds.symm, e]
    have hu : u = Function.update (Function.update t scratch w) src (b :: s src) := by
      simp only [u, Operation.run, ht']
      simp [ht, Function.update_of_ne hss, Function.update_of_ne hsd]
    have huScratch : u scratch = w := by simp [hu, Function.update_of_ne hss.symm]
    have huDst : u dst = b :: s dst := by
      simp [hu, ht, Function.update_of_ne hsd.symm, Function.update_of_ne hds]
    have huSrc : u src = b :: s src := by simp [hu]
    have htest : (Test.nonempty scratch).run s = true := by
      simp [Test.run, Test.reg, Test.accept, e]
    have run := Executes.next htest
      ((Executes.operation (.copyTop scratch dst) s).seq
        (Executes.operation (.move scratch src) t)) (ih u huScratch)
    have htime : (1 + (1 + 1)) + (3 * w.length + 1) = 3 * (b :: w).length + 1 := by
      simp only [List.length_cons]
      omega
    have hend :
        Function.update (Function.update (Function.update u scratch []) dst
          (w.reverse ++ u dst)) src (w.reverse ++ u src) =
        Function.update (Function.update (Function.update s scratch []) dst
          ((b :: w).reverse ++ s dst)) src ((b :: w).reverse ++ s src) := by
      simp only [huDst, huSrc, List.reverse_cons, List.append_assoc, List.singleton_append]
      funext k
      by_cases h₁ : k = src
      · simp [h₁]
      · by_cases h₂ : k = dst
        · simp only [h₂, Function.update_of_ne hsd.symm, Function.update_self]
        · by_cases h₃ : k = scratch
          · simp only [h₃, Function.update_of_ne hss.symm, Function.update_of_ne hds.symm,
              Function.update_self]
          · simp only [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
            simp only [hu, ht, Function.update_of_ne h₁, Function.update_of_ne h₂,
              Function.update_of_ne h₃]
    rw [hend, htime] at run
    exact run

theorem copyOnto_exec {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (hs : s scratch = []) :
    Executes (copyOnto src dst scratch) s (Function.update s dst (s src ++ s dst))
      (5 * (s src).length + 2) := by
  let t := Function.update (Function.update s src []) scratch ((s src).reverse ++ s scratch)
  have ht : t scratch = (s src).reverse := by simp [t, hs]
  have htSrc : t src = [] := by simp [t, Function.update_of_ne hss]
  have htDst : t dst = s dst := by simp [t, Function.update_of_ne hsd.symm, Function.update_of_ne hds]
  have h := (reverseOnto_exec hss s).seq (copyBack_exec hsd hss hds t)
  have hfinal :
      Function.update (Function.update (Function.update t scratch []) dst
        ((t scratch).reverse ++ t dst)) src ((t scratch).reverse ++ t src) =
      Function.update s dst (s src ++ s dst) := by
    simp only [ht, htSrc, htDst, List.reverse_reverse, List.append_nil]
    funext k
    by_cases h₁ : k = src
    · simp [h₁, Function.update_of_ne hsd]
    · by_cases h₂ : k = dst
      · simp [h₂, Function.update_of_ne hsd.symm]
      · by_cases h₃ : k = scratch
        · simp [h₃, hs, Function.update_of_ne hss.symm, Function.update_of_ne hds.symm]
        · simp [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃, t]
  rw [hfinal, ht, List.length_reverse] at h
  have htime : (2 * (s src).length + 1) + (3 * (s src).length + 1) =
      5 * (s src).length + 2 := by omega
  rw [htime] at h
  exact h

theorem emitUnary_exec {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (h : s src = List.replicate n true) :
    Executes (emitUnary src dst) s
      (Function.update (Function.update s src []) dst
        ((TimeModelSpec.unary n).reverse ++ s dst)) (2 * n + 2) := by
  have run := (reverseOnto_exec hne s).seq (Executes.operation (.push dst false) _)
  simpa only [emitUnary, Operation.run, Function.update_self, Function.update_idem, h,
    List.length_replicate, List.reverse_replicate, TimeModelSpec.unary, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.cons_append,
    Nat.add_assoc, Nat.reduceAdd] using run

theorem reverseNumerals_exec {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (ns : List Nat) (hsrc : s src = numerals ns) (hs : s scratch = []) :
    Executes (reverseNumerals src dst scratch) s
      (Function.update (Function.update s src []) dst (numerals ns.reverse ++ s dst))
      (4 * (numerals ns).length + ns.length + 1) := by
  induction ns generalizing s with
  | nil =>
    have hsrc : s src = [] := hsrc
    have htest : (Test.nonempty src).run s = false := by simp [Test.run, Test.reg, Test.accept, hsrc]
    have hs' : Function.update s src [] = s := by rw [← hsrc, Function.update_eq_self]
    simp only [hs', numerals, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.mul_zero, Nat.zero_add, Function.update_eq_self]
    exact .done htest
  | cons n ns ih =>
    let q := List.replicate n true
    let t := Function.update (Function.update s src (numerals ns)) scratch (q ++ s scratch)
    have ts : t scratch = q := by simp [t, hs]
    let u := Function.update (Function.update t scratch []) dst (TimeModelSpec.unary n ++ t dst)
    have td : t dst = s dst := by simp [t, Function.update_of_ne hds, Function.update_of_ne hsd.symm]
    have usrc : u src = numerals ns := by
      simp [u, t, Function.update_of_ne hsd, Function.update_of_ne hss]
    have us : u scratch = [] := by simp [u, Function.update_of_ne hds.symm]
    have ud : u dst = TimeModelSpec.unary n ++ s dst := by simp [u, td]
    have htest : (Test.nonempty src).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hsrc, numerals, TimeModelSpec.unary]
    have body := (readUnary_exec hss s n (numerals ns) hsrc).seq
      (pushUnary_exec hds.symm t n ts)
    have run := Executes.next htest body (ih u usrc us)
    have hend :
        Function.update (Function.update u src []) dst (numerals ns.reverse ++ u dst) =
          Function.update (Function.update s src []) dst (numerals (n :: ns).reverse ++ s dst) := by
      rw [ud, List.reverse_cons]
      simp only [numerals, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
      funext k
      by_cases h₁ : k = dst
      · simp [h₁]
      · by_cases h₂ : k = src
        · simp [h₂, Function.update_of_ne hsd]
        · by_cases h₃ : k = scratch
          · simp [h₃, Function.update_of_ne hds.symm, Function.update_of_ne hss.symm, hs, us]
          · simp [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃, u, t]
    have ht : (1 + ((2 * n + 2) + (2 * n + 2))) +
          (4 * (numerals ns).length + ns.length + 1) =
        4 * (numerals (n :: ns)).length + (n :: ns).length + 1 := by
      simp [numerals, TimeModelSpec.unary]
      omega
    rw [hend, ht] at run
    exact run

theorem moveNumeral_exec {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (n : Nat) (rest : Word) (hsrc : s src = TimeModelSpec.unary n ++ rest)
    (hs : s scratch = []) :
    Executes (moveNumeral src dst scratch) s
      (Function.update (Function.update s src rest) dst (TimeModelSpec.unary n ++ s dst))
      (4 * n + 4) := by
  let t := Function.update (Function.update s src rest) scratch (List.replicate n true ++ s scratch)
  have ht : t scratch = List.replicate n true := by simp [t, hs]
  have htd : t dst = s dst := by simp [t, Function.update_of_ne hsd.symm, Function.update_of_ne hds]
  have e := (readUnary_exec hss s n rest hsrc).seq (pushUnary_exec hds.symm t n ht)
  have hre : Function.update t scratch [] = Function.update s src rest := by
    have h : Function.update s src rest scratch = [] :=
      (Function.update_of_ne hss.symm _ _).trans hs
    simp only [t, Function.update_idem, ← h, Function.update_eq_self]
  rw [hre, htd] at e
  have he : 2 * n + 2 + (2 * n + 2) = 4 * n + 4 := by omega
  rw [he] at e
  exact e

theorem update_empty (s : Memory) (k : Register) (h : s k = []) :
    Function.update s k [] = s := by rw [← h, Function.update_eq_self]

theorem emptyOutside.update {s : Memory} {occupied : List Register}
    (h : emptyOutside s occupied) {k : Register} (hk : k ∈ occupied) (w : Word) :
    emptyOutside (Function.update s k w) occupied :=
  fun j hj =>
    have hne : j ≠ k := fun eq => hj (eq.symm ▸ hk)
    (Function.update_of_ne hne _ _).trans (h j hj)

theorem numerals_append (as bs : List Nat) :
    numerals (as ++ bs) = numerals as ++ numerals bs :=
  List.flatMap_append

theorem numerals_cons (x : Nat) (xs : List Nat) :
    numerals (x :: xs) = TimeModelSpec.unary x ++ numerals xs := rfl

theorem numerals_length_le (xs : List Nat) (n : Nat) (h : ∀ x ∈ xs, x ≤ n) :
    (numerals xs).length ≤ (n + 1) * xs.length := by
  induction xs with
  | nil => simp [numerals]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [numerals_cons, List.length_append, List.length_cons, TimeModelSpec.unary,
      List.length_replicate, List.length_nil, Nat.mul_succ]
    omega

private theorem takeNumber_form (w : Word) :
    w = TimeModelSpec.unary (takeNumber w).1 ++ (takeNumber w).2 ∨
      (w = List.replicate (takeNumber w).1 true ∧ (takeNumber w).2 = []) := by
  induction w with
  | nil => exact Or.inr ⟨rfl, rfl⟩
  | cons b w ih =>
    cases b
    · exact Or.inl rfl
    · rcases ih with h | ⟨hw, hr⟩
      · left
        change true :: w = TimeModelSpec.unary ((takeNumber w).1 + 1) ++ (takeNumber w).2
        conv => lhs; rw [h]
        rfl
      · right
        change true :: w = List.replicate ((takeNumber w).1 + 1) true ∧ (takeNumber w).2 = []
        constructor
        · conv => lhs; rw [hw]
          rfl
        · exact hr

theorem takeNumber_length (w : Word) :
    (takeNumber w).1 + (takeNumber w).2.length ≤ w.length := by
  rcases takeNumber_form w with h | ⟨h, h'⟩
  · conv => rhs; rw [h]
    simp [TimeModelSpec.unary]
  · conv => rhs; rw [h]
    simp [h']

theorem takeNumber_encode (n : Nat) (rest : Word) :
    takeNumber (TimeModelSpec.unary n ++ rest) = (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change takeNumber (true :: (TimeModelSpec.unary n ++ rest)) = (n + 1, rest)
    simp [takeNumber, ih]

theorem readUnary_any_exec {src dst : Register} (hne : src ≠ dst) (s : Memory) :
    let (n, rest) := takeNumber (s src)
    Executes (readUnary src dst) s
      (Function.update (Function.update s src rest) dst (List.replicate n true ++ s dst))
      (2 * n + 2) := by
  have hs := takeNumber_form (s src)
  generalize h : takeNumber (s src) = q at hs ⊢
  obtain ⟨n, rest⟩ := q
  change s src = TimeModelSpec.unary n ++ rest ∨ _ at hs
  rcases hs with hs | ⟨hs, hrest⟩
  · exact readUnary_exec hne s n rest hs
  · change rest = [] at hrest
    subst rest
    have r := transfer_exec (.bit src true) dst hne s (List.replicate n true) []
      (by simpa only [Test.reg, List.append_nil] using hs)
      (fun a ha => by rw [(List.mem_replicate.mp ha).2]; rfl) rfl
    simp only [Test.reg, List.reverse_replicate, List.length_replicate] at r
    let t := Function.update (Function.update s src []) dst (List.replicate n true ++ s dst)
    have ht : t src = [] := by simp [t, Function.update_of_ne hne]
    have r' : Executes (popBit src) t t 1 := by
      have hu : Function.update t src (t src).tail = t := by
        rw [ht, List.tail_nil, update_empty t src ht]
      simpa only [Operation.run, hu] using (Executes.operation (.pop src) t)
    exact r.seq r'


theorem takeNumber_eq_readUnary (w : Word) :
    takeNumber w = (TimeModelSpec.readUnary w).getD (w.length, []) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rfl
    | true =>
      cases h : TimeModelSpec.readUnary w with
      | none => simp [takeNumber, TimeModelSpec.readUnary, h, ih]
      | some q =>
        obtain ⟨n, rest⟩ := q
        simp [takeNumber, TimeModelSpec.readUnary, h, ih]

private theorem skipTrue_exec (src : Register) (s : Memory) (n : Nat) (rest : Word)
    (hs : s src = List.replicate n true ++ false :: rest) :
    Executes (Program.loop (.bit src true) (popBit src)) s
      (Function.update s src (false :: rest)) (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have h : (Test.bit src true).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hs]
    have hs' : s src = false :: rest := hs
    rw [← hs', Function.update_eq_self]
    exact .done h
  | succ n ih =>
    let t := Function.update s src (List.replicate n true ++ false :: rest)
    have ht : t src = List.replicate n true ++ false :: rest := by simp [t]
    have h : (Test.bit src true).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hs, List.replicate_succ]
    have hi : Executes (popBit src) s t 1 := by
      simpa only [t, Operation.run, hs, List.replicate_succ, List.cons_append, List.tail_cons] using
        (Executes.operation (.pop src) s)
    have run := Executes.next h hi (ih t ht)
    simp only [t, Function.update_idem] at run
    have htime : (1 + 1) + (2 * n + 1) = 2 * (n + 1) + 1 := by omega
    rw [htime] at run
    exact run

theorem skipUnary_exec (src : Register) (s : Memory) (n : Nat) (rest : Word)
    (hs : s src = TimeModelSpec.unary n ++ rest) :
    Executes (skipUnary src) s (Function.update s src rest) (2 * n + 2) := by
  have h :=
    (skipTrue_exec src s n rest (by simpa only [TimeModelSpec.unary, List.append_assoc,
      List.singleton_append] using hs)).seq
      (Executes.operation (.pop src) _)
  simpa only [skipUnary, Operation.run, Function.update_self, List.tail_cons,
    Function.update_idem, Nat.add_assoc, Nat.reduceAdd] using h

private theorem skipUnary_empty_exec (src : Register) (s : Memory) (hs : s src = []) :
    Executes (skipUnary src) s s 2 := by
  have h : (Test.bit src true).run s = false := by simp [Test.run, Test.reg, Test.accept, hs]
  have hp : Executes (popBit src) s s 1 := by
    simpa only [Operation.run, hs, List.tail_nil, update_empty s src hs] using
      (Executes.operation (.pop src) s)
  exact (Executes.done h).seq hp

private theorem skipPositions_count_exec (i : Nat) (xs : List Nat) (s : Memory)
    (hidx : s lookupIndex = List.replicate i true) (hscan : s scanTape = numerals xs) :
    ExecutesWithin skipPositions s
      (Function.update (Function.update s lookupIndex []) scanTape (numerals (xs.drop i)))
      (2 * (numerals xs).length + 4 * i + 1) := by
  induction i generalizing xs s with
  | zero =>
    have hidx' : s lookupIndex = [] := hidx
    have h : (Test.nonempty lookupIndex).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hidx']
    rw [update_empty s lookupIndex hidx', List.drop_zero, ← hscan, Function.update_eq_self]
    exact (Executes.done (p := popBit lookupIndex ;;ₛ skipUnary scanTape) h).within.weaken (by omega)
  | succ i ih =>
    let t := Function.update s lookupIndex (List.replicate i true)
    have ht : (Test.nonempty lookupIndex).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hidx, List.replicate_succ]
    have pop : Executes (popBit lookupIndex) s t 1 := by
      simpa only [t, Operation.run, hidx, List.replicate_succ, List.tail_cons] using
        (Executes.operation (.pop lookupIndex) s)
    have ht₁ : t lookupIndex = List.replicate i true := Function.update_self ..
    have ht₂ : t scanTape = numerals xs :=
      (Function.update_of_ne (by decide : scanTape ≠ lookupIndex) _ _).trans hscan
    cases xs with
    | nil =>
      have hskip : Executes (skipUnary scanTape) t t 2 := skipUnary_empty_exec scanTape t ht₂
      have tail := ih [] t ht₁ ht₂
      change ExecutesWithin (.loop (.nonempty lookupIndex) _) _ _ _ at tail
      have run := ExecutesWithin.next ht (pop.seq hskip).within tail
      simp only [List.drop_nil, t, Function.update_idem] at run ⊢
      exact run.weaken (by omega)
    | cons x xs =>
      let u := Function.update t scanTape (numerals xs)
      have hskip : Executes (skipUnary scanTape) t u (2 * x + 2) :=
        skipUnary_exec scanTape t x (numerals xs) ht₂
      have hu₁ : u lookupIndex = List.replicate i true :=
        (Function.update_of_ne (by decide : lookupIndex ≠ scanTape) _ _).trans ht₁
      have hu₂ : u scanTape = numerals xs := Function.update_self ..
      have tail := ih xs u hu₁ hu₂
      change ExecutesWithin (.loop (.nonempty lookupIndex) _) _ _ _ at tail
      have run := ExecutesWithin.next ht (pop.seq hskip).within tail
      have hmem : Function.update (Function.update u lookupIndex []) scanTape (numerals (xs.drop i)) =
          Function.update (Function.update s lookupIndex []) scanTape (numerals (xs.drop i)) := by
        simp only [u, t]
        rw [Function.update_comm (by decide : scanTape ≠ lookupIndex),
          Function.update_idem, Function.update_idem]
      rw [hmem] at run
      rw [List.drop_succ_cons]
      refine run.weaken ?_
      simp only [numerals_cons, List.length_append, TimeModelSpec.unary, List.length_replicate,
        List.length_cons, List.length_nil]
      omega

theorem getLabel_any_exec (dst : Register) (hd₂ : dst ≠ scanTape)
    (hd₃ : dst ≠ lookupIndex) (i : Nat) (xs : List Nat) (s : Memory)
    (hi : s lookupIndex = List.replicate i true) (htab : s table = numerals xs)
    (hscan : s scanTape = []) (hbuf : s copyBuffer = []) :
    ExecutesWithin (getLabel dst) s
      (Function.update (Function.update s lookupIndex []) dst
        (List.replicate (xs[i]?.getD 0) true ++ s dst))
      (11 * (s table).length + 4 * i + 6) := by
  let t := Function.update s scanTape (s table)
  let u := Function.update (Function.update t lookupIndex []) scanTape (numerals (xs.drop i))
  let a := xs[i]?.getD 0
  let rem := (numerals (xs.drop i).tail)
  let w := Function.update (Function.update u scanTape rem) dst (List.replicate a true ++ u dst)
  have hc : Executes (copy table scanTape) s t (5 * (s table).length + 2) := by
    simpa only [copy, t, hscan, List.append_nil] using
      copyOnto_exec (by decide : table ≠ scanTape) (by decide : table ≠ copyBuffer)
        (by decide : scanTape ≠ copyBuffer) s hbuf
  have hskip : ExecutesWithin skipPositions t u (2 * (numerals xs).length + 4 * i + 1) :=
    skipPositions_count_exec i xs t
      ((Function.update_of_ne (by decide : lookupIndex ≠ scanTape) _ _).trans hi)
      ((Function.update_self ..).trans htab)
  have hu : u scanTape = numerals (xs.drop i) := Function.update_self ..
  have hn : takeNumber (u scanTape) = (a, rem) := by
    rw [hu]
    have hhead : (xs.drop i).head? = xs[i]? := by
      rw [List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]
    cases h : xs.drop i with
    | nil =>
      simp only [h, List.head?_nil] at hhead
      simp [a, rem, h, ← hhead, numerals, takeNumber]
    | cons x ys =>
      simp only [h, List.head?_cons] at hhead
      simp [a, rem, h, ← hhead, numerals_cons, takeNumber_encode]
  have hread : Executes (readUnary scanTape dst) u w (2 * a + 2) := by
    have run := readUnary_any_exec hd₂.symm u
    rw [hn] at run
    exact run
  have hw : w scanTape = rem := by simp [w, Function.update_of_ne hd₂.symm]
  have wdst : u dst = s dst := by simp [u, t, Function.update_of_ne hd₂, Function.update_of_ne hd₃]
  have hf :
      Function.update w scanTape [] =
      Function.update (Function.update s lookupIndex []) dst (List.replicate a true ++ s dst) := by
    simp only [w, wdst, u, t, Function.update_idem]
    rw [Function.update_comm hd₂, Function.update_idem,
      Function.update_comm (by decide : scanTape ≠ lookupIndex), Function.update_idem,
      Function.update_comm (by decide : lookupIndex ≠ scanTape), update_empty s scanTape hscan]
  have hclear := clear_exec scanTape w
  rw [hf, hw] at hclear
  have hlen : (numerals (xs.drop i)).length ≤ (numerals xs).length := by
    rw [← List.take_append_drop i xs, numerals_append] at *
    simp [List.length_append]
  have hdata := takeNumber_length (u scanTape)
  rw [hn, hu] at hdata
  change a + rem.length ≤ (numerals (xs.drop i)).length at hdata
  have run := hc.within.seq (hskip.seq (hread.within.seq hclear.within))
  exact run.weaken (by rw [htab]; omega)

theorem readLabel_exec {src dst : Register}
    (hs₁ : src ≠ lookupIndex) (hs₂ : src ≠ table) (hs₃ : src ≠ scanTape)
    (hs₄ : src ≠ copyBuffer) (hsd : src ≠ dst) (hd₁ : dst ≠ scanTape) (hd₂ : dst ≠ lookupIndex)
    (s : Memory) (xs : List Nat) (i : Nat) (rest : Word) (hi : takeNumber (s src) = (i, rest))
    (htab : s table = numerals xs) (hidx : s lookupIndex = []) (hscan : s scanTape = [])
    (hbuf : s copyBuffer = []) :
    ExecutesWithin (readLabel src dst) s
      (Function.update (Function.update s src rest) dst
        (List.replicate (xs[i]?.getD 0) true ++ s dst))
      (11 * (numerals xs).length + 6 * i + 8) := by
  let t := Function.update (Function.update s src rest) lookupIndex (List.replicate i true)
  have r₁ : Executes (readUnary src lookupIndex) s t (2 * i + 2) := by
    have e := readUnary_any_exec hs₁ s
    rw [hi] at e
    simpa only [t, hidx, List.append_nil] using e
  have eq (k : Register) (hk : k ≠ lookupIndex) (hk' : k ≠ src) : t k = s k :=
    (Function.update_of_ne hk _ _).trans (Function.update_of_ne hk' _ _)
  have ht := (eq table (by decide) hs₂.symm).trans htab
  have r₂ := getLabel_any_exec dst hd₁ hd₂ i xs t (Function.update_self ..) ht
    ((eq scanTape (by decide) hs₃.symm).trans hscan)
    ((eq copyBuffer (by decide) hs₄.symm).trans hbuf)
  have hf : Function.update t lookupIndex [] = Function.update s src rest := by
    simp only [t, Function.update_idem]
    rw [Function.update_comm hs₁, update_empty s lookupIndex hidx]
  rw [hf, eq dst hd₂ hsd.symm, ht] at r₂
  exact (r₁.within.seq r₂).weaken (by omega)

private theorem consumeComparison_exec {a b : Register}
    (hab : a ≠ b) (ham : a ≠ mismatch) (hbm : b ≠ mismatch)
    (s : Memory) (x y : Nat)
    (ha : s a = List.replicate x true) (hb : s b = List.replicate y true) :
    ExecutesWithin (consumeComparison a b) s
      (Function.update (Function.update (Function.update s a []) b (List.replicate (y - x) true))
        mismatch (if y < x then true :: s mismatch else s mismatch))
      (4 * x + 2) := by
  induction x generalizing y s with
  | zero =>
    have ha : s a = [] := ha
    have htest : (Test.nonempty a).run s = false := by
      simp [Test.run, Test.reg, Test.accept, ha]
    simp only [← ha, Function.update_eq_self, Nat.sub_zero, Nat.not_lt_zero, ite_false,
      ← hb]
    exact (Executes.done htest).within.weaken (by decide)
  | succ x ih =>
    let t := Function.update s a (List.replicate x true)
    have ht : t a = List.replicate x true := by simp [t]
    have ta : (Test.nonempty a).run s = true := by
      simp [Test.run, Test.reg, Test.accept, ha, List.replicate_succ]
    have apop : Executes (popBit a) s t 1 := by
      simpa only [t, Operation.run, ha, List.replicate_succ, List.tail_cons] using
        (Executes.operation (.pop a) s)
    have tb : t b = List.replicate y true := by
      simpa only [t, Function.update_of_ne hab.symm] using hb
    have tm : t mismatch = s mismatch := by
      simp [t, Function.update_of_ne ham.symm]
    cases y with
    | zero =>
      let u := Function.update t a []
      let v := Function.update u mismatch (true :: u mismatch)
      have um : u mismatch = s mismatch := by
        simpa only [u, Function.update_of_ne ham.symm] using tm
      have va : v a = [] := by simp [v, u, Function.update_of_ne ham]
      have bad : (Test.nonempty b).run t = false := by
        simp [Test.run, Test.reg, Test.accept, tb]
      have stop : (Test.nonempty a).run v = false := by
        simp [Test.run, Test.reg, Test.accept, va]
      have clearA : Executes (clear a) t u (2 * x + 1) := by
        simpa only [u, ht, List.length_replicate] using clear_exec a t
      have setFlag : Executes (pushBit mismatch true) u v 1 := .operation _ _
      have step : Executes
          (popBit a ;;ₛ Program.branch (.nonempty b) (popBit b)
            (clear a ;;ₛ pushBit mismatch true))
          s v (1 + (1 + ((2 * x + 1) + 1))) :=
        apop.seq (.no bad (clearA.seq setFlag))
      have run := Executes.next ta step (Executes.done stop)
      have hf :
          Function.update (Function.update (Function.update s a []) b
              (List.replicate (0 - (x + 1)) true))
            mismatch (if 0 < x + 1 then true :: s mismatch else s mismatch) = v := by
        simp only [v, u, t, Function.update_idem, Nat.zero_sub, List.replicate_zero,
          Nat.zero_lt_succ, ite_true]
        have hb' : s b = [] := hb
        rw [Function.update_comm hab, ← hb', Function.update_eq_self]
        simp [Function.update_of_ne ham.symm]
      rw [hf]
      exact run.within.weaken (by omega)
    | succ y =>
      let u := Function.update t b (List.replicate y true)
      have hu₁ : u a = List.replicate x true := by
        simpa only [u, Function.update_of_ne hab] using ht
      have hu₂ : u b = List.replicate y true := by simp [u]
      have good : (Test.nonempty b).run t = true := by
        simp [Test.run, Test.reg, Test.accept, tb, List.replicate_succ]
      have bp : Executes (popBit b) t u 1 := by
        simpa only [u, Operation.run, tb, List.replicate_succ, List.tail_cons] using
          (Executes.operation (.pop b) t)
      have step : Executes
          (popBit a ;;ₛ Program.branch (.nonempty b) (popBit b)
            (clear a ;;ₛ pushBit mismatch true)) s u (1 + (1 + 1)) :=
        apop.seq (.yes good bp)
      obtain ⟨j, hj, tail⟩ := ih u y hu₁ hu₂
      change Executes (Program.loop (.nonempty a) _) _ _ _ at tail
      have run := Executes.next ta step tail
      have hmem :
          Function.update (Function.update (Function.update u a []) b (List.replicate (y - x) true))
            mismatch (if y < x then true :: u mismatch else u mismatch) =
          Function.update (Function.update (Function.update s a []) b
              (List.replicate (y + 1 - (x + 1)) true))
            mismatch (if y + 1 < x + 1 then true :: s mismatch else s mismatch) := by
        simp only [u, t, Function.update_of_ne ham.symm, Function.update_of_ne hbm.symm,
          Nat.succ_sub_succ_eq_sub, Nat.add_lt_add_iff_right]
        rw [Function.update_comm hab.symm, Function.update_idem, Function.update_idem]
      rw [hmem] at run
      exact run.within.weaken (by omega)

theorem compare_exec {a b : Register}
    (hab : a ≠ b) (ham : a ≠ mismatch) (hbm : b ≠ mismatch) (hbs : b ≠ skip)
    (has : a ≠ skip) (s : Memory) (x y : Nat)
    (ha : s a = List.replicate x true) (hb : s b = List.replicate y true)
    (hm : s mismatch = []) (hs : s skip = []) :
    ExecutesWithin (compare a b) s
      (Function.update (Function.update (Function.update s a []) b [])
        mismatch (if x = y then [] else [true]))
      (4 * x + 2 * y + 6) := by
  let t := Function.update (Function.update (Function.update s a []) b
    (List.replicate (y - x) true)) mismatch (if y < x then true :: s mismatch else s mismatch)
  have rt : ExecutesWithin (consumeComparison a b) s t (4 * x + 2) :=
    consumeComparison_exec hab ham hbm s x y ha hb
  have tb : t b = List.replicate (y - x) true := by
    simp [t, Function.update_of_ne hbm]
  have ts : t skip = [] := by
    simpa only [t, Function.update_of_ne hbs.symm, Function.update_of_ne has.symm,
      Function.update_of_ne (by decide : skip ≠ mismatch)] using hs
  let p := Program.branch (.nonempty b) (clear b ;;ₛ pushBit mismatch true) noAction
  by_cases h : x < y
  · have htest : (Test.nonempty b).run t = true := by
      have hpos : 0 < y - x := Nat.sub_pos_of_lt h
      cases he : y - x with
      | zero => omega
      | succ n => simp [Test.run, Test.reg, Test.accept, tb, he, List.replicate_succ]
    let u := Function.update t b []
    have hclear : Executes (clear b) t u (2 * (y - x) + 1) := by
      simpa only [u, tb, List.length_replicate] using clear_exec b t
    have hum : u mismatch = [] := by
      simp [u, t, Function.update_of_ne hbm.symm, Nat.not_lt_of_ge h.le, hm]
    have hp : Executes p t (Function.update u mismatch (true :: u mismatch))
        (1 + ((2 * (y - x) + 1) + 1)) :=
      .yes htest (hclear.seq (.operation (.push mismatch true) u))
    have hf :
        Function.update u mismatch (true :: u mismatch) =
        Function.update (Function.update (Function.update s a []) b [])
          mismatch (if x = y then [] else [true]) := by
      simp only [u, t, hum, ite_eq_right h.ne]
      rw [Function.update_comm hbm.symm, Function.update_idem, Function.update_idem]
    rw [hf] at hp
    exact (rt.seq hp.within).weaken (by omega)
  · have hsub : y - x = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt h)
    have htest : (Test.nonempty b).run t = false := by
      simp [Test.run, Test.reg, Test.accept, tb, hsub]
    have hnoop : Executes noAction t t 1 := by
      have hu : Function.update t skip (t skip).tail = t := by
        rw [ts, List.tail_nil, ← ts, Function.update_eq_self]
      simpa only [Operation.run, hu] using (Executes.operation (.pop skip) t)
    have hp : Executes p t t (1 + 1) := .no htest hnoop
    have hf :
        t = Function.update (Function.update (Function.update s a []) b [])
          mismatch (if x = y then [] else [true]) := by
      simp only [t, hsub, List.replicate_zero, hm]
      congr 1
      by_cases he : x = y
      · subst x
        simp
      · simp [he, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)]
    have run := rt.seq hp.within
    rw [hf] at run
    exact run.weaken (by omega)

theorem loadNat_exec (dst : Register) (hd : dst ≠ skip) (n : Nat) (s : Memory)
    (hs : s skip = []) :
    Executes (loadNat dst n) s (Function.update s dst (List.replicate n true ++ s dst))
      (n + 1) := by
  induction n generalizing s with
  | zero =>
    have h : Function.update s skip (s skip).tail = s := by
      rw [hs, List.tail_nil, ← hs, Function.update_eq_self]
    simpa only [loadNat, List.replicate_zero, List.nil_append, Function.update_eq_self,
      Operation.run, h] using (Executes.operation (.pop skip) s)
  | succ n ih =>
    let t := Function.update s dst (true :: s dst)
    have ht : t skip = [] := by
      simpa only [t, Function.update_of_ne hd.symm] using hs
    have run := (Executes.operation (.push dst true) s).seq (ih t ht)
    have he : List.replicate n true ++ true :: s dst =
        List.replicate (n + 1) true ++ s dst := by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    simpa only [loadNat, Operation.run, t, Function.update_self, Function.update_idem,
      he, Nat.add_comm 1 (n + 1)] using run

theorem selectArity_exec (arities : List Nat) (s : Memory) (j : Nat)
    (hi : s numeral = List.replicate j true) (hs : s skip = []) :
    let a := arities[j]?.getD 0
    ExecutesWithin (selectArity arities) s
      (Function.update (Function.update s numeral []) coordinateCount
        (List.replicate a true ++ s coordinateCount))
      (2 * j + a + 2) := by
  induction arities generalizing s j with
  | nil =>
    have ht : (Function.update s numeral []) coordinateCount = s coordinateCount :=
      Function.update_of_ne (by decide : coordinateCount ≠ numeral) _ _
    simp only [List.getElem?_nil, Option.getD_none, selectArity, List.replicate_zero,
      List.nil_append, ← ht, Function.update_eq_self]
    have run := clear_exec numeral s
    rw [hi, List.length_replicate] at run
    exact run.within.weaken (by omega)
  | cons a as ih =>
    cases j with
    | zero =>
      have ht : (Test.empty numeral).run s = true := by
        simp [Test.run, Test.reg, Test.accept, hi]
      have hnorm : Function.update s numeral [] = s := by
        have hi' : s numeral = [] := hi
        rw [← hi', Function.update_eq_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, hnorm]
      exact (.yes ht (loadNat_exec coordinateCount (by decide) a s hs) :
        Executes (selectArity (a :: as)) s _ _).within.weaken (by omega)
    | succ j =>
      let t := Function.update s numeral (List.replicate j true)
      have ht : t numeral = List.replicate j true := by simp [t]
      have hfalse : (Test.empty numeral).run s = false := by
        simp [Test.run, Test.reg, Test.accept, hi, List.replicate_succ]
      have ht' : t skip = [] := by
        simpa only [t, Function.update_of_ne (by decide : skip ≠ numeral)] using hs
      have hp : Executes (popBit numeral) s t 1 := by
        simpa only [t, Operation.run, hi, List.replicate_succ, List.tail_cons] using
          (Executes.operation (.pop numeral) s)
      obtain ⟨cost, hc, rr⟩ := ih t j ht ht'
      have run : Executes (selectArity (a :: as)) s _ (1 + (1 + cost)) :=
        .no hfalse (hp.seq rr)
      simp only [List.getElem?_cons_succ]
      simp only [t, Function.update_idem,
        Function.update_of_ne (by decide : coordinateCount ≠ numeral)] at run
      exact run.within.weaken (by omega)

private theorem readAndCompare_exec (s : Memory) (a n : Nat) (rest : Word)
    (hp : s scanTape = TimeModelSpec.unary n ++ rest)
    (hkey : s label = List.replicate a true)
    (hn : s scanNumeral = []) (hq : s soughtCopy = [])
    (hm : s mismatch = []) (hb : s copyBuffer = []) (hs : s skip = []) :
    ExecutesWithin readAndCompare s
      (Function.update (Function.update s scanTape rest) mismatch (if a = n then [] else [true]))
      (4 * n + 9 * a + 10) := by
  let t := Function.update (Function.update s scanTape rest) scanNumeral (List.replicate n true)
  let u := Function.update t soughtCopy (List.replicate a true)
  have r : Executes (readUnary scanTape scanNumeral) s t (2 * n + 2) := by
    simpa only [t, hn, List.append_nil] using
      readUnary_exec (by decide : scanTape ≠ scanNumeral) s n rest hp
  have hcopy : Executes (copy label soughtCopy) t u (5 * a + 2) := by
    have ht₁ : t soughtCopy = [] := by
      simpa only [t, Function.update_of_ne (by decide : soughtCopy ≠ scanTape),
        Function.update_of_ne (by decide : soughtCopy ≠ scanNumeral)] using hq
    have ht₂ : t label = List.replicate a true := by
      simpa only [t, Function.update_of_ne (by decide : label ≠ scanTape),
        Function.update_of_ne (by decide : label ≠ scanNumeral)] using hkey
    have hb' : t copyBuffer = [] := by
      simpa only [t, Function.update_of_ne (by decide : copyBuffer ≠ scanTape),
        Function.update_of_ne (by decide : copyBuffer ≠ scanNumeral)] using hb
    simpa only [copy, u, ht₁, ht₂, List.length_replicate, List.append_nil] using
      copyOnto_exec (by decide : label ≠ soughtCopy) (by decide : label ≠ copyBuffer)
        (by decide : soughtCopy ≠ copyBuffer) t hb'
  have uc : u soughtCopy = List.replicate a true := by simp [u]
  have un : u scanNumeral = List.replicate n true := by
    simp [u, t, Function.update_of_ne (by decide : scanNumeral ≠ soughtCopy)]
  have um : u mismatch = [] := by
    simpa only [u, t, Function.update_of_ne (by decide : mismatch ≠ soughtCopy),
      Function.update_of_ne (by decide : mismatch ≠ scanTape),
      Function.update_of_ne (by decide : mismatch ≠ scanNumeral)] using hm
  have us : u skip = [] := by
    simpa only [u, t, Function.update_of_ne (by decide : skip ≠ soughtCopy),
      Function.update_of_ne (by decide : skip ≠ scanTape),
      Function.update_of_ne (by decide : skip ≠ scanNumeral)] using hs
  have go := compare_exec (by decide : soughtCopy ≠ scanNumeral)
    (by decide : soughtCopy ≠ mismatch) (by decide : scanNumeral ≠ mismatch)
    (by decide : scanNumeral ≠ skip) (by decide : soughtCopy ≠ skip) u a n uc un um us
  have hrestore :
      Function.update (Function.update u soughtCopy []) scanNumeral [] =
      Function.update s scanTape rest := by
    simp only [u, t, Function.update_idem]
    rw [Function.update_comm (by decide : scanNumeral ≠ soughtCopy), Function.update_idem]
    have hn' : Function.update s scanNumeral [] = s := by rw [← hn, Function.update_eq_self]
    have hq' : Function.update s soughtCopy [] = s := by rw [← hq, Function.update_eq_self]
    rw [Function.update_comm (by decide : soughtCopy ≠ scanNumeral),
      Function.update_comm (by decide : scanTape ≠ scanNumeral), hn',
      Function.update_comm (by decide : scanTape ≠ soughtCopy), hq']
  rw [hrestore] at go
  exact (r.within.seq (hcopy.within.seq go)).weaken (by omega)

private theorem searchTape_exec (s : Memory) (a : Nat) (xs : List Nat)
    (hp : s scanTape = numerals xs)
    (hkey : s label = List.replicate a true)
    (hn : s scanNumeral = []) (hq : s soughtCopy = [])
    (hf : s found = []) (hm : s mismatch = []) (hb : s copyBuffer = []) (hs : s skip = []) :
    ExecutesWithin searchTape s
      (Function.update (Function.update (Function.update s scanTape []) found
        (if a ∈ xs then [true] else [])) lookupIndex
        (List.replicate (xs.idxOf a) true ++ s lookupIndex))
      ((9 * a + 20) * xs.length + 4 * (numerals xs).length + 3) := by
  induction xs generalizing s with
  | nil =>
    have hp' : s scanTape = [] := hp
    have htest : (Test.nonempty scanTape).run s = false := by
      simp [Test.run, Test.reg, Test.accept, hp']
    have he : Function.update s scanTape [] = s := by rw [← hp', Function.update_eq_self]
    have hf' : Function.update s found [] = s := by rw [← hf, Function.update_eq_self]
    simp only [he, List.not_mem_nil, ite_false, hf', List.idxOf_nil,
      List.replicate_zero, List.nil_append, List.length_nil, Nat.mul_zero, numerals,
      List.flatMap_nil, Nat.zero_add, Function.update_eq_self]
    exact (Executes.done (p := searchStep) htest).within.weaken (by decide)
  | cons n xs ih =>
    let rem := numerals xs
    have hp' : s scanTape = TimeModelSpec.unary n ++ rem := hp
    have htest : (Test.nonempty scanTape).run s = true := by
      simp [Test.run, Test.reg, Test.accept, hp, numerals, TimeModelSpec.unary]
    let t := Function.update (Function.update s scanTape rem) mismatch
      (if a = n then [] else [true])
    have r : ExecutesWithin readAndCompare s t (4 * n + 9 * a + 10) :=
      readAndCompare_exec s a n rem hp' hkey hn hq hm hb hs
    have tscan : t scanTape = rem := by
      simp [t, Function.update_of_ne (by decide : scanTape ≠ mismatch)]
    have tflag : t mismatch = if a = n then [] else [true] := by simp [t]
    have hcostkey : (numerals (n :: xs)).length = n + 1 + rem.length := by
      simp only [rem, numerals, List.flatMap_cons, List.length_append, TimeModelSpec.unary,
        List.length_cons, List.length_nil, List.length_replicate]
    by_cases e : a = n
    · let u := Function.update t found (true :: t found)
      let w := Function.update u scanTape []
      have hm' : (Test.empty mismatch).run t = true := by
        simp [Test.run, Test.reg, Test.accept, tflag, e]
      have hset : Executes (pushBit found true) t u 1 := .operation _ _
      have hlen : (u scanTape).length = rem.length := by
        simpa only [u, Function.update_of_ne (by decide : scanTape ≠ found)] using congrArg List.length tscan
      have hclear : Executes (clear scanTape) u w (2 * rem.length + 1) := by
        simpa only [w, hlen] using clear_exec scanTape u
      have hstop : (Test.nonempty scanTape).run w = false := by
        simp [w, Test.run, Test.reg, Test.accept]
      have step : ExecutesWithin searchStep s w ((4 * n + 9 * a + 10) + (1 + (1 + (2 * rem.length + 1)))) :=
        r.seq (ExecutesWithin.yes hm' ((hset.seq hclear).within))
      have run := ExecutesWithin.next htest step (Executes.done hstop).within
      have hmem : w = Function.update (Function.update s scanTape []) found [true] := by
        have hu : t found = [] := by
          simpa only [t, Function.update_of_ne (by decide : found ≠ mismatch),
            Function.update_of_ne (by decide : found ≠ scanTape)] using hf
        change Function.update (Function.update t found (true :: t found)) scanTape [] = _
        rw [hu]
        simp only [t, ite_eq_left e]
        have hm'' : Function.update s mismatch [] = s := by rw [← hm, Function.update_eq_self]
        rw [Function.update_comm (by decide : found ≠ scanTape),
          Function.update_comm (by decide : mismatch ≠ scanTape), Function.update_idem,
          Function.update_comm (by decide : scanTape ≠ mismatch), hm'']
      have ha : a ∈ n :: xs := by simp [e]
      have hidx : (n :: xs).idxOf a = 0 := List.idxOf_cons_eq xs e.symm
      have hsame : (Function.update (Function.update s scanTape []) found [true]) lookupIndex =
          s lookupIndex := by
        simp only [Function.update_of_ne (by decide : lookupIndex ≠ found),
          Function.update_of_ne (by decide : lookupIndex ≠ scanTape)]
      rw [hmem] at run
      simp only [ite_eq_left ha, hidx, List.replicate_zero, List.nil_append, ← hsame,
        Function.update_eq_self]
      exact run.weaken (by
        simp only [List.length_cons, Nat.mul_succ, hcostkey, rem]
        omega)
    · let u := Function.update t mismatch []
      let w := Function.update u lookupIndex (true :: u lookupIndex)
      have hm' : (Test.empty mismatch).run t = false := by
        simp [Test.run, Test.reg, Test.accept, tflag, e]
      have hc : Executes (clear mismatch) t u 3 := by
        simpa [u, tflag, e] using clear_exec mismatch t
      have hinc : Executes (pushBit lookupIndex true) u w 1 := .operation _ _
      have step : ExecutesWithin searchStep s w ((4 * n + 9 * a + 10) + (1 + (3 + 1))) :=
        r.seq (ExecutesWithin.no hm' ((hc.seq hinc).within))
      have wmem : w = Function.update (Function.update s scanTape rem) lookupIndex (true :: s lookupIndex) := by
        have hu : u lookupIndex = s lookupIndex := by
          simp only [u, t, Function.update_of_ne (by decide : lookupIndex ≠ mismatch),
            Function.update_of_ne (by decide : lookupIndex ≠ scanTape)]
        change Function.update u lookupIndex (true :: u lookupIndex) = _
        rw [hu]
        simp only [u, t, Function.update_idem]
        have hm'' : Function.update s mismatch [] = s := by rw [← hm, Function.update_eq_self]
        rw [Function.update_comm (by decide : scanTape ≠ mismatch), hm'']
      have wp : w scanTape = numerals xs := by
        simp [wmem, rem, Function.update_of_ne (by decide : scanTape ≠ lookupIndex)]
      have wm : w mismatch = [] := by
        simp [w, u, Function.update_of_ne (by decide : mismatch ≠ lookupIndex)]
      have frame (k) (h₁ : k ≠ lookupIndex) (h₂ : k ≠ scanTape) : w k = s k := by
        simp only [wmem, Function.update_of_ne h₁, Function.update_of_ne h₂]
      have ht := ih w wp
        ((frame label (by decide) (by decide)).trans hkey)
        ((frame scanNumeral (by decide) (by decide)).trans hn)
        ((frame soughtCopy (by decide) (by decide)).trans hq)
        ((frame found (by decide) (by decide)).trans hf)
        wm ((frame copyBuffer (by decide) (by decide)).trans hb)
        ((frame skip (by decide) (by decide)).trans hs)
      change ExecutesWithin (.loop (.nonempty scanTape) searchStep) w _ _ at ht
      have run := ExecutesWithin.next htest step ht
      have hidx : (n :: xs).idxOf a = (xs.idxOf a).succ := List.idxOf_cons_ne xs (Ne.symm e)
      have hmem :
          Function.update (Function.update (Function.update w scanTape []) found
            (if a ∈ xs then [true] else [])) lookupIndex
            (List.replicate (xs.idxOf a) true ++ w lookupIndex) =
          Function.update (Function.update (Function.update s scanTape []) found
            (if a ∈ n :: xs then [true] else [])) lookupIndex
            (List.replicate ((n :: xs).idxOf a) true ++ s lookupIndex) := by
        simp only [wmem, Function.update_self, hidx, List.replicate_succ', List.append_assoc,
          List.singleton_append, List.mem_cons, e, false_or]
        rw [Function.update_comm (by decide : lookupIndex ≠ scanTape), Function.update_idem,
          Function.update_comm (by decide : lookupIndex ≠ found), Function.update_idem]
      rw [hmem] at run
      exact run.weaken (by
        simp only [List.length_cons, Nat.mul_succ, hcostkey, rem]
        omega)

theorem findLabel_exec (src : Register) (hd₁ : src ≠ scanTape) (hd₂ : src ≠ copyBuffer)
    (s : Memory) (a : Nat) (xs : List Nat)
    (hp : s src = numerals xs) (hscan : s scanTape = [])
    (hkey : s label = List.replicate a true)
    (hn : s scanNumeral = []) (hq : s soughtCopy = [])
    (hf : s found = []) (hm : s mismatch = []) (hb : s copyBuffer = []) (hs : s skip = []) :
    ExecutesWithin (findLabel src) s
      (Function.update (Function.update s found (if a ∈ xs then [true] else []))
        lookupIndex (List.replicate (xs.idxOf a) true ++ s lookupIndex))
      ((9 * a + 20) * xs.length + 9 * (numerals xs).length + 5) := by
  let t := Function.update s scanTape (numerals xs)
  have hr : Executes (copy src scanTape) s t (5 * (numerals xs).length + 2) := by
    simpa only [copy, t, hp, hscan, List.append_nil] using
      copyOnto_exec hd₁ hd₂ (by decide : scanTape ≠ copyBuffer) s hb
  have ht : t scanTape = numerals xs := by simp [t]
  have eq (k : Register) (hk : k ≠ scanTape) : t k = s k :=
    Function.update_of_ne hk _ _
  have run := searchTape_exec t a xs ht
    ((eq label (by decide)).trans hkey) ((eq scanNumeral (by decide)).trans hn)
    ((eq soughtCopy (by decide)).trans hq) ((eq found (by decide)).trans hf)
    ((eq mismatch (by decide)).trans hm) ((eq copyBuffer (by decide)).trans hb)
    ((eq skip (by decide)).trans hs)
  have hframe : Function.update t scanTape [] = s := by
    simp only [t, Function.update_idem]
    rw [← hscan, Function.update_eq_self]
  rw [eq lookupIndex (by decide), hframe] at run
  exact (hr.within.seq run).weaken (by omega)


theorem findLabel_missing_exec : UnaryStackProgramsSpec.FindLabelMissing := by
  intro src hscan hbuf s a xs hsrc hkey hmiss hclear
  have run := findLabel_exec src hscan hbuf s a xs hsrc (hclear _ (by decide)) hkey
    (hclear _ (by decide)) (hclear _ (by decide)) (hclear _ (by decide))
    (hclear _ (by decide)) (hclear _ (by decide)) (hclear _ (by decide))
  simp only [ite_eq_right hmiss, List.idxOf_of_notMem hmiss] at run
  refine ⟨_, ?_, Function.update_self .., run⟩
  simp [notFound, Test.run, Test.reg, Test.accept,
    Function.update_of_ne (by decide : found ≠ lookupIndex)]

end TopicsUA.CSP.StackProgram
