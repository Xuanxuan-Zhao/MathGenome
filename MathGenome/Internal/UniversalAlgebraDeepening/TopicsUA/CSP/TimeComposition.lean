import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeComposition
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

namespace TopicsUA.CSP

open Turing Turing.TM2 StateTransition

namespace StackScan

abbrev Runs := @TimeCompositionSpec.Scan.Runs
abbrev prefixStmt := @TimeCompositionSpec.Scan.prefixStmt
abbrev lookupStmt := @TimeCompositionSpec.Scan.lookupStmt

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
variable {program : Λ → Stmt Γ Λ σ}

theorem Runs.one {a b : Cfg Γ Λ σ} (h : step program a = some b) : Runs program a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem Runs.thenRun {a b c : Cfg Γ Λ σ} {m n : Nat}
    (h : Runs program a b m) (h' : Runs program b c n) : Runs program a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

theorem Runs.weaken {a b : Cfg Γ Λ σ} {m n : Nat}
    (h : Runs program a b m) (hmn : m ≤ n) : Runs program a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩⟩

theorem prefix_run : TimeCompositionSpec.Scan.PrefixRun := by
  intro K Λ σ Γ inst program source target again done remember read keep emit finish
    S p rest v hne hread hprogram hsource hp hrest
  induction p generalizing S v with
  | nil =>
    apply Runs.one
    simp [step, hprogram, TimeCompositionSpec.Scan.prefixStmt, hread, hsource, hrest, Function.update_of_ne hne.symm]
  | cons a p ih =>
    have ha : keep a = true := hp a List.mem_cons_self
    have hp' : ∀ b ∈ p, keep b = true := fun b hb => hp b (List.mem_cons_of_mem a hb)
    let S' := Function.update (Function.update S source (p ++ rest)) target
      (emit (some a) :: S target)
    have hstep : step program ⟨some again, v, S⟩ = some ⟨some again, remember (some a), S'⟩ := by
      simp [step, hprogram, TimeCompositionSpec.Scan.prefixStmt, hread, hsource, ha, S', Function.update_of_ne hne.symm]
    have hr := ih S' (remember (some a)) (by simp [S', Function.update_of_ne hne]) hp'
    have hstacks : Function.update (Function.update S' source rest.tail) target
          (p.reverse.map (emit ∘ some) ++ S' target) =
        Function.update (Function.update S source rest.tail) target
          ((a :: p).reverse.map (emit ∘ some) ++ S target) := by
      funext k
      by_cases hk : k = target
      · subst k
        simp [S', List.reverse_cons, List.append_assoc]
      by_cases hs : k = source
      · subst k
        simp [Function.update_of_ne hne]
      simp [S', Function.update_of_ne hk, Function.update_of_ne hs]
    rw [hstacks] at hr
    simpa [Nat.add_left_comm, Nat.add_comm] using (Runs.one hstep).thenRun hr

/-- Transfer the entire source stack, reversing its order and translating each symbol. -/
theorem transfer_run (source target : K) (again done : Λ)
    (remember : Option (Γ source) → σ) (read : σ → Option (Γ source))
    (emit : Option (Γ source) → Γ target) (finish : σ → σ)
    (S : ∀ k, List (Γ k)) (v : σ) (hne : source ≠ target)
    (hread : ∀ b, read (remember b) = b)
    (hprogram : program again = prefixStmt source target again done remember read
      (fun _ => true) emit finish) :
    Runs program ⟨some again, v, S⟩
      ⟨some done, finish (remember none), Function.update (Function.update S source []) target
        ((S source).reverse.map (emit ∘ some) ++ S target)⟩ ((S source).length + 1) := by
  simpa using prefix_run program source target again done remember read (fun _ => true)
    emit finish S (S source) [] v hne hread hprogram (by simp) (by simp) (by simp)

theorem lookup_run : TimeCompositionSpec.Scan.LookupRun := by
  intro K Λ σ Γ inst program counter row again done count hasCount remember S v hne hcount hprogram
  generalize hindex : S counter = index
  induction index generalizing S v with
  | nil =>
    apply Runs.one
    simp [step, hprogram, TimeCompositionSpec.Scan.lookupStmt, hindex, hcount, Function.update_of_ne hne.symm]
  | cons a index ih =>
    let S' := Function.update (Function.update S counter index) row (S row).tail
    have hstep : step program ⟨some again, v, S⟩ = some ⟨some again, count v (some a), S'⟩ := by
      simp [step, hprogram, TimeCompositionSpec.Scan.lookupStmt, hindex, hcount, S', Function.update_of_ne hne.symm]
    have hr := ih S' (count v (some a)) (by simp [S', Function.update_of_ne hne])
    have hstacks : Function.update (Function.update S' counter []) row
          ((S' row).drop index.length) =
        Function.update (Function.update S counter []) row ((S row).drop (index.length + 1)) := by
      funext k
      by_cases hk : k = row
      · subst k
        simp [S']
      by_cases hs : k = counter
      · subst k
        simp [Function.update_of_ne hne]
      simp [S', Function.update_of_ne hk, Function.update_of_ne hs]
    rw [hstacks] at hr
    have hrow : (S' row).drop index.length = (S row).drop (index.length + 1) := by
      simp [S']
    rw [hrow] at hr
    simpa [Nat.add_left_comm, Nat.add_comm] using (Runs.one hstep).thenRun hr

abbrev copyBackStmt := @TimeCompositionSpec.Scan.copyBackStmt

private theorem copyBack_run {α : Type} [Inhabited α]
    (p : Λ → Stmt (fun _ : K => α) Λ σ) (scratch source target : K) (again done : Λ)
    (remember : Option α → σ) (read : σ → Option α)
    (hss : scratch ≠ source) (hst : scratch ≠ target) (hs : source ≠ target)
    (hread : ∀ b, read (remember b) = b)
    (hp : p again = copyBackStmt scratch source target again done remember read)
    (S : K → List α) (v : σ) :
    Runs p ⟨some again, v, S⟩
      ⟨some done, remember none,
        Function.update (Function.update (Function.update S scratch []) source
          ((S scratch).reverse ++ S source)) target ((S scratch).reverse ++ S target)⟩
      ((S scratch).length + 1) := by
  generalize hstack : S scratch = w
  induction w generalizing S v with
  | nil =>
    apply Runs.one
    simp [hp, TimeCompositionSpec.Scan.copyBackStmt, hstack, hread]
    rw [← hstack, Function.update_eq_self, Function.update_eq_self, Function.update_eq_self]
  | cons x w ih =>
    let R := Function.update (Function.update (Function.update S scratch w) source
      (x :: S source)) target (x :: S target)
    have hstep : step p ⟨some again, v, S⟩ = some ⟨some again, remember (some x), R⟩ := by
      simp [hp, TimeCompositionSpec.Scan.copyBackStmt, hstack, hread, R,
        Function.update_of_ne hss.symm, Function.update_of_ne hst.symm,
        Function.update_of_ne hs.symm]
    have hr := ih R (remember (some x))
      (by simp [R, Function.update_of_ne hss, Function.update_of_ne hst])
    have hstacks :
        Function.update (Function.update (Function.update R scratch []) source
          (w.reverse ++ R source)) target (w.reverse ++ R target) =
        Function.update (Function.update (Function.update S scratch []) source
          ((x :: w).reverse ++ S source)) target ((x :: w).reverse ++ S target) := by
      funext k
      by_cases kt : k = target
      · subst k
        simp [R, List.reverse_cons, List.append_assoc]
      by_cases ks : k = source
      · subst k
        simp [R, Function.update_of_ne hs, List.reverse_cons, List.append_assoc]
      by_cases kb : k = scratch
      · subst k
        simp [Function.update_of_ne hss, Function.update_of_ne hst]
      simp [R, Function.update_of_ne kt, Function.update_of_ne ks, Function.update_of_ne kb]
    rw [hstacks] at hr
    simpa [Nat.add_left_comm, Nat.add_comm] using (Runs.one hstep).thenRun hr

theorem copy_run : TimeCompositionSpec.Scan.CopyRun := by
  intro K Λ σ α inst inhabited p source scratch target start again done remember read S v
    hss hst hbt hread hs hp hp'
  let R := Function.update (Function.update S source []) scratch (S source).reverse
  have h₁ := transfer_run (program := p) source scratch start again remember read
    (fun b => b.getD default) id S v hss hread hp
  have hem : (fun b : Option α => b.getD default) ∘ some = id := rfl
  rw [hem, List.map_id, hs, List.append_nil] at h₁
  change Runs p _ ⟨some again, remember none, R⟩ _ at h₁
  have h₂ := copyBack_run p scratch source target again done remember read hss.symm hbt hst
    hread hp' R (remember none)
  have hb : R scratch = (S source).reverse := by simp [R]
  have hsource : R source = [] := by simp [R, Function.update_of_ne hss]
  have ht : R target = S target := by
    simp [R, Function.update_of_ne hst.symm, Function.update_of_ne hbt.symm]
  rw [hb, List.reverse_reverse, List.length_reverse, hsource, List.append_nil, ht] at h₂
  have hstacks :
      Function.update (Function.update (Function.update R scratch []) source (S source))
        target (S source ++ S target) = Function.update S target (S source ++ S target) := by
    unfold R
    rw [Function.update_idem, ← hs, Function.update_comm hss, Function.update_idem]
    simp
  rw [hstacks] at h₂
  exact h₁.thenRun h₂

private theorem readUnary_decomp (w : Word) :
    match TimeModelSpec.readUnary w with
    | none => w = List.replicate w.length true
    | some (n, r) => w = List.replicate n true ++ false :: r := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rfl
    | true =>
      cases h : TimeModelSpec.readUnary w with
      | none =>
        rw [h] at ih
        simp only [TimeModelSpec.readUnary, h, Option.map_none, List.length_cons,
          List.replicate_succ]
        exact congrArg (true :: ·) ih
      | some result =>
        obtain ⟨n, r⟩ := result
        rw [h] at ih
        simpa [TimeModelSpec.readUnary, h, List.replicate_succ] using
          congrArg (true :: ·) ih

theorem readUnary_run : TimeCompositionSpec.Scan.UnaryReadRun := by
  intro K Λ σ inst p source counter again done remember read finish S v hsc hread hp
  dsimp only
  have hd := readUnary_decomp (S source)
  cases h : TimeModelSpec.readUnary (S source) with
  | none =>
    rw [h] at hd
    have hr := prefix_run p source counter again done remember read id (fun _ => true)
      finish S (List.replicate (S source).length true) [] v hsc hread hp
      (by simpa using hd) (by simp +contextual) (by simp)
    simpa [List.map_const', Function.comp_def] using hr
  | some result =>
    obtain ⟨n, r⟩ := result
    rw [h] at hd
    have hr := prefix_run p source counter again done remember read id (fun _ => true)
      finish S (List.replicate n true) (false :: r) v hsc hread hp
      hd (by simp +contextual) (by simp)
    have hn : n ≤ (S source).length := by
      have hl := congrArg List.length hd
      simp only [List.length_append, List.length_replicate, List.length_cons] at hl
      omega
    have hr' := Runs.weaken hr (m := (List.replicate n true).length + 1)
      (n := (S source).length + 1) (by simpa using Nat.succ_le_succ hn)
    simpa [List.map_const', Function.comp_def] using hr'

theorem writeUnary_run : TimeCompositionSpec.Scan.UnaryWriteRun := by
  intro K Λ σ inst p counter target start again done remember read S v hct hread hp hp'
  let R := Function.update S target (false :: S target)
  have h₁ : Runs p ⟨some start, v, S⟩ ⟨some again, v, R⟩ 1 :=
    Runs.one (by simp [hp, R])
  have h₂ := transfer_run (program := p) counter target again done remember read
    (fun _ => true) id R v hct hread hp'
  have hc : R counter = S counter := Function.update_of_ne hct _ _
  have ht : R target = false :: S target := Function.update_self _ _ _
  rw [hc, ht] at h₂
  have hstacks : Function.update (Function.update R counter []) target
      (((S counter).reverse.map ((fun _ => true) ∘ some)) ++ false :: S target) =
      Function.update (Function.update S counter []) target
        (TimeModelSpec.unary (S counter).length ++ S target) := by
    rw [Function.update_comm hct.symm, Function.update_idem]
    simp [List.map_const', Function.comp_def, TimeModelSpec.unary, List.append_assoc]
  rw [hstacks] at h₂
  simpa [Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using h₁.thenRun h₂

end StackScan

private def pushBudget {K Λ σ : Type} {Γ : K → Type} : Stmt Γ Λ σ → Nat
  | .push _ _ q => pushBudget q + 1
  | .pop _ _ q | .peek _ _ q | .load _ q => pushBudget q
  | .branch _ q r => max (pushBudget q) (pushBudget r)
  | .goto _ | .halt => 0

private theorem stepAux_length_le {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
    (stmt : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux stmt v S).stk k).length ≤ (S k).length + pushBudget stmt := by
  induction stmt generalizing v S with
  | push j f q ih =>
    simp only [stepAux, pushBudget]
    have h := ih v (Function.update S j (f v :: S j))
    by_cases hkj : k = j
    · subst k
      simp only [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne hkj] at h
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [stepAux, pushBudget]
    have h := ih (f v (S j).head?) (Function.update S j (S j).tail)
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self] at h
      exact h.trans (Nat.add_le_add_right (by cases S j <;> simp) _)
    · rwa [Function.update_of_ne hkj] at h
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    simp only [stepAux, pushBudget]
    cases hf : f v
    · exact (ihr _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihq _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto => simp [stepAux, pushBudget]
  | halt => simp [stepAux, pushBudget]

private theorem tm_length_le (tm : FinTM2) (P : Nat)
    (hP : ∀ l, pushBudget (tm.m l) ≤ P)
    (n : Nat) (a b : tm.Cfg) (h : (flip Option.bind tm.step)^[n] (some a) = some b) (k : tm.K) :
    (b.stk k).length ≤ (a.stk k).length + P * n := by
  induction n generalizing b with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst b
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    change ((flip Option.bind tm.step)^[n] (some a)).bind tm.step = some b at h
    cases he : (flip Option.bind tm.step)^[n] (some a) with
    | none => rw [he] at h; contradiction
    | some c =>
      rw [he] at h
      have hcb : tm.step c = some b := h
      have h₁ := ih c he
      have h₂ : (b.stk k).length ≤ (c.stk k).length + P := by
        obtain ⟨l, v, S⟩ := c
        cases l with
        | none => simp [FinTM2.step, step] at hcb
        | some l =>
          have hcb' : stepAux (tm.m l) v S = b := Option.some.inj hcb
          subst b
          exact (stepAux_length_le _ _ _ _).trans (Nat.add_le_add_left (hP l) _)
      rw [Nat.mul_succ]
      omega

private theorem cast_stack_length {K : Type} {Γ : K → Type} {k j : K}
    (h : j = k) (xs : List (Γ k)) :
    (Eq.mpr (congrArg (fun l => List (Γ l)) h) xs).length = xs.length := by
  subst j
  rfl

theorem polyTime_output_length : TimeCompositionSpec.OutputLength := by
  intro α β ea eb f hf
  obtain ⟨m, _⟩ := hf
  let : Fintype m.tm.Λ := m.tm.ΛFin
  let P := (Finset.univ : Finset m.tm.Λ).sup fun l => pushBudget (m.tm.m l)
  refine ⟨Polynomial.X + Polynomial.C P * m.time, fun a => ?_⟩
  have hP (l : m.tm.Λ) : pushBudget (m.tm.m l) ≤ P :=
    Finset.le_sup (f := fun l => pushBudget (m.tm.m l)) (Finset.mem_univ l)
  have ht := m.outputsFun a
  have h := tm_length_le m.tm P hP ht.steps _ _ ht.evals_in_steps m.tm.k₁
  have ho : ((haltList m.tm ((eb (f a)).map m.outputAlphabet.symm)).stk m.tm.k₁).length =
      (eb (f a)).length := by simp [haltList]
  have hi : ((initList m.tm ((ea a).map m.inputAlphabet.symm)).stk m.tm.k₁).length ≤ (ea a).length := by
    simp only [initList]
    split <;> rename_i hk
    · rw [cast_stack_length hk, List.length_map]
    · simp
  change ((haltList m.tm ((eb (f a)).map m.outputAlphabet.symm)).stk m.tm.k₁).length ≤
    ((initList m.tm ((ea a).map m.inputAlphabet.symm)).stk m.tm.k₁).length + P * ht.steps at h
  rw [ho] at h
  simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    using h.trans (Nat.add_le_add hi (Nat.mul_le_mul_left P ht.steps_le_m))

theorem polyTime_id : TimeCompositionSpec.Identity := by
  intro α ea
  exact ⟨idComputableInPolyTime ea, ⟨fun _ => inferInstanceAs (Fintype Bool)⟩⟩

/-- Compile a machine's instructions into a machine with extra stacks and control state.
The two stack laws express that those instructions see precisely the embedded stacks. -/
private structure MachineEmbedding {K Λ σ H L τ : Type} [DecidableEq K] [DecidableEq H]
    (Γ : K → Type) (Δ : H → Type) where
  key : K → H
  symbol : ∀ k, Γ k ≃ Δ (key k)
  label : Λ → L
  exit : Option L
  put : σ → τ
  get : τ → σ
  get_put : ∀ v, get (put v) = v
  embedStacks : (∀ k, List (Γ k)) → ∀ j, List (Δ j)
  stacks_apply : ∀ S k, embedStacks S (key k) = (S k).map (symbol k)
  stacks_update : ∀ S k w, embedStacks (Function.update S k w) =
    Function.update (embedStacks S) (key k) (w.map (symbol k))

namespace MachineEmbedding

variable {K Λ σ H L τ : Type} [DecidableEq K] [DecidableEq H]
variable {Γ : K → Type} {Δ : H → Type}
variable (e : MachineEmbedding (Λ := Λ) (σ := σ) (L := L) (τ := τ) Γ Δ)

private def labelOpt : Option Λ → Option L
  | some l => some (e.label l)
  | none => e.exit

private def cfg (c : Cfg Γ Λ σ) : Cfg Δ L τ :=
  ⟨e.labelOpt c.l, e.put c.var, e.embedStacks c.stk⟩

private def stmt : Stmt Γ Λ σ → Stmt Δ L τ
  | .push k f q => .push (e.key k) (e.symbol k ∘ f ∘ e.get) (stmt q)
  | .peek k f q => .peek (e.key k) (fun v b => e.put (f (e.get v) (b.map (e.symbol k).symm)))
      (stmt q)
  | .pop k f q => .pop (e.key k) (fun v b => e.put (f (e.get v) (b.map (e.symbol k).symm)))
      (stmt q)
  | .load f q => .load (e.put ∘ f ∘ e.get) (stmt q)
  | .branch f q r => .branch (f ∘ e.get) (stmt q) (stmt r)
  | .goto f => .goto (e.label ∘ f ∘ e.get)
  | .halt => e.exit.elim .halt (fun l => .goto fun _ => l)

private theorem read_symbol (S : ∀ k, List (Γ k)) (k : K) :
    (e.embedStacks S (e.key k)).head?.map (e.symbol k).symm = (S k).head? := by
  rw [e.stacks_apply]
  cases S k <;> simp

private theorem stepAux_stmt (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAux (e.stmt q) (e.put v) (e.embedStacks S) = e.cfg (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stmt, stepAux, Function.comp_apply, e.get_put]
    rw [e.stacks_apply S k, ← List.map_cons, ← e.stacks_update]
    exact ih _ _
  | peek k f q ih =>
    simpa only [stmt, stepAux, e.get_put, e.read_symbol] using ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [stmt, stepAux, e.get_put, e.read_symbol]
    rw [e.stacks_apply S k, ← List.map_tail, ← e.stacks_update]
    exact ih _ _
  | load f q ih => simpa only [stmt, stepAux, Function.comp_apply, e.get_put] using ih (f v) S
  | branch f q r ihq ihr =>
    simp only [stmt, stepAux, Function.comp_apply, e.get_put]
    cases f v
    · exact ihr _ _
    · exact ihq _ _
  | goto f => simp [stmt, cfg, labelOpt, e.get_put]
  | halt =>
    cases he : e.exit <;> simp [stmt, cfg, labelOpt, he]

private theorem step_stmt (p : Λ → Stmt Γ Λ σ) (p' : L → Stmt Δ L τ)
    (hp : ∀ l, p' (e.label l) = e.stmt (p l)) {a b : Cfg Γ Λ σ}
    (h : step p a = some b) : step p' (e.cfg a) = some (e.cfg b) := by
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none => simp at h
  | some l =>
    simp only [step, Option.some.injEq] at h
    subst b
    change some (stepAux (p' (e.label l)) (e.put v) (e.embedStacks S)) = _
    rw [hp, e.stepAux_stmt]

private theorem iterate_map {A B : Type} (f : A → Option A) (g : B → Option B)
    (embed : A → B) (hs : ∀ a b, f a = some b → g (embed a) = some (embed b))
    (n : Nat) {a b : A} (h : (flip Option.bind f)^[n] (some a) = some b) :
    (flip Option.bind g)^[n] (some (embed a)) = some (embed b) := by
  induction n generalizing b with
  | zero => simpa using congrArg (Option.map embed) h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    change ((flip Option.bind f)^[n] (some a)).bind f = some b at h
    change ((flip Option.bind g)^[n] (some (embed a))).bind g = some (embed b)
    cases hi : (flip Option.bind f)^[n] (some a) with
    | none => rw [hi] at h; contradiction
    | some c =>
      rw [hi] at h
      rw [ih hi]
      exact hs c b h

private theorem runs (p : Λ → Stmt Γ Λ σ) (p' : L → Stmt Δ L τ)
    (hp : ∀ l, p' (e.label l) = e.stmt (p l)) {a b : Cfg Γ Λ σ} {n : Nat}
    (h : StackScan.Runs p a b n) : StackScan.Runs p' (e.cfg a) (e.cfg b) n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, iterate_map _ _ _ (fun _ _ => e.step_stmt p p' hp) _ h.evals_in_steps⟩,
    h.steps_le_m⟩⟩

end MachineEmbedding

namespace Sequential

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

private abbrev Keys (a b : FinTM2) := a.K ⊕ (b.K ⊕ Unit)
private abbrev Labels (a b : FinTM2) := a.Λ ⊕ (b.Λ ⊕ Bool)
private abbrev Control (a b : FinTM2) := a.σ × b.σ × Option (a.Γ a.k₁)

private abbrev alphabet (a b : FinTM2) : Keys a b → Type
  | .inl k => a.Γ k
  | .inr (.inl k) => b.Γ k
  | .inr (.inr _) => a.Γ a.k₁

private abbrev firstKey {a b : FinTM2} (k : a.K) : Keys a b := .inl k
private abbrev secondKey {a b : FinTM2} (k : b.K) : Keys a b := .inr (.inl k)
private abbrev buffer {a b : FinTM2} : Keys a b := .inr (.inr ())
private abbrev firstLabel {a b : FinTM2} (l : a.Λ) : Labels a b := .inl l
private abbrev secondLabel {a b : FinTM2} (l : b.Λ) : Labels a b := .inr (.inl l)
private abbrev moveLabel {a b : FinTM2} (pass : Bool) : Labels a b := .inr (.inr pass)

private def firstStacks (a b : FinTM2) (S : ∀ k, List (a.Γ k)) :
    ∀ j, List (alphabet a b j)
  | .inl k => S k
  | .inr (.inl _) | .inr (.inr _) => []

private def secondStacks (a b : FinTM2) (S : ∀ k, List (b.Γ k)) :
    ∀ j, List (alphabet a b j)
  | .inr (.inl k) => S k
  | .inl _ | .inr (.inr _) => []

private def left (a b : FinTM2) :
    MachineEmbedding (Λ := a.Λ) (σ := a.σ) (L := Labels a b) (τ := Control a b)
      a.Γ (alphabet a b) where
  key := firstKey
  symbol k := Equiv.refl (a.Γ k)
  label := firstLabel
  exit := some (moveLabel false)
  put v := (v, b.initialState, none)
  get := Prod.fst
  get_put _ := rfl
  embedStacks := firstStacks a b
  stacks_apply := by
    intro S k
    change S k = (S k).map id
    simp only [List.map_id_fun, id_eq]
  stacks_update := by
    intro S k w
    funext j
    rcases j with j | (j | j)
    · by_cases h : j = k
      · subst j; simp [firstStacks]
      · have h' : firstKey (b := b) j ≠ firstKey k := fun e => h (Sum.inl.inj e)
        simp [firstStacks, Function.update_of_ne h, Function.update_of_ne h']
    · rfl
    · rfl

private def right (a b : FinTM2) :
    MachineEmbedding (Λ := b.Λ) (σ := b.σ) (L := Labels a b) (τ := Control a b)
      b.Γ (alphabet a b) where
  key := secondKey
  symbol k := Equiv.refl (b.Γ k)
  label := secondLabel
  exit := none
  put v := (a.initialState, v, none)
  get := fun v => v.2.1
  get_put _ := rfl
  embedStacks := secondStacks a b
  stacks_apply := by
    intro S k
    change S k = (S k).map id
    simp only [List.map_id_fun, id_eq]
  stacks_update := by
    intro S k w
    funext j
    rcases j with j | (j | j)
    · rfl
    · by_cases h : j = k
      · subst j; simp [secondStacks]
      · have h' : secondKey (a := a) j ≠ secondKey k := fun e =>
          h (Sum.inl.inj (Sum.inr.inj e))
        simp [secondStacks, Function.update_of_ne h, Function.update_of_ne h']
    · rfl

private def store (a b : FinTM2) (s : Option (a.Γ a.k₁)) : Control a b :=
  (a.initialState, b.initialState, s)

private def program (a b : FinTM2) (outA : a.Γ a.k₁ ≃ Bool) (inB : b.Γ b.k₀ ≃ Bool) :
    Labels a b → Stmt (alphabet a b) (Labels a b) (Control a b)
  | .inl l => (left a b).stmt (a.m l)
  | .inr (.inl l) => (right a b).stmt (b.m l)
  | .inr (.inr false) => StackScan.prefixStmt (firstKey a.k₁) buffer
      (moveLabel false) (moveLabel true) (store a b) (fun s => s.2.2)
      (fun _ => true) (fun x => x.getD (outA.symm false)) id
  | .inr (.inr true) => StackScan.prefixStmt buffer (secondKey b.k₀)
      (moveLabel true) (secondLabel b.main) (store a b) (fun s => s.2.2)
      (fun _ => true) (fun x => inB.symm (outA (x.getD (outA.symm false)))) id

private abbrev machine (a b : FinTM2) (outA : a.Γ a.k₁ ≃ Bool) (inB : b.Γ b.k₀ ≃ Bool) :
    FinTM2 := by
  letI : Fintype (a.Γ a.k₁) := Fintype.ofEquiv Bool outA.symm
  exact {
    K := Keys a b
    k₀ := firstKey a.k₀
    k₁ := secondKey b.k₁
    Γ := alphabet a b
    Λ := Labels a b
    main := firstLabel a.main
    σ := Control a b
    initialState := store a b none
    Γk₀Fin := a.Γk₀Fin
    m := program a b outA inB
  }

variable (a b : FinTM2) (outA : a.Γ a.k₁ ≃ Bool) (inB : b.Γ b.k₀ ≃ Bool)

private abbrev finiteAlphabet (ha : ∀ k, Fintype (a.Γ k)) (hb : ∀ k, Fintype (b.Γ k)) :
    ∀ k, Fintype ((machine a b outA inB).Γ k)
  | .inl k => ha k
  | .inr (.inl k) => hb k
  | .inr (.inr _) => ha a.k₁

private theorem init_eq (w : List (a.Γ a.k₀)) :
    initList (machine a b outA inB) w = (left a b).cfg (initList a w) := by
  change Cfg.mk _ _ _ = Cfg.mk _ _ _
  congr 1
  funext k
  rcases k with k | (k | k)
  · by_cases h : k = a.k₀
    · subst k
      simp [initList, machine, left, firstStacks]
    · simp [initList, machine, left, firstStacks, h]
  · rfl
  · rfl

private theorem halt_eq (w : List (b.Γ b.k₁)) :
    haltList (machine a b outA inB) w = (right a b).cfg (haltList b w) := by
  change Cfg.mk _ _ _ = Cfg.mk _ _ _
  congr 1
  funext k
  rcases k with k | (k | k)
  · rfl
  · by_cases h : k = b.k₁
    · subst k
      simp [haltList, machine, right, secondStacks]
    · have hn : secondKey (a := a) k ≠ secondKey b.k₁ := fun e =>
        h (Sum.inl.inj (Sum.inr.inj e))
      simp [haltList, machine, right, secondStacks, h, hn]
  · rfl

private def inTransit (pass : Bool) (leftWord reversed : List (a.Γ a.k₁)) :
    Cfg (alphabet a b) (Labels a b) (Control a b) :=
  ⟨some (moveLabel pass), store a b none,
    Function.update (firstStacks a b (haltList a leftWord).stk) buffer reversed⟩

private theorem left_halt_eq (w : List (a.Γ a.k₁)) :
    (left a b).cfg (haltList a w) = inTransit a b false w [] := by
  change Cfg.mk _ _ (firstStacks a b (haltList a w).stk) = Cfg.mk _ _
    (Function.update (firstStacks a b (haltList a w).stk) (buffer (a := a) (b := b)) [])
  congr 1
  exact (Function.update_eq_self buffer (firstStacks a b (haltList a w).stk)).symm

private theorem first_pass (w : List (a.Γ a.k₁)) :
    StackScan.Runs (program a b outA inB)
      (inTransit a b false w []) (inTransit a b true [] w.reverse) (w.length + 1) := by
  let wst := (inTransit a b false w []).stk
  have hs : wst (firstKey a.k₁) = w := by
    simp [wst, inTransit, firstStacks, haltList]
  have hr := StackScan.transfer_run (program := program a b outA inB)
    (firstKey a.k₁) buffer (moveLabel false) (moveLabel true)
    (store a b) (fun s => s.2.2) (fun x => x.getD (outA.symm false)) id
    wst (store a b none) (by intro h; cases h) (fun _ => rfl) rfl
  rw [hs] at hr
  have hm : (fun x => x.getD (outA.symm false)) ∘ some = id := rfl
  rw [hm, List.map_id_fun] at hr
  suffices hst :
      (inTransit a b true [] w.reverse).stk =
        Function.update (Function.update wst (firstKey a.k₁) []) buffer
          (w.reverse ++ wst buffer) by
    change StackScan.Runs _ _ ⟨some (moveLabel true), store a b none,
      (inTransit a b true [] w.reverse).stk⟩ _
    rw [hst]
    exact hr
  funext k
  rcases k with k | (k | k)
  · by_cases hk : k = a.k₁
    · subst k
      simp [inTransit, wst, firstStacks, haltList]
    · simp [inTransit, wst, firstStacks, haltList, hk]
  · rfl
  · cases k; simp [inTransit, wst]

private theorem second_pass (w : List (a.Γ a.k₁)) :
    StackScan.Runs (program a b outA inB) (inTransit a b true [] w.reverse)
      ((right a b).cfg (initList b (w.map (inB.symm ∘ outA)))) (w.length + 1) := by
  let wst := (inTransit a b true [] w.reverse).stk
  have hs : wst buffer = w.reverse := by simp [wst, inTransit]
  have hr := StackScan.transfer_run (program := program a b outA inB)
    buffer (secondKey b.k₀) (moveLabel true) (secondLabel b.main)
    (store a b) (fun s => s.2.2) (fun x => inB.symm (outA (x.getD (outA.symm false)))) id
    wst (store a b none) (by intro h; cases h) (fun _ => rfl) rfl
  rw [hs, List.reverse_reverse, List.length_reverse] at hr
  change StackScan.Runs _ _ (Cfg.mk _ _ _) _ at hr
  have hm : (fun x => inB.symm (outA (x.getD (outA.symm false)))) ∘ some =
      inB.symm ∘ outA := rfl
  rw [hm] at hr
  suffices hst :
      ((right a b).cfg (initList b (w.map (inB.symm ∘ outA)))).stk =
        Function.update (Function.update wst buffer []) (secondKey b.k₀)
          (w.map (inB.symm ∘ outA) ++ wst (secondKey b.k₀)) by
    change StackScan.Runs _ _ ⟨some (secondLabel b.main), store a b none,
      ((right a b).cfg (initList b (w.map (inB.symm ∘ outA)))).stk⟩ _
    rw [hst]
    exact hr
  funext k
  rcases k with k | (k | k)
  · by_cases hk : k = a.k₁
    · subst k
      simp [MachineEmbedding.cfg, right, secondStacks, wst, inTransit, firstStacks, haltList]
    · simp [MachineEmbedding.cfg, right, secondStacks, wst, inTransit, firstStacks, haltList, hk]
  · by_cases hk : k = b.k₀
    · subst k
      simp [MachineEmbedding.cfg, right, secondStacks, initList, wst, inTransit]
      rfl
    · simp [MachineEmbedding.cfg, right, secondStacks, initList, wst, inTransit, firstStacks, hk]
  · cases k
    simp [MachineEmbedding.cfg, right, secondStacks]

private theorem run {x : List (a.Γ a.k₀)} {y : List (a.Γ a.k₁)} {z : List (b.Γ b.k₁)} {m n : Nat}
    (ha : StackScan.Runs a.m (initList a x) (haltList a y) m)
    (hb : StackScan.Runs b.m (initList b (y.map (inB.symm ∘ outA))) (haltList b z) n) :
    StackScan.Runs (machine a b outA inB).m
      (initList (machine a b outA inB) x) (haltList (machine a b outA inB) z)
      (m + (y.length + 1) + (y.length + 1) + n) := by
  rw [init_eq, halt_eq]
  have h₁ := (left a b).runs a.m (program a b outA inB) (fun _ => rfl) ha
  rw [left_halt_eq] at h₁
  have h₂ := (right a b).runs b.m (program a b outA inB) (fun _ => rfl) hb
  exact ((h₁.thenRun (first_pass a b outA inB y)).thenRun (second_pass a b outA inB y)).thenRun h₂

end Sequential

private theorem nat_eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro a b h; simpa only [Polynomial.eval_add] using add_le_add (hp h) (hq h)
  | monomial n c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem PolyTime.comp : TimeCompositionSpec.Composition := by
  intro α β γ ea eb ec f g hf hg
  obtain ⟨q, hq⟩ := polyTime_output_length hf
  obtain ⟨m, ⟨hm⟩⟩ := hf
  obtain ⟨n, ⟨hn⟩⟩ := hg
  let tm := Sequential.machine m.tm n.tm m.outputAlphabet n.inputAlphabet
  let bound := m.time + (q + 1) + (q + 1) + n.time.comp q
  refine ⟨{
    tm := tm
    inputAlphabet := m.inputAlphabet
    outputAlphabet := n.outputAlphabet
    time := bound
    outputsFun := fun a => ?_
  }, ⟨Sequential.finiteAlphabet m.tm n.tm m.outputAlphabet n.inputAlphabet hm hn⟩⟩
  have ha : StackScan.Runs m.tm.m _ _ _ := ⟨m.outputsFun a⟩
  have hb : StackScan.Runs n.tm.m
      (initList n.tm (((eb (f a)).map m.outputAlphabet.symm).map
        (n.inputAlphabet.symm ∘ m.outputAlphabet)))
      (haltList n.tm ((ec (g (f a))).map n.outputAlphabet.symm))
      (n.time.eval (eb (f a)).length) := by
    have hmap : ((eb (f a)).map m.outputAlphabet.symm).map
        (n.inputAlphabet.symm ∘ m.outputAlphabet) = (eb (f a)).map n.inputAlphabet.symm := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]
    exact ⟨n.outputsFun (f a)⟩
  have hr := Sequential.run m.tm n.tm m.outputAlphabet n.inputAlphabet ha hb
  apply Classical.choice (hr.weaken ?_)
  simp only [bound, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp, List.length_map]
  exact add_le_add (add_le_add (add_le_add_right (Nat.succ_le_succ (hq a)) _)
    (Nat.succ_le_succ (hq a))) (nat_eval_mono n.time (hq a))

theorem ManyOneReduction.trans : TimeCompositionSpec.ReductionTransitivity := by
  intro A B C hAB hBC
  obtain ⟨f, hf, hAB⟩ := hAB
  obtain ⟨g, hg, hBC⟩ := hBC
  exact ⟨g ∘ f, PolyTime.comp hf hg, fun w => (hAB w).trans (hBC (f w))⟩

theorem ManyOneReduction.inP : TimeCompositionSpec.PullbackP := by
  intro A B hAB hB
  obtain ⟨f, hf, hAB⟩ := hAB
  obtain ⟨decide, hd, hB⟩ := hB
  exact ⟨decide ∘ f, PolyTime.comp hf hd, fun w => (hAB w).trans (hB (f w))⟩

theorem ManyOneReduction.npHard : TimeCompositionSpec.TransferNPHard := by
  intro A B hAB hA L hL
  exact ManyOneReduction.trans (hA L hL) hAB

end TopicsUA.CSP
