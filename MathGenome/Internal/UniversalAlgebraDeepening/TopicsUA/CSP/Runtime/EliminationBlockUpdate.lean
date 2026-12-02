import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.EliminationBlockUpdate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

namespace TopicsUA.CSP.Runtime.EliminationBlockSpec

deriving instance Fintype for Stack

instance {m : Nat} {K : Type} {Γ : K → Type} [∀ k, Fintype (Γ k)] (k : Stack K) :
    Fintype (Alphabet m Γ k) := by
  cases k <;> unfold Alphabet <;> infer_instance

end TopicsUA.CSP.Runtime.EliminationBlockSpec

namespace TopicsUA.CSP.Runtime.EliminationBlockUpdate

abbrev Word := List Bool
namespace Control

open Turing.TM2 (Stmt Cfg stepAux step)
open Turing.TM2.Stmt

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

abbrev Store (Γ : K → Type) (σ : Type) := σ × ((k : K) → List (Γ k))

def config {L : Type} (pc : Option L) (s : Store Γ σ) : Cfg Γ L σ :=
  ⟨pc, s.1, s.2⟩

abbrev Runs {L : Type} (p : L → Stmt Γ L σ) (a b : Cfg Γ L σ) (t : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (step p) a (some b) t)

theorem Runs.one {L : Type} {p : L → Stmt Γ L σ} {a b : Cfg Γ L σ}
    (h : step p a = some b) : Runs p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

theorem Runs.trans {L : Type} {p : L → Stmt Γ L σ} {a b c : Cfg Γ L σ}
    {m n : Nat} (h : Runs p a b m) (h' : Runs p b c n) : Runs p a c (m + n) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h h'⟩

theorem Runs.weaken {L : Type} {p : L → Stmt Γ L σ} {a b : Cfg Γ L σ}
    {m n : Nat} (h : Runs p a b m) (hn : m ≤ n) : Runs p a b n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans hn⟩⟩

/-- Rewrite gotos and replace the local halt by an optional return address. -/
def relocate {L J : Type} (f : L → J) (ret : Option J) :
    Stmt Γ L σ → Stmt Γ J σ
  | .push k g q => .push k g (relocate f ret q)
  | .peek k g q => .peek k g (relocate f ret q)
  | .pop k g q => .pop k g (relocate f ret q)
  | .load g q => .load g (relocate f ret q)
  | .branch g q r => .branch g (relocate f ret q) (relocate f ret r)
  | .goto g => .goto (f ∘ g)
  | .halt => ret.elim .halt (fun r => .goto fun _ => r)

def relocateCfg {L J : Type} (f : L → J) (ret : Option J)
    (s : Cfg Γ L σ) : Cfg Γ J σ :=
  ⟨(s.l.map f).or ret, s.var, s.stk⟩

private theorem relocate_aux {L J : Type} (f : L → J) (ret : Option J)
    (q : Stmt Γ L σ) (v : σ) (s : (k : K) → List (Γ k)) :
    stepAux (relocate f ret q) v s = relocateCfg f ret (stepAux q v s) := by
  induction q generalizing v s with
  | push k g q ih => exact ih _ _
  | peek k g q ih => exact ih _ _
  | pop k g q ih => exact ih _ _
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
    simp only [relocate, stepAux]
    cases g v with
    | false => exact ihr _ _
    | true => exact ihq _ _
  | goto g => rfl
  | halt => cases ret <;> rfl

private theorem relocate_step {L J : Type} (f : L → J) (ret : Option J)
    (p : L → Stmt Γ L σ) (q : J → Stmt Γ J σ)
    (hq : ∀ l, q (f l) = relocate f ret (p l)) {a b : Cfg Γ L σ}
    (h : step p a = some b) :
    step q (relocateCfg f ret a) = some (relocateCfg f ret b) := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => simp at h
  | some l =>
    simp only [step, Option.some.injEq] at h
    subst b
    simp [relocateCfg, step, hq, relocate_aux]

private theorem iterate_none {A : Type} (f : A → Option A) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [Function.iterate_succ_apply]

private theorem relocate_iterate {L J : Type} (f : L → J) (ret : Option J)
    (p : L → Stmt Γ L σ) (q : J → Stmt Γ J σ)
    (hq : ∀ l, q (f l) = relocate f ret (p l)) (n : Nat) {a b : Cfg Γ L σ}
    (h : (flip bind (step p))^[n] (some a) = some b) :
    (flip bind (step q))^[n] (some (relocateCfg f ret a)) = some (relocateCfg f ret b) := by
  induction n generalizing a with
  | zero =>
    have e : a = b := Option.some.inj h
    subst b
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind (step p))^[n] (step p a) = _ at h
    change (flip bind (step q))^[n] (step q (relocateCfg f ret a)) = _
    cases hs : step p a with
    | none => rw [hs, iterate_none] at h; contradiction
    | some c =>
      rw [hs] at h
      rw [relocate_step f ret p q hq hs]
      exact ih h

theorem Runs.relocate {L J : Type} (f : L → J) (ret : Option J)
    {p : L → Stmt Γ L σ} {q : J → Stmt Γ J σ}
    (hq : ∀ l, q (f l) = Control.relocate f ret (p l)) {a b : Cfg Γ L σ} {n : Nat}
    (h : Runs p a b n) : Runs q (relocateCfg f ret a) (relocateCfg f ret b) n := by
  obtain ⟨h⟩ := h
  exact ⟨⟨⟨h.steps, relocate_iterate f ret p q hq h.steps h.evals_in_steps⟩, h.steps_le_m⟩⟩

/-- Code with a finite set of local labels and one entry point. -/
structure Procedure (Γ : K → Type) (σ : Type) where
  Label : Type
  [fintype : Fintype Label]
  entry : Label
  code : Label → Stmt Γ Label σ

attribute [instance] Procedure.fintype

namespace Procedure

def Runs (p : Procedure Γ σ) (x y : Store Γ σ) (t : Nat) : Prop :=
  Control.Runs p.code (config (some p.entry) x) (config none y) t

/-- Execute a single straight-line statement that cannot jump to another label. -/
def atom (q : Stmt Γ Empty σ) : Procedure Γ σ where
  Label := Unit
  entry := ()
  code _ := relocate Empty.elim none q

theorem atom_runs (q : Stmt Γ Empty σ) {x y : Store Γ σ}
    (h : stepAux q x.1 x.2 = config none y) : (atom q).Runs x y 1 := by
  apply Control.Runs.one
  simp only [config, atom, step]
  rw [relocate_aux, h]
  rfl

/-- Thread the first halt to the entry of the second procedure. -/
def seq (p q : Procedure Γ σ) : Procedure Γ σ where
  Label := p.Label ⊕ q.Label
  entry := .inl p.entry
  code
    | .inl l => relocate Sum.inl (some (.inr q.entry)) (p.code l)
    | .inr l => relocate Sum.inr none (q.code l)

theorem seq_runs {p q : Procedure Γ σ} {x y z : Store Γ σ} {m n : Nat}
    (hp : p.Runs x y m) (hq : q.Runs y z n) : (seq p q).Runs x z (m + n) := by
  have a := Control.Runs.relocate Sum.inl (some (Sum.inr q.entry))
    (q := (seq p q).code) (fun _ => rfl) hp
  have b := Control.Runs.relocate Sum.inr none (q := (seq p q).code) (fun _ => rfl) hq
  exact a.trans b

/-- Choose between two procedures using the current finite registers. -/
def choose (test : σ → Bool) (p q : Procedure Γ σ) : Procedure Γ σ where
  Label := Option (p.Label ⊕ q.Label)
  entry := none
  code
    | none => branch test (goto fun _ => some (.inl p.entry))
        (goto fun _ => some (.inr q.entry))
    | some (.inl l) => relocate (some ∘ Sum.inl) none (p.code l)
    | some (.inr l) => relocate (some ∘ Sum.inr) none (q.code l)

theorem choose_true {test : σ → Bool} {p q : Procedure Γ σ} {x y : Store Γ σ} {n : Nat}
    (ht : test x.1 = true) (hp : p.Runs x y n) : (choose test p q).Runs x y (1 + n) := by
  have h := Control.Runs.relocate (some ∘ Sum.inl) none (q := (choose test p q).code)
    (fun _ => rfl) hp
  apply Control.Runs.trans _ h
  apply Control.Runs.one
  simp [choose, relocateCfg, config, ht]

theorem choose_false {test : σ → Bool} {p q : Procedure Γ σ} {x y : Store Γ σ} {n : Nat}
    (ht : test x.1 = false) (hq : q.Runs x y n) : (choose test p q).Runs x y (1 + n) := by
  have h := Control.Runs.relocate (some ∘ Sum.inr) none (q := (choose test p q).code)
    (fun _ => rfl) hq
  apply Control.Runs.trans _ h
  apply Control.Runs.one
  simp [choose, relocateCfg, config, ht]

/-- Execute a fixed finite list of procedures with the same store layout. -/
def sequence : List (Procedure Γ σ) → Procedure Γ σ
  | [] => atom halt
  | p :: ps => seq p (sequence ps)

/-- An exact store relation for the fixed control program. -/
inductive Chain : List (Procedure Γ σ) → Store Γ σ → Store Γ σ → Nat → Prop
  | nil (x : Store Γ σ) : Chain [] x x 0
  | cons {p ps x y z t u} : p.Runs x y t → Chain ps y z u → Chain (p :: ps) x z (t + u)

theorem sequence_runs {ps : List (Procedure Γ σ)} {x y : Store Γ σ} {t : Nat}
    (h : Chain ps x y t) : (sequence ps).Runs x y (t + 1) := by
  induction h with
  | nil =>
    exact atom_runs halt rfl
  | cons hp _ ih =>
    exact (seq_runs hp ih).weaken (Nat.add_assoc _ _ _).symm.le

end Procedure

namespace StackOps

/-- Drain one stack while preserving the surrounding registers and stacks. -/
def clear (k : K) : Procedure Γ (σ × Bool) where
  Label := Unit
  entry := ()
  code _ :=
    pop k (fun v o => (v.1, o.isSome))
      (branch Prod.snd (goto fun _ => ()) halt)

private def clearCfg (k : K) (pc : Option Unit) (v : σ) (b : Bool)
    (s : (k : K) → List (Γ k)) (xs : List (Γ k)) : Cfg Γ Unit (σ × Bool) :=
  ⟨pc, (v, b), Function.update s k xs⟩

theorem clear_runs (k : K) (v : σ) (b : Bool) (s : (k : K) → List (Γ k)) :
    (clear k).Runs ((v, b), s) ((v, false), Function.update s k []) ((s k).length + 1) := by
  suffices h : ∀ (xs : List (Γ k)) (b : Bool), Control.Runs (clear k).code
      (clearCfg k (some ()) v b s xs) (clearCfg k none v false s []) (xs.length + 1) by
    simpa [Procedure.Runs, clearCfg, config, clear] using h (s k) b
  intro xs b
  induction xs generalizing b with
  | nil => exact Control.Runs.one (by simp [clearCfg, clear, Function.update_idem])
  | cons x xs ih =>
    have hstep : step (clear k).code (clearCfg k (some ()) v b s (x :: xs)) =
        some (clearCfg k (some ()) v true s xs) := by
      simp [clearCfg, clear, Function.update_idem]
    exact ((Control.Runs.one hstep).trans (ih true)).weaken (by simp; omega)

/-- Pop a source stack one symbol at a time, translating each symbol and
pushing it onto a distinct destination stack. -/
def transfer (i j : K) (f : Γ i → Γ j) (fallback : Γ i) :
    Procedure Γ (σ × Option (Γ i)) where
  Label := Unit
  entry := ()
  code _ :=
    pop i (fun v o => (v.1, o))
      (branch (Option.isSome ∘ Prod.snd)
        (push j (fun v => f (v.2.getD fallback)) (goto fun _ => ())) halt)

private def transferCfg (i j : K) (pc : Option Unit) (v : σ) (b : Option (Γ i))
    (s : (k : K) → List (Γ k)) (xs : List (Γ i)) (ys : List (Γ j)) :
    Cfg Γ Unit (σ × Option (Γ i)) :=
  ⟨pc, (v, b), Function.update (Function.update s j ys) i xs⟩

theorem transfer_runs (i j : K) (hij : i ≠ j) (f : Γ i → Γ j) (fallback : Γ i)
    (v : σ) (b : Option (Γ i)) (s : (k : K) → List (Γ k)) :
    (transfer i j f fallback).Runs ((v, b), s)
      ((v, none), Function.update (Function.update s j (((s i).map f).reverse ++ s j)) i [])
      ((s i).length + 1) := by
  suffices h : ∀ (xs : List (Γ i)) (ys : List (Γ j)) (b : Option (Γ i)),
      Control.Runs (transfer i j f fallback).code
        (transferCfg i j (some ()) v b s xs ys)
        (transferCfg i j none v none s [] ((xs.map f).reverse ++ ys)) (xs.length + 1) by
    simpa [Procedure.Runs, transferCfg, config, transfer] using h (s i) (s j) b
  intro xs ys b
  induction xs generalizing ys b with
  | nil => exact Control.Runs.one (by simp [transferCfg, transfer, Function.update_idem])
  | cons x xs ih =>
    have hstep : step (transfer i j f fallback).code (transferCfg i j (some ()) v b s (x :: xs) ys) =
        some (transferCfg i j (some ()) v (some x) s xs (f x :: ys)) := by
      simp only [transferCfg, transfer, step, stepAux, Function.update_self, List.head?_cons,
        Option.isSome_some, Function.comp_apply, Bool.cond_true, List.tail_cons,
        Function.update_idem, Option.getD_some, Function.update_of_ne (Ne.symm hij)]
      rw [Function.update_comm hij, Function.update_idem]
    have hr := (Control.Runs.one hstep).trans (ih (f x :: ys) (some x))
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact hr.weaken (by simp; omega)

end StackOps
end Control

namespace TypedCall

open Turing.TM2 (Stmt Cfg stepAux step)

variable {K L A B σ τ ρ : Type} {Γ : K → Type} {Δ : L → Type}
variable (tape : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (tape k))
variable (regs : τ ≃ σ × ρ) (label : A → B) (ret : Option B)

/-- Use corresponding stacks in the caller, translating symbols and
updating only the subroutine's finite registers. -/
def relocate : Stmt Γ A σ → Stmt Δ B τ
  | .push k f q => .push (tape k) (fun v => symbol k (f (regs v).1))
      (relocate q)
  | .peek k f q => .peek (tape k)
      (fun v o => regs.symm (f (regs v).1 (o.map (symbol k).symm), (regs v).2)) (relocate q)
  | .pop k f q => .pop (tape k)
      (fun v o => regs.symm (f (regs v).1 (o.map (symbol k).symm), (regs v).2)) (relocate q)
  | .load f q => .load (fun v => regs.symm (f (regs v).1, (regs v).2)) (relocate q)
  | .branch f q r => .branch (f ∘ Prod.fst ∘ regs) (relocate q) (relocate r)
  | .goto f => .goto (label ∘ f ∘ Prod.fst ∘ regs)
  | .halt => ret.elim .halt (fun p => .goto fun _ => p)

/-- The private stacks hold the encoded local contents. All other stacks
and the caller's extra registers have their original values. -/
structure Matches (frame : (j : L) → List (Δ j)) (extra : ρ)
    (small : Cfg Γ A σ) (large : Cfg Δ B τ) : Prop where
  pc : large.l = (small.l.map label).or ret
  registers : regs large.var = (small.var, extra)
  privateStacks : ∀ k, large.stk (tape k) = (small.stk k).map (symbol k)
  publicStacks : ∀ j, (∀ k, tape k ≠ j) → large.stk j = frame j

variable [DecidableEq K] [DecidableEq L]

private theorem update_private {s : (k : K) → List (Γ k)} {t : (j : L) → List (Δ j)}
    (h : ∀ k, t (tape k) = (s k).map (symbol k)) (k : K) (w : List (Γ k)) :
    ∀ i, Function.update t (tape k) (w.map (symbol k)) (tape i) =
      (Function.update s k w i).map (symbol i) := by
  intro i
  by_cases he : i = k
  · subst i
    simp
  · rw [Function.update_of_ne (fun e => he (tape.injective e)), Function.update_of_ne he, h]

omit [DecidableEq K] in
private theorem update_public {frame t : (j : L) → List (Δ j)}
    (h : ∀ j, (∀ i, tape i ≠ j) → t j = frame j) (k : K) (w : List (Δ (tape k))) :
    ∀ j, (∀ i, tape i ≠ j) → Function.update t (tape k) w j = frame j := by
  intro j hj
  rw [Function.update_of_ne (Ne.symm (hj k)), h j hj]

private theorem decode_head {X Y : Type} (e : X ≃ Y) (xs : List X) :
    ((xs.map e).head?).map e.symm = xs.head? := by
  cases xs <;> simp

theorem stepAux_matches (q : Stmt Γ A σ) (frame t : (j : L) → List (Δ j))
    (s : (k : K) → List (Γ k)) (extra : ρ) (v : σ)
    (hs : ∀ k, t (tape k) = (s k).map (symbol k))
    (ht : ∀ j, (∀ k, tape k ≠ j) → t j = frame j) :
    Matches tape symbol regs label ret frame extra (stepAux q v s)
      (stepAux (relocate tape symbol regs label ret q) (regs.symm (v, extra)) t) := by
  induction q generalizing t s v with
  | push k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k]
    exact ih _ _ _ (update_private tape symbol hs k (f v :: s k)) (update_public tape ht k _)
  | peek k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k, decode_head]
    exact ih _ _ _ hs ht
  | pop k f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply, hs k, decode_head, ← List.map_tail]
    exact ih _ _ _ (update_private tape symbol hs k (s k).tail) (update_public tape ht k _)
  | load f q ih =>
    simp only [relocate, stepAux, Equiv.apply_symm_apply]
    exact ih _ _ _ hs ht
  | branch f q r ihq ihr =>
    simp only [relocate, stepAux, Function.comp_apply, Equiv.apply_symm_apply]
    cases f v with
    | false => exact ihr _ _ _ hs ht
    | true => exact ihq _ _ _ hs ht
  | goto f =>
    exact ⟨by simp [relocate, Function.comp_def], regs.apply_symm_apply _, hs, ht⟩
  | halt =>
    cases ret <;> exact ⟨rfl, regs.apply_symm_apply _, hs, ht⟩

theorem step_matches (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hs : step p a = some b) :
    ∃ b', step q a' = some b' ∧ Matches tape symbol regs label ret frame extra b b' := by
  rcases a with ⟨pc, v, s⟩
  rcases a' with ⟨pc', v', t⟩
  cases pc with
  | none => simp at hs
  | some pc =>
    have hp : pc' = some (label pc) := h.pc
    have hv : v' = regs.symm (v, extra) := regs.eq_symm_apply.mpr h.registers
    subst pc' v'
    simp only [step, Option.some.injEq] at hs
    subst b
    refine ⟨_, ?_, stepAux_matches tape symbol regs label ret _ _ _ _ _ _ h.privateStacks h.publicStacks⟩
    simp only [step, hq]

private theorem iterate_none {X : Type} (f : X → Option X) (n : Nat) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [Function.iterate_succ_apply]

private theorem iterate_matches (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l)) (n : Nat)
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hr : (flip bind (step p))^[n] (some a) = some b) :
    ∃ b', (flip bind (step q))^[n] (some a') = some b' ∧
      Matches tape symbol regs label ret frame extra b b' := by
  induction n generalizing a a' with
  | zero =>
    have he : a = b := Option.some.inj hr
    subst b
    exact ⟨a', rfl, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hr ⊢
    change (flip bind (step p))^[n] (step p a) = _ at hr
    cases hs : step p a with
    | none => rw [hs, iterate_none] at hr; contradiction
    | some c =>
      rw [hs] at hr
      obtain ⟨c', hc', hm⟩ := step_matches tape symbol regs label ret p q hq h hs
      change ∃ b', (flip bind (step q))^[n] (step q a') = some b' ∧ _
      rw [hc']
      exact ih hm hr

theorem runs (p : A → Stmt Γ A σ) (q : B → Stmt Δ B τ)
    (hq : ∀ l, q (label l) = relocate tape symbol regs label ret (p l))
    {frame : (j : L) → List (Δ j)} {extra : ρ} {a b : Cfg Γ A σ} {a' : Cfg Δ B τ} {n : Nat}
    (h : Matches tape symbol regs label ret frame extra a a')
    (hr : Nonempty (StateTransition.EvalsToInTime (step p) a (some b) n)) :
    ∃ b', Matches tape symbol regs label ret frame extra b b' ∧
      Nonempty (StateTransition.EvalsToInTime (step q) a' (some b') n) := by
  obtain ⟨hr⟩ := hr
  obtain ⟨b', hb', hm⟩ := iterate_matches tape symbol regs label ret p q hq hr.steps h hr.evals_in_steps
  exact ⟨b', hm, ⟨⟨⟨hr.steps, hb'⟩, hr.steps_le_m⟩⟩⟩

/-- Insert a local store into a larger one, leaving all the other stacks
in the caller's frame. This is a description of configurations. -/
noncomputable def install (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k))
    (j : L) : List (Δ j) := by
  classical
  exact if h : ∃ k, tape k = j then h.choose_spec ▸ (s h.choose).map (symbol h.choose)
    else frame j

omit [DecidableEq K] [DecidableEq L] in
@[simp] theorem install_on (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k)) (k : K) :
    install tape symbol frame s (tape k) = (s k).map (symbol k) := by
  classical
  have h : ∃ i, tape i = tape k := ⟨k, rfl⟩
  unfold install
  rw [dite_eq_left h]
  have aux (i : K) (hi : tape i = tape k) :
      hi ▸ (s i).map (symbol i) = (s k).map (symbol k) := by
    have he : i = k := tape.injective hi
    subst i
    rfl
  exact aux h.choose h.choose_spec

omit [DecidableEq K] [DecidableEq L] in
theorem install_off (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k)) {j : L}
    (h : ∀ k, tape k ≠ j) :
    install tape symbol frame s j = frame j := by
  classical
  unfold install
  rw [dite_eq_right (fun ⟨k, hk⟩ => h k hk)]

omit [DecidableEq K] [DecidableEq L] in
theorem install_same (frame : (j : L) → List (Δ j)) (s : (k : K) → List (Γ k))
    (h : ∀ k, frame (tape k) = (s k).map (symbol k)) :
    install tape symbol frame s = frame := by
  funext j
  by_cases hj : ∃ k, tape k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [install_on, h]
  · exact install_off tape symbol frame s (fun k hk => hj ⟨k, hk⟩)

/-- A lifted procedure can be used in the same sequence or loop as the
caller. Its finite labels are the original procedure's labels. -/
def procedure (p : Control.Procedure Γ σ) : Control.Procedure Δ τ where
  Label := p.Label
  entry := p.entry
  code l := relocate tape symbol regs id none (p.code l)

omit [DecidableEq K] [DecidableEq L] in
private theorem relocate_exists_unique (frame : (j : L) → List (Δ j)) (extra : ρ)
    {p : Control.Procedure Γ σ} {q : Control.Procedure Δ τ} (f : p.Label → q.Label) (ret : Option q.Label)
    (small : Cfg Γ p.Label σ) (large : Cfg Δ q.Label τ)
    (h : Matches tape symbol regs f ret frame extra small large) :
    large = ⟨(small.l.map f).or ret, regs.symm (small.var, extra),
      install tape symbol frame small.stk⟩ := by
  have hs : large.stk = install tape symbol frame small.stk := by
    funext j
    by_cases hj : ∃ k, tape k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [install_on, h.privateStacks]
    · rw [install_off _ _ _ _ (fun k hk => hj ⟨k, hk⟩),
        h.publicStacks _ (fun k hk => hj ⟨k, hk⟩)]
  cases large
  simp only [Cfg.mk.injEq]
  exact ⟨h.pc, regs.eq_symm_apply.mpr h.registers, hs⟩

/-- Executing the lifted procedure has the same time bound and preserves the
caller's larger frame. -/
theorem procedure_runs (p : Control.Procedure Γ σ) (frame : (j : L) → List (Δ j))
    (extra : ρ) {a b : Control.Store Γ σ} {n : Nat} (h : p.Runs a b n) :
    (procedure tape symbol regs p).Runs
      (regs.symm (a.1, extra), install tape symbol frame a.2)
      (regs.symm (b.1, extra), install tape symbol frame b.2) n := by
  let q := procedure tape symbol regs p
  let a' : Cfg Δ q.Label τ := Control.config (some q.entry)
    (regs.symm (a.1, extra), install tape symbol frame a.2)
  have hm : Matches tape symbol regs id none frame extra
      (Control.config (some p.entry) a) a' := by
    exact ⟨rfl, regs.apply_symm_apply _, install_on tape symbol frame a.2,
      fun _ hk => install_off tape symbol frame a.2 hk⟩
  obtain ⟨b', hb, hrun⟩ := runs tape symbol regs id none p.code q.code (fun _ => rfl) hm h
  have he := relocate_exists_unique tape symbol regs frame extra (p := p) (q := q) id none _ _ hb
  subst b'
  exact hrun

end TypedCall
namespace Control.StackOps

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

private def swapRegisters (A B : Type) :
    ((σ × Option B) × Option A) ≃ (((σ × Option A) × Option B) × Unit) where
  toFun v := (((v.1.1, v.2), v.1.2), ())
  invFun v := ((v.1.1.1, v.1.2), v.1.1.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; cases v.2; rfl

private def sameSymbol (k : K) : Γ k ≃ Γ ((Function.Embedding.refl K) k) :=
  Equiv.refl _

omit [DecidableEq K] in
private theorem install_refl (s t : (k : K) → List (Γ k)) :
    TypedCall.install (Function.Embedding.refl K) sameSymbol s t = t := by
  funext k
  have h := TypedCall.install_on (Function.Embedding.refl K) sameSymbol s t k
  change TypedCall.install (Function.Embedding.refl K) sameSymbol s t k = (t k).map id at h
  simpa only [List.map_id_fun, id_eq] using h

/-- Transfer through an initially empty temporary stack, preserving the
original order and converting one symbol at a time. -/
def transferForward (i t o : K) (f : Γ i → Γ o) (e : Γ t ≃ Γ o)
    (a : Γ i) (b : Γ t) : Procedure Γ ((σ × Option (Γ t)) × Option (Γ i)) :=
  (transfer i t (e.symm ∘ f) a).seq <|
    TypedCall.procedure (Function.Embedding.refl K) sameSymbol (swapRegisters _ _)
      (transfer t o e b)

theorem transferForward_runs (i t o : K) (hit : i ≠ t) (hio : i ≠ o) (hto : t ≠ o)
    (f : Γ i → Γ o) (e : Γ t ≃ Γ o) (a : Γ i) (b : Γ t)
    (v : σ) (x : Option (Γ t)) (y : Option (Γ i))
    (s : (k : K) → List (Γ k)) (clean : s t = []) :
    (transferForward i t o f e a b).Runs (((v, x), y), s)
      (((v, none), none), Function.update (Function.update s o ((s i).map f ++ s o)) i [])
      (2 * (s i).length + 2) := by
  let mid := Function.update (Function.update s t (((s i).map (e.symm ∘ f)).reverse)) i []
  have ha := transfer_runs i t hit (e.symm ∘ f) a (v, x) y s
  rw [clean, List.append_nil] at ha
  change (transfer i t (e.symm ∘ f) a).Runs _ (((v, x), none), mid) _ at ha
  have hb := transfer_runs t o hto e b (v, (none : Option (Γ i))) x mid
  have hl := TypedCall.procedure_runs (Function.Embedding.refl K) (sameSymbol (Γ := Γ))
    (swapRegisters (σ := σ) (Γ i) (Γ t)) (transfer t o e b) mid () hb
  simp only [install_refl] at hl
  have hm : mid t = ((s i).map (e.symm ∘ f)).reverse := by
    simp [mid, Function.update_of_ne (Ne.symm hit)]
  have ho : mid o = s o := by
    simp [mid, Function.update_of_ne (Ne.symm hio), Function.update_of_ne (Ne.symm hto)]
  have hl' := Procedure.seq_runs ha hl
  change (transferForward i t o f e a b).Runs _ (((v, none), none), _) _ at hl'
  have he : ((mid t).map e).reverse ++ mid o = (s i).map f ++ s o := by
    rw [hm, ho, List.map_reverse, List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  rw [he] at hl'
  have hh : Function.update (Function.update mid o ((s i).map f ++ s o)) t [] =
      Function.update (Function.update s o ((s i).map f ++ s o)) i [] := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [mid, Function.update_of_ne hit, Function.update_of_ne hio]
    · by_cases ht : k = t
      · subst k
        simp [clean, Function.update_of_ne (Ne.symm hit), Function.update_of_ne hto]
      · by_cases ho' : k = o
        · subst k
          simp [Function.update_of_ne (Ne.symm hto), Function.update_of_ne (Ne.symm hio)]
        · simp [mid, Function.update_of_ne hi, Function.update_of_ne ht, Function.update_of_ne ho']
  rw [hh] at hl'
  rw [hm, List.length_reverse, List.length_map] at hl'
  simpa only [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hl'


end Control.StackOps

namespace TapeGrowth

open Turing.TM2

variable {K L σ : Type} {Γ : K → Type}

/-- Upper bound on the number of pushes within one TM2 statement. -/
def pushBudget : Stmt Γ L σ → Nat
  | .push _ _ q => pushBudget q + 1
  | .peek _ _ q => pushBudget q
  | .pop _ _ q => pushBudget q
  | .load _ q => pushBudget q
  | .branch _ q r => max (pushBudget q) (pushBudget r)
  | .goto _ | .halt => 0

variable [DecidableEq K]

theorem length_stepAux (q : Stmt Γ L σ) (v : σ) (s : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v s).stk k).length ≤ (s k).length + pushBudget q := by
  induction q generalizing s v with
  | push j f q ih =>
    simp only [stepAux, pushBudget]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst j
      simp only [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [stepAux, pushBudget]
    apply (ih _ _).trans
    apply Nat.add_le_add_right
    by_cases h : k = j
    · subst j
      simp only [Function.update_self]
      simp
    · rw [Function.update_of_ne h]
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases h : f v
    · simp only [stepAux, h, pushBudget]
      exact (ihr _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [stepAux, h, pushBudget]
      exact (ihq _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [pushBudget]
  | halt => simp [pushBudget]

theorem length_step (p : L → Stmt Γ L σ) (B : Nat) (hp : ∀ l, pushBudget (p l) ≤ B)
    {a b : Cfg Γ L σ} (hs : step p a = some b) (k : K) :
    (b.stk k).length ≤ (a.stk k).length + B := by
  rcases a with ⟨l, v, s⟩
  cases l with
  | none => simp at hs
  | some l =>
    simp only [step, Option.some.injEq] at hs
    subst b
    exact (length_stepAux (p l) v s k).trans (Nat.add_le_add_left (hp l) _)

private theorem iterate_empty {α : Type} (f : α → Option α) (n : Nat) :
    (flip bind f)^[n] (none : Option α) = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih

theorem length_run (p : L → Stmt Γ L σ) (B : Nat) (hp : ∀ l, pushBudget (p l) ≤ B)
    {a b : Cfg Γ L σ} {n : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) n)
    (k : K) : (b.stk k).length ≤ (a.stk k).length + h.steps * B := by
  have aux (t : Nat) {a b : Cfg Γ L σ}
      (ht : (flip bind (step p))^[t] (some a) = some b) :
      (b.stk k).length ≤ (a.stk k).length + t * B := by
    induction t generalizing a with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at ht
      subst b
      simp
    | succ t ih =>
      rw [Function.iterate_succ_apply] at ht
      change (flip bind (step p))^[t] (step p a) = _ at ht
      cases hs : step p a with
      | none => rw [hs, iterate_empty] at ht; contradiction
      | some c =>
        rw [hs] at ht
        have hc := length_step p B hp hs k
        have hb := ih ht
        rw [Nat.succ_mul]
        omega
  exact aux h.steps h.evals_in_steps

/-- Every finite label set bounds the number of pushes in any transition. -/
def machineBudget [Fintype L] (p : L → Stmt Γ L σ) : Nat :=
  Finset.univ.sup (fun l => pushBudget (p l))

/-- One stack gains at most a constant number of cells per TM2 transition.
In particular, a time bound on a parser also bounds its leftover junk on
rejection, allowing a separate certified cleanup. -/
theorem length_run_of_time [Fintype L] (p : L → Stmt Γ L σ)
    {a b : Cfg Γ L σ} {n : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) n)
    (k : K) : (b.stk k).length ≤ (a.stk k).length + n * machineBudget p := by
  apply (length_run p (machineBudget p) (fun l => Finset.le_sup (f := fun i => pushBudget (p i))
    (Finset.mem_univ l)) h k).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _

end TapeGrowth

namespace TypedCall

variable {K L σ τ ρ : Type} {Γ : K → Type} {Δ : L → Type}
variable [DecidableEq K] [DecidableEq L]

/-- Lift a run to concrete caller stores given the tape correspondence at
its endpoints and the frame condition on the untouched tapes. -/
theorem procedure_frame_runs (tape : K ↪ L) (symbol : ∀ k, Γ k ≃ Δ (tape k))
    (regs : τ ≃ σ × ρ) (p : Control.Procedure Γ σ)
    {a b : Control.Store Γ σ} {x y : Control.Store Δ τ} {extra : ρ} {n : Nat}
    (ha : regs x.1 = (a.1, extra)) (hb : regs y.1 = (b.1, extra))
    (hi : ∀ k, x.2 (tape k) = (a.2 k).map (symbol k))
    (ho : ∀ k, y.2 (tape k) = (b.2 k).map (symbol k))
    (hf : ∀ j, (∀ k, tape k ≠ j) → y.2 j = x.2 j)
    (h : p.Runs a b n) :
    (procedure tape symbol regs p).Runs x y n := by
  have hr := procedure_runs tape symbol regs p x.2 extra h
  rw [install_same tape symbol x.2 a.2 hi, ← regs.eq_symm_apply.mpr ha,
    ← regs.eq_symm_apply.mpr hb] at hr
  have hs : install tape symbol x.2 b.2 = y.2 := by
    funext j
    by_cases hj : ∃ k, tape k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [install_on, ho]
    · have hkj : ∀ k, tape k ≠ j := fun k hkj => hj ⟨k, hkj⟩
      rw [install_off tape symbol _ _ hkj, hf j hkj]
  rw [hs] at hr
  exact hr

end TypedCall

namespace Control.StackOps

variable {K σ : Type} [DecidableEq K] {Γ : K → Type}

/-- Drain the listed stacks. Each stack contributes its initial length
and one transition for the final empty pop. -/
def clearMany (keys : List K) : Procedure Γ (σ × Bool) :=
  Procedure.sequence (keys.map clear)

private def without (keys : List K) (s : (k : K) → List (Γ k)) :
    (k : K) → List (Γ k) := fun k => if k ∈ keys then [] else s k

private theorem without_cons (k : K) (keys : List K) (s : (k : K) → List (Γ k)) :
    without keys (Function.update s k []) = without (k :: keys) s := by
  funext j
  by_cases hj : j ∈ keys
  · simp [without, hj]
  · by_cases he : j = k
    · subst j
      simp [without]
    · simp [without, hj, he]

private theorem clear_chain (keys : List K) (hn : keys.Nodup)
    (v : σ) (b : Bool) (s : (k : K) → List (Γ k)) :
    Procedure.Chain (keys.map (clear (Γ := Γ) (σ := σ)))
      ((v, b), s) ((v, if keys.isEmpty then b else false), without keys s)
      ((keys.map fun k => (s k).length + 1).sum) := by
  induction keys generalizing s b with
  | nil =>
    have hs : without [] s = s := by funext j; simp [without]
    simpa [hs] using Procedure.Chain.nil ((v, b), s)
  | cons k keys ih =>
    obtain ⟨hnk, hns⟩ := List.nodup_cons.mp hn
    have ha := clear_runs k v b s
    have hb := ih hns false (Function.update s k [])
    have he : keys.map (fun j => (Function.update s k [] j).length + 1) =
        keys.map (fun j => (s j).length + 1) := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ k := by intro h; exact hnk (h ▸ hj)
      rw [Function.update_of_ne hne]
    rw [he, without_cons] at hb
    simpa using Procedure.Chain.cons ha hb

theorem clearMany_runs (keys : List K) (hn : keys.Nodup)
    (v : σ) (b : Bool) (s : (k : K) → List (Γ k)) :
    (clearMany keys).Runs ((v, b), s)
      ((v, if keys.isEmpty then b else false), fun k => if k ∈ keys then [] else s k)
      ((keys.map fun k => (s k).length + 1).sum + 1) :=
  Procedure.sequence_runs (clear_chain keys hn v b s)

end Control.StackOps

namespace TapeGrowth

open Turing.TM2

variable {K L σ : Type} {Γ : K → Type} [DecidableEq K]

/-- A configuration reached before an observed halt has used no more steps
than the halting run, since the transition is undefined at a halt. -/
theorem reached_le_halt (p : L → Stmt Γ L σ)
    {a b c : Cfg Γ L σ} {n t : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) t)
    (halted : b.l = none) (reached : (flip bind (step p))^[n] (some a) = some c) :
    n ≤ h.steps := by
  by_contra hlt
  have hnone : step p b = none := by
    rcases b with ⟨pc, v, tapes⟩
    change pc = none at halted
    subst pc
    rfl
  rw [show n = ((n - h.steps - 1) + 1) + h.steps by omega,
    Function.iterate_add_apply, h.evals_in_steps, Function.iterate_succ_apply] at reached
  change (flip bind (step p))^[n - h.steps - 1] (step p b) = some c at reached
  rw [hnone, iterate_empty] at reached
  contradiction

theorem length_reached_of_time [Fintype L] (p : L → Stmt Γ L σ)
    {a b c : Cfg Γ L σ} {n t : Nat} (h : StateTransition.EvalsToInTime (step p) a (some b) t)
    (halted : b.l = none) (reached : (flip bind (step p))^[n] (some a) = some c) (k : K) :
    (c.stk k).length ≤ (a.stk k).length + t * machineBudget p :=
  length_run_of_time p ⟨⟨n, reached⟩, (reached_le_halt p h halted reached).trans h.steps_le_m⟩ k

end TapeGrowth

namespace TypedCall

variable {K σ τ : Type} [DecidableEq K] {Γ : K → Type}

private def unitRegs (e : τ ≃ σ) : τ ≃ σ × Unit where
  toFun v := (e v, ())
  invFun v := e.symm v.1
  left_inv := e.symm_apply_apply
  right_inv := by rintro ⟨v, ⟨⟩⟩; simp

private def onIdentity (k : K) : Γ k ≃ Γ ((Function.Embedding.refl K) k) :=
  Equiv.refl _

/-- Change the finite register representation without changing any tape. -/
def repack (e : τ ≃ σ) (p : Control.Procedure Γ σ) : Control.Procedure Γ τ :=
  procedure (Function.Embedding.refl K) onIdentity (unitRegs e) p

theorem repack_runs (e : τ ≃ σ) (p : Control.Procedure Γ σ)
    {x y : Control.Store Γ τ} {n : Nat}
    (h : p.Runs (e x.1, x.2) (e y.1, y.2) n) :
    (repack e p).Runs x y n := by
  apply procedure_frame_runs (Function.Embedding.refl K) onIdentity (unitRegs e) p
    (extra := ()) (a := (e x.1, x.2)) (b := (e y.1, y.2)) rfl rfl
  · intro k
    change x.2 k = (x.2 k).map id
    simp
  · intro k
    change y.2 k = (y.2 k).map id
    simp
  · intro k hk
    exact (hk k rfl).elim
  · exact h

end TypedCall
namespace ScalarCells

/-- The dictionary index lies in finite control. For fixed m there is a
separate table for every allowed prime, including primes of empty blocks. -/
def PrimeCode (m : Nat) := {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1}

instance (m : Nat) : Fintype (PrimeCode m) :=
  inferInstanceAs (Fintype {p : Fin m // p.val.Prime ∧ p.val ∣ m - 1})


inductive Op
  | add | sub | mul | div
  deriving DecidableEq

instance : Fintype Op := ⟨{.add, .sub, .mul, .div}, by intro op; cases op <;> simp⟩

def Op.eval {p : Nat} [Fact p.Prime] (op : Op) (a b : ZMod p) : ZMod p :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b

def encodeScalar {m : Nat} (p : PrimeCode m) (a : ZMod p.val.val) : Fin m := by
  haveI : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  exact ⟨a.val, (ZMod.val_lt a).trans p.val.isLt⟩

def table {m : Nat} (p : PrimeCode m) (op : Op) (a b : Fin m) : Fin m :=
  letI : Fact p.val.val.Prime := ⟨p.property.1⟩
  encodeScalar p (op.eval (a.val : ZMod p.val.val) (b.val : ZMod p.val.val))

theorem table_exact {m : Nat} (p : PrimeCode m) (op : Op) (a b : ZMod p.val.val) :
    letI : Fact p.val.val.Prime := ⟨p.property.1⟩
    table p op (encodeScalar p a) (encodeScalar p b) = encodeScalar p (op.eval a b) := by
  have : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  simp [table, encodeScalar]


end ScalarCells


namespace DotProduct

open ScalarCells

variable {m : Nat}


def value (p : PrimeCode m) (as bs : List (ZMod p.val.val)) : ZMod p.val.val :=
  (as.zipWith (· * ·) bs).sum

private theorem zipWith_map_same {ι A B C : Type*} (xs : List ι) (a : ι → A)
    (b : ι → B) (f : A → B → C) :
    (xs.map a).zipWith f (xs.map b) = xs.map (fun i => f (a i) (b i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [ih]

theorem value_ofFn (p : PrimeCode m) {n : Nat} (a b : Fin n → ZMod p.val.val) :
    value p (List.ofFn a) (List.ofFn b) = ∑ i, a i * b i := by
  unfold value
  rw [List.ofFn_eq_map (f := a), List.ofFn_eq_map (f := b), zipWith_map_same, ← List.ofFn_eq_map]
  exact List.sum_ofFn


end DotProduct

namespace RankOne

open ScalarCells

/-- Retained columns are contracted by the pivot. The offset is augmented,
and the pivot and other nonfree columns are filled with zeros. -/
inductive Mode
  | augment | contract | erase
  deriving DecidableEq

instance : Fintype Mode :=
  ⟨{.augment, .contract, .erase}, by intro mode; cases mode <;> simp⟩

variable {m : Nat}

def Mode.eval (mode : Mode) (p : PrimeCode m) (factor x y : ZMod p.val.val) :
    ZMod p.val.val :=
  match mode with
  | .augment => x + factor * y
  | .contract => x - factor * y
  | .erase => 0

def Mode.evalCell (mode : Mode) (p : PrimeCode m) (factor x y : Fin m) : Fin m :=
  match mode with
  | .augment => table p .add x (table p .mul factor y)
  | .contract => table p .sub x (table p .mul factor y)
  | .erase => encodeScalar p 0

theorem Mode.evalCell_exact (mode : Mode) (p : PrimeCode m)
    (factor x y : ZMod p.val.val) :
    mode.evalCell p (encodeScalar p factor) (encodeScalar p x) (encodeScalar p y) =
      encodeScalar p (mode.eval p factor x y) := by
  cases mode <;> simp [Mode.evalCell, Mode.eval, table_exact, Op.eval]

theorem eval_ofFn (p : PrimeCode m) (mode : Mode) (factor : ZMod p.val.val)
    {n : Nat} (a b : Fin n → ZMod p.val.val) :
    (List.ofFn a).zipWith (mode.eval p factor) (List.ofFn b) =
      List.ofFn (fun i => mode.eval p factor (a i) (b i)) := by
  rw [List.ofFn_eq_map (f := a), List.ofFn_eq_map (f := b), List.ofFn_eq_map]
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => simp [ih]

end RankOne

namespace PivotScan

open ScalarCells
open Turing.TM2.Stmt

inductive Stack
  | cells | moved | index
  deriving DecidableEq

instance : Fintype Stack := ⟨{.cells, .moved, .index}, by intro k; cases k <;> simp⟩

inductive Label
  | seek | restore
  deriving DecidableEq

instance : Fintype Label := ⟨{.seek, .restore}, by intro l; cases l <;> simp⟩

abbrev Cell (m : Nat) := Bool × Fin m
abbrev Registers (m : Nat) := Option (Fin m) × Option (Cell m)
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (fun _ : Stack => Cell m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (fun _ : Stack => Cell m) Label (Registers m)

variable {m : Nat}

def encodeCell (p : PrimeCode m) (a : Bool × ZMod p.val.val) : Cell m :=
  (a.1, encodeScalar p a.2)

def eligible (p : PrimeCode m) (a : Bool × ZMod p.val.val) : Bool :=
  a.1 && (a.2 != 0)

private def eligibleCell (p : PrimeCode m) (a : Cell m) : Bool :=
  a.1 && (a.2 != encodeScalar p 0)

private theorem eligibleCell_exact (p : PrimeCode m) (a : Bool × ZMod p.val.val) :
    eligibleCell p (encodeCell p a) = eligible p a := by
  have : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  have hinj : Function.Injective (encodeScalar p) := by
    intro x y h
    apply ZMod.val_injective p.val.val
    exact congrArg Fin.val h
  apply Bool.eq_iff_iff.mpr
  simp [eligibleCell, encodeCell, eligible, hinj.eq_iff]

private def clear (q : Stmt m) : Stmt m :=
  load (fun (found, _) => (found, none)) q

private def capture (_ : Registers m) (x : Option (Cell m)) : Registers m := (none, x)

private def put (p : PrimeCode m) (k : Stack) (q : Stmt m) : Stmt m :=
  push k (fun (_, cell) => cell.getD (false, encodeScalar p 0)) q

/-- The cursor selects the first live nonzero coefficient and keeps its
ordinal as a unary stack. The scanned cells are restored before returning. -/
def program (p : PrimeCode m) : Label → Stmt m
  | .seek =>
    peek .cells capture <|
      branch (fun (_, cell) => cell.isNone)
        (clear (goto fun _ => .restore))
        (branch (fun (_, cell) => (cell.map (eligibleCell p)).getD false)
          (load (fun (_, cell) => (cell.map Prod.snd, none)) (goto fun _ => .restore))
          (pop .cells capture <| put p .moved <|
            push .index (fun _ => (false, encodeScalar p 0)) <| clear (goto fun _ => .seek)))
  | .restore =>
    pop .moved (fun (found, _) x => (found, x)) <|
      branch (fun (_, cell) => cell.isSome)
        (put p .cells (clear (goto fun _ => .restore))) (clear halt)

def tapes (cells moved index : List (Cell m)) : Stack → List (Cell m)
  | .cells => cells
  | .moved => moved
  | .index => index

@[simp] private theorem tapes_cells (xs ys zs : List (Cell m)) : tapes xs ys zs .cells = xs := rfl
@[simp] private theorem tapes_moved (xs ys zs : List (Cell m)) : tapes xs ys zs .moved = ys := rfl
@[simp] private theorem tapes_index (xs ys zs : List (Cell m)) : tapes xs ys zs .index = zs := rfl

@[simp] private theorem set_cells (xs ys zs v : List (Cell m)) :
    Function.update (tapes xs ys zs) Stack.cells v = tapes v ys zs := by
  funext k
  cases k <;> rfl

@[simp] private theorem set_moved (xs ys zs v : List (Cell m)) :
    Function.update (tapes xs ys zs) Stack.moved v = tapes xs v zs := by
  funext k
  cases k <;> rfl

@[simp] private theorem set_index (xs ys zs v : List (Cell m)) :
    Function.update (tapes xs ys zs) Stack.index v = tapes xs ys v := by
  funext k
  cases k <;> rfl

def cfg (p : PrimeCode m) (label : Option Label) (found : Option (ZMod p.val.val))
    (xs ys : List (Bool × ZMod p.val.val)) (k : Nat) : Cfg m :=
  ⟨label, (found.map (encodeScalar p), none),
    tapes (xs.map (encodeCell p)) (ys.map (encodeCell p))
      (List.replicate k (false, encodeScalar p 0))⟩

abbrev Runs (p : PrimeCode m) (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step (program p)) a (some b) n)

private theorem next {p : PrimeCode m} {a b c : Cfg m} {n bound : Nat}
    (h : Turing.TM2.step (program p) a = some b) (h' : Runs p b c n)
    (hle : n + 1 ≤ bound) : Runs p a c bound := by
  obtain ⟨hr⟩ := h'
  have hs : StateTransition.EvalsToInTime (Turing.TM2.step (program p)) a (some b) 1 :=
    ⟨⟨1, h⟩, le_rfl⟩
  have ht := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hs hr
  exact ⟨⟨ht.toEvalsTo, ht.steps_le_m.trans hle⟩⟩

private theorem restored (p : PrimeCode m) (found : Option (ZMod p.val.val))
    (xs ys : List (Bool × ZMod p.val.val)) (k : Nat) :
    Runs p (cfg p (some .restore) found xs ys k) (cfg p none found (ys.reverse ++ xs) [] k)
      (ys.length + 1) := by
  induction ys generalizing xs with
  | nil =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    change Turing.TM2.step (program p) (cfg p (some .restore) found xs [] k) =
      some (cfg p none found xs [] k)
    simp [cfg, program, clear]
  | cons y ys ih =>
    have hs : Turing.TM2.step (program p) (cfg p (some .restore) found xs (y :: ys) k) =
        some (cfg p (some .restore) found (y :: xs) ys k) := by
      simp [cfg, program, clear, put]
    simpa using next hs (ih (y :: xs)) (by simp : ys.length + 1 + 1 ≤ (y :: ys).length + 1)

private theorem sought (p : PrimeCode m) (xs ys : List (Bool × ZMod p.val.val)) (k : Nat) :
    Runs p (cfg p (some .seek) none xs ys k)
      (cfg p none ((xs.find? (eligible p)).map Prod.snd) (ys.reverse ++ xs) []
        (k + xs.findIdx (eligible p))) (2 * xs.findIdx (eligible p) + ys.length + 2) := by
  induction xs generalizing ys k with
  | nil =>
    have hs : Turing.TM2.step (program p) (cfg p (some .seek) none [] ys k) =
        some (cfg p (some .restore) none [] ys k) := by
      simp [cfg, program, capture, clear]
    simpa using next hs (restored p none [] ys k) (by omega : ys.length + 1 + 1 ≤ ys.length + 2)
  | cons x xs ih =>
    cases h : eligible p x with
    | true =>
      have hs : Turing.TM2.step (program p) (cfg p (some .seek) none (x :: xs) ys k) =
          some (cfg p (some .restore) (some x.2) (x :: xs) ys k) := by
        have hc : eligibleCell p (x.1, encodeScalar p x.2) = true :=
          (eligibleCell_exact p x).trans h
        simp [cfg, program, capture, clear, encodeCell, hc]
      simpa [List.find?_cons, List.findIdx_cons, h] using
        next hs (restored p (some x.2) (x :: xs) ys k)
          (by omega : ys.length + 1 + 1 ≤ ys.length + 2)
    | false =>
      have hs : Turing.TM2.step (program p) (cfg p (some .seek) none (x :: xs) ys k) =
          some (cfg p (some .seek) none xs (x :: ys) (k + 1)) := by
        simp [cfg, program, capture, clear, put, eligibleCell_exact, h, List.replicate_succ]
      have htime : 2 * xs.findIdx (eligible p) + (x :: ys).length + 2 + 1 ≤
          2 * (xs.findIdx (eligible p) + 1) + ys.length + 2 := by
        simp only [List.length_cons]
        omega
      have ha : k + 1 + xs.findIdx (eligible p) = k + (xs.findIdx (eligible p) + 1) := by omega
      simpa [List.find?_cons, List.findIdx_cons, h, ha] using
        next hs (ih (x :: ys) (k + 1)) htime

theorem runs (p : PrimeCode m) (xs : List (Bool × ZMod p.val.val)) :
    Runs p (cfg p (some .seek) none xs [] 0)
      (cfg p none ((xs.find? (eligible p)).map Prod.snd) xs [] (xs.findIdx (eligible p)))
      (2 * xs.length + 2) := by
  obtain ⟨hr⟩ := sought p xs [] 0
  have hlen := List.findIdx_le_length (xs := xs) (p := eligible p)
  have hbound : 2 * xs.findIdx (eligible p) + ([] : List (Bool × ZMod p.val.val)).length + 2 ≤
      2 * xs.length + 2 := by simp only [List.length_nil, Nat.add_zero]; omega
  let hb : StateTransition.EvalsToInTime (Turing.TM2.step (program p))
      (cfg p (some .seek) none xs [] 0)
      (some (cfg p none ((xs.find? (eligible p)).map Prod.snd)
        (([] : List (Bool × ZMod p.val.val)).reverse ++ xs) [] (0 + xs.findIdx (eligible p))))
      (2 * xs.length + 2) := ⟨hr.toEvalsTo, hr.steps_le_m.trans hbound⟩
  simpa using Nonempty.intro hb

private theorem findIdx_ordinal {n : Nat} (accept : Fin n → Bool) :
    (List.finRange n).findIdx accept =
      (((List.finRange n).find? accept).map Fin.val).getD n := by
  rw [List.find?_eq_getElem?_findIdx]
  by_cases hi : (List.finRange n).findIdx accept < (List.finRange n).length
  · rw [getElem?_pos (List.finRange n) _ hi]
    simp
  · rw [getElem?_neg (List.finRange n) _ hi]
    have hle := List.findIdx_le_length (xs := List.finRange n) (p := accept)
    simp only [List.length_finRange] at hi hle
    simp only [Option.map_none, Option.getD_none]
    omega

theorem runs_ofFn (p : PrimeCode m) {n : Nat} (free : Fin n → Bool)
    (g : Fin n → ZMod p.val.val) :
    let cells := List.ofFn fun j => (free j, g j)
    let selected := (List.finRange n).find? fun j => free j && (g j != 0)
    Runs p (cfg p (some .seek) none cells [] 0)
      (cfg p none (selected.map g) cells [] ((selected.map Fin.val).getD n)) (2 * n + 2) := by
  dsimp only
  have hr := runs p (List.ofFn fun j => (free j, g j))
  rw [List.length_ofFn, List.ofFn_eq_map, List.findIdx_map, List.find?_map, Option.map_map] at hr
  simpa only [List.ofFn_eq_map, Function.comp_def, eligible, findIdx_ordinal] using hr


end PivotScan

namespace PullColumns

open ScalarCells
open Turing.TM2.Stmt

inductive Stack
  | row | rowRev | matrix | matrixRev | result | resultRev
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.row, .rowRev, .matrix, .matrixRev, .result, .resultRev}, by intro k; cases k <;> simp⟩

inductive Label
  | scan | restoreRow | restoreMatrix | restoreResult
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.scan, .restoreRow, .restoreMatrix, .restoreResult}, by intro l; cases l <;> simp⟩

abbrev Cell (m : Nat) := Option (Fin m)
abbrev Registers (m : Nat) := Fin m × Option (Cell m) × Option (Cell m)
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (fun _ : Stack => Cell m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (fun _ : Stack => Cell m) Label (Registers m)

variable {m : Nat}

private def clear (q : Stmt m) : Stmt m :=
  load (fun (acc, _, _) => (acc, none, none)) q

private def move (src dst : Stack) (loop : Label) (done : Stmt m) : Stmt m :=
  pop src (fun (acc, _, _) x => (acc, x, none)) <|
    branch (fun (_, x, _) => x.isSome)
      (push dst (fun (_, x, _) => x.getD none) (clear (goto fun _ => loop))) (clear done)

def program (p : PrimeCode m) : Label → Stmt m
  | .scan =>
    pop .matrix (fun (acc, _, _) x => (acc, x, none)) <|
      branch (fun (_, x, _) => x.isNone)
        (clear (goto fun _ => .restoreMatrix))
        (push .matrixRev (fun (_, x, _) => x.getD none) <|
          branch (fun (_, x, _) => (x.getD none).isNone)
            (push .resultRev (fun (acc, _, _) => some acc) <|
              load (fun _ => (encodeScalar p 0, none, none)) (goto fun _ => .restoreRow))
            (pop .row (fun (acc, x, _) y => (acc, x, y)) <|
              push .rowRev (fun (_, _, y) => y.getD none) <|
                load (fun (acc, x, y) =>
                  (table p .add acc (table p .mul ((y.getD none).getD acc)
                    ((x.getD none).getD acc)), none, none)) (goto fun _ => .scan)))
  | .restoreRow => move .rowRev .row .restoreRow (goto fun _ => .scan)
  | .restoreMatrix => move .matrixRev .matrix .restoreMatrix (goto fun _ => .restoreResult)
  | .restoreResult => move .resultRev .result .restoreResult halt

def tapes (row rowRev matrix matrixRev result resultRev : List (Cell m)) : Stack → List (Cell m)
  | .row => row
  | .rowRev => rowRev
  | .matrix => matrix
  | .matrixRev => matrixRev
  | .result => result
  | .resultRev => resultRev

@[simp] private theorem tapes_row (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .row = row := rfl

@[simp] private theorem set_row (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.row v =
      tapes v rowRev matrix matrixRev result resultRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_rowRev (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .rowRev = rowRev := rfl

@[simp] private theorem set_rowRev (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.rowRev v =
      tapes row v matrix matrixRev result resultRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_matrix (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .matrix = matrix := rfl

@[simp] private theorem set_matrix (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.matrix v =
      tapes row rowRev v matrixRev result resultRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_matrixRev (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .matrixRev = matrixRev := rfl

@[simp] private theorem set_matrixRev (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.matrixRev v =
      tapes row rowRev matrix v result resultRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_result (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .result = result := rfl

@[simp] private theorem set_result (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.result v =
      tapes row rowRev matrix matrixRev v resultRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_resultRev (row rowRev matrix matrixRev result resultRev : List (Cell m)) :
    tapes row rowRev matrix matrixRev result resultRev .resultRev = resultRev := rfl

@[simp] private theorem set_resultRev (row rowRev matrix matrixRev result resultRev v : List (Cell m)) :
    Function.update (tapes row rowRev matrix matrixRev result resultRev) Stack.resultRev v =
      tapes row rowRev matrix matrixRev result v := by
  funext k
  cases k <;> rfl

/-- Each vector is written in forward ambient ordinal order, followed by a
single delimiter, and the vectors occur in forward column order. The
offset vector can occupy the first slot. -/
def encodeVector (p : PrimeCode m) (xs : List (ZMod p.val.val)) : List (Cell m) :=
  xs.map (some ∘ encodeScalar p)

def encodeColumn (p : PrimeCode m) (xs : List (ZMod p.val.val)) : List (Cell m) :=
  encodeVector p xs ++ [none]

def cfg (p : PrimeCode m) (label : Option Label) (acc : ZMod p.val.val)
    (row rowRev matrix matrixRev result resultRev : List (Cell m)) : Cfg m :=
  ⟨label, (encodeScalar p acc, none, none), tapes row rowRev matrix matrixRev result resultRev⟩

abbrev Runs (p : PrimeCode m) (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step (program p)) a (some b) n)

private theorem one {p : PrimeCode m} {a b : Cfg m}
    (h : Turing.TM2.step (program p) a = some b) : Runs p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {p : PrimeCode m} {a b c : Cfg m} {i j : Nat}
    (h : Runs p a b i) (h' : Runs p b c j) : Runs p a c (i + j) := by
  obtain ⟨h₁⟩ := h
  obtain ⟨h₂⟩ := h'
  simpa only [Nat.add_comm] using
    Nonempty.intro (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂)

private theorem scan_one (p : PrimeCode m) (row col : List (ZMod p.val.val))
    (h : row.length = col.length) (acc : ZMod p.val.val)
    (rr suffix mr out zr : List (Cell m)) :
    Runs p (cfg p (some .scan) acc (encodeVector p row) rr (encodeColumn p col ++ suffix)
        mr out zr)
      (cfg p (some .restoreRow) 0 [] ((encodeVector p row).reverse ++ rr) suffix
        ((encodeColumn p col).reverse ++ mr) out
        (some (encodeScalar p (acc + DotProduct.value p row col)) :: zr))
      (row.length + 1) := by
  induction row generalizing col acc rr mr with
  | nil =>
    have hcol : col = [] := List.length_eq_zero_iff.mp h.symm
    subst col
    apply one
    simp [cfg, program, encodeColumn, encodeVector, DotProduct.value]
  | cons a row ih =>
    cases col with
    | nil => simp at h
    | cons b col =>
      have hs : Turing.TM2.step (program p)
          (cfg p (some .scan) acc (encodeVector p (a :: row)) rr
            (encodeColumn p (b :: col) ++ suffix) mr out zr) =
          some (cfg p (some .scan) (acc + a * b) (encodeVector p row)
            (some (encodeScalar p a) :: rr) (encodeColumn p col ++ suffix)
            (some (encodeScalar p b) :: mr) out zr) := by
        simp [cfg, program, encodeColumn, encodeVector, table_exact, Op.eval]
      simpa [encodeColumn, encodeVector, DotProduct.value, add_assoc, Nat.add_comm 1]
        using thenRun (one hs) (ih col (Nat.succ.inj h) (acc + a * b)
          (some (encodeScalar p a) :: rr) (some (encodeScalar p b) :: mr))

private theorem restore_row (p : PrimeCode m) (r rr mat mr out zr : List (Cell m)) :
    Runs p (cfg p (some .restoreRow) 0 r rr mat mr out zr)
      (cfg p (some .scan) 0 (rr.reverse ++ r) [] mat mr out zr) (rr.length + 1) := by
  induction rr generalizing r with
  | nil =>
    apply one
    simp [cfg, program, move, clear]
  | cons a rr ih =>
    have hs : Turing.TM2.step (program p) (cfg p (some .restoreRow) 0 r (a :: rr) mat mr out zr) =
        some (cfg p (some .restoreRow) 0 (a :: r) rr mat mr out zr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: r))

private theorem restore_matrix (p : PrimeCode m) (r mat mr out zr : List (Cell m)) :
    Runs p (cfg p (some .restoreMatrix) 0 r [] mat mr out zr)
      (cfg p (some .restoreResult) 0 r [] (mr.reverse ++ mat) [] out zr) (mr.length + 1) := by
  induction mr generalizing mat with
  | nil =>
    apply one
    simp [cfg, program, move, clear]
  | cons a mr ih =>
    have hs : Turing.TM2.step (program p) (cfg p (some .restoreMatrix) 0 r [] mat (a :: mr) out zr) =
        some (cfg p (some .restoreMatrix) 0 r [] (a :: mat) mr out zr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: mat))

private theorem restore_result (p : PrimeCode m) (r mat out zr : List (Cell m)) :
    Runs p (cfg p (some .restoreResult) 0 r [] mat [] out zr)
      (cfg p none 0 r [] mat [] (zr.reverse ++ out) []) (zr.length + 1) := by
  induction zr generalizing out with
  | nil =>
    apply one
    simp [cfg, program, move, clear]
  | cons a zr ih =>
    have hs : Turing.TM2.step (program p) (cfg p (some .restoreResult) 0 r [] mat [] out (a :: zr)) =
        some (cfg p (some .restoreResult) 0 r [] mat [] (a :: out) zr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: out))

private theorem scan_columns (p : PrimeCode m) (row : List (ZMod p.val.val))
    (cols : List (List (ZMod p.val.val))) (h : ∀ col ∈ cols, row.length = col.length)
    (mr zr : List (Cell m)) :
    Runs p (cfg p (some .scan) 0 (encodeVector p row) [] (cols.flatMap (encodeColumn p))
        mr [] zr)
      (cfg p (some .restoreMatrix) 0 (encodeVector p row) [] []
        ((cols.flatMap (encodeColumn p)).reverse ++ mr) []
        ((encodeVector p (cols.map (DotProduct.value p row))).reverse ++ zr))
      ((2 * row.length + 2) * cols.length + 1) := by
  induction cols generalizing mr zr with
  | nil =>
    simp only [List.flatMap_nil, List.map_nil, encodeVector, List.reverse_nil, List.nil_append]
    apply one
    simp [cfg, program, clear]
  | cons col cols ih =>
    have hl := h col (List.mem_cons_self)
    let matTail := cols.flatMap (encodeColumn p)
    let nextMR := (encodeColumn p col).reverse ++ mr
    let nextZR := some (encodeScalar p (DotProduct.value p row col)) :: zr
    have hs :
        Runs p (cfg p (some .scan) 0 (encodeVector p row) []
          (encodeColumn p col ++ matTail) mr [] zr)
          (cfg p (some .restoreRow) 0 [] (encodeVector p row).reverse matTail nextMR [] nextZR)
          (row.length + 1) := by
      simpa [nextMR, nextZR] using scan_one p row col hl 0 [] matTail mr [] zr
    have hr :
        Runs p (cfg p (some .restoreRow) 0 [] (encodeVector p row).reverse matTail nextMR [] nextZR)
          (cfg p (some .scan) 0 (encodeVector p row) [] matTail nextMR [] nextZR)
          (row.length + 1) := by
      simpa [encodeVector] using restore_row p [] (encodeVector p row).reverse matTail nextMR [] nextZR
    have ht := thenRun (thenRun hs hr)
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) nextMR nextZR)
    have he : row.length + 1 + (row.length + 1) + ((2 * row.length + 2) * cols.length + 1) =
        (2 * row.length + 2) * (col :: cols).length + 1 := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    rw [he] at ht
    simpa [matTail, nextMR, nextZR, encodeVector, List.append_assoc] using ht

private theorem length_columns (p : PrimeCode m) (row : List (ZMod p.val.val))
    (cols : List (List (ZMod p.val.val))) (h : ∀ col ∈ cols, row.length = col.length) :
    (cols.flatMap (encodeColumn p)).length = (row.length + 1) * cols.length := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    simp only [List.flatMap_cons, List.length_append, encodeColumn, encodeVector, List.length_map,
      List.length_cons, List.length_nil]
    rw [← h c List.mem_cons_self,
      show (cols.flatMap (encodeColumn p)).length = (row.length + 1) * cols.length from
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), Nat.mul_succ, Nat.add_comm]

/-- Form every pulled coefficient by one sweep through the column-major
matrix. Both inputs are restored, and all three reverse stacks are empty. -/
theorem runs (p : PrimeCode m) (row : List (ZMod p.val.val))
    (cols : List (List (ZMod p.val.val))) (h : ∀ col ∈ cols, row.length = col.length) :
    let r := encodeVector p row
    let mat := cols.flatMap (encodeColumn p)
    let out := encodeVector p (cols.map (DotProduct.value p row))
    Runs p (cfg p (some .scan) 0 r [] mat [] [] [])
      (cfg p none 0 r [] mat [] out []) ((3 * row.length + 4) * cols.length + 3) := by
  dsimp only
  let r := encodeVector p row
  let mat := cols.flatMap (encodeColumn p)
  let out := encodeVector p (cols.map (DotProduct.value p row))
  have hs : Runs p (cfg p (some .scan) 0 r [] mat [] [] [])
      (cfg p (some .restoreMatrix) 0 r [] [] mat.reverse [] out.reverse)
      ((2 * row.length + 2) * cols.length + 1) := by
    simpa [r, mat, out] using scan_columns p row cols h [] []
  have hm : Runs p (cfg p (some .restoreMatrix) 0 r [] [] mat.reverse [] out.reverse)
      (cfg p (some .restoreResult) 0 r [] mat [] [] out.reverse)
      ((row.length + 1) * cols.length + 1) := by
    simpa [mat, length_columns p row cols h] using restore_matrix p r [] mat.reverse [] out.reverse
  have ho : Runs p (cfg p (some .restoreResult) 0 r [] mat [] [] out.reverse)
      (cfg p none 0 r [] mat [] out []) (cols.length + 1) := by
    simpa [out, encodeVector] using restore_result p r mat [] out.reverse
  have ht := thenRun (thenRun hs hm) ho
  have htime : (2 * row.length + 2) * cols.length + 1 +
      ((row.length + 1) * cols.length + 1) + (cols.length + 1) =
      (3 * row.length + 4) * cols.length + 3 := by ring
  rwa [htime] at ht

end PullColumns

namespace PullColumns

open ScalarCells

variable {m : Nat}

theorem runs_ofFn (p : PrimeCode m) {d k : Nat} (a offset : Fin d → ZMod p.val.val)
    (column : Fin k → Fin d → ZMod p.val.val) :
    let rows := List.ofFn a
    let cols := List.ofFn offset :: List.ofFn (fun j => List.ofFn (column j))
    let dots := (∑ i, a i * offset i) :: List.ofFn (fun j => ∑ i, a i * column j i)
    let r := encodeVector p rows
    let mat := cols.flatMap (encodeColumn p)
    Runs p (cfg p (some .scan) 0 r [] mat [] [] [])
      (cfg p none 0 r [] mat [] (encodeVector p dots) []) ((3 * d + 4) * (k + 1) + 3) := by
  dsimp only
  let rows := List.ofFn a
  let cols := List.ofFn offset :: List.ofFn (fun j => List.ofFn (column j))
  have hlen : ∀ col ∈ cols, rows.length = col.length := by
    intro col hc
    rcases List.mem_cons.mp hc with h | h
    · subst col
      simp [rows]
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      simp [rows]
  have hcols : cols.length = k + 1 := by simp [cols]
  have hrows : rows.length = d := List.length_ofFn
  have hvals : cols.map (DotProduct.value p rows) =
      (∑ i, a i * offset i) :: List.ofFn (fun j => ∑ i, a i * column j i) := by
    simp [cols, rows, List.map_ofFn, Function.comp_def, DotProduct.value_ofFn]
  simpa only [hrows, hcols, hvals] using runs p rows cols hlen


end PullColumns

namespace MatrixColumn

open Turing.TM2.Stmt

inductive Stack
  | index | matrix | matrixRev | vector | vectorRev
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.index, .matrix, .matrixRev, .vector, .vectorRev}, by intro k; cases k <;> simp⟩

inductive Label
  | count | skip | copy | restoreMatrix | restoreVector
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.count, .skip, .copy, .restoreMatrix, .restoreVector}, by intro l; cases l <;> simp⟩

abbrev Cell (m : Nat) := Option (Fin m)
abbrev Registers (m : Nat) := Option (Cell m)
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (fun _ : Stack => Cell m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (fun _ : Stack => Cell m) Label (Registers m)

variable {m : Nat}

private def clear (q : Stmt m) : Stmt m := load (fun _ => none) q

private def move (src dst : Stack) (loop : Label) (done : Stmt m) : Stmt m :=
  pop src (fun _ c => c) <|
    branch Option.isSome
      (push dst (fun c => c.getD none) (clear (goto fun _ => loop))) (clear done)

private def readStart (copy : Bool) : Label := if copy then .copy else .skip
private def readEnd (copy : Bool) : Label := if copy then .restoreMatrix else .count

private def readVector (copy : Bool) : Stmt m :=
  pop .matrix (fun _ c => c) <|
    branch Option.isNone
      (clear (goto fun _ => .restoreMatrix))
      (push .matrixRev (fun c => c.getD none) <|
        branch (fun c => (c.getD none).isNone)
          (clear (goto fun _ => readEnd copy))
          (if copy then
            push .vectorRev (fun c => c.getD none) (clear (goto fun _ => readStart copy))
          else clear (goto fun _ => readStart copy)))

def program : Label → Stmt m
  | .count =>
    pop .index (fun _ c => c) <|
      branch Option.isSome (clear (goto fun _ => .skip)) (clear (goto fun _ => .copy))
  | .skip => readVector false
  | .copy => readVector true
  | .restoreMatrix => move .matrixRev .matrix .restoreMatrix (goto fun _ => .restoreVector)
  | .restoreVector => move .vectorRev .vector .restoreVector halt

def tapes (index matrix matrixRev vector vectorRev : List (Cell m)) : Stack → List (Cell m)
  | .index => index
  | .matrix => matrix
  | .matrixRev => matrixRev
  | .vector => vector
  | .vectorRev => vectorRev

@[simp] private theorem tapes_index (index matrix matrixRev vector vectorRev : List (Cell m)) :
    tapes index matrix matrixRev vector vectorRev .index = index := rfl

@[simp] private theorem set_index (index matrix matrixRev vector vectorRev v : List (Cell m)) :
    Function.update (tapes index matrix matrixRev vector vectorRev) Stack.index v = tapes v matrix matrixRev vector vectorRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_matrix (index matrix matrixRev vector vectorRev : List (Cell m)) :
    tapes index matrix matrixRev vector vectorRev .matrix = matrix := rfl

@[simp] private theorem set_matrix (index matrix matrixRev vector vectorRev v : List (Cell m)) :
    Function.update (tapes index matrix matrixRev vector vectorRev) Stack.matrix v = tapes index v matrixRev vector vectorRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_matrixRev (index matrix matrixRev vector vectorRev : List (Cell m)) :
    tapes index matrix matrixRev vector vectorRev .matrixRev = matrixRev := rfl

@[simp] private theorem set_matrixRev (index matrix matrixRev vector vectorRev v : List (Cell m)) :
    Function.update (tapes index matrix matrixRev vector vectorRev) Stack.matrixRev v = tapes index matrix v vector vectorRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_vector (index matrix matrixRev vector vectorRev : List (Cell m)) :
    tapes index matrix matrixRev vector vectorRev .vector = vector := rfl

@[simp] private theorem set_vector (index matrix matrixRev vector vectorRev v : List (Cell m)) :
    Function.update (tapes index matrix matrixRev vector vectorRev) Stack.vector v = tapes index matrix matrixRev v vectorRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_vectorRev (index matrix matrixRev vector vectorRev : List (Cell m)) :
    tapes index matrix matrixRev vector vectorRev .vectorRev = vectorRev := rfl

@[simp] private theorem set_vectorRev (index matrix matrixRev vector vectorRev v : List (Cell m)) :
    Function.update (tapes index matrix matrixRev vector vectorRev) Stack.vectorRev v = tapes index matrix matrixRev vector v := by
  funext k
  cases k <;> rfl

def cfg (label : Option Label) (index : Nat) (mat mr out vr : List (Cell m)) : Cfg m :=
  ⟨label, none, tapes (List.replicate index none) mat mr out vr⟩

def vectorWord (xs : List (Fin m)) : List (Cell m) := xs.map some
def columnWord (xs : List (Fin m)) : List (Cell m) := vectorWord xs ++ [none]
def matrixWord (cols : List (List (Fin m))) : List (Cell m) := cols.flatMap columnWord

abbrev Runs (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step program) a (some b) n)

private theorem one {a b : Cfg m} (h : Turing.TM2.step program a = some b) : Runs a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {a b c : Cfg m} {i j : Nat}
    (h : Runs a b i) (h' : Runs b c j) : Runs a c (i + j) := by
  obtain ⟨h₁⟩ := h
  obtain ⟨h₂⟩ := h'
  simpa only [Nat.add_comm] using
    Nonempty.intro (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂)

private theorem read_runs (copy : Bool) (index : Nat) (xs : List (Fin m))
    (suffix mr out vr : List (Cell m)) :
    Runs (cfg (some (readStart copy)) index (columnWord xs ++ suffix) mr out vr)
      (cfg (some (readEnd copy)) index suffix ((columnWord xs).reverse ++ mr) out
        (if copy then (vectorWord xs).reverse ++ vr else vr)) (xs.length + 1) := by
  induction xs generalizing mr vr with
  | nil =>
    apply one
    cases copy <;> simp [cfg, program, readVector, readStart, readEnd, clear, columnWord, vectorWord]
  | cons x xs ih =>
    have hs : Turing.TM2.step program
        (cfg (some (readStart copy)) index (columnWord (x :: xs) ++ suffix) mr out vr) =
        some (cfg (some (readStart copy)) index (columnWord xs ++ suffix) (some x :: mr) out
          (if copy then some x :: vr else vr)) := by
      cases copy <;>
        simp [cfg, program, readVector, readStart, readEnd, clear, columnWord, vectorWord]
    cases copy
    · simpa [columnWord, vectorWord, Nat.add_comm 1] using
        thenRun (one hs) (ih (some x :: mr) vr)
    · simpa [columnWord, vectorWord, Nat.add_comm 1] using
        thenRun (one hs) (ih (some x :: mr) (some x :: vr))

private theorem restore_matrix (index : Nat) (mat mr out vr : List (Cell m)) :
    Runs (cfg (some .restoreMatrix) index mat mr out vr)
      (cfg (some .restoreVector) index (mr.reverse ++ mat) [] out vr) (mr.length + 1) := by
  induction mr generalizing mat with
  | nil =>
    apply one
    simp [cfg, program, move, clear]
  | cons a mr ih =>
    have hs : Turing.TM2.step program (cfg (some .restoreMatrix) index mat (a :: mr) out vr) =
        some (cfg (some .restoreMatrix) index (a :: mat) mr out vr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: mat))

private theorem restore_vector (index : Nat) (mat out vr : List (Cell m)) :
    Runs (cfg (some .restoreVector) index mat [] out vr)
      (cfg none index mat [] (vr.reverse ++ out) []) (vr.length + 1) := by
  induction vr generalizing out with
  | nil =>
    apply one
    simp [cfg, program, move, clear]
  | cons a vr ih =>
    have hs : Turing.TM2.step program (cfg (some .restoreVector) index mat [] out (a :: vr)) =
        some (cfg (some .restoreVector) index mat [] (a :: out) vr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: out))

private theorem skip_columns (preceding : List (List (Fin m))) (suffix mr out vr : List (Cell m)) :
    Runs (cfg (some .count) preceding.length (matrixWord preceding ++ suffix) mr out vr)
      (cfg (some .count) 0 suffix ((matrixWord preceding).reverse ++ mr) out vr)
      ((matrixWord preceding).length + preceding.length) := by
  induction preceding generalizing mr with
  | nil =>
    exact ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | cons xs preceding ih =>
    let tail := matrixWord preceding ++ suffix
    let nextMR := (columnWord xs).reverse ++ mr
    have hs : Turing.TM2.step program
        (cfg (some .count) (xs :: preceding).length (matrixWord (xs :: preceding) ++ suffix) mr out vr) =
        some (cfg (some .skip) preceding.length (columnWord xs ++ tail) mr out vr) := by
      simp [cfg, program, clear, matrixWord, tail, List.replicate_succ]
    have hr : Runs (cfg (some .skip) preceding.length (columnWord xs ++ tail) mr out vr)
        (cfg (some .count) preceding.length tail nextMR out vr) (xs.length + 1) :=
      read_runs false preceding.length xs tail mr out vr
    have ht := thenRun (thenRun (one hs) hr) (ih nextMR)
    have he : 1 + (xs.length + 1) + ((matrixWord preceding).length + preceding.length) =
        (matrixWord (xs :: preceding)).length + (xs :: preceding).length := by
      simp [matrixWord, columnWord, vectorWord]
      omega
    rw [he] at ht
    simpa [nextMR, matrixWord, List.append_assoc] using ht

/-- Retrieve the vector at the given unary index of a column-major matrix
with a delimiter after every vector. Preserve the matrix exactly and
leave both scratch tapes and the index tape empty. -/
theorem runs (preceding : List (List (Fin m))) (xs : List (Fin m)) (suffix : List (Cell m)) :
    let mat := matrixWord preceding ++ columnWord xs ++ suffix
    Runs (cfg (some .count) preceding.length mat [] [] [])
      (cfg none 0 mat [] (vectorWord xs) [])
      (2 * (matrixWord preceding).length + preceding.length + 3 * xs.length + 5) := by
  dsimp only
  let left := matrixWord preceding
  let col := columnWord xs
  let rev := left.reverse
  have hp : Runs (cfg (some .count) preceding.length (left ++ col ++ suffix) [] [] [])
      (cfg (some .count) 0 (col ++ suffix) rev [] []) (left.length + preceding.length) := by
    simpa [left, col, rev, List.append_assoc] using skip_columns preceding (col ++ suffix) [] [] []
  have hs : Turing.TM2.step program (cfg (some .count) 0 (col ++ suffix) rev [] []) =
      some (cfg (some .copy) 0 (col ++ suffix) rev [] []) := by
    simp [cfg, program, clear]
  have hr : Runs (cfg (some .copy) 0 (col ++ suffix) rev [] [])
      (cfg (some .restoreMatrix) 0 suffix (col.reverse ++ rev) [] (vectorWord xs).reverse)
      (xs.length + 1) := by
    simpa [col, readStart, readEnd] using read_runs true 0 xs suffix rev [] []
  have hm : Runs (cfg (some .restoreMatrix) 0 suffix (col.reverse ++ rev) [] (vectorWord xs).reverse)
      (cfg (some .restoreVector) 0 (left ++ col ++ suffix) [] [] (vectorWord xs).reverse)
      ((col.reverse ++ rev).length + 1) := by
    simpa [rev, List.append_assoc] using
      restore_matrix 0 suffix (col.reverse ++ rev) [] (vectorWord xs).reverse
  have hv : Runs (cfg (some .restoreVector) 0 (left ++ col ++ suffix) [] [] (vectorWord xs).reverse)
      (cfg none 0 (left ++ col ++ suffix) [] (vectorWord xs) []) (xs.length + 1) := by
    simpa [vectorWord] using restore_vector 0 (left ++ col ++ suffix) [] (vectorWord xs).reverse
  have ht := thenRun (thenRun (thenRun (thenRun hp (one hs)) hr) hm) hv
  have htime : left.length + preceding.length + 1 + (xs.length + 1) +
      ((col.reverse ++ rev).length + 1) + (xs.length + 1) =
      2 * left.length + preceding.length + 3 * xs.length + 5 := by
    simp [col, rev, columnWord, vectorWord]
    omega
  rwa [htime] at ht

end MatrixColumn

namespace MatrixColumn

private theorem length_le_matrixWord {m : Nat} (cols : List (List (Fin m))) :
    cols.length ≤ (matrixWord cols).length := by
  induction cols with
  | nil => simp
  | cons c cols ih =>
    simp [matrixWord, columnWord, vectorWord] at *
    omega

theorem runs_at {m : Nat} (cols : List (List (Fin m))) (i : Fin cols.length) :
    Runs (cfg (some .count) i.val (matrixWord cols) [] [] [])
      (cfg none 0 (matrixWord cols) [] (vectorWord cols[i.val]) [])
      (4 * (matrixWord cols).length + 5) := by
  let pre := cols.take i.val
  let chosen := cols[i.val]
  let rest := cols.drop (i.val + 1)
  have hcols : pre ++ chosen :: rest = cols := by
    rw [← show cols.drop i.val = chosen :: rest from List.drop_eq_getElem_cons i.isLt]
    exact List.take_append_drop _ _
  have hmat : matrixWord pre ++ columnWord chosen ++ matrixWord rest = matrixWord cols := by
    rw [← hcols]
    simp only [matrixWord, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hi : pre.length = i.val := List.length_take_of_le i.isLt.le
  have hr := runs pre chosen (matrixWord rest)
  dsimp only at hr
  rw [hmat, hi] at hr
  obtain ⟨hr⟩ := hr
  have hpre := length_le_matrixWord pre
  have hsize : (matrixWord cols).length =
      (matrixWord pre).length + (chosen.length + 1) + (matrixWord rest).length := by
    rw [← hmat]
    simp only [List.length_append, columnWord, vectorWord, List.length_map, List.length_singleton]
  exact ⟨⟨hr.toEvalsTo, hr.steps_le_m.trans (by omega)⟩⟩

open ScalarCells

private theorem matrixWord_residues {m : Nat} (code : PrimeCode m) (cs : List (List (ZMod code.val.val))) :
    matrixWord (cs.map (List.map (encodeScalar code))) = cs.flatMap (PullColumns.encodeColumn code) := by
  rw [matrixWord, List.flatMap_map]
  congr 1
  funext xs
  simp [Function.comp_def, columnWord, vectorWord, PullColumns.encodeColumn,
    PullColumns.encodeVector, List.map_map]

theorem runs_residue_ofFn {m d : Nat} (code : PrimeCode m)
    (offset : Fin d → ZMod code.val.val) (column : Fin d → Fin d → ZMod code.val.val)
    (i : Fin d) :
    let cols := List.ofFn offset :: List.ofFn (fun j => List.ofFn (column j))
    let mat := cols.flatMap (PullColumns.encodeColumn code)
    Runs (cfg (some .count) (i.val + 1) mat [] [] [])
      (cfg none 0 mat [] (PullColumns.encodeVector code (List.ofFn (column i))) [])
      (4 * mat.length + 5) := by
  dsimp only
  let cols := List.ofFn offset :: List.ofFn (fun j => List.ofFn (column j))
  let entries := cols.map (List.map (encodeScalar code))
  have hlen : entries.length = d + 1 := by simp [entries, cols]
  let index : Fin entries.length := ⟨i.val + 1, by rw [hlen]; exact Nat.succ_lt_succ i.isLt⟩
  have hi : entries[index.val] = (List.ofFn (column i)).map (encodeScalar code) := by
    simp only [index, entries, cols, List.getElem_map, List.getElem_cons_succ, List.getElem_ofFn]
  have hr := runs_at entries index
  rw [hi, show matrixWord entries = cols.flatMap (PullColumns.encodeColumn code) from
    matrixWord_residues code cols] at hr
  simpa only [index, vectorWord, PullColumns.encodeVector, List.map_map] using hr


end MatrixColumn

namespace ReplaceColumns

open ScalarCells
open RankOne (Mode)
open Turing.TM2.Stmt

inductive Stack
  | modes | factors | old | pivot | pivotRev | new | newRev
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.modes, .factors, .old, .pivot, .pivotRev, .new, .newRev}, by intro k; cases k <;> simp⟩

inductive Label
  | next | scan | restorePivot | restoreResult
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.next, .scan, .restorePivot, .restoreResult}, by intro l; cases l <;> simp⟩

abbrev Cell (m : Nat) := Option (Fin m)
abbrev Registers (m : Nat) := Mode × Fin m × Option (Cell m) × Cell m
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (fun _ : Stack => Cell m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (fun _ : Stack => Cell m) Label (Registers m)

variable {m : Nat}

def encodeMode (p : PrimeCode m) : Mode → Cell m
  | .augment => some (encodeScalar p 0)
  | .contract => some (encodeScalar p 1)
  | .erase => none

private def readMode (p : PrimeCode m) : Cell m → Mode
  | none => .erase
  | some x => if x == encodeScalar p 0 then .augment else .contract

private theorem readMode_exact (p : PrimeCode m) (mode : Mode) :
    readMode p (encodeMode p mode) = mode := by
  have : Fact p.val.val.Prime := ⟨p.property.1⟩
  have : NeZero p.val.val := ⟨p.property.1.ne_zero⟩
  have hn : encodeScalar p 1 ≠ encodeScalar p 0 := by
    intro h
    exact one_ne_zero (ZMod.val_injective _ (congrArg Fin.val h))
  cases mode <;> simp [readMode, encodeMode, hn]

private def clear (q : Stmt m) : Stmt m :=
  load (fun (mode, factor, _, _) => (mode, factor, none, none)) q

private def reset (p : PrimeCode m) (q : Stmt m) : Stmt m :=
  load (fun _ => (.erase, encodeScalar p 0, none, none)) q

private def move (src dst : Stack) (loop : Label) (done : Stmt m) : Stmt m :=
  pop src (fun (mode, factor, _, _) x => (mode, factor, x, none)) <|
    branch (fun (_, _, x, _) => x.isSome)
      (push dst (fun (_, _, x, _) => x.getD none) (clear (goto fun _ => loop))) done

def program (p : PrimeCode m) : Label → Stmt m
  | .next =>
    pop .modes (fun (mode, factor, _, _) x => (mode, factor, x, none)) <|
      branch (fun (_, _, x, _) => x.isNone)
        (reset p (goto fun _ => .restoreResult))
        (pop .factors (fun (mode, factor, x, _) y => (mode, factor, x, y.getD none)) <|
          load (fun (_, _, x, y) =>
            (readMode p (x.getD none), y.getD (encodeScalar p 0), none, none))
            (goto fun _ => .scan))
  | .scan =>
    pop .old (fun (mode, factor, _, _) x => (mode, factor, x, none)) <|
      branch (fun (_, _, x, _) => x.isNone)
        (reset p (goto fun _ => .restoreResult))
        (branch (fun (_, _, x, _) => (x.getD none).isNone)
          (push .newRev (fun _ => none) <| reset p (goto fun _ => .restorePivot))
          (pop .pivot (fun (mode, factor, x, _) y => (mode, factor, x, y.getD none)) <|
            push .pivotRev (fun (_, _, _, y) => y) <|
              push .newRev (fun (mode, factor, x, y) =>
                some (mode.evalCell p factor ((x.getD none).getD factor) (y.getD factor))) <|
                  clear (goto fun _ => .scan)))
  | .restorePivot => move .pivotRev .pivot .restorePivot (reset p (goto fun _ => .next))
  | .restoreResult => move .newRev .new .restoreResult (reset p halt)

def tapes (modes factors old pivot pivotRev new newRev : List (Cell m)) : Stack → List (Cell m)
  | .modes => modes
  | .factors => factors
  | .old => old
  | .pivot => pivot
  | .pivotRev => pivotRev
  | .new => new
  | .newRev => newRev

@[simp] private theorem tapes_modes (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .modes = modes := rfl

@[simp] private theorem set_modes (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.modes v =
      tapes v factors old pivot pivotRev new newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_factors (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .factors = factors := rfl

@[simp] private theorem set_factors (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.factors v =
      tapes modes v old pivot pivotRev new newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_old (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .old = old := rfl

@[simp] private theorem set_old (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.old v =
      tapes modes factors v pivot pivotRev new newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_pivot (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .pivot = pivot := rfl

@[simp] private theorem set_pivot (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.pivot v =
      tapes modes factors old v pivotRev new newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_pivotRev (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .pivotRev = pivotRev := rfl

@[simp] private theorem set_pivotRev (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.pivotRev v =
      tapes modes factors old pivot v new newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_new (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .new = new := rfl

@[simp] private theorem set_new (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.new v =
      tapes modes factors old pivot pivotRev v newRev := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_newRev (modes factors old pivot pivotRev new newRev : List (Cell m)) :
    tapes modes factors old pivot pivotRev new newRev .newRev = newRev := rfl

@[simp] private theorem set_newRev (modes factors old pivot pivotRev new newRev v : List (Cell m)) :
    Function.update (tapes modes factors old pivot pivotRev new newRev) Stack.newRev v =
      tapes modes factors old pivot pivotRev new v := by
  funext k
  cases k <;> rfl

def cfg (p : PrimeCode m) (label : Option Label) (mode : Mode) (factor : ZMod p.val.val)
    (modes factors old pivot pivotRev new newRev : List (Cell m)) : Cfg m :=
  ⟨label, (mode, encodeScalar p factor, none, none), tapes modes factors old pivot pivotRev new newRev⟩

abbrev Runs (p : PrimeCode m) (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step (program p)) a (some b) n)

private theorem one {p : PrimeCode m} {a b : Cfg m}
    (h : Turing.TM2.step (program p) a = some b) : Runs p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {p : PrimeCode m} {a b c : Cfg m} {i j : Nat}
    (h : Runs p a b i) (h' : Runs p b c j) : Runs p a c (i + j) := by
  obtain ⟨h₁⟩ := h
  obtain ⟨h₂⟩ := h'
  simpa only [Nat.add_comm] using
    Nonempty.intro (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂)

open PullColumns (encodeVector encodeColumn)

private theorem scan_one (p : PrimeCode m) (mode : Mode) (factor : ZMod p.val.val)
    (xs ys : List (ZMod p.val.val)) (hlen : xs.length = ys.length)
    (ms fs suffix pr out nr : List (Cell m)) :
    Runs p (cfg p (some .scan) mode factor ms fs (encodeColumn p xs ++ suffix)
        (encodeVector p ys) pr out nr)
      (cfg p (some .restorePivot) .erase 0 ms fs suffix [] ((encodeVector p ys).reverse ++ pr) out
        ((encodeColumn p (xs.zipWith (mode.eval p factor) ys)).reverse ++ nr))
      (xs.length + 1) := by
  induction xs generalizing ys pr nr with
  | nil =>
    have hys : ys = [] := List.length_eq_zero_iff.mp hlen.symm
    subst ys
    apply one
    simp [cfg, program, reset, encodeColumn, encodeVector]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hs : Turing.TM2.step (program p)
          (cfg p (some .scan) mode factor ms fs (encodeColumn p (x :: xs) ++ suffix)
            (encodeVector p (y :: ys)) pr out nr) =
          some (cfg p (some .scan) mode factor ms fs (encodeColumn p xs ++ suffix)
            (encodeVector p ys) (some (encodeScalar p y) :: pr) out
            (some (encodeScalar p (mode.eval p factor x y)) :: nr)) := by
        simp [cfg, program, clear, encodeColumn, encodeVector, Mode.evalCell_exact]
      simpa [encodeColumn, encodeVector, Nat.add_comm 1] using thenRun (one hs)
        (ih ys (Nat.succ.inj hlen) (some (encodeScalar p y) :: pr)
          (some (encodeScalar p (mode.eval p factor x y)) :: nr))

private theorem restore_pivot (p : PrimeCode m) (ms fs mat piv pr out nr : List (Cell m)) :
    Runs p (cfg p (some .restorePivot) .erase 0 ms fs mat piv pr out nr)
      (cfg p (some .next) .erase 0 ms fs mat (pr.reverse ++ piv) [] out nr) (pr.length + 1) := by
  induction pr generalizing piv with
  | nil =>
    apply one
    simp [cfg, program, move, reset]
  | cons a pr ih =>
    have hs : Turing.TM2.step (program p)
        (cfg p (some .restorePivot) .erase 0 ms fs mat piv (a :: pr) out nr) =
        some (cfg p (some .restorePivot) .erase 0 ms fs mat (a :: piv) pr out nr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: piv))

private theorem restore_result (p : PrimeCode m) (piv out nr : List (Cell m)) :
    Runs p (cfg p (some .restoreResult) .erase 0 [] [] [] piv [] out nr)
      (cfg p none .erase 0 [] [] [] piv [] (nr.reverse ++ out) []) (nr.length + 1) := by
  induction nr generalizing out with
  | nil =>
    apply one
    simp [cfg, program, move, reset]
  | cons a nr ih =>
    have hs : Turing.TM2.step (program p)
        (cfg p (some .restoreResult) .erase 0 [] [] [] piv [] out (a :: nr)) =
        some (cfg p (some .restoreResult) .erase 0 [] [] [] piv [] (a :: out) nr) := by
      simp [cfg, program, move, clear]
    simpa [Nat.add_comm 1] using thenRun (one hs) (ih (a :: out))

abbrev Plan (p : PrimeCode m) := Mode × ZMod p.val.val

def updated (p : PrimeCode m) (pivot : List (ZMod p.val.val)) :
    Plan p → List (ZMod p.val.val) → List (ZMod p.val.val) :=
  fun (mode, factor) xs => xs.zipWith (mode.eval p factor) pivot

def modesWord (p : PrimeCode m) (plans : List (Plan p)) : List (Cell m) :=
  plans.map (fun item => encodeMode p item.1)

def factorsWord (p : PrimeCode m) (plans : List (Plan p)) : List (Cell m) :=
  plans.map (fun item => some (encodeScalar p item.2))

private theorem scan_columns (p : PrimeCode m) (pivot : List (ZMod p.val.val))
    (plans : List (Plan p)) (cols : List (List (ZMod p.val.val)))
    (hn : plans.length = cols.length) (hd : ∀ c ∈ cols, c.length = pivot.length)
    (nr : List (Cell m)) :
    let old := cols.flatMap (encodeColumn p)
    let new := (plans.zipWith (updated p pivot) cols).flatMap (encodeColumn p)
    Runs p (cfg p (some .next) .erase 0 (modesWord p plans) (factorsWord p plans) old
        (encodeVector p pivot) [] [] nr)
      (cfg p (some .restoreResult) .erase 0 [] [] [] (encodeVector p pivot) [] [] (new.reverse ++ nr))
      ((2 * pivot.length + 3) * cols.length + 1) := by
  induction plans generalizing cols nr with
  | nil =>
    have hcol := List.length_eq_zero_iff.mp hn.symm
    subst cols
    dsimp only
    apply one
    simp [cfg, program, reset, modesWord, factorsWord]
  | cons plan plans ih =>
    cases cols with
    | nil => simp at hn
    | cons c cols =>
      dsimp only
      rcases plan with ⟨mode, factor⟩
      have hl := hd c List.mem_cons_self
      let ms := modesWord p plans
      let fs := factorsWord p plans
      let suffix := cols.flatMap (encodeColumn p)
      let nextNR := (encodeColumn p (updated p pivot (mode, factor) c)).reverse ++ nr
      have hs : Turing.TM2.step (program p)
          (cfg p (some .next) .erase 0 (modesWord p ((mode, factor) :: plans))
            (factorsWord p ((mode, factor) :: plans))
            ((c :: cols).flatMap (encodeColumn p)) (encodeVector p pivot) [] [] nr) =
          some (cfg p (some .scan) mode factor ms fs (encodeColumn p c ++ suffix)
            (encodeVector p pivot) [] [] nr) := by
        simp [cfg, program, ms, fs, suffix, modesWord, factorsWord, readMode_exact]
      have hu : Runs p (cfg p (some .scan) mode factor ms fs (encodeColumn p c ++ suffix)
          (encodeVector p pivot) [] [] nr)
          (cfg p (some .restorePivot) .erase 0 ms fs suffix []
            (encodeVector p pivot).reverse [] nextNR) (pivot.length + 1) := by
        simpa [nextNR, updated, hl] using scan_one p mode factor c pivot hl ms fs suffix [] [] nr
      have hr : Runs p (cfg p (some .restorePivot) .erase 0 ms fs suffix []
            (encodeVector p pivot).reverse [] nextNR)
          (cfg p (some .next) .erase 0 ms fs suffix (encodeVector p pivot) [] [] nextNR)
          (pivot.length + 1) := by
        simpa [encodeVector] using restore_pivot p ms fs suffix [] (encodeVector p pivot).reverse [] nextNR
      have ht := thenRun (thenRun (thenRun (one hs) hu) hr)
        (ih cols (Nat.succ.inj hn) (fun c hc => hd c (List.mem_cons_of_mem _ hc)) nextNR)
      have he : 1 + (pivot.length + 1) + (pivot.length + 1) +
          ((2 * pivot.length + 3) * cols.length + 1) =
          (2 * pivot.length + 3) * (c :: cols).length + 1 := by
        rw [List.length_cons, Nat.mul_succ]
        omega
      rw [he] at ht
      simpa [nextNR, updated, List.append_assoc] using ht

private theorem update_lengths (p : PrimeCode m) (pivot : List (ZMod p.val.val))
    (plans : List (Plan p)) (cols : List (List (ZMod p.val.val)))
    (hn : plans.length = cols.length) (hd : ∀ c ∈ cols, c.length = pivot.length) :
    ((plans.zipWith (updated p pivot) cols).flatMap (encodeColumn p)).length =
      (pivot.length + 1) * cols.length := by
  induction plans generalizing cols with
  | nil =>
    have hcol := List.length_eq_zero_iff.mp hn.symm
    subst cols
    simp
  | cons plan plans ih =>
    cases cols with
    | nil => simp at hn
    | cons c cols =>
      have hl := hd c List.mem_cons_self
      have ht := ih cols (Nat.succ.inj hn) (fun c hc => hd c (List.mem_cons_of_mem _ hc))
      simp only [List.zipWith_cons_cons, List.flatMap_cons, List.length_append, ht,
        List.length_cons, Nat.mul_succ]
      rcases plan with ⟨mode, factor⟩
      simp [encodeColumn, encodeVector, updated, hl, Nat.add_comm]

/-- Rewrite every vector into a separate matrix, using one factor and mode
per vector. The old matrix and plan are consumed, whereas the saved
pivot is preserved for every update. -/
theorem runs (p : PrimeCode m) (pivot : List (ZMod p.val.val))
    (plans : List (Plan p)) (cols : List (List (ZMod p.val.val)))
    (hn : plans.length = cols.length) (hd : ∀ c ∈ cols, c.length = pivot.length) :
    let old := cols.flatMap (encodeColumn p)
    let new := (plans.zipWith (updated p pivot) cols).flatMap (encodeColumn p)
    Runs p (cfg p (some .next) .erase 0 (modesWord p plans) (factorsWord p plans) old
        (encodeVector p pivot) [] [] [])
      (cfg p none .erase 0 [] [] [] (encodeVector p pivot) [] new [])
      ((3 * pivot.length + 4) * cols.length + 2) := by
  dsimp only
  let new := (plans.zipWith (updated p pivot) cols).flatMap (encodeColumn p)
  have hs :
      Runs p (cfg p (some .next) .erase 0 (modesWord p plans) (factorsWord p plans)
        (cols.flatMap (encodeColumn p)) (encodeVector p pivot) [] [] [])
      (cfg p (some .restoreResult) .erase 0 [] [] [] (encodeVector p pivot) [] [] new.reverse)
      ((2 * pivot.length + 3) * cols.length + 1) := by
    simpa [new] using scan_columns p pivot plans cols hn hd []
  have hr : Runs p (cfg p (some .restoreResult) .erase 0 [] [] [] (encodeVector p pivot) [] [] new.reverse)
      (cfg p none .erase 0 [] [] [] (encodeVector p pivot) [] new [])
      ((pivot.length + 1) * cols.length + 1) := by
    simpa [new, update_lengths p pivot plans cols hn hd] using
      restore_result p (encodeVector p pivot) [] new.reverse
  have ht := thenRun hs hr
  have htime : (2 * pivot.length + 3) * cols.length + 1 + ((pivot.length + 1) * cols.length + 1) =
      (3 * pivot.length + 4) * cols.length + 2 := by ring
  rwa [htime] at ht

end ReplaceColumns

namespace ReplaceColumns

open ScalarCells
open RankOne (Mode)
open PullColumns (encodeVector encodeColumn)

variable {m : Nat}

private theorem update_ofFn (code : PrimeCode m) {d k : Nat}
    (pivot : Fin d → ZMod code.val.val) (plan : Fin k → Plan code)
    (cols : Fin k → Fin d → ZMod code.val.val) :
    (List.ofFn plan).zipWith (updated code (List.ofFn pivot)) (List.ofFn (fun j => List.ofFn (cols j))) =
      List.ofFn (fun j => List.ofFn (fun i =>
        (plan j).1.eval code (plan j).2 (cols j i) (pivot i))) := by
  have hh (j : Fin k) :
      updated code (List.ofFn pivot) (plan j) (List.ofFn (cols j)) =
        List.ofFn (fun i => (plan j).1.eval code (plan j).2 (cols j i) (pivot i)) :=
    RankOne.eval_ofFn code (plan j).1 (plan j).2 (cols j) pivot
  rw [List.ofFn_eq_map (f := plan), List.ofFn_eq_map (f := fun j => List.ofFn (cols j)),
    List.ofFn_eq_map (f := fun j => List.ofFn (fun i =>
        (plan j).1.eval code (plan j).2 (cols j i) (pivot i)))]
  induction List.finRange k with
  | nil => rfl
  | cons j js ih => simp [hh j, ih]

theorem runs_ofFn (code : PrimeCode m) {d k : Nat} (pivot : Fin d → ZMod code.val.val)
    (base : Fin d → ZMod code.val.val) (basePlan : Plan code)
    (column : Fin k → Fin d → ZMod code.val.val) (plan : Fin k → Plan code) :
    let rowPlans := basePlan :: List.ofFn plan
    let colWords := List.ofFn base :: List.ofFn (fun j => List.ofFn (column j))
    let newBase := List.ofFn (fun i => basePlan.1.eval code basePlan.2 (base i) (pivot i))
    let newColumns := List.ofFn (fun j => List.ofFn fun i =>
      (plan j).1.eval code (plan j).2 (column j i) (pivot i))
    let old := colWords.flatMap (encodeColumn code)
    let new := (newBase :: newColumns).flatMap (encodeColumn code)
    let pivotWord := encodeVector code (List.ofFn pivot)
    Runs code (cfg code (some .next) .erase 0 (modesWord code rowPlans) (factorsWord code rowPlans)
        old pivotWord [] [] [])
      (cfg code none .erase 0 [] [] [] pivotWord [] new []) ((3 * d + 4) * (k + 1) + 2) := by
  dsimp only
  let ps := basePlan :: List.ofFn plan
  let vs := List.ofFn base :: List.ofFn (fun j => List.ofFn (column j))
  have hv : ∀ c ∈ vs, c.length = (List.ofFn pivot).length := by
    intro c hc
    rcases List.mem_cons.mp hc with h | h
    · subst c
      simp
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      simp
  have hz : ps.length = vs.length := by simp [ps, vs]
  have hn :
      ps.zipWith (updated code (List.ofFn pivot)) vs =
        List.ofFn (fun i => basePlan.1.eval code basePlan.2 (base i) (pivot i)) ::
          List.ofFn (fun j => List.ofFn fun i =>
            (plan j).1.eval code (plan j).2 (column j i) (pivot i)) := by
    dsimp only [ps, vs]
    rw [List.zipWith_cons_cons, update_ofFn]
    congr 1
    exact RankOne.eval_ofFn code basePlan.1 basePlan.2 base pivot
  simpa only [hn, List.length_ofFn, show vs.length = k + 1 by simp [vs]] using
    runs code (List.ofFn pivot) ps vs hz hv

end ReplaceColumns

namespace PlanColumns

open ScalarCells
open RankOne (Mode)
open Turing.TM2.Stmt

inductive Stack
  | cells | index | staged | mask | modes | factors
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.cells, .index, .staged, .mask, .modes, .factors}, by intro k; cases k <;> simp⟩

inductive Label
  | offset | scan | restore
  deriving DecidableEq

instance : Fintype Label := ⟨{.offset, .scan, .restore}, by intro l; cases l <;> simp⟩

abbrev PlanCell (m : Nat) := Option Bool × Option (Fin m) × Fin m

abbrev Alphabet (m : Nat) : Stack → Type
  | .cells => PivotScan.Cell m
  | .index => Unit
  | .staged => PlanCell m
  | .mask => Bool
  | .modes => Option (Fin m)
  | .factors => Option (Fin m)

instance (m : Nat) (k : Stack) : Fintype (Alphabet m k) := by cases k <;> exact inferInstance

abbrev Registers (m : Nat) :=
  Fin m × Fin m × Bool × Option (PivotScan.Cell m) × Option (PlanCell m) × Bool
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (Alphabet m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (Alphabet m) Label (Registers m)

variable {m : Nat}

private def clear (q : Stmt m) : Stmt m :=
  load (fun (rhs, divisor, passed, _, _, _) => (rhs, divisor, passed, none, none, false)) q

private def restart (q : Stmt m) : Stmt m :=
  load (fun (rhs, divisor, _, _, _, _) => (rhs, divisor, false, none, none, false)) q

def offsetCell (p : PrimeCode m) (r pivot : ZMod p.val.val) : PlanCell m :=
  letI : Fact p.val.val.Prime := ⟨p.property.1⟩
  (none, ReplaceColumns.encodeMode p .augment, encodeScalar p (r / pivot))

def columnCell (p : PrimeCode m) (pivot : ZMod p.val.val) (x : Bool × ZMod p.val.val) : PlanCell m :=
  letI : Fact p.val.val.Prime := ⟨p.property.1⟩
  (some x.1, ReplaceColumns.encodeMode p (if x.1 then .contract else .erase),
    encodeScalar p (x.2 / pivot))

/-- A run receives the aligned live-mask/coefficient cells and unary
pivot ordinal. It clears exactly that mask bit, computes the scalar
ratios, and emits the three aligned forward tapes. -/
def program (p : PrimeCode m) : Label → Stmt m
  | .offset =>
    push .staged (fun (rhs, divisor, _, _, _, _) =>
      (none, ReplaceColumns.encodeMode p .augment, table p .div rhs divisor))
      (clear (goto fun _ => .scan))
  | .scan =>
    pop .cells (fun (rhs, divisor, past, _, _, _) x =>
      (rhs, divisor, past, x, none, false)) <|
      branch (fun (_, _, _, x, _, _) => x.isNone)
        (restart (goto fun _ => .restore))
        (pop .index (fun (rhs, divisor, past, x, _, _) k =>
          (rhs, divisor, past, x, none, k.isSome)) <|
          push .staged (fun (_, divisor, past, x, _, marked) =>
            let s := x.getD (false, divisor)
            let active := s.1 && (past || marked)
            (some active, ReplaceColumns.encodeMode p (if active then .contract else .erase),
              table p .div s.2 divisor)) <|
            load (fun (rhs, divisor, past, _, _, marked) =>
              (rhs, divisor, past || !marked, none, none, false)) (goto fun _ => .scan))
  | .restore =>
    pop .staged (fun (rhs, divisor, past, _, _, _) y =>
      (rhs, divisor, past, none, y, false)) <|
      branch (fun (_, _, _, _, y, _) => y.isSome)
        (branch (fun (_, _, _, _, y, _) => (y.bind Prod.fst).isSome)
          (push .mask (fun (_, _, _, _, y, _) => (y.bind Prod.fst).getD false)
            (push .modes (fun (_, _, _, _, y, _) => y.bind (·.2.1)) <|
              push .factors (fun (_, _, _, _, y, _) => y.map (·.2.2))
                (clear (goto fun _ => .restore))))
          (push .modes (fun (_, _, _, _, y, _) => y.bind (·.2.1)) <|
            push .factors (fun (_, _, _, _, y, _) => y.map (·.2.2))
              (clear (goto fun _ => .restore))))
        (restart halt)

def tapes (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    (k : Stack) → List (Alphabet m k)
  | .cells => cells
  | .index => index
  | .staged => staged
  | .mask => mask
  | .modes => modes
  | .factors => factors

@[simp] private theorem tapes_cells (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .cells = cells := rfl

@[simp] private theorem set_cells (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.cells)) :
    Function.update (tapes cells index staged mask modes factors) Stack.cells v =
      tapes v index staged mask modes factors := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_index (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .index = index := rfl

@[simp] private theorem set_index (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.index)) :
    Function.update (tapes cells index staged mask modes factors) Stack.index v =
      tapes cells v staged mask modes factors := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_staged (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .staged = staged := rfl

@[simp] private theorem set_staged (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.staged)) :
    Function.update (tapes cells index staged mask modes factors) Stack.staged v =
      tapes cells index v mask modes factors := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_mask (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .mask = mask := rfl

@[simp] private theorem set_mask (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.mask)) :
    Function.update (tapes cells index staged mask modes factors) Stack.mask v =
      tapes cells index staged v modes factors := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_modes (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .modes = modes := rfl

@[simp] private theorem set_modes (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.modes)) :
    Function.update (tapes cells index staged mask modes factors) Stack.modes v =
      tapes cells index staged mask v factors := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_factors (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    tapes cells index staged mask modes factors .factors = factors := rfl

@[simp] private theorem set_factors (cells : List (PivotScan.Cell m)) (index : List Unit)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) (v : List (Alphabet m Stack.factors)) :
    Function.update (tapes cells index staged mask modes factors) Stack.factors v =
      tapes cells index staged mask modes v := by
  funext k
  cases k <;> rfl

def cfg (p : PrimeCode m) (label : Option Label) (r pivot : ZMod p.val.val)
    (passed : Bool) (cells : List (Bool × ZMod p.val.val)) (index : Nat)
    (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) : Cfg m :=
  ⟨label, (encodeScalar p r, encodeScalar p pivot, passed, none, none, false),
    tapes (cells.map (PivotScan.encodeCell p)) (List.replicate index ()) staged mask modes factors⟩

abbrev Runs (p : PrimeCode m) (a b : Cfg m) (n : Nat) :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step (program p)) a (some b) n)

private theorem one {p : PrimeCode m} {a b : Cfg m}
    (h : Turing.TM2.step (program p) a = some b) : Runs p a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem thenRun {p : PrimeCode m} {a b c : Cfg m} {i j : Nat}
    (h : Runs p a b i) (h' : Runs p b c j) : Runs p a c (i + j) := by
  obtain ⟨h₁⟩ := h
  obtain ⟨h₂⟩ := h'
  simpa only [Nat.add_comm] using
    Nonempty.intro (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h₁ h₂)

def planned (p : PrimeCode m) (pivot : ZMod p.val.val) :
    Bool → Nat → List (Bool × ZMod p.val.val) → List (PlanCell m)
  | _, _, [] => []
  | passed, 0, x :: xs =>
    columnCell p pivot (x.1 && passed, x.2) :: planned p pivot true 0 xs
  | passed, n + 1, x :: xs => columnCell p pivot x :: planned p pivot passed n xs

private theorem planned_length (p : PrimeCode m) (pivot : ZMod p.val.val) (past : Bool)
    (n : Nat) (xs : List (Bool × ZMod p.val.val)) :
    (planned p pivot past n xs).length = xs.length := by
  induction xs generalizing past n with
  | nil => cases n <;> rfl
  | cons a xs ih => cases n <;> simp [planned, ih]

private theorem scan_runs (p : PrimeCode m) (r pivot : ZMod p.val.val) (past : Bool)
    (xs : List (Bool × ZMod p.val.val)) (n : Nat) (staged : List (PlanCell m))
    (mask : List Bool) (modes factors : List (Option (Fin m))) :
    Runs p (cfg p (some .scan) r pivot past xs n staged mask modes factors)
      (cfg p (some .restore) r pivot false [] (n - xs.length)
        ((planned p pivot past n xs).reverse ++ staged) mask modes factors) (xs.length + 1) := by
  induction xs generalizing past n staged with
  | nil =>
    apply one
    simp [cfg, program, restart, planned]
  | cons x xs ih =>
    cases n with
    | zero =>
      have hs : Turing.TM2.step (program p)
          (cfg p (some .scan) r pivot past (x :: xs) 0 staged mask modes factors) =
          some (cfg p (some .scan) r pivot true xs 0
            (columnCell p pivot (x.1 && past, x.2) :: staged) mask modes factors) := by
        simp [cfg, program, PivotScan.encodeCell, columnCell, table_exact, Op.eval]
      simpa [planned, Nat.add_comm 1] using thenRun (one hs)
        (ih true 0 (columnCell p pivot (x.1 && past, x.2) :: staged))
    | succ n =>
      have hs : Turing.TM2.step (program p)
          (cfg p (some .scan) r pivot past (x :: xs) (n + 1) staged mask modes factors) =
          some (cfg p (some .scan) r pivot past xs n
            (columnCell p pivot x :: staged) mask modes factors) := by
        simp [cfg, program, List.replicate_succ, PivotScan.encodeCell, columnCell, table_exact, Op.eval]
      simpa [planned, Nat.add_comm 1] using thenRun (one hs)
        (ih past n (columnCell p pivot x :: staged))

private theorem restore_runs (p : PrimeCode m) (r pivot : ZMod p.val.val)
    (n : Nat) (staged : List (PlanCell m)) (mask : List Bool) (modes factors : List (Option (Fin m))) :
    Runs p (cfg p (some .restore) r pivot false [] n staged mask modes factors)
      (cfg p none r pivot false [] n [] (staged.reverse.filterMap Prod.fst ++ mask)
        (staged.reverse.map (·.2.1) ++ modes) (staged.reverse.map (some ∘ (·.2.2)) ++ factors))
      (staged.length + 1) := by
  induction staged generalizing mask modes factors with
  | nil =>
    apply one
    simp [cfg, program, restart]
  | cons x staged ih =>
    let mask' := x.1.toList ++ mask
    have hs : Turing.TM2.step (program p)
        (cfg p (some .restore) r pivot false [] n (x :: staged) mask modes factors) =
        some (cfg p (some .restore) r pivot false [] n staged mask' (x.2.1 :: modes)
          (some x.2.2 :: factors)) := by
      cases hx : x.1 <;> simp [cfg, program, clear, mask', hx]
    cases hx : x.1 <;>
      simpa [mask', hx, Nat.add_comm 1] using thenRun (one hs)
        (ih mask' (x.2.1 :: modes) (some x.2.2 :: factors))

theorem runs (p : PrimeCode m) (r pivot : ZMod p.val.val) (n : Nat)
    (xs : List (Bool × ZMod p.val.val)) (hn : n ≤ xs.length) :
    let ps := offsetCell p r pivot :: planned p pivot false n xs
    Runs p (cfg p (some .offset) r pivot false xs n [] [] [] [])
      (cfg p none r pivot false [] 0 [] (ps.filterMap Prod.fst) (ps.map (·.2.1))
        (ps.map (some ∘ (·.2.2)))) (2 * xs.length + 4) := by
  dsimp only
  let ps := offsetCell p r pivot :: planned p pivot false n xs
  have hs : Turing.TM2.step (program p) (cfg p (some .offset) r pivot false xs n [] [] [] []) =
      some (cfg p (some .scan) r pivot false xs n [offsetCell p r pivot] [] [] []) := by
    simp [cfg, program, clear, offsetCell, table_exact, Op.eval]
  have hr : Runs p (cfg p (some .scan) r pivot false xs n [offsetCell p r pivot] [] [] [])
      (cfg p (some .restore) r pivot false [] 0 ps.reverse [] [] []) (xs.length + 1) := by
    simpa [ps, Nat.sub_eq_zero_of_le hn] using scan_runs p r pivot false xs n [offsetCell p r pivot] [] [] []
  have ht := thenRun (thenRun (one hs) hr) (restore_runs p r pivot 0 ps.reverse [] [] [])
  have htime : 1 + (xs.length + 1) + (ps.reverse.length + 1) = 2 * xs.length + 4 := by
    simp [ps, planned_length]
    omega
  rw [htime] at ht
  simpa [ps] using ht

end PlanColumns

namespace PlanColumns

open ScalarCells
open RankOne (Mode)

variable {m : Nat}

private theorem planned_passed (p : PrimeCode m) (pivot : ZMod p.val.val)
    (xs : List (Bool × ZMod p.val.val)) (n : Nat) :
    planned p pivot true n xs = xs.map (columnCell p pivot) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp [planned, ih]

private theorem planned_modify (p : PrimeCode m) (pivot : ZMod p.val.val)
    (xs : List (Bool × ZMod p.val.val)) (n : Nat) :
    planned p pivot false n xs = (xs.modify n (fun x => (false, x.2))).map (columnCell p pivot) := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih =>
    cases n with
    | zero => simp [planned, planned_passed]
    | succ n => simp [planned, ih]

def eraseBit {d : Nat} (free : Fin d → Bool) (i j : Fin d) : Bool :=
  free j && (j != i)

private theorem modify_ofFn {d : Nat} {S : Type} (free : Fin d → Bool) (g : Fin d → S)
    (i : Fin d) :
    (List.ofFn (fun j => (free j, g j))).modify i.val (fun x => (false, x.2)) =
      List.ofFn (fun j => (eraseBit free i j, g j)) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    rw [List.getElem_modify, List.getElem_ofFn, List.getElem_ofFn]
    by_cases h : i.val = j
    · have he : (⟨j, by simpa using h₂⟩ : Fin d) = i := Fin.ext h.symm
      simp [h, eraseBit, he]
    · have hne : (⟨j, by simpa using h₂⟩ : Fin d) ≠ i :=
        fun e => h (congrArg Fin.val e).symm
      have hb : (((⟨j, by simpa using h₂⟩ : Fin d) != i)) = true := by simp [hne]
      simp [h, eraseBit, hb]

theorem plans_ofFn (p : PrimeCode m) (r : ZMod p.val.val)
    {d : Nat} (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) (i : Fin d) :
    letI : Fact p.val.val.Prime := ⟨p.property.1⟩
    let cells := List.ofFn fun j => (free j, g j)
    let mask := List.ofFn (eraseBit free i)
    let plan : List (ReplaceColumns.Plan p) :=
      (.augment, r / g i) :: List.ofFn (fun j =>
        (if eraseBit free i j then .contract else .erase, g j / g i))
    Runs p (cfg p (some .offset) r (g i) false cells i.val [] [] [] [])
      (cfg p none r (g i) false [] 0 [] mask (ReplaceColumns.modesWord p plan)
        (ReplaceColumns.factorsWord p plan)) (2 * d + 4) := by
  dsimp only
  let cells := List.ofFn fun j => (free j, g j)
  have hlen : cells.length = d := List.length_ofFn
  have hn : i.val ≤ cells.length := hlen.symm ▸ i.isLt.le
  have ht := runs p r (g i) i.val cells hn
  rw [planned_modify, modify_ofFn free g i] at ht
  simp only [List.filterMap_cons, offsetCell, List.map_cons, Function.comp_def,
    List.map_ofFn, columnCell, ReplaceColumns.modesWord, ReplaceColumns.factorsWord] at ht ⊢
  have hm (codes : Fin d → Option (Fin m)) (fs : Fin d → Fin m) :
      (List.ofFn fun j => (some (eraseBit free i j), codes j, fs j)).filterMap Prod.fst =
        List.ofFn (eraseBit free i) := by
    rw [List.ofFn_eq_map (f := fun j => (some (eraseBit free i j), codes j, fs j)),
      List.ofFn_eq_map (f := eraseBit free i), List.filterMap_map]
    exact congrFun List.filterMap_eq_map _
  rw [hm, hlen] at ht
  exact ht

end PlanColumns

namespace PullMask

open ScalarCells
open Control (Runs)
open Turing.TM2 (step)
open Turing.TM2.Stmt

inductive Stack
  | mask | dots | maskRev | cells | cellsRev
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.mask, .dots, .maskRev, .cells, .cellsRev}, by intro k; cases k <;> simp⟩

inductive Label
  | offset | scan | restoreMask | restoreCells
  deriving DecidableEq

instance : Fintype Label :=
  ⟨{.offset, .scan, .restoreMask, .restoreCells}, by intro l; cases l <;> simp⟩

abbrev Alphabet (m : Nat) : Stack → Type
  | .mask | .maskRev => Bool
  | .dots => Option (Fin m)
  | .cells | .cellsRev => PivotScan.Cell m

instance (m : Nat) (k : Stack) : Fintype (Alphabet m k) := by
  cases k <;> exact inferInstance

abbrev Registers (m : Nat) := Fin m × Option Bool × Option (Fin m)
abbrev Stmt (m : Nat) := Turing.TM2.Stmt (Alphabet m) Label (Registers m)
abbrev Cfg (m : Nat) := Turing.TM2.Cfg (Alphabet m) Label (Registers m)

variable {m : Nat}

private def readMask (k : Stack) (h : Alphabet m k = Bool) (next : Stmt m) : Stmt m :=
  pop k (fun (r, _, g) b => (r, b.map (cast h), g)) next

private def readDot (next : Stmt m) : Stmt m :=
  pop .dots (fun (r, b, _) g => (r, b, g.join)) next

private def hasMask (v : Registers m) : Bool := v.2.1.isSome
private def clear (next : Stmt m) : Stmt m := load (fun (r, _, _) => (r, none, none)) next
private def go (l : Label) : Stmt m := clear (goto fun _ => l)
private def putMask (k : Stack) (h : Bool = Alphabet m k) (next : Stmt m) : Stmt m :=
  push k (fun (_, b, _) => cast h (b.getD false)) next
private def putCell (k : Stack) (h : PivotScan.Cell m = Alphabet m k) (next : Stmt m) : Stmt m :=
  push k (fun (r, b, g) => cast h (b.getD false, g.getD r)) next

/-- Form mask/coefficient cells in ambient order, restoring the mask and
consuming the offset-first vector of dot products. The residual is stored
in a finite register. -/
def program (p : PrimeCode m) : Label → Stmt m
  | .offset => readDot <|
    load (fun (r, _, g) => (table p .sub r (g.getD (encodeScalar p 0)), none, none))
      (goto fun _ => .scan)
  | .scan => readMask .mask rfl <|
    branch hasMask (readDot (putMask .maskRev rfl (putCell .cellsRev rfl (go .scan))))
      (go .restoreMask)
  | .restoreMask => readMask .maskRev rfl <|
    branch hasMask (putMask .mask rfl (go .restoreMask)) (go .restoreCells)
  | .restoreCells =>
    pop .cellsRev (fun (r, _, _) x => (r, x.map Prod.fst, x.map Prod.snd)) <|
      branch hasMask (putCell .cells rfl (go .restoreCells)) (clear halt)

def tapes (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) : (k : Stack) → List (Alphabet m k)
  | .mask => mask
  | .dots => dots
  | .maskRev => mr
  | .cells => cells
  | .cellsRev => cr

@[simp] private theorem tapes_mask (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) :
    tapes mask dots mr cells cr .mask = mask := rfl

@[simp] private theorem set_mask (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) (x : List (Alphabet m .mask)) :
    Function.update (tapes mask dots mr cells cr) Stack.mask x = tapes x dots mr cells cr := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_dots (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) :
    tapes mask dots mr cells cr .dots = dots := rfl

@[simp] private theorem set_dots (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) (x : List (Alphabet m .dots)) :
    Function.update (tapes mask dots mr cells cr) Stack.dots x = tapes mask x mr cells cr := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_maskRev (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) :
    tapes mask dots mr cells cr .maskRev = mr := rfl

@[simp] private theorem set_maskRev (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) (x : List (Alphabet m .maskRev)) :
    Function.update (tapes mask dots mr cells cr) Stack.maskRev x = tapes mask dots x cells cr := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_cells (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) :
    tapes mask dots mr cells cr .cells = cells := rfl

@[simp] private theorem set_cells (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) (x : List (Alphabet m .cells)) :
    Function.update (tapes mask dots mr cells cr) Stack.cells x = tapes mask dots mr x cr := by
  funext k
  cases k <;> rfl

@[simp] private theorem tapes_cellsRev (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) :
    tapes mask dots mr cells cr .cellsRev = cr := rfl

@[simp] private theorem set_cellsRev (mask : Word) (dots : List (Option (Fin m))) (mr : Word)
    (cells cr : List (PivotScan.Cell m)) (x : List (Alphabet m .cellsRev)) :
    Function.update (tapes mask dots mr cells cr) Stack.cellsRev x = tapes mask dots mr cells x := by
  funext k
  cases k <;> rfl

def cfg (l : Option Label) (r : Fin m) (mask : Word)
    (dots : List (Option (Fin m))) (mr : Word) (cells cr : List (PivotScan.Cell m)) : Cfg m :=
  ⟨l, (r, none, none), tapes mask dots mr cells cr⟩

local macro "mask_step" : tactic => `(tactic|
  simp [cfg, program, readMask, readDot, hasMask, clear, go, putMask, putCell])

private theorem restoreCells_runs (p : PrimeCode m) (r : Fin m) (mask : Word)
    (dots : List (Option (Fin m))) (cells cr : List (PivotScan.Cell m)) :
    Runs (program p) (cfg (some .restoreCells) r mask dots [] cells cr)
      (cfg none r mask dots [] (cr.reverse ++ cells) []) (cr.length + 1) := by
  induction cr generalizing cells with
  | nil =>
    exact Runs.one (by mask_step)
  | cons x xs ih =>
    have h : step (program p) (cfg (some .restoreCells) r mask dots [] cells (x :: xs)) =
        some (cfg (some .restoreCells) r mask dots [] (x :: cells) xs) := by
      mask_step
    have h' := (Runs.one h).trans (ih (x :: cells))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact h'.weaken (by omega)

private theorem restoreMask_runs (p : PrimeCode m) (r : Fin m) (mask mr : Word)
    (dots : List (Option (Fin m))) (cells cr : List (PivotScan.Cell m)) :
    Runs (program p) (cfg (some .restoreMask) r mask dots mr cells cr)
      (cfg (some .restoreCells) r (mr.reverse ++ mask) dots [] cells cr) (mr.length + 1) := by
  induction mr generalizing mask with
  | nil =>
    exact Runs.one (by mask_step)
  | cons b mr ih =>
    have h : step (program p) (cfg (some .restoreMask) r mask dots (b :: mr) cells cr) =
        some (cfg (some .restoreMask) r (b :: mask) dots mr cells cr) := by
      mask_step
    have h' := (Runs.one h).trans (ih (b :: mask))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact h'.weaken (by omega)

def packed (p : PrimeCode m) (mask : Word) (g : List (ZMod p.val.val)) :
    List (PivotScan.Cell m) :=
  List.zipWith (fun b a => (b, encodeScalar p a)) mask g

private theorem scan_runs (p : PrimeCode m) (r : Fin m) (mask mr : Word)
    (g : List (ZMod p.val.val)) (cells cr : List (PivotScan.Cell m))
    (hlen : mask.length = g.length) :
    Runs (program p) (cfg (some .scan) r mask (PullColumns.encodeVector p g) mr cells cr)
      (cfg (some .restoreMask) r [] [] (mask.reverse ++ mr) cells
        ((packed p mask g).reverse ++ cr)) (mask.length + 1) := by
  induction mask generalizing mr g cr with
  | nil =>
    have he : g = [] := List.length_eq_zero_iff.mp hlen.symm
    subst g
    exact Runs.one (by simp [packed, PullColumns.encodeVector]; mask_step)
  | cons b mask ih =>
    cases g with
    | nil => simp at hlen
    | cons a g =>
      have hs : step (program p)
          (cfg (some .scan) r (b :: mask) (PullColumns.encodeVector p (a :: g)) mr cells cr) =
          some (cfg (some .scan) r mask (PullColumns.encodeVector p g) (b :: mr) cells
            ((b, encodeScalar p a) :: cr)) := by
        simp only [PullColumns.encodeVector, List.map_cons]
        mask_step
      have hr := ih (b :: mr) g ((b, encodeScalar p a) :: cr) (by simpa using hlen)
      simp only [packed, List.zipWith_cons_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.length_cons]
      exact ((Runs.one hs).trans hr).weaken (by omega)

theorem runs (p : PrimeCode m) (rhs base : ZMod p.val.val) (mask : Word)
    (g : List (ZMod p.val.val)) (hlen : mask.length = g.length) :
    Runs (program p) (cfg (some .offset) (encodeScalar p rhs) mask
      (PullColumns.encodeVector p (base :: g)) [] [] [])
      (cfg none (encodeScalar p (rhs - base)) mask [] [] (packed p mask g) [])
      (3 * mask.length + 4) := by
  let r := encodeScalar p (rhs - base)
  have ho : step (program p) (cfg (some .offset) (encodeScalar p rhs) mask
      (PullColumns.encodeVector p (base :: g)) [] [] []) =
      some (cfg (some .scan) r mask (PullColumns.encodeVector p g) [] [] []) := by
    simp only [PullColumns.encodeVector, List.map_cons]
    simp [cfg, program, readDot, table_exact, Op.eval, r]
  have hs := scan_runs p r mask [] g [] [] hlen
  simp only [List.append_nil] at hs
  have hm := restoreMask_runs p r [] mask.reverse [] [] (packed p mask g).reverse
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hm
  have hc := restoreCells_runs p r mask [] [] (packed p mask g).reverse
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hc
  have hp : (packed p mask g).length = mask.length := by
    simp [packed, List.length_zipWith, hlen]
  rw [hp] at hc
  exact ((((Runs.one ho).trans hs).trans hm).trans hc).weaken (by omega)

theorem runs_ofFn (p : PrimeCode m) {d : Nat} (rhs base : ZMod p.val.val)
    (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) :
    Runs (program p) (cfg (some .offset) (encodeScalar p rhs) (List.ofFn free)
      (PullColumns.encodeVector p (base :: List.ofFn g)) [] [] [])
      (cfg none (encodeScalar p (rhs - base)) (List.ofFn free) [] []
        ((List.ofFn fun j => (free j, g j)).map (PivotScan.encodeCell p)) [])
      (3 * d + 4) := by
  have h := runs p rhs base (List.ofFn free) (List.ofFn g) (by simp)
  have hz : packed p (List.ofFn free) (List.ofFn g) =
      (List.ofFn fun j => (free j, g j)).map (PivotScan.encodeCell p) := by
    apply List.ext_getElem
    · simp [packed]
    · intro i hi hj
      simp [packed, PivotScan.encodeCell]
  simpa only [List.length_ofFn, hz] using h

end PullMask
open EliminationBlockSpec (Block)

inductive Work
  | row | rowRev | matrixRev | dots | dotsRev | maskRev | cells | cellsRev
  | scanIndex | lookupIndex | planIndex | staged | pivot | pivotRev
  | modes | factors | newMatrix | buffer
  deriving DecidableEq

instance : Fintype Work :=
  ⟨{.row, .rowRev, .matrixRev, .dots, .dotsRev, .maskRev, .cells, .cellsRev,
     .scanIndex, .lookupIndex, .planIndex, .staged, .pivot, .pivotRev,
     .modes, .factors, .newMatrix, .buffer}, by intro k; cases k <;> simp⟩

abbrev Key := EliminationBlockSpec.Stack Work

abbrev WorkAlphabet (m : Nat) : Work → Type
  | .maskRev => Bool
  | .cells | .cellsRev | .scanIndex => PivotScan.Cell m
  | .planIndex => Unit
  | .staged => PlanColumns.PlanCell m
  | _ => Option (Fin m)

instance (m : Nat) (k : Work) : Fintype (WorkAlphabet m k) := by
  cases k <;> infer_instance

abbrev Alphabet (m : Nat) := EliminationBlockSpec.Alphabet m (WorkAlphabet m)
abbrev Tapes (m : Nat) := (k : Key) → List (Alphabet m k)
abbrev Store (m : Nat) (R : Type) := Control.Store (Alphabet m) R
abbrev Proc (m : Nat) (R : Type) := Control.Procedure (Alphabet m) R

def publicTapes {m : Nat} (mask : List Bool) (matrix : List (Option (Fin m)))
    (coefficients : List (Fin m)) : Tapes m
  | .mask => mask
  | .matrix => matrix
  | .coefficients => coefficients
  | .scratch _ => []

abbrev setTape {m : Nat} (s : Tapes m) (k : Key) (xs : List (Alphabet m k)) : Tapes m :=
  Function.update s k xs

abbrev Early (m : Nat) :=
  PullColumns.Registers m × (PullMask.Registers m × (PivotScan.Registers m × Option (Fin m)))

abbrev EarlyRegisters (m : Nat) := EliminationBlockSpec.Registers m (Early m)

namespace Semantic

open EliminationBlockSpec ScalarCells
open scoped BigOperators

variable {m p d : Nat}

theorem columnWord_length (encode : ZMod p → Fin m) (x : Fin d → ZMod p) :
    (columnWord encode x).length = d + 1 := by
  simp [columnWord]

theorem matrixWord_length (encode : ZMod p → Fin m) (B : Block p d) :
    (matrixWord encode B).length = (d + 1) * (d + 1) := by
  simp only [matrixWord, List.length_append, columnWord_length, List.length_flatMap,
    List.map_const', List.length_ofFn, List.sum_replicate_nat]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem residue_eq (hm : 3 ≤ m) (q : PrimeCode m) :
    residue hm q.property.1 q.property.2 = encodeScalar q := rfl

theorem encodeScalar_injective (q : PrimeCode m) :
    Function.Injective (encodeScalar q) := by
  have : NeZero q.val.val := ⟨q.property.1.ne_zero⟩
  intro x y h
  exact ZMod.val_injective _ (congrArg Fin.val h)

theorem encoded_nonzero (q : PrimeCode m) (x : ZMod q.val.val) :
    decide (encodeScalar q x ≠ encodeScalar q 0) = decide (x ≠ 0) := by
  simp [encodeScalar_injective q |>.eq_iff]

theorem columnWord_eq (q : PrimeCode m) (x : Fin d → ZMod q.val.val) :
    columnWord (encodeScalar q) x = PullColumns.encodeColumn q (List.ofFn x) := by
  simp [columnWord, PullColumns.encodeColumn, PullColumns.encodeVector, List.map_ofFn,
    Function.comp_def]

theorem matrixWord_eq (q : PrimeCode m) (B : Block q.val.val d) :
    matrixWord (encodeScalar q) B =
      (List.ofFn B.offset :: List.ofFn (fun j => List.ofFn (B.column j))).flatMap
        (PullColumns.encodeColumn q) := by
  rw [matrixWord, List.flatMap_cons, columnWord_eq]
  rw [show (List.ofFn (fun j => List.ofFn (B.column j))) =
    (List.ofFn B.column).map (fun x => List.ofFn x) from
      by simpa only [Function.comp_def] using
        (List.map_ofFn (f := B.column) (g := fun x => List.ofFn x)).symm,
    List.flatMap_map]
  exact congrArg (fun f => PullColumns.encodeColumn q (List.ofFn B.offset) ++
    (List.ofFn B.column).flatMap f) (funext (columnWord_eq q))

theorem firstPivot_eq (B : Block p d) (a : Fin d → ZMod p) :
    firstPivot B a = (List.finRange d).find? (fun j => B.free j && (dot a (B.column j) != 0)) := by
  unfold firstPivot
  apply congrArg (fun accept => (List.finRange d).find? accept)
  funext j
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]

theorem planErase_eq (free : Fin d → Bool) (j : Fin d) :
    PlanColumns.eraseBit free j = erase free j := by
  funext k
  rw [Bool.eq_iff_iff]
  simp only [PlanColumns.eraseBit, erase, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]

theorem update_none [Fact p.Prime] (B : Block p d) (a : Fin d → ZMod p) (rhs : ZMod p)
    (h : firstPivot B a = none) :
    update B a rhs = ⟨decide (rhs - dot a B.offset ≠ 0), B⟩ := by
  simp [update, h]

theorem update_pivot (q : PrimeCode m) (B : Block q.val.val d)
    (a : Fin d → ZMod q.val.val) (rhs : ZMod q.val.val)
    (j : Fin d) (h : firstPivot B a = some j) :
    letI : Fact q.val.val.Prime := ⟨q.property.1⟩
    let g := fun k => dot a (B.column k)
    let r := rhs - dot a B.offset
    let basePlan : ReplaceColumns.Plan q := (.augment, r / g j)
    let plan : Fin d → ReplaceColumns.Plan q := fun k =>
      (if PlanColumns.eraseBit B.free j k then .contract else .erase, g k / g j)
    let newBase := List.ofFn (fun i =>
      basePlan.1.eval q basePlan.2 (B.offset i) (B.column j i))
    let newColumns := List.ofFn (fun k => List.ofFn fun i =>
      (plan k).1.eval q (plan k).2 (B.column k i) (B.column j i))
    let out := update B a rhs
    out.inconsistent = false ∧
      out.block.free = PlanColumns.eraseBit B.free j ∧
      matrixWord (encodeScalar q) out.block =
        (newBase :: newColumns).flatMap (PullColumns.encodeColumn q) := by
  dsimp only
  have : Fact q.val.val.Prime := ⟨q.property.1⟩
  have hcol (k i : Fin d) :
      RankOne.Mode.eval
        (if PlanColumns.eraseBit B.free j k then .contract else .erase)
        q (dot a (B.column k) / dot a (B.column j)) (B.column k i) (B.column j i) =
      if erase B.free j k then
        B.column k i - (dot a (B.column k) / dot a (B.column j)) * B.column j i else 0 := by
    rw [planErase_eq]
    cases erase B.free j k <;> simp [RankOne.Mode.eval]
  simp only [update, h]
  refine ⟨trivial, (planErase_eq B.free j).symm, ?_⟩
  rw [matrixWord_eq]
  exact congrArg (fun cs => (_ :: cs).flatMap (PullColumns.encodeColumn q)) <|
    congrArg List.ofFn <| funext fun k => congrArg List.ofFn <| funext fun i => (hcol k i).symm

end Semantic

theorem outputShape : EliminationBlockSpec.OutputShape := by
  intro m p d hm hp hd B a rhs
  exact ⟨List.length_ofFn, Semantic.columnWord_length _ _,
    fun _ => Semantic.columnWord_length _ _, Semantic.matrixWord_length _ _⟩
namespace EarlyStage

open ScalarCells Control
open EliminationBlockSpec (matrixWord dot firstPivot)

private def pullKeys : PullColumns.Stack ↪ Key where
  toFun
    | .row => .scratch .row
    | .rowRev => .scratch .rowRev
    | .matrix => .matrix
    | .matrixRev => .scratch .matrixRev
    | .result => .scratch .dots
    | .resultRev => .scratch .dotsRev
  inj' := by
    intro x y h
    cases x <;> cases y <;> first | rfl | contradiction

private def pullSymbols (m : Nat) (k : PullColumns.Stack) :
    PullColumns.Cell m ≃ Alphabet m (pullKeys k) := by
  cases k <;> exact Equiv.refl _

private def maskKeys : PullMask.Stack ↪ Key where
  toFun
    | .mask => .mask
    | .dots => .scratch .dots
    | .maskRev => .scratch .maskRev
    | .cells => .scratch .cells
    | .cellsRev => .scratch .cellsRev
  inj' := by
    intro x y h
    cases x <;> cases y <;> first | rfl | contradiction

private def maskSymbols (m : Nat) (k : PullMask.Stack) :
    PullMask.Alphabet m k ≃ Alphabet m (maskKeys k) := by
  cases k <;> exact Equiv.refl _

private def scanKeys : PivotScan.Stack ↪ Key where
  toFun
    | .cells => .scratch .cells
    | .moved => .scratch .cellsRev
    | .index => .scratch .scanIndex
  inj' := by
    intro x y h
    cases x <;> cases y <;> first | rfl | contradiction

private def scanSymbols (m : Nat) (k : PivotScan.Stack) :
    PivotScan.Cell m ≃ Alphabet m (scanKeys k) := by
  cases k <;> exact Equiv.refl _

private def pullProcedure {m : Nat} (p : PrimeCode m) :
    Procedure (fun _ : PullColumns.Stack => PullColumns.Cell m) (PullColumns.Registers m) :=
  ⟨PullColumns.Label, .scan, PullColumns.program p⟩

private def maskProcedure {m : Nat} (p : PrimeCode m) :
    Procedure (PullMask.Alphabet m) (PullMask.Registers m) :=
  ⟨PullMask.Label, .offset, PullMask.program p⟩

private def scanProcedure {m : Nat} (p : PrimeCode m) :
    Procedure (fun _ : PivotScan.Stack => PivotScan.Cell m) (PivotScan.Registers m) :=
  ⟨PivotScan.Label, .seek, PivotScan.program p⟩


private abbrev PublicRegisters (m : Nat) := Fin m × Bool

def reset {m : Nat} (p : PrimeCode m) : Early m :=
  ((encodeScalar p 0, none, none), (encodeScalar p 0, none, none), (none, none), none)

private def pullRegisters (m : Nat) : EarlyRegisters m ≃
    PullColumns.Registers m ×
      (PublicRegisters m × (PullMask.Registers m × (PivotScan.Registers m × Option (Fin m)))) where
  toFun := fun (pub, pull, mask, scan, transfer) => (pull, pub, mask, scan, transfer)
  invFun := fun (pull, pub, mask, scan, transfer) => (pub, pull, mask, scan, transfer)
  left_inv _ := rfl
  right_inv _ := rfl

private def maskRegisters (m : Nat) : EarlyRegisters m ≃
    PullMask.Registers m ×
      (PublicRegisters m × (PullColumns.Registers m × (PivotScan.Registers m × Option (Fin m)))) where
  toFun := fun (pub, pull, mask, scan, transfer) => (mask, pub, pull, scan, transfer)
  invFun := fun (mask, pub, pull, scan, transfer) => (pub, pull, mask, scan, transfer)
  left_inv _ := rfl
  right_inv _ := rfl

private def scanRegisters (m : Nat) : EarlyRegisters m ≃
    PivotScan.Registers m ×
      (PublicRegisters m × (PullColumns.Registers m × (PullMask.Registers m × Option (Fin m)))) where
  toFun := fun (pub, pull, mask, scan, transfer) => (scan, pub, pull, mask, transfer)
  invFun := fun (scan, pub, pull, mask, transfer) => (pub, pull, mask, scan, transfer)
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev TransferFixed (m : Nat) :=
  PublicRegisters m × Fin m × Option (Option (Fin m)) × PullMask.Registers m × PivotScan.Registers m

private abbrev TransferState (m : Nat) :=
  (TransferFixed m × Option (Option (Fin m))) × Option (Fin m)

private def transferRegisterOrder (m : Nat) : EarlyRegisters m ≃ TransferState m where
  toFun := fun (pub, (acc, tmp, spare), mask, scan, transfer) =>
    (((pub, acc, spare, mask, scan), tmp), transfer)
  invFun := fun (((pub, acc, spare, mask, scan), tmp), transfer) =>
    (pub, (acc, tmp, spare), mask, scan, transfer)
  left_inv _ := rfl
  right_inv _ := rfl

private def transferRegisters (m : Nat) : EarlyRegisters m ≃ TransferState m × Unit where
  toFun v := (transferRegisterOrder m v, ())
  invFun v := (transferRegisterOrder m).symm v.1
  left_inv _ := rfl
  right_inv _ := rfl

private def identityTape : Key ↪ Key := Function.Embedding.refl Key

private def identitySymbol (m : Nat) (k : Key) : Alphabet m k ≃ Alphabet m (identityTape k) :=
  Equiv.refl _

private def rowReverse (m : Nat) : Alphabet m (.scratch .rowRev) ≃ Alphabet m (.scratch .row) :=
  Equiv.refl _

private def prepare {m : Nat} (p : PrimeCode m) : Proc m (EarlyRegisters m) :=
  TypedCall.procedure identityTape (identitySymbol m) (transferRegisters m)
    (StackOps.transferForward (.coefficients : Key) (.scratch .rowRev) (.scratch .row)
      some (rowReverse m) (encodeScalar p 0) none)

private def pull {m : Nat} (p : PrimeCode m) : Proc m (EarlyRegisters m) :=
  TypedCall.procedure pullKeys (pullSymbols m) (pullRegisters m) (pullProcedure p)

private def initMaskStmt (m : Nat) :
    Turing.TM2.Stmt (Alphabet m) Empty (EarlyRegisters m) :=
  .load (fun (pub, pull, _, scan, transfer) => (pub, pull, (pub.1, none, none), scan, transfer)) .halt

private def initMask (m : Nat) : Proc m (EarlyRegisters m) :=
  Procedure.atom (initMaskStmt m)

private def mask {m : Nat} (p : PrimeCode m) : Proc m (EarlyRegisters m) :=
  TypedCall.procedure maskKeys (maskSymbols m) (maskRegisters m) (maskProcedure p)

private def scan {m : Nat} (p : PrimeCode m) : Proc m (EarlyRegisters m) :=
  TypedCall.procedure scanKeys (scanSymbols m) (scanRegisters m) (scanProcedure p)

def procedure {m : Nat} (p : PrimeCode m) : Proc m (EarlyRegisters m) :=
  (prepare p).seq ((pull p).seq ((initMask m).seq ((mask p).seq (scan p))))

def before {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  (((encodeScalar p rhs, false), reset p), publicTapes (List.ofFn B.free)
    (matrixWord (encodeScalar p) B) (List.ofFn (encodeScalar p ∘ a)))

private def emptyPublic {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d) : Tapes m :=
  publicTapes (List.ofFn B.free) (matrixWord (encodeScalar p) B) []

def taggedTapes {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) : Tapes m :=
  setTape (emptyPublic p B) (.scratch .row) (PullColumns.encodeVector p (List.ofFn a))

private def projectedTapes {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) : Tapes m :=
  setTape (taggedTapes p B a) (.scratch .dots)
    (PullColumns.encodeVector p (dot a B.offset :: List.ofFn fun j => dot a (B.column j)))

def cells {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) : List (PivotScan.Cell m) :=
  (List.ofFn fun j => (B.free j, dot a (B.column j))).map (PivotScan.encodeCell p)

def zippedTapes {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) : Tapes m :=
  setTape (taggedTapes p B a) (.scratch .cells) (cells p B a)

def scannedTapes {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) : Tapes m :=
  setTape (zippedTapes p B a) (.scratch .scanIndex)
    (List.replicate (((firstPivot B a).map Fin.val).getD d) (false, encodeScalar p 0))

def after {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  (((encodeScalar p rhs, false), (encodeScalar p 0, none, none),
    (encodeScalar p (rhs - dot a B.offset), none, none),
    ((firstPivot B a).map (fun j => encodeScalar p (dot a (B.column j))), none), none),
    scannedTapes p B a)


private def rowReady {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  ((before p B a rhs).1, taggedTapes p B a)

private def dotsReady {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  ((before p B a rhs).1, projectedTapes p B a)

private def maskReady {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  (((encodeScalar p rhs, false), (encodeScalar p 0, none, none),
    (encodeScalar p rhs, none, none), (none, none), none), projectedTapes p B a)

private def cellsReady {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) : Store m (EarlyRegisters m) :=
  (((encodeScalar p rhs, false), (encodeScalar p 0, none, none),
    (encodeScalar p (rhs - dot a B.offset), none, none), (none, none), none), zippedTapes p B a)

private theorem prepare_runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (prepare p).Runs (before p B a rhs) (rowReady p B a rhs) (2 * d + 2) := by
  let s := (before p B a rhs).2
  let r : TransferFixed m := ((encodeScalar p rhs, false), encodeScalar p 0, (none : Option (Option (Fin m))),
    (encodeScalar p 0, none, none), (none, none))
  have h := StackOps.transferForward_runs (.coefficients : Key) (.scratch .rowRev) (.scratch .row)
    (by decide) (by decide) (by decide) some (rowReverse m)
    (encodeScalar p 0) none r none none s rfl
  have hTapes : Function.update (Function.update s (.scratch .row)
      (List.append ((s .coefficients).map (some : Fin m → Option (Fin m)))
        (s (.scratch .row)))) .coefficients [] =
      taggedTapes p B a := by
    have htags : List.append ((s .coefficients).map (some : Fin m → Option (Fin m)))
        (s (.scratch .row)) = PullColumns.encodeVector p (List.ofFn a) := by
      change ((List.ofFn (encodeScalar p ∘ a)).map some) ++ [] = _
      simp [List.map_ofFn, PullColumns.encodeVector, Function.comp_def]
    erw [htags]
    funext k
    cases k with
    | mask => rfl
    | matrix => rfl
    | coefficients => rfl
    | scratch k => cases k <;> rfl
  have hLength : (s .coefficients).length = d := List.length_ofFn
  erw [hTapes, hLength] at h
  unfold prepare
  apply TypedCall.procedure_frame_runs identityTape (identitySymbol m) (transferRegisters m) _ 
    (extra := ()) (a := (((r, none), none), s)) (b := (((r, none), none), taggedTapes p B a))
  · rfl
  · rfl
  · intro k
    change s k = List.map id (s k)
    rw [List.map_id_fun]
    rfl
  · intro k
    change taggedTapes p B a k = List.map id (taggedTapes p B a k)
    rw [List.map_id_fun]
    rfl
  · intro j hj
    exact False.elim (hj j rfl)
  · exact h

private theorem pull_runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (pull p).Runs (rowReady p B a rhs) (dotsReady p B a rhs) ((3 * d + 4) * (d + 1) + 3) := by
  let row := PullColumns.encodeVector p (List.ofFn a)
  let mat := matrixWord (encodeScalar p) B
  let dots := PullColumns.encodeVector p (dot a B.offset :: List.ofFn fun j => dot a (B.column j))
  have h := PullColumns.runs_ofFn p a B.offset B.column
  change (pullProcedure p).Runs
    ((encodeScalar p 0, none, none), PullColumns.tapes row [] _ [] [] [])
    ((encodeScalar p 0, none, none), PullColumns.tapes row [] _ [] dots []) _ at h
  rw [← Semantic.matrixWord_eq p B] at h
  unfold pull
  apply TypedCall.procedure_frame_runs pullKeys (pullSymbols m) (pullRegisters m) _ 
    (extra := ((encodeScalar p rhs, false), (encodeScalar p 0, none, none), (none, none), none))
    (a := ((encodeScalar p 0, none, none), PullColumns.tapes row [] mat [] [] []))
    (b := ((encodeScalar p 0, none, none), PullColumns.tapes row [] mat [] dots []))
  · rfl
  · rfl
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro j hj
    have hj' : j ≠ .scratch .dots := Ne.symm (hj .result)
    exact Function.update_of_ne hj' _ _
  · exact h

private theorem mask_init_runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (initMask m).Runs (dotsReady p B a rhs) (maskReady p B a rhs) 1 :=
  Procedure.atom_runs _ rfl

private theorem mask_runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (mask p).Runs (maskReady p B a rhs) (cellsReady p B a rhs) (3 * d + 4) := by
  let dots := PullColumns.encodeVector p (dot a B.offset :: List.ofFn fun j => dot a (B.column j))
  let r : PullMask.Registers m := (encodeScalar p (rhs - dot a B.offset), none, none)
  let x := PullMask.tapes (List.ofFn B.free) dots [] [] []
  let y := PullMask.tapes (List.ofFn B.free) [] [] (cells p B a) []
  have h : (maskProcedure p).Runs ((encodeScalar p rhs, none, none), x) (r, y) (3 * d + 4) :=
    PullMask.runs_ofFn p rhs (dot a B.offset) B.free (fun j => dot a (B.column j))
  unfold mask
  apply TypedCall.procedure_frame_runs maskKeys (maskSymbols m) (maskRegisters m) _
    (extra := ((encodeScalar p rhs, false), (encodeScalar p 0, none, none), (none, none), none))
    (a := ((encodeScalar p rhs, none, none), x)) (b := (r, y))
  · rfl
  · rfl
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro j hj
    have hdot : j ≠ .scratch .dots := Ne.symm (hj .dots)
    have hcell : j ≠ .scratch .cells := Ne.symm (hj .cells)
    change (zippedTapes p B a) j = (projectedTapes p B a) j
    exact (Function.update_of_ne hcell _ _).trans (Function.update_of_ne hdot _ _).symm
  · exact h

private theorem scan_runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (scan p).Runs (cellsReady p B a rhs) (after p B a rhs) (2 * d + 2) := by
  let selected := firstPivot B a
  let x := PivotScan.tapes (cells p B a) [] []
  let y := PivotScan.tapes (cells p B a) []
    (List.replicate ((selected.map Fin.val).getD d) (false, encodeScalar p 0))
  let scanned : PivotScan.Registers m :=
    (selected.map (fun j => encodeScalar p (dot a (B.column j))), none)
  have h : (scanProcedure p).Runs ((none, none), x) (scanned, y) (2 * d + 2) := by
    have h := PivotScan.runs_ofFn p B.free (fun j => dot a (B.column j))
    simpa [Procedure.Runs, scanProcedure, config, PivotScan.cfg, x, y, cells,
      scanned, selected, Semantic.firstPivot_eq, Option.map_map, Function.comp_def] using h
  unfold scan
  apply TypedCall.procedure_frame_runs scanKeys (scanSymbols m) (scanRegisters m) _
    (extra := ((encodeScalar p rhs, false), (encodeScalar p 0, none, none),
      (encodeScalar p (rhs - dot a B.offset), none, none), none))
    (a := ((none, none), x)) (b := (scanned, y))
  · rfl
  · rfl
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro k
    cases k <;> first | rfl | (change _ = List.map id _; rw [List.map_id_fun]; rfl)
  · intro j hj
    have hidx : j ≠ .scratch .scanIndex := Ne.symm (hj .index)
    exact Function.update_of_ne hidx _ _
  · exact h

theorem runs {m d : Nat} (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (procedure p).Runs (before p B a rhs) (after p B a rhs) (3 * d * d + 14 * d + 16) := by
  have h := Procedure.seq_runs (prepare_runs p B a rhs)
    (Procedure.seq_runs (pull_runs p B a rhs) (Procedure.seq_runs (mask_init_runs p B a rhs)
      (Procedure.seq_runs (mask_runs p B a rhs) (scan_runs p B a rhs))))
  have htime : 2 * d + 2 + ((3 * d + 4) * (d + 1) + 3 + (1 + (3 * d + 4 + (2 * d + 2)))) =
      3 * d * d + 14 * d + 16 := by ring
  rw [htime] at h
  exact h

end EarlyStage
namespace Assembly

open Control (Procedure)
open ScalarCells (PrimeCode encodeScalar)
open Turing.TM2.Stmt

abbrev Late (m : Nat) :=
  MatrixColumn.Registers m × (PlanColumns.Registers m ×
    (ReplaceColumns.Registers m × (Bool × Option (Option (Fin m)))))

abbrev Registers (m : Nat) := EliminationBlockSpec.Registers m (Early m × Late m)

private def resetLate (p : PrimeCode m) : Late m :=
  (none, (encodeScalar p 0, encodeScalar p 0, false, none, none, false),
    (.erase, encodeScalar p 0, none, none), false, none)

variable {m : Nat}

private def residual (v : Registers m) : Fin m := v.2.1.2.1.1

private def divisor (v : Registers m) : Option (Fin m) := v.2.1.2.2.1.1

private def earlyRegs : Registers m ≃ EarlyRegisters m × Late m where
  toFun v := ((v.1, v.2.1), v.2.2)
  invFun v := (v.1.1, v.1.2, v.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private def matrixRegs : Registers m ≃ MatrixColumn.Registers m ×
    (EarlyRegisters m × (PlanColumns.Registers m ×
      (ReplaceColumns.Registers m × (Bool × Option (Option (Fin m)))))) where
  toFun v := (v.2.2.1, (v.1, v.2.1), v.2.2.2)
  invFun v := (v.2.1.1, v.2.1.2, v.1, v.2.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private def planRegs : Registers m ≃ PlanColumns.Registers m ×
    (EarlyRegisters m × MatrixColumn.Registers m ×
      (ReplaceColumns.Registers m × (Bool × Option (Option (Fin m))))) where
  toFun v := (v.2.2.2.1, (v.1, v.2.1), v.2.2.1, v.2.2.2.2)
  invFun v := (v.2.1.1, v.2.1.2, v.2.2.1, v.1, v.2.2.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private def replaceRegs : Registers m ≃ ReplaceColumns.Registers m ×
    (EarlyRegisters m × MatrixColumn.Registers m × PlanColumns.Registers m ×
      (Bool × Option (Option (Fin m)))) where
  toFun v := (v.2.2.2.2.1, (v.1, v.2.1), v.2.2.1, v.2.2.2.1, v.2.2.2.2.2)
  invFun v := (v.2.1.1, v.2.1.2, v.2.2.1, v.2.2.2.1, v.1, v.2.2.2.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private abbrev Rest (m : Nat) :=
  EarlyRegisters m × MatrixColumn.Registers m ×
    PlanColumns.Registers m × ReplaceColumns.Registers m

private def clearRegs : Registers m ≃ (Rest m × Option (Option (Fin m))) × Bool where
  toFun v := ((((v.1, v.2.1), v.2.2.1, v.2.2.2.1, v.2.2.2.2.1), v.2.2.2.2.2.2),
    v.2.2.2.2.2.1)
  invFun v :=
    (v.1.1.1.1, v.1.1.1.2, v.1.1.2.1, v.1.1.2.2.1, v.1.1.2.2.2, v.2, v.1.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private def moveRegs : Registers m ≃ (Rest m × Bool) × Option (Option (Fin m)) where
  toFun v := ((((v.1, v.2.1), v.2.2.1, v.2.2.2.1, v.2.2.2.2.1), v.2.2.2.2.2.1),
    v.2.2.2.2.2.2)
  invFun v :=
    (v.1.1.1.1, v.1.1.1.2, v.1.1.2.1, v.1.1.2.2.1, v.1.1.2.2.2, v.1.2, v.2)
  left_inv := by intro v; rfl
  right_inv := by intro v; rfl

private abbrev putIndex {m : Nat} (s : Tapes m) (cells : List (PivotScan.Cell m))
    (lookup : List (Option (Fin m))) (plan : List Unit) : Tapes m :=
  setTape (setTape (setTape s (.scratch .scanIndex) cells) (.scratch .lookupIndex) lookup)
    (.scratch .planIndex) plan

/-- Consume the unary ordinal once and prepare the two different index alphabets.
The matrix lookup index skips the offset column. -/
private def indices : Proc m (Registers m) where
  Label := Unit
  entry := ()
  code _ :=
    pop (.scratch .scanIndex)
      (fun v o => clearRegs.symm ((clearRegs v).1, o.isSome)) <|
      branch (fun v => (clearRegs v).2)
        (push (.scratch .lookupIndex) (fun _ => none) <|
          push (.scratch .planIndex) (fun _ => ()) (goto fun _ => ()))
        (push (.scratch .lookupIndex) (fun _ => none) halt)

private theorem indices_loop (v : (Rest m × Option (Option (Fin m)))) (s : Tapes m)
    (xs : List (PivotScan.Cell m)) (lookup : List (Option (Fin m))) (plan : List Unit)
    (b : Bool) :
    indices.Runs (clearRegs.symm (v, b), putIndex s xs lookup plan)
      (clearRegs.symm (v, false),
        putIndex s [] (List.replicate (xs.length + 1) none ++ lookup)
          (List.replicate xs.length () ++ plan)) (xs.length + 1) := by
  induction xs generalizing lookup plan b with
  | nil =>
    apply Control.Runs.one
    let t := setTape (setTape (putIndex s [] lookup plan) (.scratch .scanIndex) [])
      (.scratch .lookupIndex) (none :: lookup)
    have ht : t = putIndex s [] (none :: lookup) plan := by
      funext k
      cases k with
      | scratch k => cases k <;> rfl
      | _ => rfl
    change some (Turing.TM2.Cfg.mk (none : Option Unit) (clearRegs.symm (v, false)) t) =
      some (Turing.TM2.Cfg.mk none (clearRegs.symm (v, false))
        (putIndex s [] (none :: lookup) plan))
    rw [ht]
  | cons x xs ih =>
    have hs : Turing.TM2.step indices.code
        (Control.config (some indices.entry) (clearRegs.symm (v, b),
          putIndex s (x :: xs) lookup plan)) =
        some (Control.config (some indices.entry) (clearRegs.symm (v, true),
          putIndex s xs (none :: lookup) (() :: plan))) := by
      let t := setTape (setTape (setTape (putIndex s (x :: xs) lookup plan)
        (.scratch .scanIndex) xs) (.scratch .lookupIndex) (none :: lookup))
        (.scratch .planIndex) (() :: plan)
      have ht : t = putIndex s xs (none :: lookup) (() :: plan) := by
        funext k
        cases k with
        | scratch k => cases k <;> rfl
        | _ => rfl
      change some (Turing.TM2.Cfg.mk (some ()) (clearRegs.symm (v, true)) t) =
        some (Turing.TM2.Cfg.mk (some ()) (clearRegs.symm (v, true))
          (putIndex s xs (none :: lookup) (() :: plan)))
      rw [ht]
    have h := (Control.Runs.one hs).trans (ih (none :: lookup) (() :: plan) true)
    simpa [Procedure.Runs, List.replicate_succ', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem putIndex_same (s : Tapes m) :
    putIndex s (s (.scratch .scanIndex)) (s (.scratch .lookupIndex))
      (s (.scratch .planIndex)) = s := by simp [putIndex]

private theorem indices_runs (v : Registers m) (s : Tapes m)
    (lookup : s (.scratch .lookupIndex) = []) (plan : s (.scratch .planIndex) = []) :
    indices.Runs (v, s) (clearRegs.symm ((clearRegs v).1, false),
      putIndex s [] (List.replicate ((s (.scratch .scanIndex)).length + 1) none)
        (List.replicate (s (.scratch .scanIndex)).length ())) ((s (.scratch .scanIndex)).length + 1) := by
  have h := indices_loop (clearRegs v).1 s (s (.scratch .scanIndex))
    (s (.scratch .lookupIndex)) (s (.scratch .planIndex)) (clearRegs v).2
  rw [putIndex_same] at h
  erw [lookup, plan, List.append_nil, List.append_nil] at h
  exact h

end Assembly

namespace Assembly

open Control (Procedure)
open Control.StackOps (transfer)

variable {m : Nat}

/-- Move the new dense matrix to the public tape in its existing order. -/
private def installMatrix : Proc m (Registers m) :=
  TypedCall.repack moveRegs <|
    (transfer (Γ := Alphabet m) (.scratch .newMatrix) (.scratch .buffer) id none).seq
      (transfer (Γ := Alphabet m) (.scratch .buffer) .matrix id none)

private theorem installMatrix_runs (v : Registers m) (s : Tapes m)
    (matrixEmpty : s .matrix = []) (bufferEmpty : s (.scratch .buffer) = []) :
    installMatrix.Runs (v, s)
      (moveRegs.symm ((moveRegs v).1, none),
        setTape (setTape s .matrix (s (.scratch .newMatrix))) (.scratch .newMatrix) [])
      (2 * (s (.scratch .newMatrix)).length + 2) := by
  let src : Key := .scratch .newMatrix
  let buf : Key := .scratch .buffer
  let mid := setTape (setTape s buf (s src).reverse) src []
  have ha := Control.StackOps.transfer_runs (Γ := Alphabet m) src buf (by decide) id none
    (moveRegs v).1 (moveRegs v).2 s
  erw [show (s src).map id = s src from List.map_id _, show s buf = [] from bufferEmpty,
    List.append_nil] at ha
  have ha' : (transfer (Γ := Alphabet m) src buf id none).Runs (moveRegs v, s)
      (((moveRegs v).1, none), mid) ((s src).length + 1) := by
    exact ha
  have hb := Control.StackOps.transfer_runs (Γ := Alphabet m) buf .matrix (by decide) id none
    (moveRegs v).1 none mid
  have hbuf : mid buf = (s src).reverse := by
    dsimp only [mid, setTape]
    erw [Function.update_of_ne (show buf ≠ src by decide), Function.update_self]
  have hmatrix : mid .matrix = [] := by
    dsimp only [mid, setTape]
    erw [Function.update_of_ne (show (.matrix : Key) ≠ src by decide),
      Function.update_of_ne (show (.matrix : Key) ≠ buf by decide), matrixEmpty]
  have hs : setTape (setTape mid .matrix (s src)) buf [] =
      setTape (setTape s .matrix (s src)) src [] := by
    have hclean : Function.update s buf [] = s := by
      exact (congrArg (Function.update s buf) bufferEmpty).symm.trans (Function.update_eq_self buf s)
    dsimp only [mid, setTape]
    erw [Function.update_comm (show (.matrix : Key) ≠ buf by decide),
      Function.update_comm (show src ≠ buf by decide), Function.update_idem, hclean,
      Function.update_comm (show src ≠ .matrix by decide)]
  erw [show (mid buf).map id = mid buf from List.map_id _, hbuf, hmatrix,
    List.reverse_reverse, List.append_nil, List.length_reverse] at hb
  change (transfer (Γ := Alphabet m) buf .matrix id none).Runs _ _
    ((s src).length + 1) at hb
  have hb' : (transfer (Γ := Alphabet m) buf .matrix id none).Runs
      (((moveRegs v).1, none), mid)
      (((moveRegs v).1, none), setTape (setTape mid .matrix (s src)) buf [])
      ((s src).length + 1) := hb
  rw [hs] at hb'

  have h := Procedure.seq_runs ha' hb'
  unfold installMatrix
  apply TypedCall.repack_runs
  simp only [Equiv.apply_symm_apply]
  exact h.weaken (by dsimp only [src]; omega)

private def clearTapes (keys : List Key) : Proc m (Registers m) :=
  TypedCall.repack clearRegs (Control.StackOps.clearMany keys)

private theorem clearTapes_runs (keys : List Key) (hn : keys.Nodup)
    (v : Registers m) (s : Tapes m) :
    (clearTapes keys).Runs (v, s)
      (clearRegs.symm ((clearRegs v).1, if keys.isEmpty then (clearRegs v).2 else false),
        fun k => if k ∈ keys then [] else s k)
      ((keys.map fun k => (s k).length + 1).sum + 1) := by
  apply TypedCall.repack_runs
  simp only [Equiv.apply_symm_apply]
  exact Control.StackOps.clearMany_runs keys hn (clearRegs v).1 (clearRegs v).2 s

end Assembly

namespace Assembly

open Control (Procedure)
open EliminationBlockSpec (Block)
open ScalarCells (PrimeCode encodeScalar)
open Turing.TM2.Stmt

variable {m d : Nat}

private def lookupKey : MatrixColumn.Stack ↪ Key where
  toFun
    | .index => .scratch .lookupIndex
    | .matrix => .matrix
    | .matrixRev => .scratch .matrixRev
    | .vector => .scratch .pivot
    | .vectorRev => .scratch .pivotRev
  inj' := by intro i j h; cases i <;> cases j <;> cases h <;> rfl

private def lookupSymbols (k : MatrixColumn.Stack) :
    MatrixColumn.Cell m ≃ Alphabet m (lookupKey k) := by
  cases k <;> exact Equiv.refl _

private def lookupLocal (m : Nat) :
    Procedure (fun _ : MatrixColumn.Stack => MatrixColumn.Cell m) (MatrixColumn.Registers m) :=
  ⟨MatrixColumn.Label, .count, MatrixColumn.program⟩

private def lookup : Proc m (Registers m) :=
  TypedCall.procedure lookupKey lookupSymbols matrixRegs (lookupLocal m)

private abbrev foundColumn (p : PrimeCode m) (B : Block p.val.val d) (j : Fin d) :=
  PullColumns.encodeVector p (List.ofFn (B.column j))

private abbrev oldMatrix (p : PrimeCode m) (B : Block p.val.val d) :=
  EliminationBlockSpec.matrixWord (encodeScalar p) B

private theorem lookup_runs (p : PrimeCode m) (B : Block p.val.val d) (j : Fin d)
    (v : Registers m) (s : Tapes m) (hv : (matrixRegs v).1 = none)
    (hmat : s .matrix = oldMatrix p B) (hi : s (.scratch .lookupIndex) = List.replicate (j.val + 1) none)
    (hmr : s (.scratch .matrixRev) = []) (hp : s (.scratch .pivot) = [])
    (hpr : s (.scratch .pivotRev) = []) :
    lookup.Runs (v, s)
      (v, setTape (setTape s (.scratch .lookupIndex) []) (.scratch .pivot) (foundColumn p B j))
      (4 * (oldMatrix p B).length + 5) := by
  let a := MatrixColumn.cfg (m := m) (some .count) (j.val + 1) (oldMatrix p B) [] [] []
  let b := MatrixColumn.cfg (m := m) none 0 (oldMatrix p B) [] (foundColumn p B j) []
  have hr : (lookupLocal m).Runs (a.var, a.stk) (b.var, b.stk) (4 * (oldMatrix p B).length + 5) := by
    change MatrixColumn.Runs a b _
    simpa only [a, b, Semantic.matrixWord_eq] using MatrixColumn.runs_residue_ofFn p B.offset B.column j
  refine TypedCall.procedure_frame_runs lookupKey lookupSymbols matrixRegs (lookupLocal m)
    (a := (a.var, a.stk)) (b := (b.var, b.stk)) (extra := (matrixRegs v).2) ?_ ?_ ?_ ?_ ?_ hr
  · exact Prod.ext hv rfl
  · exact Prod.ext hv rfl
  · intro k
    cases k <;> change _ = List.map id _ <;> rw [List.map_id_fun]
    · exact hi
    · exact hmat
    · exact hmr
    · exact hp
    · exact hpr
  · intro k
    let i : Key := .scratch .lookupIndex
    let o : Key := .scratch .pivot
    let out := foundColumn p B j
    let mid := setTape s i []
    have off {k : Key} (hk : k ≠ o) (hk' : k ≠ i) :
        setTape mid o out k = s k :=
      (Function.update_of_ne hk out mid).trans (Function.update_of_ne hk' [] s)
    cases k <;> change _ = List.map id _ <;> rw [List.map_id_fun]
    · exact (Function.update_of_ne (show i ≠ o by decide) out mid).trans
        (Function.update_self i [] s)
    · exact (off (show (.matrix : Key) ≠ o by decide) (show (.matrix : Key) ≠ i by decide)).trans hmat
    · exact (off (show (.scratch .matrixRev : Key) ≠ o by decide)
        (show (.scratch .matrixRev : Key) ≠ i by decide)).trans hmr
    · exact Function.update_self o out mid
    · exact (off (show (.scratch .pivotRev : Key) ≠ o by decide)
        (show (.scratch .pivotRev : Key) ≠ i by decide)).trans hpr
  · intro k hk
    have h1 : k ≠ .scratch .pivot := Ne.symm (hk .vector)
    have h2 : k ≠ .scratch .lookupIndex := Ne.symm (hk .index)
    exact (Function.update_of_ne h1 _ _).trans (Function.update_of_ne h2 _ _)


private def planKey : PlanColumns.Stack ↪ Key where
  toFun
    | .cells => .scratch .cells
    | .index => .scratch .planIndex
    | .staged => .scratch .staged
    | .mask => .mask
    | .modes => .scratch .modes
    | .factors => .scratch .factors
  inj' := by intro i j h; cases i <;> cases j <;> cases h <;> rfl

private def planSymbols (k : PlanColumns.Stack) :
    PlanColumns.Alphabet m k ≃ Alphabet m (planKey k) := by
  cases k <;> exact Equiv.refl _

private def planLocal (p : PrimeCode m) :
    Procedure (PlanColumns.Alphabet m) (PlanColumns.Registers m) :=
  ⟨PlanColumns.Label, .offset, PlanColumns.program p⟩

private def setPlan (p : PrimeCode m) (v : Registers m) : Registers m :=
  planRegs.symm ((residual v, (divisor v).getD (encodeScalar p 0),
    false, none, none, false), (planRegs v).2)

private def planPhase (p : PrimeCode m) : Proc m (Registers m) :=
  (Procedure.atom (load (setPlan p) halt)).seq
    (TypedCall.procedure planKey planSymbols planRegs (planLocal p))

private abbrev columnPlan (p : PrimeCode m) [Fact p.val.val.Prime]
    (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) (j k : Fin d) :
    ReplaceColumns.Plan p :=
  (if PlanColumns.eraseBit free j k then .contract else .erase, g k / g j)

private abbrev offsetPlan (p : PrimeCode m) [Fact p.val.val.Prime]
    (r g : ZMod p.val.val) : ReplaceColumns.Plan p :=
  (.augment, r / g)

private abbrev scannedCells (p : PrimeCode m) (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) :=
  (List.ofFn (fun j => (free j, g j))).map (PivotScan.encodeCell p)

private abbrev plannedTapes (p : PrimeCode m) [Fact p.val.val.Prime] (s : Tapes m)
    (r : ZMod p.val.val) (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) (j : Fin d) :
    Tapes m :=
  let plans := offsetPlan p r (g j) :: List.ofFn (columnPlan p free g j)
  setTape (setTape (setTape (setTape (setTape s
    (.scratch .cells) []) (.scratch .planIndex) []) .mask (List.ofFn (PlanColumns.eraseBit free j)))
    (.scratch .modes) (ReplaceColumns.modesWord p plans)) (.scratch .factors)
    (ReplaceColumns.factorsWord p plans)

private theorem planPhase_runs (p : PrimeCode m) (r : ZMod p.val.val)
    (free : Fin d → Bool) (g : Fin d → ZMod p.val.val) (j : Fin d)
    (v : Registers m) (s : Tapes m)
    (hr : residual v = encodeScalar p r) (hj : divisor v = some (encodeScalar p (g j)))
    (hc : s (.scratch .cells) = scannedCells p free g)
    (hi : s (.scratch .planIndex) = List.replicate j.val ())
    (hs : s (.scratch .staged) = []) (hm : s .mask = [])
    (hmodes : s (.scratch .modes) = []) (hfactors : s (.scratch .factors) = []) :
    letI : Fact p.val.val.Prime := ⟨p.property.1⟩
    (planPhase p).Runs (v, s) (setPlan p v, plannedTapes p s r free g j) (1 + (2 * d + 4)) := by
  let : Fact p.val.val.Prime := ⟨p.property.1⟩
  let plans := offsetPlan p r (g j) :: List.ofFn (columnPlan p free g j)
  let a := PlanColumns.cfg p (some .offset) r (g j) false
    (List.ofFn fun k => (free k, g k)) j.val [] [] [] []
  let b := PlanColumns.cfg p none r (g j) false [] 0 []
    (List.ofFn (PlanColumns.eraseBit free j)) (ReplaceColumns.modesWord p plans)
    (ReplaceColumns.factorsWord p plans)
  have h : (planLocal p).Runs (a.var, a.stk) (b.var, b.stk) (2 * d + 4) :=
    PlanColumns.plans_ofFn p r free g j
  have hinit : (Procedure.atom (load (setPlan p) halt)).Runs (v, s) (setPlan p v, s) 1 :=
    Procedure.atom_runs _ rfl
  refine Procedure.seq_runs hinit
    (TypedCall.procedure_frame_runs planKey planSymbols planRegs (planLocal p)
    (a := (a.var, a.stk)) (b := (b.var, b.stk)) (extra := (planRegs v).2) ?_ ?_ ?_ ?_ ?_ h)
  · simp [setPlan, hr, hj, a, PlanColumns.cfg]
  · simp [setPlan, hr, hj, b, PlanColumns.cfg]
  · intro k
    cases k <;> change _ = List.map id _ <;> rw [List.map_id_fun]
    · exact hc
    · exact hi
    · exact hs
    · exact hm
    · exact hmodes
    · exact hfactors
  · intro k
    cases k <;> change _ = List.map id _ <;> rw [List.map_id_fun] <;> first | rfl | exact hs
  · intro k hk
    have h1 : k ≠ .scratch .factors := Ne.symm (hk .factors)
    have h2 : k ≠ .scratch .modes := Ne.symm (hk .modes)
    have h3 : k ≠ .mask := Ne.symm (hk .mask)
    have h4 : k ≠ .scratch .planIndex := Ne.symm (hk .index)
    have h5 : k ≠ .scratch .cells := Ne.symm (hk .cells)
    exact (Function.update_of_ne h1 _ _).trans ((Function.update_of_ne h2 _ _).trans
      ((Function.update_of_ne h3 _ _).trans ((Function.update_of_ne h4 _ _).trans
        (Function.update_of_ne h5 _ _))))

private def replaceKey : ReplaceColumns.Stack ↪ Key where
  toFun
    | .modes => .scratch .modes
    | .factors => .scratch .factors
    | .old => .matrix
    | .pivot => .scratch .pivot
    | .pivotRev => .scratch .pivotRev
    | .new => .scratch .newMatrix
    | .newRev => .scratch .buffer
  inj' := by intro i j h; cases i <;> cases j <;> cases h <;> rfl

private def replaceSymbols (k : ReplaceColumns.Stack) :
    ReplaceColumns.Cell m ≃ Alphabet m (replaceKey k) := by
  cases k <;> exact Equiv.refl _

private def replaceLocal (p : PrimeCode m) :
    Procedure (fun _ : ReplaceColumns.Stack => ReplaceColumns.Cell m) (ReplaceColumns.Registers m) :=
  ⟨ReplaceColumns.Label, .next, ReplaceColumns.program p⟩

private def replacePhase (p : PrimeCode m) : Proc m (Registers m) :=
  TypedCall.procedure replaceKey replaceSymbols replaceRegs (replaceLocal p)

private abbrev resultMatrix (p : PrimeCode m) [Fact p.val.val.Prime] (B : Block p.val.val d)
    (r : ZMod p.val.val) (g : Fin d → ZMod p.val.val) (j : Fin d) :=
  let bp := offsetPlan p r (g j)
  let cs := columnPlan p B.free g j
  let b := List.ofFn fun i => bp.1.eval p bp.2 (B.offset i) (B.column j i)
  let cols := List.ofFn fun k => List.ofFn fun i =>
    (cs k).1.eval p (cs k).2 (B.column k i) (B.column j i)
  (b :: cols).flatMap (PullColumns.encodeColumn p)

private abbrev replacedTapes {m : Nat} (s : Tapes m) (mat : List (Option (Fin m))) :=
  setTape (setTape (setTape (setTape s .matrix []) (.scratch .modes) [])
    (.scratch .factors) []) (.scratch .newMatrix) mat

private theorem replaceTapeOther (s : Tapes m) {target source : Key} (h : target ≠ source)
    (xs : List (Alphabet m source)) : setTape s source xs target = s target :=
  Function.update_of_ne h xs s

private theorem replacePhase_runs (p : PrimeCode m) [Fact p.val.val.Prime]
    (B : Block p.val.val d) (r : ZMod p.val.val) (g : Fin d → ZMod p.val.val) (j : Fin d)
    (v : Registers m) (s : Tapes m)
    (hv : (replaceRegs v).1 = (.erase, encodeScalar p 0, none, none))
    (hmat : s .matrix = oldMatrix p B) (hp : s (.scratch .pivot) = foundColumn p B j)
    (hpr : s (.scratch .pivotRev) = []) (hn : s (.scratch .newMatrix) = [])
    (hb : s (.scratch .buffer) = [])
    (hmodes : s (.scratch .modes) =
      ReplaceColumns.modesWord p (offsetPlan p r (g j) :: List.ofFn (columnPlan p B.free g j)))
    (hfactors : s (.scratch .factors) =
      ReplaceColumns.factorsWord p (offsetPlan p r (g j) :: List.ofFn (columnPlan p B.free g j))) :
    (replacePhase p).Runs (v, s) (v, replacedTapes s (resultMatrix p B r g j))
      ((3 * d + 4) * (d + 1) + 2) := by
  let plans := offsetPlan p r (g j) :: List.ofFn (columnPlan p B.free g j)
  let modes := ReplaceColumns.modesWord p plans
  let factors := ReplaceColumns.factorsWord p plans
  let a := ReplaceColumns.cfg p (some .next) .erase 0 modes factors
    (oldMatrix p B) (foundColumn p B j) [] [] []
  let b := ReplaceColumns.cfg p none .erase 0 [] [] [] (foundColumn p B j) []
    (resultMatrix p B r g j) []
  have h : (replaceLocal p).Runs (a.var, a.stk) (b.var, b.stk) ((3 * d + 4) * (d + 1) + 2) := by
    change ReplaceColumns.Runs p a b _
    simpa only [a, b, modes, factors, plans, Semantic.matrixWord_eq] using
      ReplaceColumns.runs_ofFn p (B.column j) B.offset (offsetPlan p r (g j)) B.column
        (columnPlan p B.free g j)
  refine TypedCall.procedure_frame_runs replaceKey replaceSymbols replaceRegs (replaceLocal p)
    (a := (a.var, a.stk)) (b := (b.var, b.stk)) (extra := (replaceRegs v).2) ?_ ?_ ?_ ?_ ?_ h
  · exact Prod.ext hv rfl
  · exact Prod.ext hv rfl
  · intro k
    cases k <;> change _ = List.map id _ <;> rw [List.map_id_fun]
    · exact hmodes
    · exact hfactors
    · exact hmat
    · exact hp
    · exact hpr
    · exact hn
    · exact hb
  · intro k
    let out := replacedTapes s (resultMatrix p B r g j)
    cases k with
    | modes => rfl
    | factors => rfl
    | old => rfl
    | pivot =>
      change out (.scratch .pivot) = List.map id (foundColumn p B j)
      rw [List.map_id_fun]
      exact hp
    | pivotRev => exact hpr
    | new =>
      change out (.scratch .newMatrix) = List.map id (resultMatrix p B r g j)
      rw [List.map_id_fun]
      rfl
    | newRev => exact hb
  · intro k hk
    have h1 : k ≠ .scratch .newMatrix := Ne.symm (hk .new)
    have h2 : k ≠ .scratch .factors := Ne.symm (hk .factors)
    have h3 : k ≠ .scratch .modes := Ne.symm (hk .modes)
    have h4 : k ≠ .matrix := Ne.symm (hk .old)
    exact (replaceTapeOther _ h1 _).trans <| (replaceTapeOther _ h2 _).trans <|
      (replaceTapeOther _ h3 _).trans (replaceTapeOther _ h4 _)

end Assembly

namespace Assembly

open Control (Procedure)
open EliminationBlockSpec (Outcome dot firstPivot matrixWord)
open ScalarCells (PrimeCode encodeScalar)
open Turing.TM2.Stmt

variable {m d : Nat}

private def finalRegisters (p : PrimeCode m) (inconsistent : Bool) : Registers m :=
  ((encodeScalar p 0, inconsistent), EarlyStage.reset p, resetLate p)

private def finishStmt (p : PrimeCode m) (status : Registers m → Bool) :
    Turing.TM2.Stmt (Alphabet m) Empty (Registers m) :=
  load (fun v => finalRegisters p (status v)) halt

private def finish (p : PrimeCode m) (status : Registers m → Bool) : Proc m (Registers m) :=
  Procedure.atom (finishStmt p status)

private theorem finish_runs (p : PrimeCode m) (status : Registers m → Bool)
    (v : Registers m) (s : Tapes m) :
    (finish p status).Runs (v, s) (finalRegisters p (status v), s) 1 :=
  Procedure.atom_runs _ rfl

private def finalStore (p : PrimeCode m) (out : Outcome p.val.val d) :
    Store m (Registers m) :=
  (finalRegisters p out.inconsistent,
    publicTapes (List.ofFn out.block.free) (matrixWord (encodeScalar p) out.block) [])

private def noPivotKeys : List Key :=
  [.scratch .row, .scratch .cells, .scratch .scanIndex]

private def constantStatus (p : PrimeCode m) (v : Registers m) : Bool :=
  decide (residual v ≠ encodeScalar p 0)

private def noPivot (p : PrimeCode m) : Proc m (Registers m) :=
  (clearTapes noPivotKeys).seq (finish p (constantStatus p))

private theorem noPivot_runs (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) (hp : firstPivot B a = none) :
    (noPivot p).Runs
      (earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p),
        (EarlyStage.after p B a rhs).2)
      (finalStore p ⟨decide (rhs - dot a B.offset ≠ 0), B⟩) (3 * d + 5) := by
  let v := earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p)
  let s := (EarlyStage.after p B a rhs).2
  let out := publicTapes (List.ofFn B.free) (matrixWord (encodeScalar p) B) []
  let v' := clearRegs.symm ((clearRegs v).1, false)
  have hclear := clearTapes_runs noPivotKeys (by decide) v s
  have htapes : (fun k => if k ∈ noPivotKeys then [] else s k) = out := by
    funext k
    cases k with
    | scratch k => cases k <;> rfl
    | _ => rfl
  have htime : ((noPivotKeys.map fun k => (s k).length + 1).sum + 1) = 3 * d + 4 := by
    change ([(PullColumns.encodeVector p (List.ofFn a)).length + 1,
      (EarlyStage.cells p B a).length + 1,
      (List.replicate (((firstPivot B a).map Fin.val).getD d)
        (false, encodeScalar p 0)).length + 1].sum + 1) = _
    simp [EarlyStage.cells, PullColumns.encodeVector, hp]
    omega
  change (clearTapes noPivotKeys).Runs (v, s)
    (v', fun k => if k ∈ noPivotKeys then [] else s k) _ at hclear
  rw [htapes, htime] at hclear
  have hstatus : constantStatus p v' = decide (rhs - dot a B.offset ≠ 0) := by
    change decide (encodeScalar p (rhs - dot a B.offset) ≠ encodeScalar p 0) = _
    exact Semantic.encoded_nonzero p _
  have hr := Procedure.seq_runs hclear (finish_runs p (constantStatus p) v' out)
  rw [hstatus] at hr
  exact hr

end Assembly

/-- A polynomial halting trace bounds every scratch tape throughout the call. -/
theorem kernelCorrect_of_runs {m p : Nat} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1)
    (K : EliminationBlockSpec.Kernel m) (time : Polynomial Nat)
    (run : ∀ (d : Nat) (B : EliminationBlockSpec.Block p d)
        (a : Fin d → ZMod p) (rhs : ZMod p),
      letI : Fact p.Prime := ⟨hp⟩
      let encode := EliminationBlockSpec.residue hm hp hd
      Nonempty (StateTransition.EvalsToInTime K.step (K.input encode B a rhs)
        (some (K.output encode (EliminationBlockSpec.update B a rhs))) (time.eval d))) :
    EliminationBlockSpec.KernelCorrect hm hp hd K := by
  let budget := TapeGrowth.machineBudget K.program
  refine ⟨time, time * Polynomial.C budget, ?_⟩
  intro d B a rhs
  obtain ⟨trace⟩ := run d B a rhs
  refine ⟨⟨trace⟩, ?_⟩
  intro n c hc k
  have hs := TapeGrowth.length_reached_of_time K.program trace rfl hc (.scratch k)
  simpa [budget, EliminationBlockSpec.Kernel.input, EliminationBlockSpec.tapes,
    Polynomial.eval_mul] using hs

noncomputable def timeBound : Polynomial Nat := 100 * (Polynomial.X + 1)^2

theorem timeBound_eval (d : Nat) : timeBound.eval d = 100 * (d + 1)^2 := by
  simp [timeBound]

namespace Assembly

open Control (Procedure)
open EliminationBlockSpec (Block dot firstPivot update)
open ScalarCells (PrimeCode encodeScalar)

variable {m d : Nat}

private def pivotBranch (p : PrimeCode m) : Proc m (Registers m) :=
  indices.seq <| lookup.seq <| (clearTapes [.mask]).seq <| (planPhase p).seq <|
    (replacePhase p).seq <| installMatrix.seq <|
      (clearTapes [.scratch .row, .scratch .pivot]).seq (finish p (fun _ => false))

private theorem pivotBranch_runs (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) (j : Fin d)
    (hj : firstPivot B a = some j) :
    let : Fact p.val.val.Prime := ⟨p.property.1⟩
    (pivotBranch p).Runs
      (earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p),
        (EarlyStage.after p B a rhs).2)
      (finalStore p (update B a rhs)) (50 * (d + 1)^2) := by
  let : Fact p.val.val.Prime := ⟨p.property.1⟩
  let v := earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p)
  let s := (EarlyStage.after p B a rhs).2
  let r := rhs - dot a B.offset
  let g := fun k => dot a (B.column k)
  let mat := oldMatrix p B
  let newMat := resultMatrix p B r g j
  let s1 := putIndex s [] (List.replicate (j.val + 1) none) (List.replicate j.val ())
  let s2 := setTape (setTape s1 (.scratch .lookupIndex) []) (.scratch .pivot) (foundColumn p B j)
  let s3 : Tapes m := fun k => if k ∈ ([.mask] : List Key) then [] else s2 k
  let v4 := setPlan p v
  let s4 := plannedTapes p s3 r B.free g j
  let s5 := replacedTapes s4 newMat
  let s6 := setTape (setTape s5 .matrix newMat) (.scratch .newMatrix) []
  let lastKeys : List Key := [.scratch .row, .scratch .pivot]
  let s7 : Tapes m := fun k => if k ∈ lastKeys then [] else s6 k
  have hn : (s (.scratch .scanIndex)).length = j.val := by
    change (List.replicate (((firstPivot B a).map Fin.val).getD d)
      (false, encodeScalar p 0)).length = _
    simp [hj]
  have h1 : indices.Runs (v, s) (v, s1) (j.val + 1) := by
    have hrv : clearRegs.symm ((clearRegs v).1, false) = v := by
      change clearRegs.symm (clearRegs v) = v
      exact Equiv.symm_apply_apply _ _
    simpa only [hn, hrv] using indices_runs v s rfl rfl
  have h2 : lookup.Runs (v, s1) (v, s2) (4 * mat.length + 5) :=
    lookup_runs p B j v s1 rfl rfl rfl rfl rfl rfl
  have h3 : (clearTapes [.mask]).Runs (v, s2) (v, s3) (d + 2) := by
    have h := clearTapes_runs [.mask] (by decide) v s2
    change (clearTapes [.mask]).Runs (v, s2) (v, s3)
      ([(List.ofFn B.free).length + 1].sum + 1) at h
    simpa only [List.length_ofFn, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using h
  have hdiv : divisor v = some (encodeScalar p (g j)) := by
    change (firstPivot B a).map (fun k => encodeScalar p (g k)) = _
    rw [hj]
    rfl
  have h4 : (planPhase p).Runs (v, s3) (v4, s4) (1 + (2 * d + 4)) :=
    planPhase_runs p r B.free g j v s3 rfl hdiv rfl rfl rfl rfl rfl rfl
  have h5 : (replacePhase p).Runs (v4, s4) (v4, s5) ((3 * d + 4) * (d + 1) + 2) :=
    replacePhase_runs p B r g j v4 s4 rfl rfl rfl rfl rfl rfl rfl rfl
  have h6 : installMatrix.Runs (v4, s5) (v4, s6) (2 * newMat.length + 2) :=
    installMatrix_runs v4 s5 rfl rfl
  have h7 : (clearTapes lastKeys).Runs (v4, s6) (v4, s7) (2 * d + 3) := by
    have h := clearTapes_runs lastKeys (by decide) v4 s6
    change (clearTapes lastKeys).Runs (v4, s6) (v4, s7)
      ([(PullColumns.encodeVector p (List.ofFn a)).length + 1,
        (foundColumn p B j).length + 1].sum + 1) at h
    have htime : ([(PullColumns.encodeVector p (List.ofFn a)).length + 1,
        (foundColumn p B j).length + 1].sum + 1) = 2 * d + 3 := by
      simp [PullColumns.encodeVector]
      omega
    rwa [htime] at h
  have hout := Semantic.update_pivot p B a rhs j hj
  change (update B a rhs).inconsistent = false ∧
    (update B a rhs).block.free = PlanColumns.eraseBit B.free j ∧
    EliminationBlockSpec.matrixWord (encodeScalar p) (update B a rhs).block = newMat at hout
  have hs7 : s7 = (finalStore p (update B a rhs)).2 := by
    funext k
    cases k with
    | mask =>
      change List.ofFn (PlanColumns.eraseBit B.free j) = List.ofFn (update B a rhs).block.free
      rw [hout.2.1]
    | matrix =>
      change newMat = EliminationBlockSpec.matrixWord (encodeScalar p) (update B a rhs).block
      exact hout.2.2.symm
    | coefficients => rfl
    | scratch k => cases k <;> rfl
  have hm : mat.length = (d + 1) * (d + 1) := Semantic.matrixWord_length _ _
  have hm' : newMat.length = (d + 1) * (d + 1) := by
    rw [← hout.2.2]
    exact Semantic.matrixWord_length _ _
  have h8 : (finish p (fun _ => false)).Runs (v4, s7) (finalStore p (update B a rhs)) 1 := by
    have hfinish : finalStore p (update B a rhs) = (finalRegisters p false, s7) := by
      apply Prod.ext
      · change finalRegisters p (update B a rhs).inconsistent = _
        rw [hout.1]
      · exact hs7.symm
    rw [hfinish]
    exact finish_runs p (fun _ => false) v4 s7
  have h := Procedure.seq_runs h1 (Procedure.seq_runs h2 (Procedure.seq_runs h3
    (Procedure.seq_runs h4 (Procedure.seq_runs h5 (Procedure.seq_runs h6
      (Procedure.seq_runs h7 h8))))))
  rw [hm, hm'] at h
  exact h.weaken (by
    have hjb : j.val ≤ d := j.isLt.le
    ring_nf
    omega)

private def runEarly (p : PrimeCode m) : Proc m (Registers m) :=
  TypedCall.procedure (Function.Embedding.refl Key) (fun k => Equiv.refl (Alphabet m k))
    earlyRegs (EarlyStage.procedure p)

private theorem runEarly_runs (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    (runEarly p).Runs
      (earlyRegs.symm ((EarlyStage.before p B a rhs).1, resetLate p),
        (EarlyStage.before p B a rhs).2)
      (earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p),
        (EarlyStage.after p B a rhs).2) (3 * d * d + 14 * d + 16) := by
  unfold runEarly
  refine TypedCall.procedure_frame_runs _ _ _ _ (extra := resetLate p)
    (a := EarlyStage.before p B a rhs) (b := EarlyStage.after p B a rhs)
    (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) ?_ ?_ ?_ (EarlyStage.runs p B a rhs)
  · intro k
    change (EarlyStage.before p B a rhs).2 k = ((EarlyStage.before p B a rhs).2 k).map id
    rw [List.map_id]
  · intro k
    change (EarlyStage.after p B a rhs).2 k = ((EarlyStage.after p B a rhs).2 k).map id
    rw [List.map_id]
  · intro k hk
    exact (hk k rfl).elim

private def complete (p : PrimeCode m) : Proc m (Registers m) :=
  (runEarly p).seq (Procedure.choose (fun v => (divisor v).isSome) (pivotBranch p) (noPivot p))

private theorem complete_runs (p : PrimeCode m) (B : Block p.val.val d)
    (a : Fin d → ZMod p.val.val) (rhs : ZMod p.val.val) :
    let : Fact p.val.val.Prime := ⟨p.property.1⟩
    (complete p).Runs
      (earlyRegs.symm ((EarlyStage.before p B a rhs).1, resetLate p),
        (EarlyStage.before p B a rhs).2)
      (finalStore p (update B a rhs)) (100 * (d + 1)^2) := by
  let : Fact p.val.val.Prime := ⟨p.property.1⟩
  let v := earlyRegs.symm ((EarlyStage.after p B a rhs).1, resetLate p)
  have h := runEarly_runs p B a rhs
  cases hselection : firstPivot B a with
  | none =>
    have htest : (divisor v).isSome = false := by
      change ((firstPivot B a).map (fun j => encodeScalar p (dot a (B.column j)))).isSome = false
      simp [hselection]
    have hb := Procedure.choose_false (test := fun v : Registers m => (divisor v).isSome) 
      (p := pivotBranch p) htest (noPivot_runs p B a rhs hselection)
    have hrun := Procedure.seq_runs h hb
    dsimp only
    erw [Semantic.update_none B a rhs hselection]
    exact hrun.weaken (by ring_nf; omega)
  | some j =>
    have htest : (divisor v).isSome = true := by
      change ((firstPivot B a).map (fun j => encodeScalar p (dot a (B.column j)))).isSome = true
      simp [hselection]
    have hb := Procedure.choose_true (test := fun v : Registers m => (divisor v).isSome) 
      (q := noPivot p) htest (pivotBranch_runs p B a rhs j hselection)
    exact (Procedure.seq_runs h hb).weaken (by ring_nf; omega)

/-- Concrete callable program for a fixed prime in the given arity. -/
def kernel (p : PrimeCode m) : EliminationBlockSpec.Kernel m where
  Work := Work
  workFinite := inferInstance
  workDecidable := inferInstance
  Γ := WorkAlphabet m
  alphabetFinite := inferInstance
  Label := (complete p).Label
  labelsFinite := inferInstance
  Private := Early m × Late m
  registersFinite := inferInstance
  reset := (EarlyStage.reset p, resetLate p)
  entry := (complete p).entry
  program := (complete p).code

theorem kernel_correct (hm : 3 ≤ m) (p : PrimeCode m) :
    EliminationBlockSpec.KernelCorrect hm p.property.1 p.property.2 (kernel p) := by
  apply kernelCorrect_of_runs hm p.property.1 p.property.2 (kernel p) timeBound
  intro d B a rhs
  rw [timeBound_eval]
  let : Fact p.val.val.Prime := ⟨p.property.1⟩
  have hi : (kernel p).input (encodeScalar p) B a rhs =
      Control.config (some (complete p).entry)
        (earlyRegs.symm ((EarlyStage.before p B a rhs).1, resetLate p),
          (EarlyStage.before p B a rhs).2) := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : (kernel p).output (encodeScalar p) (update B a rhs) =
      Control.config none (finalStore p (update B a rhs)) := by
    change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  dsimp only
  erw [Semantic.residue_eq hm p, hi, ho]
  exact complete_runs p B a rhs

end Assembly

theorem blockUpdate : EliminationBlockSpec.BlockUpdate := by
  intro m hm p hp hd
  let q : ScalarCells.PrimeCode m := ⟨⟨p, EliminationBlockSpec.prime_lt hm hd⟩, hp, hd⟩
  exact ⟨Assembly.kernel q, Assembly.kernel_correct hm q⟩

end TopicsUA.CSP.Runtime.EliminationBlockUpdate
