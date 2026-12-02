import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.UnaryWordDispatcher
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

namespace TopicsUA.CSP.Runtime

open TimeModelSpec (Word)
open Turing TM2
open StateTransition
open Function

namespace UnaryDispatchMachine

namespace DispatchLength

/-- Upper bound on the pushes performed by a single statement. -/
def stmtPushBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Stmt Γ Λ σ → Nat
  | .push _ _ q => stmtPushBound q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushBound q
  | .branch _ l r => max (stmtPushBound l) (stmtPushBound r)
  | .goto _ | .halt => 0

theorem stepAux_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v s).stk k).length ≤ (s k).length + stmtPushBound q := by
  induction q generalizing v s with
  | push j f q ih =>
    have h := ih v (Function.update s j (f v :: s j))
    simp only [stepAux, stmtPushBound]
    by_cases e : k = j
    · subst j
      simp only [Function.update_self, List.length_cons] at h
      omega
    · rw [Function.update_of_ne e] at h
      omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    have h := ih (f v (s j).head?) (Function.update s j (s j).tail)
    simp only [stepAux, stmtPushBound]
    by_cases e : k = j
    · subst j
      simp only [Function.update_self] at h
      exact h.trans (Nat.add_le_add_right (by simp) _)
    · rw [Function.update_of_ne e] at h
      exact h
  | load f q ih => exact ih _ _
  | branch f q r ihq ihr =>
    cases hv : f v
    · simpa only [stepAux, hv, Bool.cond_false, stmtPushBound] using
        (ihr v s).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · simpa only [stepAux, hv, Bool.cond_true, stmtPushBound] using
        (ihq v s).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto => simp
  | halt => simp

def machinePushBound (tm : FinTM2) : Nat :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup (fun l => stmtPushBound (tm.m l))

theorem iterate_length_le (tm : FinTM2) (k : tm.K) (a b : tm.Cfg) (n : Nat)
    (hn : (flip bind tm.step)^[n] (some a) = some b) :
    (b.stk k).length ≤ (a.stk k).length + machinePushBound tm * n := by
  induction n generalizing b with
  | zero =>
    simp only [iterate_zero_apply, Option.some.injEq] at hn
    subst b
    simp
  | succ n ih =>
    rw [iterate_succ_apply'] at hn
    generalize hc : (flip bind tm.step)^[n] (some a) = c at hn
    cases c with
    | none => contradiction
    | some c =>
      have hprev := ih c hc
      change tm.step c = some b at hn
      obtain ⟨l, v, s⟩ := c
      cases l with
      | none => simp [FinTM2.step] at hn
      | some l =>
        change some (stepAux (tm.m l) v s) = some b at hn
        cases hn
        have hstep := stepAux_length_le (tm.m l) v s k
        let : Fintype tm.Λ := tm.ΛFin
        have hmax : stmtPushBound (tm.m l) ≤ machinePushBound tm :=
          Finset.le_sup (f := fun l => stmtPushBound (tm.m l)) (Finset.mem_univ l)
        rw [Nat.mul_succ]
        change (s k).length ≤ _ at hprev
        omega

private theorem length_mpr {K : Type} (Γ : K → Type) {k j : K} (e : k = j)
    (s : List (Γ j)) :
    (Eq.mpr (congrArg (fun i => List (Γ i)) e) s).length = s.length := by
  cases e
  rfl

theorem word_length_le {f : List Bool → List Bool}
    (m : TM2ComputableInPolyTime id id f) (w : List Bool) :
    (f w).length ≤ w.length + machinePushBound m.tm * m.time.eval w.length := by
  have h := m.outputsFun w
  have ht := iterate_length_le m.tm m.tm.k₁ _ _ h.steps h.evals_in_steps
  have hout : ((haltList m.tm (List.map m.outputAlphabet.invFun (id (f w)))).stk m.tm.k₁).length =
      (f w).length := by
    simp [haltList]
  have hin : ((initList m.tm (List.map m.inputAlphabet.invFun (id w))).stk m.tm.k₁).length
      ≤ w.length := by
    by_cases he : m.tm.k₁ = m.tm.k₀
    · simp only [initList, dite_eq_left he]
      change (Eq.mpr (congrArg (fun i => List (m.tm.Γ i)) he)
        (List.map m.inputAlphabet.invFun (id w))).length ≤ w.length
      rw [length_mpr _ he]
      simp
    · simp [initList, he]
  rw [hout] at ht
  exact ht.trans (Nat.add_le_add hin (Nat.mul_le_mul_left _ h.steps_le_m))

end DispatchLength

open scoped BigOperators

namespace DispatchCost

variable {I : Type} [Fintype I]

/-- Include two transfers in each direction and bound output length by the
initial length plus the number of pushes in the simulated run. -/
noncomputable def dispatcherBound (pushes : I → Nat) (time : I → Polynomial Nat) : Polynomial Nat :=
  4 * Polynomial.X + 5 + ∑ i, Polynomial.C (2 * pushes i + 1) * time i

private theorem eval_dispatcherBound (pushes : I → Nat) (time : I → Polynomial Nat)
    (n : Nat) :
    (dispatcherBound pushes time).eval n =
      4 * n + 5 + ∑ i, (2 * pushes i + 1) * (time i).eval n := by
  rw [dispatcherBound]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  congr 1
  change Polynomial.evalRingHom n (∑ i, Polynomial.C (2 * pushes i + 1) * time i) = _
  rw [map_sum]
  simp

theorem success_cost_le (pushes : I → Nat) (time : I → Polynomial Nat)
    (i : I) (n y : Nat) (hy : y ≤ n + pushes i * (time i).eval n) :
    1 + (n + 1) + (n + 1) + (time i).eval n + (y + 1) + (y + 1) ≤
      (dispatcherBound pushes time).eval n := by
  rw [eval_dispatcherBound]
  have hsum : (2 * pushes i + 1) * (time i).eval n ≤
      ∑ j, (2 * pushes j + 1) * (time j).eval n :=
    Finset.single_le_sum (f := fun j => (2 * pushes j + 1) * (time j).eval n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hsum
  omega

theorem reject_cost_le (pushes : I → Nat) (time : I → Polynomial Nat) (n : Nat) :
    n + 2 ≤ (dispatcherBound pushes time).eval n := by
  rw [eval_dispatcherBound]
  omega

end DispatchCost

namespace BranchSimulation

/- Each branch keeps its own stack alphabets and state. The outer machine
   adds a Boolean frame and uses disjoint indices for the private stacks. -/

variable {I : Type} (tm : I → FinTM2)

abbrev Stack (Base : Type) := Base ⊕ (Σ i, (tm i).K)
abbrev Alphabet (Base : Type) : Stack tm Base → Type
  | .inl _ => Bool
  | .inr ⟨i, k⟩ => (tm i).Γ k
abbrev Label (Ph : Type) := Ph ⊕ (Σ i, (tm i).Λ)
abbrev Value (BaseState : Type) := BaseState × (∀ i, (tm i).σ)
abbrev Stmt (Base Ph BaseState : Type) :=
  TM2.Stmt (Alphabet tm Base) (Label tm Ph) (Value tm BaseState)
abbrev Cfg (Base Ph BaseState : Type) :=
  TM2.Cfg (Alphabet tm Base) (Label tm Ph) (Value tm BaseState)

instance (i : I) : Fintype (tm i).K := (tm i).kFin
instance (i : I) : Fintype (tm i).Λ := (tm i).ΛFin
instance (i : I) : Fintype (tm i).σ := (tm i).σFin

variable {Base Ph BaseState : Type} [DecidableEq I]

def embedStacks (i : I) (base : Base → List Bool) (stk : ∀ k, List ((tm i).Γ k)) :
    ∀ k : Stack tm Base, List (Alphabet tm Base k)
  | .inl k => base k
  | .inr ⟨j, k⟩ => if h : j = i then (h.symm ▸ stk) k else []

@[simp] theorem embedStacks_base (i : I) (base : Base → List Bool)
    (stk : ∀ k, List ((tm i).Γ k)) (k : Base) :
    embedStacks tm i base stk (.inl k) = base k := rfl

@[simp] theorem embedStacks_branch (i : I) (base : Base → List Bool)
    (stk : ∀ k, List ((tm i).Γ k)) (k : (tm i).K) :
    embedStacks tm i base stk (.inr ⟨i, k⟩) = stk k := by rw [embedStacks, dite_eq_left rfl]

@[simp] theorem embedStacks_other (i j : I) (h : j ≠ i) (base : Base → List Bool)
    (stk : ∀ k, List ((tm i).Γ k)) (k : (tm j).K) :
    embedStacks tm i base stk (.inr ⟨j, k⟩) = [] := by simp [embedStacks, h]

@[simp] theorem update_embedStacks_branch [DecidableEq Base] (i : I) (base : Base → List Bool)
    (stk : ∀ k, List ((tm i).Γ k)) (k : (tm i).K) (w : List ((tm i).Γ k)) :
    Function.update (embedStacks tm i base stk) (.inr ⟨i, k⟩) w =
      embedStacks tm i base (Function.update stk k w) := by
  funext a
  rcases a with a | ⟨j, a⟩
  · simp
  · by_cases h : j = i
    · subst j
      by_cases e : a = k
      · subst a
        simp
      · have ne : (.inr ⟨i, a⟩ : Stack tm Base) ≠ .inr ⟨i, k⟩ := by
          simpa using e
        rw [Function.update_of_ne ne, embedStacks_branch, embedStacks_branch,
          Function.update_of_ne e]
    · have ne : (.inr ⟨j, a⟩ : Stack tm Base) ≠ .inr ⟨i, k⟩ := by
        intro e
        exact h (congrArg Sigma.fst (Sum.inr.inj e))
      rw [Function.update_of_ne ne, embedStacks_other _ _ _ h, embedStacks_other _ _ _ h]

@[simp] theorem update_embedStacks_base [DecidableEq Base] (i : I) (base : Base → List Bool)
    (stk : ∀ k, List ((tm i).Γ k)) (k : Base) (w : List Bool) :
    Function.update (embedStacks tm i base stk) (.inl k) w =
      embedStacks tm i (Function.update base k w) stk := by
  funext a
  rcases a with a | ⟨j, a⟩
  · by_cases h : a = k
    · subst a
      simp
    · have ne : (.inl a : Stack tm Base) ≠ .inl k := by simpa using h
      rw [Function.update_of_ne ne, embedStacks_base, embedStacks_base, Function.update_of_ne h]
  · simp [embedStacks]

def embedState (i : I) (baseState : BaseState) (v : (tm i).σ) : Value tm BaseState :=
  (baseState, Function.update (fun j => (tm j).initialState) i v)

@[simp] theorem embedState_val (i : I) (baseState : BaseState) (v : (tm i).σ) :
    (embedState tm i baseState v).2 i = v := by simp [embedState]

@[simp] theorem embedState_base (i : I) (baseState : BaseState) (v : (tm i).σ) :
    (embedState tm i baseState v).1 = baseState := rfl

@[simp] theorem update_embedState (i : I) (baseState : BaseState) (v v' : (tm i).σ) :
    (baseState, Function.update (embedState tm i baseState v).2 i v')
      = embedState tm i baseState v' := by
  simp [embedState, Function.update_idem]

@[simp] theorem embedState_initial (i : I) (baseState : BaseState) :
    embedState tm i baseState (tm i).initialState = (baseState, fun j => (tm j).initialState) := by
  simp [embedState, Function.update_eq_self]

def embedCfg (i : I) (baseLabel : Ph) (baseState : BaseState)
    (base : Base → List Bool) (c : (tm i).Cfg) : Cfg tm Base Ph BaseState where
  l := some <| c.l.elim (.inl baseLabel) (fun l => .inr ⟨i, l⟩)
  var := embedState tm i baseState c.var
  stk := embedStacks tm i base c.stk

def translate (i : I) (baseLabel : Ph) : TM2.Stmt (tm i).Γ (tm i).Λ (tm i).σ → Stmt tm Base Ph BaseState
  | .push k f q => .push (.inr ⟨i, k⟩) (fun v => f (v.2 i)) (translate i baseLabel q)
  | .peek k f q => .peek (.inr ⟨i, k⟩)
      (fun v b => (v.1, Function.update v.2 i (f (v.2 i) b))) (translate i baseLabel q)
  | .pop k f q => .pop (.inr ⟨i, k⟩)
      (fun v b => (v.1, Function.update v.2 i (f (v.2 i) b))) (translate i baseLabel q)
  | .load f q => .load (fun v => (v.1, Function.update v.2 i (f (v.2 i)))) (translate i baseLabel q)
  | .branch f q₁ q₂ => .branch (fun v => f (v.2 i)) (translate i baseLabel q₁)
      (translate i baseLabel q₂)
  | .goto f => .goto (fun v => .inr ⟨i, f (v.2 i)⟩)
  | .halt => .goto (fun _ => .inl baseLabel)

theorem translate_stepAux [DecidableEq Base] (i : I) (baseLabel : Ph) (baseState : BaseState)
    (base : Base → List Bool) (q : TM2.Stmt (tm i).Γ (tm i).Λ (tm i).σ) (v : (tm i).σ)
    (stk : ∀ k, List ((tm i).Γ k)) :
    TM2.stepAux (translate tm i baseLabel q) (embedState tm i baseState v)
        (embedStacks tm i base stk) =
      embedCfg tm i baseLabel baseState base (TM2.stepAux q v stk) := by
  induction q generalizing v stk with
  | push k f q ih => simp [translate, ih]
  | peek k f q ih => simp [translate, ih]
  | pop k f q ih => simp [translate, ih]
  | load f q ih => simp [translate, ih]
  | branch f q₁ q₂ ih₁ ih₂ => cases h : f v <;> simp [translate, h, ih₁, ih₂]
  | goto f => simp [translate, embedCfg]
  | halt => rfl

theorem translate_step [DecidableEq Base] (program : Label tm Ph → Stmt tm Base Ph BaseState)
    (i : I) (baseLabel : Ph) (baseState : BaseState) (base : Base → List Bool)
    (hprogram : ∀ l, program (.inr ⟨i, l⟩) = translate tm i baseLabel ((tm i).m l))
    (a b : (tm i).Cfg) (h : (tm i).step a = some b) :
    TM2.step program (embedCfg tm i baseLabel baseState base a) =
      some (embedCfg tm i baseLabel baseState base b) := by
  rcases a with ⟨l, v, stk⟩
  cases l with
  | none => simp at h
  | some l =>
    change some (TM2.stepAux ((tm i).m l) v stk) = some b at h
    change some (TM2.stepAux (program (.inr ⟨i, l⟩)) (embedState tm i baseState v)
      (embedStacks tm i base stk)) = some (embedCfg tm i baseLabel baseState base b)
    rw [hprogram, translate_stepAux, Option.some.inj h]

private theorem iterateTransport {A B : Type} (f : A → Option A) (g : B → Option B)
    (embed : A → B) (comm : ∀ a b, f a = some b → g (embed a) = some (embed b))
    (n : Nat) (a b : A) (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (embed a)) = some (embed b) := by
  induction n generalizing a with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst a
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (embed a)) = some (embed b)
    cases hfa : f a with
    | none =>
      rw [hfa, Function.iterate_fixed (f := flip bind f) (x := none) rfl] at h
      contradiction
    | some x =>
      rw [hfa] at h
      rw [comm a x hfa]
      exact ih x h

def simulate [DecidableEq Base] (program : Label tm Ph → Stmt tm Base Ph BaseState)
    (i : I) (baseLabel : Ph) (baseState : BaseState) (base : Base → List Bool)
    (hprogram : ∀ l, program (.inr ⟨i, l⟩) = translate tm i baseLabel ((tm i).m l))
    {a b : (tm i).Cfg} {n : Nat} (h : EvalsToInTime (tm i).step a (some b) n) :
    EvalsToInTime (TM2.step program) (embedCfg tm i baseLabel baseState base a)
      (some (embedCfg tm i baseLabel baseState base b)) n where
  steps := h.steps
  steps_le_m := h.steps_le_m
  evals_in_steps := iterateTransport _ _ _ (translate_step tm program i baseLabel baseState base
    hprogram) _ _ _ h.evals_in_steps

@[simp] theorem embedStacks_empty_empty (i : I) :
    embedStacks tm i (fun _ : Base => []) (fun _ => []) = fun _ => [] := by
  funext a
  rcases a with a | ⟨j, a⟩
  · rfl
  · by_cases h : j = i
    · subst j
      rw [embedStacks_branch]
    · exact embedStacks_other tm i j h _ _ a

theorem initList_stk (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (Turing.initList M w).stk = Function.update (fun _ => []) M.k₀ w := by
  funext a
  by_cases h : a = M.k₀
  · subst a
    simp [Turing.initList]
  · simp [Turing.initList, h]

theorem haltList_stk (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (Turing.haltList M w).stk = Function.update (fun _ => []) M.k₁ w := by
  funext a
  by_cases h : a = M.k₁
  · subst a
    simp [Turing.haltList]
  · simp [Turing.haltList, h]

theorem embedStacks_initList [DecidableEq Base] (i : I) (w : List ((tm i).Γ (tm i).k₀)) :
    embedStacks tm i (fun _ : Base => []) (Turing.initList (tm i) w).stk =
      Function.update (β := fun k => List (Alphabet tm Base k)) (fun _ => []) (Sum.inr ⟨i, (tm i).k₀⟩ : Stack tm Base) w := by
  rw [initList_stk, ← update_embedStacks_branch, embedStacks_empty_empty]

theorem embedStacks_haltList [DecidableEq Base] (i : I) (w : List ((tm i).Γ (tm i).k₁)) :
    embedStacks tm i (fun _ : Base => []) (Turing.haltList (tm i) w).stk =
      Function.update (β := fun k => List (Alphabet tm Base k)) (fun _ => []) (Sum.inr ⟨i, (tm i).k₁⟩ : Stack tm Base) w := by
  rw [haltList_stk, ← update_embedStacks_branch, embedStacks_empty_empty]

theorem embedCfg_initList [DecidableEq Base] (i : I) (p : Ph) (v : BaseState)
    (w : List ((tm i).Γ (tm i).k₀)) :
    embedCfg tm i p v (fun _ : Base => []) (Turing.initList (tm i) w) =
      ⟨some (.inr ⟨i, (tm i).main⟩), (v, fun j => (tm j).initialState),
        Function.update (β := fun k => List (Alphabet tm Base k))
          (fun _ => []) (Sum.inr ⟨i, (tm i).k₀⟩) w⟩ := by
  change (⟨some (Sum.inr ⟨i, (tm i).main⟩), embedState tm i v (tm i).initialState,
      embedStacks tm i (fun _ : Base => []) (Turing.initList (tm i) w).stk⟩ :
      Cfg tm Base Ph BaseState) = _
  rw [embedState_initial, embedStacks_initList]

theorem embedCfg_haltList [DecidableEq Base] (i : I) (p : Ph) (v : BaseState)
    (w : List ((tm i).Γ (tm i).k₁)) :
    embedCfg tm i p v (fun _ : Base => []) (Turing.haltList (tm i) w) =
      ⟨some (.inl p), (v, fun j => (tm j).initialState),
        Function.update (β := fun k => List (Alphabet tm Base k))
          (fun _ => []) (Sum.inr ⟨i, (tm i).k₁⟩) w⟩ := by
  change (⟨some (Sum.inl p), embedState tm i v (tm i).initialState,
      embedStacks tm i (fun _ : Base => []) (Turing.haltList (tm i) w).stk⟩ :
      Cfg tm Base Ph BaseState) = _
  rw [embedState_initial, embedStacks_haltList]

end BranchSimulation

namespace UnaryScan

open Turing.TM2
open Turing.TM2.Stmt
open TimeModelSpec (Word readUnary)

variable {K Λ τ : Type} {Γ : K → Type} [DecidableEq K]
variable (input : K) (alphabet : Bool ≃ Γ input)

abbrev StmtFor (Γ : K → Type) (Λ τ : Type) := Stmt Γ Λ (Option Bool × τ)
abbrev CfgFor (Γ : K → Type) (Λ τ : Type) := Cfg Γ Λ (Option Bool × τ)

def withInput (S : ∀ k, List (Γ k)) (w : Word) : ∀ k, List (Γ k) :=
  Function.update S input (w.map alphabet)

def popBit (present empty : StmtFor Γ Λ τ) : StmtFor Γ Λ τ :=
  pop input (fun v b => (b.map alphabet.symm, v.2))
    (branch (fun v => v.1.isSome) present empty)

def clearGoto (l : Λ) : StmtFor Γ Λ τ :=
  load (fun v => (none, v.2)) (goto fun _ => l)

def pushTrues (q : StmtFor Γ Λ τ) : Nat → StmtFor Γ Λ τ
  | 0 => q
  | k + 1 => push input (fun _ => alphabet true) (pushTrues q k)

theorem pushTrues_stepAux (q : StmtFor Γ Λ τ) (k : Nat) (v : Option Bool × τ)
    (S : ∀ j, List (Γ j)) (w : Word) :
    stepAux (pushTrues input alphabet q k) v (withInput input alphabet S w) =
      stepAux q v (withInput input alphabet S (List.replicate k true ++ w)) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    simp only [pushTrues, stepAux, withInput, Function.update_self, ← List.map_cons,
      Function.update_idem]
    rw [← withInput, ih]
    congr 2
    rw [List.replicate_succ', List.append_assoc]
    rfl

/-- Unroll the bounded header check into a finite instruction tree.
A successful path restores the prefix before entering the copying loop. -/
def scan (pick : Nat → Option Λ) (reject : Λ) : (remaining seen : Nat) → StmtFor Γ Λ τ
  | remaining, seen =>
    popBit input alphabet
      (branch (fun v => v.1.getD false)
        (match remaining with
          | 0 => clearGoto reject
          | k + 1 => scan pick reject k (seen + 1))
        (match pick seen with
          | none => clearGoto reject
          | some target =>
            push input (fun _ => alphabet false)
              (pushTrues input alphabet (clearGoto target) seen)))
      (clearGoto reject)

def select (pick : Nat → Option Λ) (seen : Nat) (w : Word) : Option Λ :=
  (readUnary w).bind fun pair => pick (seen + pair.1)

@[simp] theorem select_nil (pick : Nat → Option Λ) (seen : Nat) :
    select pick seen [] = none := rfl

@[simp] theorem select_false (pick : Nat → Option Λ) (seen : Nat) (w : Word) :
    select pick seen (false :: w) = pick seen := by
  simp [select, readUnary]

@[simp] theorem select_true (pick : Nat → Option Λ) (seen : Nat) (w : Word) :
    select pick seen (true :: w) = select pick (seen + 1) w := by
  cases h : readUnary w with
  | none => simp [select, readUnary, h]
  | some pair => simp [select, readUnary, h, Nat.add_right_comm, Nat.add_assoc]

theorem select_eq_none_of_above (pick : Nat → Option Λ) (seen : Nat) (w : Word)
    (h : ∀ n, seen ≤ n → pick n = none) : select pick seen w = none := by
  cases hread : readUnary w with
  | none => simp [select, hread]
  | some pair => simp [select, hread, h _ (Nat.le_add_right _ _)]

theorem scan_stepAux (pick : Nat → Option Λ) (reject : Λ) (remaining seen : Nat)
    (noAbove : ∀ n, seen + remaining < n → pick n = none)
    (w : Word) (v : Option Bool × τ) (S : ∀ j, List (Γ j)) :
    ∃ tail : Word, tail.length ≤ w.length ∧
      stepAux (scan input alphabet pick reject remaining seen) v (withInput input alphabet S w) =
        match select pick seen w with
        | some target =>
          ⟨some target, (none, v.2), withInput input alphabet S (List.replicate seen true ++ w)⟩
        | none => ⟨some reject, (none, v.2), withInput input alphabet S tail⟩ := by
  induction remaining generalizing seen w v with
  | zero =>
    cases w with
    | nil =>
      exact ⟨[], by simp, by simp [scan, popBit, withInput, clearGoto, Function.update_idem]⟩
    | cons b w =>
      cases b with
      | false =>
        cases h : pick seen with
        | none =>
          exact ⟨w, by simp, by
            simp [scan, popBit, withInput, clearGoto, h, Function.update_idem]⟩
        | some target =>
          refine ⟨[], by simp, ?_⟩
          simp only [scan, popBit, stepAux, withInput, Function.update_self, List.map_cons,
            List.head?_cons, Option.map_some, Equiv.symm_apply_apply, List.tail_cons,
            Function.update_idem, Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false,
            select_false, h]
          rw [← withInput, ← List.map_cons, ← withInput, pushTrues_stepAux]
          rfl
      | true =>
        have hnone : select pick seen (true :: w) = none := by
          rw [select_true]
          apply select_eq_none_of_above
          intro n hn
          exact noAbove n (by omega)
        exact ⟨w, by simp, by
          simp [scan, popBit, withInput, clearGoto, hnone, Function.update_idem]⟩
  | succ remaining ih =>
    cases w with
    | nil =>
      exact ⟨[], by simp, by simp [scan, popBit, withInput, clearGoto, Function.update_idem]⟩
    | cons b w =>
      cases b with
      | false =>
        cases h : pick seen with
        | none =>
          exact ⟨w, by simp, by
            simp [scan, popBit, withInput, clearGoto, h, Function.update_idem]⟩
        | some target =>
          refine ⟨[], by simp, ?_⟩
          simp only [scan, popBit, stepAux, withInput, Function.update_self, List.map_cons,
            List.head?_cons, Option.map_some, Equiv.symm_apply_apply, List.tail_cons,
            Function.update_idem, Option.isSome_some, Bool.cond_true, Option.getD_some, Bool.cond_false,
            select_false, h]
          rw [← List.map_cons, ← withInput, pushTrues_stepAux]
          rfl
      | true =>
        obtain ⟨tail, htail, hstep⟩ := ih (seen + 1)
          (fun n hn => noAbove n (by omega)) w (some true, v.2)
        refine ⟨tail, by simp; omega, ?_⟩
        simp only [scan, popBit, stepAux, withInput, Function.update_self, List.map_cons,
          List.head?_cons, Option.map_some, Equiv.symm_apply_apply, List.tail_cons,
          Function.update_idem, Option.isSome_some, Bool.cond_true, Option.getD_some, select_true]
        rw [← withInput, hstep]
        cases h : select pick (seen + 1) w with
        | none => rfl
        | some target =>
          rw [List.replicate_succ', List.append_assoc]
          rfl

def discard (reject : Λ) : StmtFor Γ Λ τ :=
  popBit input alphabet (clearGoto reject) (load (fun v => (none, v.2)) halt)

theorem discard_run (M : Λ → StmtFor Γ Λ τ) (reject : Λ)
    (hm : M reject = discard input alphabet reject) (w : Word) (v : Option Bool × τ)
    (S : ∀ j, List (Γ j)) :
    Nonempty (StateTransition.EvalsToInTime (step M)
      (⟨some reject, v, withInput input alphabet S w⟩ : CfgFor Γ Λ τ)
      (some ⟨none, (none, v.2), withInput input alphabet S []⟩)
      (w.length + 1)) := by
  induction w generalizing v with
  | nil =>
    exact ⟨⟨⟨1, by
      simp [flip, step, hm, discard, popBit, clearGoto, withInput, Function.update_idem]⟩, by simp⟩⟩
  | cons b w ih =>
    have hs : step M (⟨some reject, v, withInput input alphabet S (b :: w)⟩ : CfgFor Γ Λ τ) =
        some ⟨some reject, (none, v.2), withInput input alphabet S w⟩ := by
      simp [step, hm, discard, popBit, clearGoto, withInput, Function.update_idem]
    let hs' : StateTransition.EvalsToInTime (step M)
        (⟨some reject, v, withInput input alphabet S (b :: w)⟩ : CfgFor Γ Λ τ)
        (some ⟨some reject, (none, v.2), withInput input alphabet S w⟩) 1 :=
      ⟨⟨1, by simpa [flip] using hs⟩, le_rfl⟩
    obtain ⟨run⟩ := ih (none, v.2)
    simpa [Nat.add_assoc] using
      (show Nonempty (StateTransition.EvalsToInTime (step M) _ _ ((w.length + 1) + 1)) from
        ⟨StateTransition.EvalsToInTime.trans (step M) _ _ _ _ _ hs' run⟩)

end UnaryScan

private abbrev Runs {C : Type} (step : C → Option C) (a b : C) (t : Nat) :=
  Nonempty (EvalsToInTime step a (some b) t)

private theorem Runs.single {C : Type} {step : C → Option C} {a b : C}
    (h : step a = some b) : Runs step a b 1 :=
  ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem Runs.trans {C : Type} {step : C → Option C} {a b c : C} {s t : Nat}
    (h₁ : Runs step a b s) (h₂ : Runs step b c t) : Runs step a c (s + t) :=
  ⟨by
    have h := EvalsToInTime.trans step s t a b (some c) h₁.some h₂.some
    simpa only [Nat.add_comm t s] using h⟩

private theorem Runs.weaken {C : Type} {step : C → Option C} {a b : C} {s t : Nat}
    (h : Runs step a b s) (hle : s ≤ t) : Runs step a b t :=
  ⟨⟨h.some.toEvalsTo, h.some.steps_le_m.trans hle⟩⟩

namespace Transfer

variable {K L V : Type} {Γ : K → Type} [DecidableEq K]

private def instruction (source target : K) (encode : Γ source → Bool)
    (decode : Bool → Γ target) (capture : Option Bool → V) (read : V → Option Bool)
    (label : L) (next : Option L) : Stmt Γ L V :=
  .pop source (fun _ x => capture (x.map encode))
    (.branch (fun v => (read v).isSome)
      (.push target (fun v => decode ((read v).getD false))
        (.load (fun _ => capture none) (.goto fun _ => label)))
      (.load (fun _ => capture none) (next.elim .halt (fun l => .goto fun _ => l))))

/-- A transfer reverses the source onto the target, with one step per symbol
and one step to leave the loop. All other stacks retain their contents. -/
private theorem run (program : L → Stmt Γ L V) (source target : K)
    (encode : Γ source → Bool) (decode : Bool → Γ target)
    (capture : Option Bool → V) (read : V → Option Bool) (read_capture : ∀ b, read (capture b) = b)
    (label : L) (next : Option L)
    (code : program label = instruction source target encode decode capture read label next)
    (store : List (Γ source) → List (Γ target) → ∀ k, List (Γ k))
    (src : ∀ xs ys, store xs ys source = xs)
    (dst : ∀ xs ys, store xs ys target = ys)
    (putSrc : ∀ xs ys zs, update (store xs ys) source zs = store zs ys)
    (putDst : ∀ xs ys zs, update (store xs ys) target zs = store xs zs)
    (xs : List (Γ source)) (ys : List (Γ target)) :
    Runs (step program) ⟨some label, capture none, store xs ys⟩
      ⟨next, capture none, store [] ((xs.map (decode ∘ encode)).reverse ++ ys)⟩
      (xs.length + 1) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add]
    apply Runs.single
    cases next <;> simp [code, instruction, src, putSrc, read_capture]
  | cons x xs ih =>
    have h : step program ⟨some label, capture none, store (x :: xs) ys⟩ =
        some ⟨some label, capture none, store xs (decode (encode x) :: ys)⟩ := by
      simp [code, instruction, src, dst, putSrc, putDst, read_capture]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using (Runs.single h).trans (ih (decode (encode x) :: ys))

end Transfer

private def onlyStack {K : Type} {Γ : K → Type} [DecidableEq K] (k : K)
    (w : List (Γ k)) : ∀ j, List (Γ j) :=
  update (fun _ => []) k w

@[simp] private theorem onlyStack_empty {K : Type} {Γ : K → Type} [DecidableEq K] (k : K) :
    onlyStack (Γ := Γ) k [] = fun _ => [] := by
  simp [onlyStack]

namespace Transfer

variable {K L V : Type} {Γ : K → Type} [DecidableEq K]

private theorem runOnly (program : L → Stmt Γ L V) (source target : K) (hne : source ≠ target)
    (encode : Γ source → Bool) (decode : Bool → Γ target)
    (capture : Option Bool → V) (read : V → Option Bool) (read_capture : ∀ b, read (capture b) = b)
    (label : L) (next : Option L)
    (code : program label = instruction source target encode decode capture read label next)
    (xs : List (Γ source)) :
    Runs (step program) ⟨some label, capture none, onlyStack source xs⟩
      ⟨next, capture none, onlyStack target (xs.map (decode ∘ encode)).reverse⟩
      (xs.length + 1) := by
  let S := fun xs ys => update (onlyStack (Γ := Γ) source xs) target ys
  have h := run program source target encode decode capture read read_capture label next code S
    (fun xs ys => by simp [S, Function.update_of_ne hne, onlyStack])
    (fun xs ys => by simp [S])
    (fun xs ys zs => by simp [S, Function.update_comm hne.symm, onlyStack])
    (fun xs ys zs => by simp [S]) xs []
  have hstart : S xs [] = onlyStack (Γ := Γ) source xs := by
    simp [S, Function.update_eq_self_iff, Function.update_of_ne hne.symm, onlyStack]
  rw [hstart] at h
  simpa [S, onlyStack] using h

end Transfer

namespace Assembly

open BranchSimulation

private inductive Base where
  | input | buffer | output
  deriving DecidableEq

private instance : Fintype Base :=
  ⟨{.input, .buffer, .output}, by intro k; cases k <;> simp⟩

private inductive Phase (I : Type) where
  | start | reject | reverseInput (i : I) | loadBranch (i : I) | reverseOutput (i : I) | unload
  deriving Fintype

variable {I : Type} [DecidableEq I] {branch : I → Word → Word}
variable (cert : ∀ i, TM2ComputableInPolyTime id id (branch i))

private abbrev machines (i : I) := (cert i).tm
private abbrev StackIndex := Stack (machines cert) Base
private abbrev Symbols := Alphabet (machines cert) Base
private abbrev PC := Label (machines cert) (Phase I)
private abbrev Register := Value (machines cert) (Option Bool)
private abbrev Command := BranchSimulation.Stmt (machines cert) Base (Phase I) (Option Bool)
private abbrev Config := BranchSimulation.Cfg (machines cert) Base (Phase I) (Option Bool)

private def register (b : Option Bool) : Register cert :=
  (b, fun i => (machines cert i).initialState)

private def enter (i : I) : PC cert := .inl (.reverseInput i)

private def program (pick : Nat → Option I) (bound : Nat) : PC cert → Command cert
  | .inl .start =>
    UnaryScan.scan (.inl .input) (Equiv.refl Bool) (fun n => (pick n).map (enter cert))
      (.inl .reject) bound 0
  | .inl .reject =>
    UnaryScan.discard (.inl .input) (Equiv.refl Bool) (.inl .reject)
  | .inl (.reverseInput i) =>
    Transfer.instruction (.inl .input) (.inl .buffer) id id (register cert) Prod.fst
      (.inl (.reverseInput i)) (some (.inl (.loadBranch i)))
  | .inl (.loadBranch i) =>
    Transfer.instruction (.inl .buffer) (.inr ⟨i, (machines cert i).k₀⟩)
      id (cert i).inputAlphabet.symm (register cert) Prod.fst
      (.inl (.loadBranch i)) (some (.inr ⟨i, (machines cert i).main⟩))
  | .inr ⟨i, l⟩ =>
    translate (machines cert) i (.reverseOutput i) ((machines cert i).m l)
  | .inl (.reverseOutput i) =>
    Transfer.instruction (.inr ⟨i, (machines cert i).k₁⟩) (.inl .buffer)
      (cert i).outputAlphabet id (register cert) Prod.fst
      (.inl (.reverseOutput i)) (some (.inl .unload))
  | .inl .unload =>
    Transfer.instruction (.inl .buffer) (.inl .output) id id (register cert) Prod.fst
      (.inl .unload) none

private def config (label : Option (PC cert)) (k : StackIndex cert)
    (w : List (Symbols cert k)) : Config cert :=
  ⟨label, register cert none, onlyStack k w⟩

private def selected (pick : Nat → Option I) (w : Word) : Option I :=
  (TimeModelSpec.readUnary w).bind fun p => pick p.1

variable (pick : Nat → Option I) (bound : Nat)

private theorem inputReverse_run (i : I) (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (enter cert i)) (.inl .input) w)
      (config cert (some (.inl (.loadBranch i))) (.inl .buffer) w.reverse)
      (w.length + 1) := by
  simpa [config, Function.comp_def] using
    Transfer.runOnly (program cert pick bound) (.inl .input) (.inl .buffer) (by simp)
      id id (register cert) Prod.fst (fun _ => rfl)
      (enter cert i) (some (.inl (.loadBranch i))) rfl w

private theorem loadBranch_run (i : I) (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inl (.loadBranch i))) (.inl .buffer) w.reverse)
      (config cert (some (.inr ⟨i, (machines cert i).main⟩))
        (.inr ⟨i, (machines cert i).k₀⟩) (w.map (cert i).inputAlphabet.symm))
      (w.length + 1) := by
  simpa [config, Function.comp_def, List.map_reverse] using
    Transfer.runOnly (program cert pick bound) (.inl .buffer) (.inr ⟨i, (machines cert i).k₀⟩)
      (by simp) id (cert i).inputAlphabet.symm (register cert) Prod.fst (fun _ => rfl)
      (.inl (.loadBranch i)) (some (.inr ⟨i, (machines cert i).main⟩)) rfl w.reverse

private theorem reverseOutput_run (i : I) (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inl (.reverseOutput i))) (.inr ⟨i, (machines cert i).k₁⟩)
        (w.map (cert i).outputAlphabet.symm))
      (config cert (some (.inl .unload)) (.inl .buffer) w.reverse)
      (w.length + 1) := by
  simpa [config, List.map_map, Function.comp_def] using
    Transfer.runOnly (program cert pick bound) (.inr ⟨i, (machines cert i).k₁⟩) (.inl .buffer)
      (by simp) (cert i).outputAlphabet id (register cert) Prod.fst (fun _ => rfl)
      (.inl (.reverseOutput i)) (some (.inl .unload)) rfl (w.map (cert i).outputAlphabet.symm)

private theorem unload_run (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inl .unload)) (.inl .buffer) w.reverse)
      (config cert none (.inl .output) w) (w.length + 1) := by
  simpa [config, Function.comp_def] using
    Transfer.runOnly (program cert pick bound) (.inl .buffer) (.inl .output) (by simp)
      id id (register cert) Prod.fst (fun _ => rfl) (.inl .unload) none rfl w.reverse

private theorem simulate_run (i : I) (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inr ⟨i, (machines cert i).main⟩))
        (.inr ⟨i, (machines cert i).k₀⟩) (w.map (cert i).inputAlphabet.symm))
      (config cert (some (.inl (.reverseOutput i))) (.inr ⟨i, (machines cert i).k₁⟩)
        ((branch i w).map (cert i).outputAlphabet.symm))
      ((cert i).time.eval w.length) := by
  refine ⟨?_⟩
  have h := simulate (machines cert) (program cert pick bound) i (.reverseOutput i)
    (none : Option Bool) (fun _ : Base => []) (fun _ => rfl) ((cert i).outputsFun w)
  simpa only [config, register, onlyStack, embedCfg_initList, embedCfg_haltList, id_eq, Equiv.invFun_as_coe] using h

private theorem scan_step
    (noAbove : ∀ tag, bound < tag → pick tag = none) (w : Word) :
    ∃ tail : Word, tail.length ≤ w.length ∧
      step (program cert pick bound) (config cert (some (.inl .start)) (.inl .input) w) =
        some (match selected pick w with
          | some i => config cert (some (enter cert i)) (.inl .input) w
          | none => config cert (some (.inl .reject)) (.inl .input) tail) := by
  have hselect :
      UnaryScan.select (fun n => (pick n).map (enter cert)) 0 w =
        (selected pick w).map (enter cert) := by
    cases h : TimeModelSpec.readUnary w <;> simp [UnaryScan.select, selected, h]
  obtain ⟨tail, hlen, hs⟩ := UnaryScan.scan_stepAux
    (Γ := Symbols cert) (.inl .input) (Equiv.refl Bool)
    (fun n => (pick n).map (enter cert)) (.inl .reject) bound 0
    (fun tag h => by rw [noAbove tag (by simpa using h)]; rfl)
    w (register cert none) (fun _ => [])
  rw [hselect] at hs
  refine ⟨tail, hlen, ?_⟩
  cases h : selected pick w <;>
    simpa [h, program, config, register, onlyStack, UnaryScan.withInput] using congrArg some hs

private theorem reject_run (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inl .reject)) (.inl .input) w)
      (config cert none (.inl .output) []) (w.length + 1) := by
  simpa [config, register, onlyStack, UnaryScan.withInput] using
    UnaryScan.discard_run (.inl .input) (Equiv.refl Bool) (program cert pick bound) (.inl .reject)
      rfl w (register cert none) (fun _ => [])

private noncomputable def timeBound [Fintype I] : Polynomial Nat :=
  DispatchCost.dispatcherBound (fun i => DispatchLength.machinePushBound (machines cert i))
    (fun i => (cert i).time)

private theorem complete_run [Fintype I] (noAbove : ∀ tag, bound < tag → pick tag = none)
    (w : Word) :
    Runs (step (program cert pick bound))
      (config cert (some (.inl .start)) (.inl .input) w)
      (config cert none (.inl .output) (match selected pick w with
        | none => []
        | some i => branch i w))
      ((timeBound cert).eval w.length) := by
  obtain ⟨tail, hlen, hs⟩ := scan_step cert pick bound noAbove w
  cases h : selected pick w with
  | none =>
    simp only [h] at hs ⊢
    apply Runs.weaken ((Runs.single hs).trans (reject_run cert pick bound tail))
    exact (show 1 + (tail.length + 1) ≤ w.length + 2 by omega).trans
      (DispatchCost.reject_cost_le _ _ _)
  | some i =>
    simp only [h] at hs ⊢
    have inputReady := (Runs.single hs).trans (inputReverse_run cert pick bound i w)
    have branchReady := inputReady.trans (loadBranch_run cert pick bound i w)
    have branchDone := branchReady.trans (simulate_run cert pick bound i w)
    have buffered := branchDone.trans (reverseOutput_run cert pick bound i (branch i w))
    apply Runs.weaken (buffered.trans (unload_run cert pick bound (branch i w)))
    exact DispatchCost.success_cost_le (fun j => DispatchLength.machinePushBound (machines cert j))
      (fun j => (cert j).time) i w.length (branch i w).length
      (DispatchLength.word_length_le (cert i) w)

private abbrev machine [Fintype I] : FinTM2 where
  K := StackIndex cert
  k₀ := .inl .input
  k₁ := .inl .output
  Γ := Symbols cert
  Λ := PC cert
  main := .inl .start
  σ := Register cert
  initialState := register cert none
  m := program cert pick bound

@[instance_reducible] private def finiteSymbols [Fintype I] (finite : ∀ i k, Fintype ((machines cert i).Γ k)) :
    ∀ k, Fintype ((machine cert pick bound).Γ k)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr ⟨i, k⟩ => finite i k

private theorem init_eq [Fintype I] (w : Word) :
    initList (machine cert pick bound) w =
      config cert (some (.inl .start)) (.inl .input) w := by
  change (⟨some (.inl .start), register cert none,
    (initList (machine cert pick bound) w).stk⟩ : Config cert) = _
  rw [initList_stk]
  rfl

private theorem halt_eq [Fintype I] (w : Word) :
    haltList (machine cert pick bound) w = config cert none (.inl .output) w := by
  change (⟨none, register cert none,
    (haltList (machine cert pick bound) w).stk⟩ : Config cert) = _
  rw [haltList_stk]
  rfl

private theorem machine_polyTime [Fintype I]
    (finite : ∀ i k, Fintype ((machines cert i).Γ k))
    (noAbove : ∀ tag, bound < tag → pick tag = none) :
    TimeModelSpec.polyTime id id (fun w => match selected pick w with
      | none => []
      | some i => branch i w) := by
  let M : TM2ComputableInPolyTime id id (fun w => match selected pick w with
      | none => []
      | some i => branch i w) :=
    { tm := machine cert pick bound
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := timeBound cert
      outputsFun := fun w => by
        change EvalsToInTime (step (program cert pick bound))
          (initList (machine cert pick bound) (w.map id))
          (some (haltList (machine cert pick bound) (List.map id _))) _
        simp only [List.map_id_fun, id_eq, init_eq, halt_eq]
        exact (complete_run cert pick bound noAbove w).some }
  exact ⟨M, ⟨finiteSymbols cert pick bound finite⟩⟩

end Assembly

end UnaryDispatchMachine

open TimeModelSpec (readUnary)
open UnaryWordDispatcherSpec (dispatch DispatchTime)

private theorem tag_le_max {tags : List Nat} {tag : Nat} (h : tag ∈ tags) :
    tag ≤ tags.foldr max 0 := by
  induction tags with
  | nil => simp at h
  | cons a tags ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left ..
    · exact (ih hm).trans (Nat.le_max_right ..)

/-- The branch selected by a listed unary tag receives the whole input. -/
theorem unaryWordDispatch_of_tag {tags : List Nat} (distinct : tags.Nodup)
    (branch : Fin tags.length → Word → Word) (w rest : Word) (i : Fin tags.length)
    (hread : readUnary w = some (tags.get i, rest)) :
    dispatch tags branch w = branch i w := by
  have hlookup : tags.finIdxOf? (tags.get i) = some i := by
    apply List.finIdxOf?_eq_some_iff.mpr
    refine ⟨rfl, ?_⟩
    intro j hj he
    exact (Nat.ne_of_lt hj) (distinct.eq_of_getElem_eq (by omega) i.isLt he)
  rw [dispatch, hread]
  change (match tags.finIdxOf? (tags.get i) with | none => [] | some j => branch j w) = branch i w
  rw [hlookup]

theorem unaryWordDispatch_of_unlisted {tags : List Nat}
    (branch : Fin tags.length → Word → Word) (w rest : Word) (tag : Nat)
    (hread : readUnary w = some (tag, rest)) (hnot : tag ∉ tags) :
    dispatch tags branch w = [] := by
  rw [dispatch, hread]
  change (match tags.finIdxOf? tag with | none => [] | some j => branch j w) = []
  rw [List.finIdxOf?_eq_none_iff.mpr hnot]

theorem unaryWordDispatch_of_missing {tags : List Nat}
    (branch : Fin tags.length → Word → Word) (w : Word) (hread : readUnary w = none) :
    dispatch tags branch w = [] := by
  simp [dispatch, hread]

/-- Finite unary dispatch preserves polynomial time for branch machines with
independent finite stack alphabets and encodings. -/
theorem unaryWordDispatch_polyTime : DispatchTime := by
  intro tags _distinct branch htime
  let cert (i : Fin tags.length) : TM2ComputableInPolyTime id id (branch i) :=
    Classical.choose (htime i)
  have finite (i : Fin tags.length) : ∀ k, Fintype ((cert i).tm.Γ k) :=
    (Classical.choose_spec (htime i)).some
  have noAbove (tag : Nat) (h : tags.foldr max 0 < tag) : tags.finIdxOf? tag = none :=
    List.finIdxOf?_eq_none_iff.mpr fun hm => (Nat.not_lt_of_ge (tag_le_max hm)) h
  have hr := UnaryDispatchMachine.Assembly.machine_polyTime cert tags.finIdxOf?
    (tags.foldr max 0) finite noAbove
  convert hr using 1
  funext w
  cases h : readUnary w with
  | none => simp [dispatch, UnaryDispatchMachine.Assembly.selected, h]
  | some p =>
    obtain ⟨tag, rest⟩ := p
    simp [dispatch, UnaryDispatchMachine.Assembly.selected, h]
    cases tags.finIdxOf? tag <;> rfl

end TopicsUA.CSP.Runtime
