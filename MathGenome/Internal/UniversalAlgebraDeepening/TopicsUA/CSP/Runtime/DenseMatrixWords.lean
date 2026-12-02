import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.DenseMatrixWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.DenseMatrixEntryPullWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.DenseMatrixEvalComposeWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.DenseMatrixWords

open DenseMatrixWordsSpec Affine
open TimeModelSpec (readUnary)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Dispatch on the first unary field and give the selected kernel the entire
request word. -/
private def dispatchWord (left right : Word → Word) (w : Word) : Word :=
  match readUnary w with
  | some (1, _) | some (5, _) => left w
  | some (2, _) | some (3, _) => right w
  | _ => []

private def fromEntryPull : DenseMatrixEntryPullWordsSpec.Request → Request
  | .entry P a M p i j => .entry P a (fun q => ⟨(M q).offset, (M q).coeff⟩) p i j
  | .pull P a M e => .pull P a (fun q => ⟨(M q).offset, (M q).coeff⟩) e

private def fromEvalCompose : DenseMatrixEvalComposeWordsSpec.Request → Request
  | .eval P a M x => .eval P a (fun q => ⟨(M q).offset, (M q).coeff⟩) x
  | .compose P a b M N =>
      .compose P a b (fun q => ⟨(M q).offset, (M q).coeff⟩)
        (fun q => ⟨(N q).offset, (N q).coeff⟩)

private theorem fromEntryPull_space (r : DenseMatrixEntryPullWordsSpec.Request) :
    (fromEntryPull r).space = r.space := by cases r <;> rfl

private theorem fromEntryPull_encode (r : DenseMatrixEntryPullWordsSpec.Request) :
    (fromEntryPull r).encode = r.encode := by
  cases r with
  | entry => rfl
  | pull P a M e => cases e <;> rfl

private theorem fromEntryPull_result (r : DenseMatrixEntryPullWordsSpec.Request) :
    (fromEntryPull r).result = r.result := by
  cases r with
  | entry => rfl
  | pull P a M e => cases e <;> rfl

private theorem fromEvalCompose_space (r : DenseMatrixEvalComposeWordsSpec.Request) :
    (fromEvalCompose r).space = r.space := by cases r <;> rfl

private theorem fromEvalCompose_encode (r : DenseMatrixEvalComposeWordsSpec.Request) :
    (fromEvalCompose r).encode = r.encode := by cases r <;> rfl

private theorem fromEvalCompose_result (r : DenseMatrixEvalComposeWordsSpec.Request) :
    (fromEvalCompose r).result = r.result := by cases r <;> rfl

private theorem dispatchWord_entryPull (left right : Word → Word)
    (r : DenseMatrixEntryPullWordsSpec.Request) :
    dispatchWord left right r.encode = left r.encode := by
  cases r <;> simp only [DenseMatrixEntryPullWordsSpec.Request.encode, List.append_assoc,
    dispatchWord, readUnary_encode]

private theorem dispatchWord_evalCompose (left right : Word → Word)
    (r : DenseMatrixEvalComposeWordsSpec.Request) :
    dispatchWord left right r.encode = right r.encode := by
  cases r <;> simp only [DenseMatrixEvalComposeWordsSpec.Request.encode, List.append_assoc,
    dispatchWord, readUnary_encode]

private theorem dispatchWord_correct (m : Nat) (left right : Word → Word)
    (hLeft : DenseMatrixEntryPullWordsSpec.Correct m left)
    (hRight :
      (∀ r : DenseMatrixEvalComposeWordsSpec.Request, r.admissible m → right r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : DenseMatrixEvalComposeWordsSpec.Request, r.admissible m ∧ r.encode = w) →
        right w = [])) :
    (∀ r : Request, (∀ p ∈ r.space, p ∣ m - 1) → dispatchWord left right r.encode = r.result) ∧
      (∀ w, (¬ ∃ r : Request, (∀ p ∈ r.space, p ∣ m - 1) ∧ r.encode = w) →
        dispatchWord left right w = []) := by
  have hₗ (r : DenseMatrixEntryPullWordsSpec.Request) (h : r.admissible m) :
      dispatchWord left right (fromEntryPull r).encode = (fromEntryPull r).result := by
    rw [fromEntryPull_encode, fromEntryPull_result, dispatchWord_entryPull]
    exact hLeft.1 r h
  have hᵣ (r : DenseMatrixEvalComposeWordsSpec.Request) (h : r.admissible m) :
      dispatchWord left right (fromEvalCompose r).encode = (fromEvalCompose r).result := by
    rw [fromEvalCompose_encode, fromEvalCompose_result, dispatchWord_evalCompose]
    exact hRight.1 r h
  constructor
  · intro r h
    cases r with
    | entry P a M p i j =>
      exact hₗ (.entry P a (fun q => ⟨(M q).offset, (M q).coeff⟩) p i j) h
    | eval P a M x =>
      exact hᵣ (.eval P a (fun q => ⟨(M q).offset, (M q).coeff⟩) x) h
    | compose P a b M N =>
      exact hᵣ (.compose P a b (fun q => ⟨(M q).offset, (M q).coeff⟩)
        (fun q => ⟨(N q).offset, (N q).coeff⟩)) h
    | pull P a M e =>
      exact hₗ (.pull P a (fun q => ⟨(M q).offset, (M q).coeff⟩) e) h
  · intro w hw
    have hl : left w = [] := hLeft.2 w (by
      rintro ⟨r, hv, he⟩
      exact hw ⟨fromEntryPull r, by simpa only [fromEntryPull_space,
        DenseMatrixEntryPullWordsSpec.Request.admissible] using hv,
        (fromEntryPull_encode r).trans he⟩)
    have hr : right w = [] := hRight.2 w (by
      rintro ⟨r, hv, he⟩
      exact hw ⟨fromEvalCompose r, by simpa only [fromEvalCompose_space,
        DenseMatrixEvalComposeWordsSpec.Request.admissible] using hv,
        (fromEvalCompose_encode r).trans he⟩)
    unfold dispatchWord
    split <;> simp [hl, hr]

/-- Bound the stored encoding by counting offsets and coefficients. -/
theorem encodeDense_length {P : PrimeSpace} {a b : Dimensions P} (M : Dense P a b)
    (n bound : Nat) (hp : ∀ p : P.primes, p.val ≤ bound)
    (ha : ∀ p, a p ≤ n) (hb : ∀ p, b p ≤ n) :
    (encodeDense M).length ≤ P.primes.card * (n * ((n + 1) * bound)) :=
  DenseMatrixEvalComposeWords.encodeDense_length
    (fun p => ⟨(M p).offset, (M p).coeff⟩) n bound hp ha hb

/-- The materialized composition has quadratic encoded size at fixed arity,
including when one or more middle dimensions vanish. -/
theorem composeResult_length {m : Nat} (hm : 3 ≤ m)
    {P : PrimeSpace} {a b : Dimensions P} (M : Dense P b P.dimension) (N : Dense P a b)
    (hp : ∀ p ∈ P.primes, p ∣ m - 1) :
    let r := Request.compose P a b M N
    r.result.length ≤ 1 + P.primes.card * (r.encode.length * ((r.encode.length + 1) * m)) := by
  let M' : DenseMatrixEvalComposeWordsSpec.Dense P b P.dimension :=
    fun p => ⟨(M p).offset, (M p).coeff⟩
  let N' : DenseMatrixEvalComposeWordsSpec.Dense P a b :=
    fun p => ⟨(N p).offset, (N p).coeff⟩
  exact DenseMatrixEvalComposeWords.composeResult_length hm M' N' hp

namespace BranchLift

open Turing Turing.TM2

variable {K K' Λ Λ' σ σ' : Type} {Γ : K → Type} {Γ' : K' → Type}

/-- An embedding of one branch's labels, stack alphabets, and active control. -/
structure Embedding (Γ : K → Type) (Γ' : K' → Type) (Λ Λ' σ σ' : Type) where
  key : K ↪ K'
  symbol : ∀ k, Γ k ≃ Γ' (key k)
  label : Λ → Λ'
  proj : σ' → σ
  inject : σ → σ'
  write : σ' → σ → σ'
  proj_inject : ∀ s, proj (inject s) = s
  write_inject : ∀ s t, write (inject s) t = inject t

namespace Embedding

variable (e : Embedding Γ Γ' Λ Λ' σ σ')

/-- Translate primitive stack operations and the branch's control flow. -/
def stmt : Stmt Γ Λ σ → Stmt Γ' Λ' σ'
  | .push k f p => .push (e.key k) (fun s => e.symbol k (f (e.proj s))) (stmt p)
  | .peek k f p => .peek (e.key k)
      (fun s x => e.write s (f (e.proj s) (x.map (e.symbol k).symm))) (stmt p)
  | .pop k f p => .pop (e.key k)
      (fun s x => e.write s (f (e.proj s) (x.map (e.symbol k).symm))) (stmt p)
  | .load f p => .load (fun s => e.write s (f (e.proj s))) (stmt p)
  | .branch f p q => .branch (f ∘ e.proj) (stmt p) (stmt q)
  | .goto f => .goto (e.label ∘ f ∘ e.proj)
  | .halt => .halt

/-- The inactive branch has empty work stacks. The common stacks and the
active branch's own work stacks are transported from its configuration. -/
noncomputable def stack (s : ∀ k, List (Γ k)) (k' : K') : List (Γ' k') := by
  classical
  exact if h : ∃ k, e.key k = k' then
    h.choose_spec ▸ (s h.choose).map (e.symbol h.choose)
  else []

@[simp] theorem stack_at (s : ∀ k, List (Γ k)) (k : K) :
    e.stack s (e.key k) = (s k).map (e.symbol k) := by
  classical
  let h : ∃ j, e.key j = e.key k := ⟨k, rfl⟩
  have hk : h.choose = k := e.key.injective h.choose_spec
  unfold stack
  rw [dite_eq_left h]
  have transport (j : K) (hj : j = k) (he : e.key j = e.key k) :
      (he ▸ (s j).map (e.symbol j)) = (s k).map (e.symbol k) := by
    subst j
    rfl
  exact transport _ hk h.choose_spec

theorem stack_outside (s : ∀ k, List (Γ k)) {k' : K'}
    (outside : ¬ ∃ k, e.key k = k') : e.stack s k' = [] := by
  classical
  simp [stack, outside]

@[simp] theorem stack_empty : e.stack (fun _ => []) = fun _ => [] := by
  funext k'
  by_cases h : ∃ k, e.key k = k'
  · obtain ⟨k, rfl⟩ := h
    simp
  · exact e.stack_outside _ h

theorem stack_update [DecidableEq K] [DecidableEq K'] (s : ∀ k, List (Γ k))
    (k : K) (v : List (Γ k)) :
    e.stack (Function.update s k v) =
      Function.update (e.stack s) (e.key k) (v.map (e.symbol k)) := by
  funext k'
  by_cases h : ∃ j, e.key j = k'
  · obtain ⟨j, rfl⟩ := h
    by_cases hkj : j = k
    · subst j
      simp
    · have hh : e.key j ≠ e.key k := fun hk => hkj (e.key.injective hk)
      simp [Function.update_of_ne hkj, Function.update_of_ne hh]
  · have hh : k' ≠ e.key k := fun hk => h ⟨k, hk.symm⟩
    simp [e.stack_outside _ h, Function.update_of_ne hh]

theorem stack_single [DecidableEq K] [DecidableEq K']
    (k : K) (v : List (Γ k)) :
    e.stack (Function.update (fun _ => []) k v) =
      Function.update (fun _ => []) (e.key k) (v.map (e.symbol k)) := by
  rw [e.stack_update, e.stack_empty]

noncomputable def cfg (c : Cfg Γ Λ σ) : Cfg Γ' Λ' σ' :=
  ⟨c.l.map e.label, e.inject c.var, e.stack c.stk⟩

private theorem map_head (k : K) (xs : List (Γ k)) :
    ((xs.map (e.symbol k)).head?).map (e.symbol k).symm = xs.head? := by
  cases xs <;> simp

theorem stepAux [DecidableEq K] [DecidableEq K'] (p : Stmt Γ Λ σ)
    (s : σ) (stk : ∀ k, List (Γ k)) :
    TM2.stepAux (e.stmt p) (e.inject s) (e.stack stk) =
      e.cfg (TM2.stepAux p s stk) := by
  induction p generalizing s stk with
  | push k f p ih =>
    simp only [stmt, TM2.stepAux, e.proj_inject, e.stack_at]
    simpa only [e.stack_update, List.map_cons] using
      ih s (Function.update stk k (f s :: stk k))
  | peek k f p ih =>
    simp only [stmt, TM2.stepAux, e.proj_inject, e.stack_at, e.map_head, e.write_inject]
    exact ih _ _
  | pop k f p ih =>
    simp only [stmt, TM2.stepAux, e.proj_inject, e.stack_at, e.map_head, e.write_inject]
    simpa only [e.stack_update, List.map_tail] using
      ih (f s (stk k).head?) (Function.update stk k (stk k).tail)
  | load f p ih =>
    simp only [stmt, TM2.stepAux, e.proj_inject, e.write_inject]
    exact ih _ _
  | branch f p q ip iq =>
    cases h : f s <;> simp [stmt, e.proj_inject, h, ip, iq, Function.comp_def]
  | goto f =>
    simp [stmt, cfg, e.proj_inject, Function.comp_def]
  | halt =>
    rfl

theorem step [DecidableEq K] [DecidableEq K'] (code : Λ → Stmt Γ Λ σ)
    (target : Λ' → Stmt Γ' Λ' σ') (agree : ∀ l, target (e.label l) = e.stmt (code l))
    (c : Cfg Γ Λ σ) :
    TM2.step target (e.cfg c) = (TM2.step code c).map e.cfg := by
  obtain ⟨_ | l, s, stk⟩ := c
  · rfl
  · simpa only [cfg, Option.map_some, TM2.step, agree] using
      congrArg some (e.stepAux (code l) s stk)

def runs [DecidableEq K] [DecidableEq K'] (code : Λ → Stmt Γ Λ σ)
    (target : Λ' → Stmt Γ' Λ' σ') (agree : ∀ l, target (e.label l) = e.stmt (code l))
    {c : Cfg Γ Λ σ} {out : Option (Cfg Γ Λ σ)} {n : Nat}
    (run : StateTransition.EvalsToInTime (TM2.step code) c out n) :
    StateTransition.EvalsToInTime (TM2.step target) (e.cfg c) (out.map e.cfg) n := by
  have bind (u : Option (Cfg Γ Λ σ)) :
      (u.map e.cfg).bind (TM2.step target) = (u.bind (TM2.step code)).map e.cfg := by
    cases u with
    | none => rfl
    | some c => exact e.step code target agree c
  have iter (k : Nat) (u : Option (Cfg Γ Λ σ)) :
      (flip Option.bind (TM2.step target))^[k] (u.map e.cfg) =
        ((flip Option.bind (TM2.step code))^[k] u).map e.cfg := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact bind _
  refine ⟨⟨run.steps, ?_⟩, run.steps_le_m⟩
  change (flip Option.bind (TM2.step target))^[run.steps] ((some c).map e.cfg) = _
  have hrun : (flip Option.bind (TM2.step code))^[run.steps] (some c) = out :=
    run.evals_in_steps
  rw [iter, hrun]

/-- Transport a stack configuration with a single live stack to the
corresponding singleton configuration of the wrapper. -/
theorem stack_single_at [DecidableEq K] [DecidableEq K']
    (k : K) (v : List (Γ k)) (targetKey : K') (hk : e.key k = targetKey) :
    e.stack (Function.update (fun _ => []) k v) =
      Function.update (fun _ => []) targetKey (hk ▸ v.map (e.symbol k)) := by
  cases hk
  exact e.stack_single k v

end Embedding

@[simp] theorem initList_stk (tm : Turing.FinTM2) (w : List (tm.Γ tm.k₀)) :
    (Turing.initList tm w).stk = Function.update (fun _ => []) tm.k₀ w := by
  funext k
  by_cases hk : k = tm.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, hk]

@[simp] theorem haltList_stk (tm : Turing.FinTM2) (w : List (tm.Γ tm.k₁)) :
    (Turing.haltList tm w).stk = Function.update (fun _ => []) tm.k₁ w := by
  funext k
  by_cases hk : k = tm.k₁
  · subst k
    simp [Turing.haltList]
  · simp [Turing.haltList, hk]

/-- The lifted start configuration has the original bit stacks and starts
at the embedded entry label. The wrapper may have a different entry label. -/
theorem cfg_init (src dst : Turing.FinTM2)
    (e : Embedding src.Γ dst.Γ src.Λ dst.Λ src.σ dst.σ)
    (hkey : e.key src.k₀ = dst.k₀) (hstate : e.inject src.initialState = dst.initialState)
    (w : List (src.Γ src.k₀)) :
    e.cfg (Turing.initList src w) =
      { Turing.initList dst (hkey ▸ w.map (e.symbol src.k₀)) with l := some (e.label src.main) } := by
  change Cfg.mk (some (e.label src.main)) (e.inject src.initialState)
      (e.stack (Turing.initList src w).stk) =
    Cfg.mk (some (e.label src.main)) dst.initialState
      (Turing.initList dst (hkey ▸ w.map (e.symbol src.k₀))).stk
  rw [hstate, initList_stk, initList_stk, e.stack_single_at _ _ _ hkey]

/-- A canonical branch halt is already a canonical wrapper halt. The
inactive work stacks are empty by construction of `Embedding.cfg`. -/
theorem cfg_halt (src dst : Turing.FinTM2)
    (e : Embedding src.Γ dst.Γ src.Λ dst.Λ src.σ dst.σ)
    (hkey : e.key src.k₁ = dst.k₁) (hstate : e.inject src.initialState = dst.initialState)
    (w : List (src.Γ src.k₁)) :
    e.cfg (Turing.haltList src w) =
      Turing.haltList dst (hkey ▸ w.map (e.symbol src.k₁)) := by
  change Cfg.mk none (e.inject src.initialState) (e.stack (Turing.haltList src w).stk) =
    Cfg.mk none dst.initialState
      (Turing.haltList dst (hkey ▸ w.map (e.symbol src.k₁))).stk
  rw [hstate, haltList_stk, haltList_stk, e.stack_single_at _ _ _ hkey]

end BranchLift

namespace Selector

open Turing.TM2 StateTransition

private abbrev Alphabet := @DenseMatrixEntryPullWordsSpec.PortAlphabet

variable {Work Label Control : Type} {workAlphabet : Work → Type} [DecidableEq Work]

private abbrev Key := Fin 3 ⊕ Work
private abbrev In : Key (Work := Work) := .inl 0

def inputStacks (w : List Bool) (k : Key (Work := Work)) : List (Alphabet workAlphabet k) :=
  if h : k = In then h.symm ▸ w else []

@[simp] theorem inputStacks_at (w : List Bool) :
    inputStacks (workAlphabet := workAlphabet) w In = w := by
  simp [inputStacks]

@[simp] theorem inputStacks_update (w v : List Bool) :
    Function.update (inputStacks (workAlphabet := workAlphabet) w) In v =
      inputStacks v := by
  funext k
  by_cases h : k = In
  · subst k
    simp
  · simp [inputStacks, h]

theorem inputStacks_empty :
    inputStacks (workAlphabet := workAlphabet) [] = fun _ => [] := by
  funext k
  by_cases h : k = In
  · subst k
    simp
  · simp [inputStacks, h]

private abbrev St := Stmt (Alphabet workAlphabet) Label Control
private abbrev Conf := Cfg (Alphabet workAlphabet) Label Control

private def pushTrue (n : Nat) (next : St (workAlphabet := workAlphabet)
    (Label := Label) (Control := Control)) : St (workAlphabet := workAlphabet)
    (Label := Label) (Control := Control) :=
  match n with
  | 0 => next
  | n + 1 => .push In (fun _ => true) (pushTrue n next)

private theorem replicate_append_true (n : Nat) (w : List Bool) :
    List.replicate n true ++ (true :: w) = List.replicate (n + 1) true ++ w := by
  rw [List.replicate_add, List.append_assoc]
  rfl

private theorem step_pushTrue (n : Nat) (next : St (workAlphabet := workAlphabet)
    (Label := Label) (Control := Control)) (s : Control) (w : List Bool) :
    stepAux (pushTrue n next) s (inputStacks w) =
      stepAux next s (inputStacks (List.replicate n true ++ w)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [pushTrue, stepAux.eq_1, inputStacks_at, inputStacks_update, ih,
      replicate_append_true]

private def route (cases : List (Option Label)) (w : List Bool) :
    Option Label × List Bool :=
  match cases, w with
  | [], w => (none, w)
  | _ :: _, [] => (none, [])
  | l :: _, false :: w => (l, w)
  | _ :: ls, true :: w => route ls w

/-- Select by the original unary tag, with one table entry for each tag in
the finite prefix range. -/
def choose (cases : List (Option Label)) (w : List Bool) : Option Label :=
  (TimeModelSpec.readUnary w).bind fun t => (cases[t.1]?).join

theorem choose_dense (left right : Label) (w : List Bool) :
    choose [none, some left, some right, some right, none, some left] w =
      match TimeModelSpec.readUnary w with
      | some (1, _) | some (5, _) => some left
      | some (2, _) | some (3, _) => some right
      | _ => none := by
  cases h : TimeModelSpec.readUnary w with
  | none => simp [choose, h]
  | some t =>
    obtain ⟨n, t⟩ := t
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [choose, h]
    | n + 6 => simp [choose, h]

private theorem route_choice (cases : List (Option Label)) (w : List Bool) :
    (route cases w).1 = choose cases w := by
  induction cases generalizing w with
  | nil =>
    cases h : TimeModelSpec.readUnary w <;> simp [choose, route, h]
  | cons a ls ih =>
    cases w with
    | nil => simp [route, choose, TimeModelSpec.readUnary]
    | cons b w =>
      cases b
      · simp [route, choose, TimeModelSpec.readUnary]
      · rw [route, ih]
        cases h : TimeModelSpec.readUnary w with
        | none => simp [choose, TimeModelSpec.readUnary, h]
        | some t =>
          rcases t with ⟨n, t⟩
          simp [choose, TimeModelSpec.readUnary, h, List.getElem?_cons_succ]

private theorem route_suffix_length (cases : List (Option Label)) (w : List Bool) :
    (route cases w).2.length ≤ w.length := by
  induction cases generalizing w with
  | nil => simp [route]
  | cons a ls ih =>
    cases w with
    | nil => simp [route]
    | cons b w =>
      cases b
      · simp [route]
      · simpa [route] using (ih w).trans (Nat.le_succ w.length)

private def scanCode (save : Control → Option Bool → Control) (bit : Control → Option Bool)
    (initial : Control) (drain : Label) (n : Nat) :
    List (Option Label) → St (workAlphabet := workAlphabet) (Label := Label) (Control := Control)
  | [] => .load (fun _ => initial) (.goto fun _ => drain)
  | l :: ls => .pop In save (.branch (fun s => bit s == some true)
      (scanCode save bit initial drain (n + 1) ls)
      (match l with
      | none => .load (fun _ => initial) (.goto fun _ => drain)
      | some dest => .branch (fun s => bit s == some false)
        (.push In (fun _ => false)
          (pushTrue n (.load (fun _ => initial) (.goto fun _ => dest))))
        (.load (fun _ => initial) (.goto fun _ => drain))))

/-- Consume just enough of the unary prefix to pick a branch. Restore the
entire prefix on a successful route and reset the finite control. -/
def startCode (save : Control → Option Bool → Control) (bit : Control → Option Bool)
    (initial : Control) (drain : Label) (cases : List (Option Label)) :
    St (workAlphabet := workAlphabet) (Label := Label) (Control := Control) :=
  scanCode save bit initial drain 0 cases

/-- Drain a rejected input one bit at a time, and halt with empty stacks. -/
def drainCode (save : Control → Option Bool → Control) (bit : Control → Option Bool)
    (initial : Control) (drain : Label) :
    St (workAlphabet := workAlphabet) (Label := Label) (Control := Control) :=
  .pop In save (.branch (fun s => (bit s).isSome)
    (.goto fun _ => drain) (.load (fun _ => initial) .halt))

private theorem step_scanCode (save : Control → Option Bool → Control)
    (bit : Control → Option Bool) (get_set : ∀ s b, bit (save s b) = b)
    (initial : Control) (drain : Label) (n : Nat) (cases : List (Option Label))
    (s : Control) (w : List Bool) :
    stepAux (scanCode (workAlphabet := workAlphabet) save bit initial drain n cases)
        s (inputStacks w) =
      match (route cases w).1 with
      | none => ⟨some drain, initial, inputStacks (route cases w).2⟩
      | some dest => ⟨some dest, initial, inputStacks (List.replicate n true ++ w)⟩ := by
  induction cases generalizing n s w with
  | nil => simp [scanCode, route]
  | cons l ls ih =>
    cases w with
    | nil =>
      cases l <;>
        simp [scanCode, route, get_set]
    | cons b w =>
      cases b
      · cases l <;>
          simp [scanCode, route, get_set, step_pushTrue]
      · simpa [scanCode, route, get_set, replicate_append_true] using
          (ih (n + 1) (save s (some true)) w)

private def oneStep (code : Label → St (workAlphabet := workAlphabet)
    (Label := Label) (Control := Control)) {a b : Conf (workAlphabet := workAlphabet)
    (Label := Label) (Control := Control)} (h : step code a = some b) :
    EvalsToInTime (step code) a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private theorem drain_runs (save : Control → Option Bool → Control)
    (bit : Control → Option Bool) (get_set : ∀ s b, bit (save s b) = b)
    (initial : Control) (drain : Label)
    (code : Label → St (workAlphabet := workAlphabet) (Label := Label) (Control := Control))
    (hcode : code drain = drainCode save bit initial drain) (s : Control) (w : List Bool) :
    Nonempty (EvalsToInTime (step code) ⟨some drain, s, inputStacks w⟩
      (some ⟨none, initial, inputStacks []⟩) (w.length + 1)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨oneStep code ?_⟩
    simp [hcode, drainCode, get_set]
  | cons b w ih =>
    have hs : step code ⟨some drain, s, inputStacks (b :: w)⟩ =
        some ⟨some drain, save s (some b), inputStacks w⟩ := by
      simp [hcode, drainCode, get_set]
    obtain ⟨hr⟩ := ih (save s (some b))
    exact ⟨(oneStep code hs).trans _ _ _ _ _ _ hr⟩

/-- A successful prefix scan takes one step, independent of the tail length.
The failure branch drains the input and has linear cost. -/
theorem prelude (save : Control → Option Bool → Control)
    (bit : Control → Option Bool) (get_set : ∀ s b, bit (save s b) = b)
    (initial : Control) (start drain : Label) (cases : List (Option Label))
    (code : Label → St (workAlphabet := workAlphabet) (Label := Label) (Control := Control))
    (hstart : code start = startCode save bit initial drain cases)
    (hdrain : code drain = drainCode save bit initial drain) (w : List Bool) :
    match choose cases w with
    | some dest => Nonempty (EvalsToInTime (step code) ⟨some start, initial, inputStacks w⟩
        (some ⟨some dest, initial, inputStacks w⟩) 1)
    | none => Nonempty (EvalsToInTime (step code) ⟨some start, initial, inputStacks w⟩
        (some ⟨none, initial, inputStacks []⟩) (w.length + 2)) := by
  have hs : step code ⟨some start, initial, inputStacks w⟩ =
      some (match choose cases w with
      | none => ⟨some drain, initial, inputStacks (route cases w).2⟩
      | some dest => ⟨some dest, initial, inputStacks w⟩) := by
    simp [hstart, startCode, step_scanCode save bit get_set, route_choice]
  cases h : choose cases w with
  | some dest => exact ⟨oneStep code (by simpa [h] using hs)⟩
  | none =>
    have hs' : step code ⟨some start, initial, inputStacks w⟩ =
        some ⟨some drain, initial, inputStacks (route cases w).2⟩ := by simpa [h] using hs
    have hscan := oneStep code hs'
    obtain ⟨hr⟩ := drain_runs save bit get_set initial drain code hdrain initial (route cases w).2
    have hrun := hscan.trans _ _ _ _ _ _ hr
    exact ⟨⟨hrun.toEvalsTo, hrun.steps_le_m.trans
      (by have := route_suffix_length cases w; omega)⟩⟩

end Selector

namespace PortDispatch

private abbrev Alphabet := @DenseMatrixEntryPullWordsSpec.PortAlphabet

/-- A certified branch can keep its own finite work alphabets and control.
Only the three Boolean stacks are shared between branches. -/
private structure Branch where
  Work : Type
  workEq : DecidableEq Work
  workFin : Fintype Work
  symbols : Work → Type
  symbolsFin : ∀ k, Fintype (symbols k)
  Label : Type
  labelFin : Fintype Label
  Control : Type
  controlFin : Fintype Control
  main : Label
  initial : Control
  code : Label → Turing.TM2.Stmt (Alphabet symbols) Label Control

attribute [local instance] Branch.workEq Branch.workFin Branch.labelFin Branch.controlFin

private abbrev Branch.machine (b : Branch) : Turing.FinTM2 :=
  DenseMatrixEntryPullWordsSpec.portMachine b.symbols b.main b.initial b.code

private abbrev Register (left right : Branch) := Fin 3 ⊕ (left.Work ⊕ right.Work)

private abbrev Control (left right : Branch) := left.Control × right.Control × Option Bool

private abbrev Label (left right : Branch) := Bool ⊕ (left.Label ⊕ right.Label)

private abbrev symbols (left right : Branch) : (left.Work ⊕ right.Work) → Type :=
  Sum.elim left.symbols right.symbols

private def initial (left right : Branch) : Control left right :=
  (left.initial, right.initial, none)

private def save {left right : Branch} (s : Control left right) (bit : Option Bool) :
    Control left right :=
  (s.1, s.2.1, bit)

private def cases (left right : Branch) : List (Option (Label left right)) :=
  [none, some (.inr (.inl left.main)), some (.inr (.inr right.main)),
    some (.inr (.inr right.main)), none, some (.inr (.inl left.main))]

private def leftKey (left right : Branch) : Fin 3 ⊕ left.Work ↪ Register left right :=
  ⟨Sum.map id Sum.inl, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

private def rightKey (left right : Branch) : Fin 3 ⊕ right.Work ↪ Register left right :=
  ⟨Sum.map id Sum.inr, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

private def leftEmbedding (left right : Branch) :
    BranchLift.Embedding (Alphabet left.symbols) (Alphabet (symbols left right))
      left.Label (Label left right) left.Control (Control left right) where
  key := leftKey left right
  symbol := fun k => by cases k <;> exact Equiv.refl _
  label := fun l => .inr (.inl l)
  proj := Prod.fst
  inject := fun s => (s, right.initial, none)
  write := fun s c => (c, s.2)
  proj_inject := by intro s; rfl
  write_inject := by intro s t; rfl

private def rightEmbedding (left right : Branch) :
    BranchLift.Embedding (Alphabet right.symbols) (Alphabet (symbols left right))
      right.Label (Label left right) right.Control (Control left right) where
  key := rightKey left right
  symbol := fun k => by cases k <;> exact Equiv.refl _
  label := fun l => .inr (.inr l)
  proj := fun s => s.2.1
  inject := fun s => (left.initial, s, none)
  write := fun s c => (s.1, c, s.2.2)
  proj_inject := by intro s; rfl
  write_inject := by intro s t; rfl

private def code (left right : Branch) :
    Label left right → Turing.TM2.Stmt (Alphabet (symbols left right))
      (Label left right) (Control left right)
  | .inl false => Selector.startCode save (fun s => s.2.2) (initial left right) (.inl true)
      (cases left right)
  | .inl true => Selector.drainCode save (fun s => s.2.2) (initial left right) (.inl true)
  | .inr (.inl l) => (leftEmbedding left right).stmt (left.code l)
  | .inr (.inr l) => (rightEmbedding left right).stmt (right.code l)

private abbrev machine (left right : Branch) : Turing.FinTM2 :=
  DenseMatrixEntryPullWordsSpec.portMachine (symbols left right) (.inl false)
    (initial left right) (code left right)

private theorem machine_finite (left right : Branch) :
    Nonempty (∀ k, Fintype ((machine left right).Γ k)) := by
  refine ⟨?_⟩
  intro k
  change Fintype (Alphabet (symbols left right) k)
  rcases k with bit | work
  · exact inferInstanceAs (Fintype Bool)
  · exact Sum.rec left.symbolsFin right.symbolsFin work

private theorem left_halt (left right : Branch) (w : Word) :
    (leftEmbedding left right).cfg (Turing.haltList left.machine w) =
      Turing.haltList (machine left right) w := by
  have h := BranchLift.cfg_halt left.machine (machine left right)
    (leftEmbedding left right) rfl rfl w
  have hw : w.map ((leftEmbedding left right).symbol left.machine.k₁) = w := List.map_id w
  exact h.trans (congrArg (Turing.haltList (machine left right)) hw)

private theorem left_init (left right : Branch) (w : Word) :
    (leftEmbedding left right).cfg (Turing.initList left.machine w) =
      { Turing.initList (machine left right) w with l := some (Sum.inr (Sum.inl left.main) : Label left right) } := by
  have h := BranchLift.cfg_init left.machine (machine left right)
    (leftEmbedding left right) rfl rfl w
  have hw : w.map ((leftEmbedding left right).symbol left.machine.k₀) = w := List.map_id w
  exact h.trans (congrArg (fun v => { Turing.initList (machine left right) v with l := some (Sum.inr (Sum.inl left.main) : Label left right) }) hw)

private theorem right_halt (left right : Branch) (w : Word) :
    (rightEmbedding left right).cfg (Turing.haltList right.machine w) =
      Turing.haltList (machine left right) w := by
  have h := BranchLift.cfg_halt right.machine (machine left right)
    (rightEmbedding left right) rfl rfl w
  have hw : w.map ((rightEmbedding left right).symbol right.machine.k₁) = w := List.map_id w
  exact h.trans (congrArg (Turing.haltList (machine left right)) hw)

private theorem right_init (left right : Branch) (w : Word) :
    (rightEmbedding left right).cfg (Turing.initList right.machine w) =
      { Turing.initList (machine left right) w with l := some (Sum.inr (Sum.inr right.main) : Label left right) } := by
  have h := BranchLift.cfg_init right.machine (machine left right)
    (rightEmbedding left right) rfl rfl w
  have hw : w.map ((rightEmbedding left right).symbol right.machine.k₀) = w := List.map_id w
  exact h.trans (congrArg (fun v => { Turing.initList (machine left right) v with l := some (Sum.inr (Sum.inr right.main) : Label left right) }) hw)

private theorem inputStacks_eq (left right : Branch) (w : Word) :
    (Turing.initList (machine left right) w).stk =
      Selector.inputStacks (workAlphabet := symbols left right) w := by
  have h := Selector.inputStacks_update (workAlphabet := symbols left right) [] w
  rw [Selector.inputStacks_empty] at h
  exact (BranchLift.initList_stk (machine left right) w).trans h

private theorem halt_empty (left right : Branch) :
    Turing.haltList (machine left right) [] =
      ⟨none, initial left right, Selector.inputStacks []⟩ := by
  have h := BranchLift.haltList_stk (machine left right) []
  have ha : (Turing.haltList (machine left right) []).stk =
      (fun _ => []) := by
    refine h.trans ?_
    funext k
    by_cases hk : k = (.inl 1 : Register left right)
    · subst k
      exact Function.update_self _ _ _
    · exact Function.update_of_ne hk _ _
  rw [Selector.inputStacks_empty]
  exact congrArg (Turing.TM2.Cfg.mk none (initial left right)) ha

-- Selection takes one transition on a recognized tag. Otherwise the selector
-- consumes at most the original input length in its drain loop and halts.
private noncomputable abbrev timeBound (left right : Polynomial Nat) : Polynomial Nat :=
  left + right + Polynomial.X + 2

private theorem run (left right : Branch) (leftRun rightRun : Word → Word)
    (leftTime rightTime : Polynomial Nat)
    (hLeft : ∀ w, Nonempty (Turing.TM2OutputsInTime left.machine w
      (some (leftRun w)) (leftTime.eval w.length)))
    (hRight : ∀ w, Nonempty (Turing.TM2OutputsInTime right.machine w
      (some (rightRun w)) (rightTime.eval w.length)))
    (w : Word) :
    Nonempty (Turing.TM2OutputsInTime (machine left right) w
      (some (dispatchWord leftRun rightRun w)) ((timeBound leftTime rightTime).eval w.length)) := by
  let M := machine left right
  let start : M.Cfg := Turing.initList M w
  have hstart : start = ⟨some (.inl false), initial left right, Selector.inputStacks w⟩ :=
    congrArg (Turing.TM2.Cfg.mk (some (Sum.inl false : Label left right)) (initial left right)) (inputStacks_eq left right w)
  have scan := Selector.prelude (workAlphabet := symbols left right)
    (save (left := left) (right := right)) (fun s => s.2.2) (fun _ _ => rfl)
    (initial left right) (.inl false) (.inl true) (cases left right) (code left right) rfl rfl w
  have leftRuns (h : Selector.choose (cases left right) w =
      some (.inr (.inl left.main))) :
      Nonempty (Turing.TM2OutputsInTime M w (some (leftRun w))
        ((timeBound leftTime rightTime).eval w.length)) := by
    rw [h] at scan
    obtain ⟨before⟩ := scan
    obtain ⟨child⟩ := hLeft w
    let e := leftEmbedding left right
    have hentry : e.cfg (Turing.initList left.machine w) =
        ⟨some (.inr (.inl left.main)), initial left right, Selector.inputStacks w⟩ :=
      (left_init left right w).trans
        (congrArg (Turing.TM2.Cfg.mk (some (Sum.inr (Sum.inl left.main) : Label left right))
          (initial left right)) (inputStacks_eq left right w))
    have stepOne : StateTransition.EvalsToInTime M.step start
        (some (e.cfg (Turing.initList left.machine w))) 1 := by
      rw [hstart, hentry]
      exact before
    have stepRest := e.runs left.code (code left right)
      (fun _ => rfl) (show StateTransition.EvalsToInTime (Turing.TM2.step left.code)
        (Turing.initList left.machine w) (some (Turing.haltList left.machine (leftRun w))) _ from
          child)
    have hhalt : e.cfg (Turing.haltList left.machine (leftRun w)) =
        Turing.haltList M (leftRun w) := left_halt left right _
    change StateTransition.EvalsToInTime M.step
      (e.cfg (Turing.initList left.machine w))
      (some (e.cfg (Turing.haltList left.machine (leftRun w))))
      (leftTime.eval w.length) at stepRest
    have stepRest' : StateTransition.EvalsToInTime M.step
        (e.cfg (Turing.initList left.machine w))
        (some (Turing.haltList M (leftRun w))) (leftTime.eval w.length) :=
      hhalt ▸ stepRest
    have steps := stepOne.trans _ _ _ _ _ _ stepRest'
    exact ⟨⟨steps.toEvalsTo, steps.steps_le_m.trans (by simp [timeBound]; omega)⟩⟩
  have rightRuns (h : Selector.choose (cases left right) w =
      some (.inr (.inr right.main))) :
      Nonempty (Turing.TM2OutputsInTime M w (some (rightRun w))
        ((timeBound leftTime rightTime).eval w.length)) := by
    rw [h] at scan
    obtain ⟨before⟩ := scan
    obtain ⟨child⟩ := hRight w
    let e := rightEmbedding left right
    have hentry : e.cfg (Turing.initList right.machine w) =
        ⟨some (.inr (.inr right.main)), initial left right, Selector.inputStacks w⟩ :=
      (right_init left right w).trans
        (congrArg (Turing.TM2.Cfg.mk (some (Sum.inr (Sum.inr right.main) : Label left right))
          (initial left right)) (inputStacks_eq left right w))
    have stepOne : StateTransition.EvalsToInTime M.step start
        (some (e.cfg (Turing.initList right.machine w))) 1 := by
      rw [hstart, hentry]
      exact before
    have stepRest := e.runs right.code (code left right)
      (fun _ => rfl) (show StateTransition.EvalsToInTime (Turing.TM2.step right.code)
        (Turing.initList right.machine w) (some (Turing.haltList right.machine (rightRun w))) _ from
          child)
    have hhalt : e.cfg (Turing.haltList right.machine (rightRun w)) =
        Turing.haltList M (rightRun w) := right_halt left right _
    change StateTransition.EvalsToInTime M.step
      (e.cfg (Turing.initList right.machine w))
      (some (e.cfg (Turing.haltList right.machine (rightRun w))))
      (rightTime.eval w.length) at stepRest
    have stepRest' : StateTransition.EvalsToInTime M.step
        (e.cfg (Turing.initList right.machine w))
        (some (Turing.haltList M (rightRun w))) (rightTime.eval w.length) :=
      hhalt ▸ stepRest
    have steps := stepOne.trans _ _ _ _ _ _ stepRest'
    exact ⟨⟨steps.toEvalsTo, steps.steps_le_m.trans (by simp [timeBound]; omega)⟩⟩
  have rejects (h : Selector.choose (cases left right) w = none) :
      Nonempty (Turing.TM2OutputsInTime M w (some [])
        ((timeBound leftTime rightTime).eval w.length)) := by
    rw [h] at scan
    obtain ⟨before⟩ := scan
    have steps : StateTransition.EvalsToInTime M.step start
        (some (Turing.haltList M [])) (w.length + 2) := by
      rw [hstart, halt_empty left right]
      exact before
    exact ⟨⟨steps.toEvalsTo, steps.steps_le_m.trans (by simp [timeBound])⟩⟩
  simp only [cases, Selector.choose_dense] at leftRuns rightRuns rejects
  unfold dispatchWord
  split <;> first
    | apply leftRuns; simp_all
    | apply rightRuns; simp_all
    | apply rejects; simp_all

private theorem polyTime (left right : Branch) (leftRun rightRun : Word → Word)
    (leftTime rightTime : Polynomial Nat)
    (hLeft : ∀ w, Nonempty (Turing.TM2OutputsInTime left.machine w
      (some (leftRun w)) (leftTime.eval w.length)))
    (hRight : ∀ w, Nonempty (Turing.TM2OutputsInTime right.machine w
      (some (rightRun w)) (rightTime.eval w.length))) :
    TimeModelSpec.polyTime id id (dispatchWord leftRun rightRun) := by
  refine ⟨{
    tm := machine left right
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := timeBound leftTime rightTime
    outputsFun := ?_
  }, machine_finite left right⟩
  intro w
  change Turing.TM2OutputsInTime (machine left right) (w.map id)
    (some ((dispatchWord leftRun rightRun w).map id)) ((timeBound leftTime rightTime).eval w.length)
  simp only [List.map_id_fun]
  exact Classical.choice (run left right leftRun rightRun leftTime rightTime hLeft hRight w)

end PortDispatch

/-- The four dense prime-field operations have exact bit-word behavior and
uniform polynomial running time on every input. -/
theorem wordSubroutine : WordSubroutine := by
  intro m hm
  obtain ⟨l, hL, hl⟩ := DenseMatrixEntryPullWords.wordSubroutine m hm
  rcases hL with ⟨WL, dL, fL, ΓL, aL, LL, flL, SL, fsL, ml, il, cl, pL, hrunL⟩
  obtain ⟨WR, dR, fR, ΓR, aR, LR, SR, flR, fsR, mr, ir, cr, pR, r, hrunR, hr⟩ :=
    DenseMatrixEvalComposeWords.wordSubroutine m hm
  let left : PortDispatch.Branch := ⟨WL, dL, fL, ΓL, aL, LL, flL, SL, fsL, ml, il, cl⟩
  let right : PortDispatch.Branch := ⟨WR, dR, fR, ΓR, aR, LR, flR, SR, fsR, mr, ir, cr⟩
  exact ⟨dispatchWord l r, PortDispatch.polyTime left right l r pL pR hrunL hrunR,
    dispatchWord_correct m l r hl hr⟩
end TopicsUA.CSP.Runtime.DenseMatrixWords
