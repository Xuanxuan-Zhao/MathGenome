import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.VerifierTableau
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import Batteries.Tactic.OpenPrivate

/-!
# Verifier tableaux

The schedule uses one-hot bits for the label, control and each symbol at
each stack position. Statement trees expand once per slot, relative to
the preceding row. Initialization and the result row use the padded
certificate inputs.
-/

namespace TopicsUA.CSP.Tableau

open TimeModelSpec (unary readUnary)
open Turing

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace Formula

@[simp] theorem eval_restrict {limit : Nat} (e : Formula Nat)
    (h : e.Bounded limit) (a : Fin limit → Bool) :
    (e.restrict h).eval a = e.eval (extend a) := by
  induction e with
  | var i => simp [restrict, eval, extend, show i < limit from h]
  | constant b => rfl
  | not e ih => exact congrArg Bool.not (ih h)
  | and e f ihe ihf => simp [restrict, eval, ihe, ihf]

@[simp] theorem nodeCount_restrict {limit : Nat} (e : Formula Nat) (h : e.Bounded limit) :
    (e.restrict h).nodeCount = e.nodeCount := by
  induction e with
  | var i => rfl
  | constant b => rfl
  | not e ih => exact congrArg (· + 1) (ih h)
  | and e f ihe ihf => simp [restrict, nodeCount, ihe, ihf]

end Formula

namespace StackSimulation

open Turing TM2 Function

theorem stepAux_length_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (s : Stmt Γ Λ σ) (v : σ) (store : ∀ k, List (Γ k)) (k : K) :
    ((stepAux s v store).stk k).length ≤ (store k).length + pushBound s := by
  induction s generalizing v store with
  | push j f s ih =>
    rw [stepAux.eq_1, pushBound]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst k
      simp only [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | peek j f s ih => exact ih _ _
  | pop j f s ih =>
    rw [stepAux.eq_3, pushBound]
    apply (ih _ _).trans
    by_cases h : k = j
    · subst k
      simp only [update_self, List.length_tail]
      omega
    · rw [update_of_ne h]
  | load f s ih => exact ih _ _
  | branch f s t ihs iht =>
    cases hf : f v
    · simp only [stepAux.eq_5, hf, Bool.cond_false, pushBound]
      exact (iht _ _).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _)
    · simp only [stepAux.eq_5, hf, Bool.cond_true, pushBound]
      exact (ihs _ _).trans (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  | goto f => simp [pushBound]
  | halt => simp [pushBound]

theorem paddedStep_halted (tm : FinTM2) (c : tm.Cfg) (h : c.l = none) :
    paddedStep tm c = c := by
  rcases c with ⟨_ | l, _, _⟩
  · rfl
  · cases h

theorem paddedStep_length_le (tm : FinTM2) (c : tm.Cfg) (k : tm.K) :
    ((paddedStep tm c).stk k).length ≤ (c.stk k).length + pushPerStep tm := by
  let := tm.ΛFin
  rcases c with ⟨_ | l, v, store⟩
  · exact Nat.le_add_right _ _
  · exact (stepAux_length_le (tm.m l) v store k).trans
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushBound (tm.m l))
        (Finset.mem_univ l)) _)

theorem paddedRun_length_le (tm : FinTM2) (c : tm.Cfg) (t : Nat) (k : tm.K) :
    (((paddedStep tm)^[t] c).stk k).length ≤ (c.stk k).length + t * pushPerStep tm := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact (paddedStep_length_le tm _ k).trans (Nat.add_le_add_right ih _)

private theorem paddedRun_of_bindSteps (tm : FinTM2) (n : Nat) (c d : tm.Cfg)
    (h : (flip Option.bind tm.step)^[n] (some c) = some d) :
    (paddedStep tm)^[n] c = d := by
  induction n generalizing c with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [iterate_succ_apply] at h ⊢
    cases he : tm.step c with
    | some next =>
      have hn : (flip Option.bind tm.step)^[n] (some next) = some d := by
        simpa only [flip, Option.bind_some, he] using h
      simpa only [paddedStep, he, Option.getD_some] using ih next hn
    | none =>
      have hn : (flip Option.bind tm.step)^[n] none = none :=
        iterate_fixed (f := flip Option.bind tm.step) rfl n
      rw [show (flip Option.bind tm.step) (some c) = none from he, hn] at h
      contradiction

theorem paddedRun_haltList (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) (t : Nat)
    (h : TM2OutputsInTime tm input (some output) t) :
    (paddedStep tm)^[t] (initList tm input) = haltList tm output := by
  obtain ⟨⟨n, reaches⟩, hnt⟩ := h
  have hn := paddedRun_of_bindSteps tm n
      (initList tm input) (haltList tm output) reaches
  have hh := paddedStep_halted tm (haltList tm output) rfl
  rw [← Nat.sub_add_cancel hnt, iterate_add_apply, hn, iterate_fixed hh]

private theorem eval_mono (p : Polynomial Nat) : Monotone p.eval := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial d n =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

theorem verifier_halt (q : Polynomial Nat) (verify : Word → Bool)
    (m : Turing.TM2ComputableInPolyTime id decisionBit verify)
    (w cert : Word) (hc : cert.length ≤ q.eval w.length) :
    (paddedStep m.tm)^[((timeBound m.time q).eval w.length)]
      (initList m.tm ((pairWords w cert).map m.inputAlphabet.invFun)) =
      haltList m.tm ((decisionBit (verify (pairWords w cert))).map m.outputAlphabet.invFun) := by
  have h := m.outputsFun (pairWords w cert)
  have htime : m.time.eval (pairWords w cert).length ≤ (timeBound m.time q).eval w.length := by
    simp only [timeBound, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact eval_mono _ (pairedCertificate_bound q w cert hc)
  apply paddedRun_haltList
  exact ⟨h.toEvalsTo, h.steps_le_m.trans htime⟩

theorem initList_length_le (tm : FinTM2) (input : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm input).stk k).length ≤ input.length := by
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

theorem verifier_window_budget (q : Polynomial Nat) (verify : Word → Bool)
    (m : Turing.TM2ComputableInPolyTime id decisionBit verify)
    (w cert : Word) (hc : cert.length ≤ q.eval w.length)
    (t : Nat) (ht : t ≤ (timeBound m.time q).eval w.length) (k : m.tm.K) :
    ((initList m.tm ((pairWords w cert).map m.inputAlphabet.invFun)).stk k).length +
      t * pushPerStep m.tm ≤ (stackWindow m.tm m.time q).eval w.length := by
  have hinit : ((initList m.tm ((pairWords w cert).map m.inputAlphabet.invFun)).stk k).length ≤
      2 * w.length + 1 + q.eval w.length := by
    apply (initList_length_le m.tm _ k).trans
    simpa only [List.length_map] using pairedCertificate_bound q w cert hc
  simpa only [stackWindow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Nat.mul_comm (pushPerStep m.tm)] using
    Nat.add_le_add hinit (Nat.mul_le_mul_right _ ht)

/-- Stack cells are stored in order from the top, with none for an unused cell. -/
abbrev Cells {K : Type} (Γ : K → Type) (width : Nat) := ∀ k, Fin width → Option (Γ k)

def capture {K : Type} {Γ : K → Type} {width : Nat} (s : ∀ k, List (Γ k)) :
    Cells Γ width := fun k i => (s k)[i.val]?

def headCell {K : Type} {Γ : K → Type} {width : Nat} (x : Cells Γ width) (k : K) :
    Option (Γ k) := if h : 0 < width then x k ⟨0, h⟩ else none

def pushCells {K : Type} [DecidableEq K] {Γ : K → Type} {width : Nat}
    (x : Cells Γ width) (k : K) (a : Γ k) : Cells Γ width :=
  update x k fun i =>
    if i.val = 0 then some a else x k ⟨i.val - 1, by omega⟩

def popCells {K : Type} [DecidableEq K] {Γ : K → Type} {width : Nat}
    (x : Cells Γ width) (k : K) : Cells Γ width :=
  update x k fun i =>
    if h : i.val + 1 < width then x k ⟨i.val + 1, h⟩ else none

private theorem headCell_capture {K : Type} {Γ : K → Type} {width : Nat}
    (s : ∀ k, List (Γ k)) (k : K) (h : (s k).length ≤ width) :
    headCell (capture (width := width) s) k = (s k).head? := by
  rw [List.head?_eq_getElem?]
  unfold headCell
  split
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

private theorem pushCells_capture {K : Type} [DecidableEq K] {Γ : K → Type} {width : Nat}
    (s : ∀ k, List (Γ k)) (k : K) (a : Γ k) :
    pushCells (capture (width := width) s) k a = capture (update s k (a :: s k)) := by
  funext j i
  by_cases h : j = k
  · subst j
    simp only [pushCells, update_self, capture]
    rcases i with ⟨i, hi⟩
    cases i <;> simp
  · simp [pushCells, capture, update_of_ne h]

private theorem popCells_capture {K : Type} [DecidableEq K] {Γ : K → Type} {width : Nat}
    (s : ∀ k, List (Γ k)) (k : K) (h : (s k).length ≤ width) :
    popCells (capture (width := width) s) k = capture (update s k (s k).tail) := by
  funext j i
  by_cases h' : j = k
  · subst j
    simp only [popCells, update_self, capture, List.getElem?_tail]
    split
    · rfl
    · exact (List.getElem?_eq_none (by omega)).symm
  · simp [popCells, capture, update_of_ne h']

structure Frame {K : Type} (Γ : K → Type) (Λ σ : Type) (width : Nat) where
  label : Option Λ
  control : σ
  cells : Cells Γ width

def project {K : Type} {Γ : K → Type} {Λ σ : Type} (width : Nat) (c : Cfg Γ Λ σ) :
    Frame Γ Λ σ width :=
  ⟨c.l, c.var, capture c.stk⟩

/-- Array semantics of a single statement. Push and pop shift the affected
coordinates by one, with an endpoint action. Other stack tracks are unchanged. -/
def frameAux {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {width : Nat} :
    Stmt Γ Λ σ → σ → Cells Γ width → Frame Γ Λ σ width
  | .push k f next, v, cells => frameAux next v (pushCells cells k (f v))
  | .peek k f next, v, cells => frameAux next (f v (headCell cells k)) cells
  | .pop k f next, v, cells => frameAux next (f v (headCell cells k)) (popCells cells k)
  | .load f next, v, cells => frameAux next (f v) cells
  | .branch f left right, v, cells => bif f v then frameAux left v cells else frameAux right v cells
  | .goto f, v, cells => ⟨some (f v), v, cells⟩
  | .halt, v, cells => ⟨none, v, cells⟩

theorem frameAux_correct {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (width : Nat) (s : Stmt Γ Λ σ) (v : σ) (store : ∀ k, List (Γ k))
    (h : ∀ k, (store k).length + pushBound s ≤ width) :
    frameAux s v (capture store) = project width (stepAux s v store) := by
  induction s generalizing v store with
  | push k f s ih =>
    rw [frameAux, pushCells_capture, stepAux.eq_1]
    apply ih
    intro j
    have hj := h j
    simp only [pushBound] at hj
    by_cases h' : j = k
    · subst j
      simp only [update_self, List.length_cons]
      omega
    · rw [update_of_ne h']
      omega
  | peek k f s ih =>
    rw [frameAux, headCell_capture, stepAux.eq_2]
    · exact ih _ _ h
    · exact (Nat.le_add_right _ _).trans (h k)
  | pop k f s ih =>
    have hk := (Nat.le_add_right _ (pushBound (.pop k f s))).trans (h k)
    rw [frameAux, popCells_capture _ _ hk, headCell_capture _ _ hk, stepAux.eq_3]
    apply ih
    intro j
    have hj := h j
    change (store j).length + pushBound s ≤ width at hj
    by_cases h' : j = k
    · subst j
      simp only [update_self, List.length_tail]
      omega
    · rwa [update_of_ne h']
  | load f s ih => exact ih _ _ h
  | branch f s t ih ih' =>
    cases hf : f v
    · simp only [frameAux, stepAux.eq_5, hf, Bool.cond_false]
      exact ih' _ _ fun k =>
        (Nat.add_le_add_left (Nat.le_max_right _ _) _).trans (h k)
    · simp only [frameAux, stepAux.eq_5, hf, Bool.cond_true]
      exact ih _ _ fun k =>
        (Nat.add_le_add_left (Nat.le_max_left _ _) _).trans (h k)
  | goto f => rfl
  | halt => rfl

def frameStep (tm : FinTM2) {width : Nat} (x : Frame tm.Γ tm.Λ tm.σ width) :
    Frame tm.Γ tm.Λ tm.σ width :=
  match x.label with
  | none => x
  | some l => frameAux (tm.m l) x.control x.cells

theorem frameStep_correct (tm : FinTM2) (width : Nat) (c : tm.Cfg)
    (h : ∀ k, (c.stk k).length + pushPerStep tm ≤ width) :
    frameStep tm (project width c) = project width (paddedStep tm c) := by
  let := tm.ΛFin
  rcases c with ⟨_ | l, v, store⟩
  · rfl
  · exact frameAux_correct _ (tm.m l) _ _ fun k =>
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushBound (tm.m l))
        (Finset.mem_univ l)) _).trans (h k)

theorem frameRun_correct (tm : FinTM2) (width : Nat) (c : tm.Cfg) (t : Nat)
    (h : ∀ k, (c.stk k).length + t * pushPerStep tm ≤ width) :
    (frameStep tm)^[t] (project width c) = project width ((paddedStep tm)^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    · apply frameStep_correct
      intro k
      have h' := Nat.add_le_add_right (paddedRun_length_le tm c t k) (pushPerStep tm)
      have hk := h k
      rw [Nat.succ_mul, ← Nat.add_assoc] at hk
      exact h'.trans hk
    · intro k
      have hk := h k
      rw [Nat.succ_mul, ← Nat.add_assoc] at hk
      exact (Nat.le_add_right _ _).trans hk

end StackSimulation

namespace SymbolicStep

open StackSimulation

noncomputable section

variable {ι : Type}

def Represents {α : Type} (assignment : ι → Bool) (x : Signal ι α) (value : α) : Prop :=
  ∀ a, (x a).eval assignment = true ↔ a = value

@[simp] theorem constant_represents {α : Type} [DecidableEq α]
    (assignment : ι → Bool) (x : α) : Represents assignment (constant x) x := by
  intro a
  simp [constant, Formula.eval]

theorem map_represents {α β : Type} [Fintype α] [DecidableEq β] {f : α → β}
    {assignment : ι → Bool} {x : Signal ι α} {value : α}
    (h : Represents assignment x value) : Represents assignment (map f x) (f value) := by
  intro b
  simp [map, Formula.eval]
  constructor
  · rintro ⟨a, ha, hb⟩
    rwa [(h a).mp ha] at hb
  · intro hb
    exact ⟨value, (h value).mpr rfl, hb⟩

theorem map₂_represents {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    {f : α → β → γ} {assignment : ι → Bool} {x : Signal ι α} {y : Signal ι β}
    {a : α} {b : β} (hx : Represents assignment x a) (hy : Represents assignment y b) :
    Represents assignment (map₂ f x y) (f a b) := by
  apply map_represents (value := (a, b))
  rintro ⟨i, j⟩
  simp [Formula.eval, hx i, hy j]

theorem choose_represents {α : Type} {assignment : ι → Bool} {p : Formula ι}
    {x y : Signal ι α} {a b : α} (hx : Represents assignment x a) (hy : Represents assignment y b) :
    Represents assignment (choose p x y) (bif p.eval assignment then a else b) := by
  intro i
  cases h : p.eval assignment <;> simp [choose, h, hx i, hy i]

theorem multiplex_represents {α β : Type} [Fintype α] {assignment : ι → Bool}
    {key : Signal ι α} {table : α → Signal ι β} {a : α} {f : α → β}
    (hk : Represents assignment key a) (ht : ∀ b, Represents assignment (table b) (f b)) :
    Represents assignment (multiplex key table) (f a) := by
  intro i
  simp [multiplex, Formula.eval, fun a => ht a i]
  constructor
  · rintro ⟨b, hb, hi⟩
    rwa [(hk b).mp hb] at hi
  · intro hi
    exact ⟨a, (hk a).mpr rfl, hi⟩

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {width : Nat}

def CellsRepresent (assignment : ι → Bool) (symbolic : SignalCells ι Γ width)
    (actual : Cells Γ width) : Prop :=
  ∀ k i, Represents assignment (symbolic k i) (actual k i)

def FrameRepresents (assignment : ι → Bool) (symbolic : SymbolicFrame ι Γ Λ σ width)
    (actual : Frame Γ Λ σ width) : Prop :=
  Represents assignment symbolic.label actual.label ∧
  Represents assignment symbolic.control actual.control ∧
  CellsRepresent assignment symbolic.cells actual.cells

variable [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

omit [DecidableEq K] [∀ k, Fintype (Γ k)] in
theorem readHead_represents {assignment : ι → Bool} {symbolic : SignalCells ι Γ width}
    {actual : Cells Γ width} (h : CellsRepresent assignment symbolic actual) (k : K) :
    Represents assignment (readHead symbolic k) (headCell actual k) := by
  unfold readHead headCell
  split
  · apply h
  · exact constant_represents _ _

omit [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
theorem pushTrack_represents {assignment : ι → Bool} {symbolic : SignalCells ι Γ width}
    {actual : Cells Γ width} {k : K} {symbol : Γ k} {x : Signal ι (Option (Γ k))}
    (h : CellsRepresent assignment symbolic actual) (hx : Represents assignment x (some symbol)) :
    CellsRepresent assignment (pushTrack symbolic k x) (pushCells actual k symbol) := by
  intro j i
  by_cases hj : j = k
  · subst j
    by_cases hi : i.val = 0
    · simpa only [pushTrack, pushCells, Function.update_self, ite_eq_left hi] using hx
    · simp only [pushTrack, pushCells, Function.update_self, ite_eq_right hi]
      apply h
  · simp only [pushTrack, pushCells, Function.update_of_ne hj]
    apply h

omit [∀ k, Fintype (Γ k)] in
theorem popTrack_represents {assignment : ι → Bool} {symbolic : SignalCells ι Γ width}
    {actual : Cells Γ width} (h : CellsRepresent assignment symbolic actual) (k : K) :
    CellsRepresent assignment (popTrack symbolic k) (popCells actual k) := by
  intro j i
  by_cases hj : j = k
  · subst j
    simp only [popTrack, popCells, Function.update_self]
    split
    · apply h
    · apply constant_represents
  · simp only [popTrack, popCells, Function.update_of_ne hj]
    apply h

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
theorem chooseFrame_represents {assignment : ι → Bool} {p : Formula ι}
    {x y : SymbolicFrame ι Γ Λ σ width} {a b : Frame Γ Λ σ width}
    (hx : FrameRepresents assignment x a) (hy : FrameRepresents assignment y b) :
    FrameRepresents assignment (chooseFrame p x y) (bif p.eval assignment then a else b) := by
  cases h : p.eval assignment <;>
    exact ⟨by simpa [chooseFrame, h] using choose_represents (p := p) hx.1 hy.1,
      by simpa [chooseFrame, h] using choose_represents (p := p) hx.2.1 hy.2.1,
      fun k i => by simpa [chooseFrame, h] using choose_represents (p := p) (hx.2.2 k i) (hy.2.2 k i)⟩

theorem encodeAux_represents (s : Turing.TM2.Stmt Γ Λ σ) {assignment : ι → Bool}
    {sv : Signal ι σ} {v : σ} {sc : SignalCells ι Γ width} {c : Cells Γ width}
    (hv : Represents assignment sv v) (hc : CellsRepresent assignment sc c) :
    FrameRepresents assignment (encodeAux s sv sc) (frameAux s v c) := by
  induction s generalizing sv v sc c with
  | push k f next ih => exact ih hv (pushTrack_represents hc (map_represents hv))
  | peek k f next ih => exact ih (map₂_represents hv (readHead_represents hc k)) hc
  | pop k f next ih =>
    exact ih (map₂_represents hv (readHead_represents hc k)) (popTrack_represents hc k)
  | load f next ih => exact ih (map_represents hv) hc
  | goto f => exact ⟨map_represents hv, hv, hc⟩
  | halt => exact ⟨constant_represents _ _, hv, hc⟩
  | branch f left right ih ih' =>
    have hbit := map_represents (f := f) hv true
    have he : (map f sv true).eval assignment = f v := Bool.eq_iff_iff.mpr (hbit.trans ⟨Eq.symm, Eq.symm⟩)
    have hrep := chooseFrame_represents (p := map f sv true) (ih hv hc) (ih' hv hc)
    rw [he] at hrep
    exact hrep

variable [Fintype Λ]

theorem encodeStep_represents (program : Λ → Turing.TM2.Stmt Γ Λ σ)
    {assignment : ι → Bool} {symbolic : SymbolicFrame ι Γ Λ σ width}
    {actual : Frame Γ Λ σ width} (h : FrameRepresents assignment symbolic actual) :
    FrameRepresents assignment (encodeStep program symbolic)
      (match actual.label with | none => actual | some l => frameAux (program l) actual.control actual.cells) := by
  let candidates (l : Option Λ) := match l with
    | none => symbolic
    | some p => encodeAux (program p) symbolic.control symbolic.cells
  let outcomes (l : Option Λ) := match l with
    | none => actual
    | some p => frameAux (program p) actual.control actual.cells
  have he : ∀ l, FrameRepresents assignment (candidates l) (outcomes l) := by
    rintro (_ | l)
    · exact h
    · exact encodeAux_represents (program l) h.2.1 h.2.2
  exact ⟨multiplex_represents h.1 (fun l => (he l).1),
    multiplex_represents h.1 (fun l => (he l).2.1),
    fun k i => multiplex_represents h.1 (fun l => (he l).2.2 k i)⟩

def SignalBound {α : Type} (cap : Nat) (signal : Signal ι α) : Prop :=
  ∀ a, (signal a).nodeCount ≤ cap

def CellBound (cap : Nat) (cells : SignalCells ι Γ width) : Prop :=
  ∀ k i, SignalBound cap (cells k i)

def FrameBound (cap : Nat) (frame : SymbolicFrame ι Γ Λ σ width) : Prop :=
  SignalBound cap frame.label ∧ SignalBound cap frame.control ∧ CellBound cap frame.cells

private theorem signalBound_mono {α : Type} {n m : Nat} {signal : Signal ι α}
    (h : SignalBound n signal) (hnm : n ≤ m) : SignalBound m signal :=
  fun a => (h a).trans hnm

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ] [Fintype Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
private theorem frameBound_mono {n m : Nat} {x : SymbolicFrame ι Γ Λ σ width}
    (h : FrameBound n x) (hnm : n ≤ m) : FrameBound m x :=
  ⟨signalBound_mono h.1 hnm, signalBound_mono h.2.1 hnm,
    fun k i => signalBound_mono (h.2.2 k i) hnm⟩

private theorem any_bound (formulas : List (Formula ι)) (n : Nat)
    (h : ∀ p ∈ formulas, p.nodeCount ≤ n) :
    (Formula.any formulas).nodeCount ≤ formulas.length * (n + 4) + 1 := by
  induction formulas with
  | nil => simp [Formula.any, Formula.nodeCount]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hps := ih (fun q hq => h q (by simp [hq]))
    simp only [Formula.any, Formula.or, Formula.nodeCount, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    omega

private theorem map_bound {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    {x : Signal ι α} {cap : Nat} (h : SignalBound cap x) :
    SignalBound (Fintype.card α * (cap + 6) + 1) (map f x) := by
  intro y
  unfold map
  have hAny := any_bound ((Finset.univ : Finset α).toList.map
    (fun a => Formula.and (x a) (.constant (decide (y = f a))))) (cap + 2)
    (by intro p hp; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
        simpa [Formula.nodeCount, Nat.add_assoc] using Nat.add_le_add_right (h a) 2)
  simpa only [List.length_map, Finset.length_toList, Finset.card_univ, Nat.add_assoc] using hAny

private theorem map₂_bound {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → γ) {x : Signal ι α} {y : Signal ι β} {cap : Nat}
    (hx : SignalBound cap x) (hy : SignalBound cap y) :
    SignalBound (Fintype.card α * Fintype.card β * (2 * cap + 7) + 1) (map₂ f x y) := by
  unfold map₂
  have hprod : SignalBound (2 * cap + 1)
      (fun p : α × β => Formula.and (x p.1) (y p.2)) := by
    intro p
    simp only [Formula.nodeCount]
    have h₁ := hx p.1
    have h₂ := hy p.2
    omega
  simpa only [Fintype.card_prod, Nat.add_assoc] using
    map_bound (fun p : α × β => f p.1 p.2) hprod

private theorem multiplex_bound {α β : Type} [Fintype α] {key : Signal ι α}
    {table : α → Signal ι β} {a b : Nat} (hk : SignalBound a key)
    (ht : ∀ i, SignalBound b (table i)) :
    SignalBound (Fintype.card α * (a + b + 5) + 1) (multiplex key table) := by
  intro y
  unfold multiplex
  have hAny := any_bound ((Finset.univ : Finset α).toList.map
    (fun i => Formula.and (key i) (table i y))) (a + b + 1)
      (by intro p hp; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
          exact Nat.add_le_add_right (Nat.add_le_add (hk i) (ht i y)) 1)
  simpa only [List.length_map, Finset.length_toList, Finset.card_univ, Nat.add_assoc] using hAny

omit [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ] [Fintype Λ]
  [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)] in
private theorem choose_bound {α : Type} {p : Formula ι} {x y : Signal ι α}
    {cap left right : Nat} (hp : p.nodeCount ≤ cap)
    (hx : SignalBound left x) (hy : SignalBound right y) :
    SignalBound (2 * cap + left + right + 7) (choose p x y) := by
  intro i
  have h₁ := hx i
  have h₂ := hy i
  simp only [choose, Formula.select, Formula.or, Formula.nodeCount]
  omega

omit [Fintype Λ] in
/-- The maximum formula size for a statement is independent of the number of
stack cells. Cell shifts copy a wire reference without expanding it. -/
theorem encodeAux_bound (s : Turing.TM2.Stmt Γ Λ σ) (cap : Nat) :
    ∃ bound, ∀ (ι : Type) (width : Nat) (v : Signal ι σ) (cells : SignalCells ι Γ width),
      SignalBound cap v → CellBound cap cells → FrameBound bound (encodeAux s v cells) := by
  induction s generalizing cap with
  | push k f next ih =>
    let extra := Fintype.card σ * (cap + 6) + 1
    let bigger := max extra cap
    obtain ⟨bound, hb⟩ := ih bigger
    refine ⟨bound, fun ι width v cells hv hc => ?_⟩
    apply hb ι width _ _ (signalBound_mono hv (Nat.le_max_right _ _))
    intro j i
    unfold pushTrack
    by_cases h : j = k
    · subst j
      rw [Function.update_self]
      split
      · exact signalBound_mono (map_bound (some ∘ f) hv) (Nat.le_max_left _ _)
      · exact signalBound_mono (hc _ _) (Nat.le_max_right _ _)
    · rw [Function.update_of_ne h]
      exact signalBound_mono (hc _ _) (Nat.le_max_right _ _)
  | peek k f next ih =>
    let base := max cap 1
    let extra := Fintype.card σ * Fintype.card (Option (Γ k)) * (2 * base + 7) + 1
    let bigger := max extra base
    obtain ⟨bound, hb⟩ := ih bigger
    refine ⟨bound, fun ι width v cells hv hc => ?_⟩
    have hr : SignalBound base (readHead cells k) := by
      unfold readHead
      split
      · exact signalBound_mono (hc _ _) (Nat.le_max_left _ _)
      · exact fun _ => Nat.le_max_right _ _
    apply hb ι width _ _
    · exact signalBound_mono (map₂_bound f (signalBound_mono hv (Nat.le_max_left _ _)) hr)
        (Nat.le_max_left _ _)
    · exact fun j i => signalBound_mono (hc j i)
        ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  | pop k f next ih =>
    let base := max cap 1
    let extra := Fintype.card σ * Fintype.card (Option (Γ k)) * (2 * base + 7) + 1
    let bigger := max extra base
    obtain ⟨bound, hb⟩ := ih bigger
    refine ⟨bound, fun ι width v cells hv hc => ?_⟩
    have hr : SignalBound base (readHead cells k) := by
      unfold readHead
      split
      · exact signalBound_mono (hc _ _) (Nat.le_max_left _ _)
      · exact fun _ => Nat.le_max_right _ _
    apply hb ι width _ _
    · exact signalBound_mono (map₂_bound f (signalBound_mono hv (Nat.le_max_left _ _)) hr)
        (Nat.le_max_left _ _)
    · intro j i
      unfold popTrack
      by_cases h : j = k
      · subst j
        rw [Function.update_self]
        split
        · exact signalBound_mono (hc _ _) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
        · exact fun _ => (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
      · rw [Function.update_of_ne h]
        exact signalBound_mono (hc _ _) ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  | load f next ih =>
    let extra := Fintype.card σ * (cap + 6) + 1
    let bigger := max extra cap
    obtain ⟨bound, hb⟩ := ih bigger
    exact ⟨bound, fun ι width v cells hv hc =>
      hb ι width _ _ (signalBound_mono (map_bound f hv) (Nat.le_max_left _ _))
        (fun j i => signalBound_mono (hc j i) (Nat.le_max_right _ _))⟩
  | branch f p q ih ih' =>
    obtain ⟨pbound, hp⟩ := ih cap
    obtain ⟨qbound, hq⟩ := ih' cap
    let guard := Fintype.card σ * (cap + 6) + 1
    refine ⟨2 * guard + pbound + qbound + 7, fun ι width v cells hv hc => ?_⟩
    have hg := map_bound f hv true
    have hl := hp ι width v cells hv hc
    have hr := hq ι width v cells hv hc
    exact ⟨choose_bound hg hl.1 hr.1, choose_bound hg hl.2.1 hr.2.1,
      fun k i => choose_bound hg (hl.2.2 k i) (hr.2.2 k i)⟩
  | goto f =>
    exact ⟨max (Fintype.card σ * (cap + 6) + 1) cap, fun ι width v cells hv hc =>
      ⟨signalBound_mono (map_bound (some ∘ f) hv) (Nat.le_max_left _ _),
        signalBound_mono hv (Nat.le_max_right _ _),
        fun k i => signalBound_mono (hc k i) (Nat.le_max_right _ _)⟩⟩
  | halt =>
    exact ⟨max 1 cap, fun ι width v cells hv hc =>
      ⟨fun _ => Nat.le_max_left _ _, signalBound_mono hv (Nat.le_max_right _ _),
        fun k i => signalBound_mono (hc k i) (Nat.le_max_right _ _)⟩⟩

/-- A fixed machine has a uniform bound on the size of every formula
describing one output bit relative to the preceding row. -/
theorem encodeStep_bound (program : Λ → Turing.TM2.Stmt Γ Λ σ) (cap : Nat) :
    ∃ bound, ∀ (ι : Type) (width : Nat) (x : SymbolicFrame ι Γ Λ σ width),
      FrameBound cap x → FrameBound bound (encodeStep program x) := by
  have haux := fun l : Λ => encodeAux_bound (program l) cap
  choose cost hcost using haux
  let maxCost := max cap (Finset.univ.sup cost)
  refine ⟨Fintype.card (Option Λ) * (cap + maxCost + 5) + 1, ?_⟩
  intro ι width x hx
  let candidates (l : Option Λ) := match l with
    | none => x
    | some p => encodeAux (program p) x.control x.cells
  have h : ∀ l, FrameBound maxCost (candidates l) := by
    rintro (_ | l)
    · exact frameBound_mono hx (Nat.le_max_left _ _)
    · exact frameBound_mono (hcost l ι width x.control x.cells hx.2.1 hx.2.2)
        ((Finset.le_sup (Finset.mem_univ l)).trans (Nat.le_max_right _ _))
  exact ⟨multiplex_bound hx.1 (fun l => (h l).1),
    multiplex_bound hx.1 (fun l => (h l).2.1),
    fun k i => multiplex_bound hx.1 (fun l => (h l).2.2 k i)⟩

end

end SymbolicStep
namespace RegisterSignals

open SymbolicStep StackSimulation

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {width : Nat}

variable [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)]

def actualBit (x : Frame Γ Λ σ width) : Address Γ Λ σ width → Prop
  | .inl (.inl l) => l = x.label
  | .inl (.inr v) => v = x.control
  | .inr (i, ⟨k, a⟩) => a = x.cells k i

omit [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] in
theorem symbolicOf_represents {ι : Type} (a : ι → Bool)
    (x : Address Γ Λ σ width → Formula ι) (y : Frame Γ Λ σ width) :
    FrameRepresents a (symbolicOf x) y ↔ ∀ r, (x r).eval a = true ↔ actualBit y r := by
  constructor
  · rintro ⟨hl, hv, hc⟩ ((l | v) | ⟨i, ⟨k, b⟩⟩)
    · exact hl l
    · exact hv v
    · exact hc k i b
  · intro h
    exact ⟨fun l => h (.inl (.inl l)), fun v => h (.inl (.inr v)),
      fun k i b => h (.inr (i, ⟨k, b⟩))⟩

omit [Fintype K] [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] in
theorem formulasOf_represents {ι : Type} (a : ι → Bool)
    (x : SymbolicFrame ι Γ Λ σ width) (y : Frame Γ Λ σ width) :
    FrameRepresents a x y ↔ ∀ r, (formulasOf x r).eval a = true ↔ actualBit y r := by
  exact symbolicOf_represents a (formulasOf x) y

end RegisterSignals

namespace CertificateSignals

theorem prefix_eval (n : Nat) (a : Nat → Bool) :
    (flagPrefix n).eval a = true ↔ ∀ i < n, a i = true := by
  simp [flagPrefix, Formula.eval]

theorem prefix_size (n : Nat) : (flagPrefix n).nodeCount = 2 * n + 1 := by
  have h (xs : List Nat) : (Formula.all (xs.map Formula.var)).nodeCount = 2 * xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [Formula.all, Formula.nodeCount, ih]; omega
  simp [flagPrefix, h]

theorem padded_parts {bound : Nat} {a : Nat → Bool} {c : Word}
    (h : paddedCertificate bound a = some c) :
    (∃ rest, markers bound a = unary c.length ++ rest) ∧
      c = (payload bound a).take c.length ∧ c.length ≤ bound := by
  change (readUnary (markers bound a)).bind
      (fun (used, _) => if used ≤ bound then some ((payload bound a).take used) else none) = some c at h
  cases hm : readUnary (markers bound a) with
  | none => rw [hm] at h; contradiction
  | some p =>
    obtain ⟨used, rest⟩ := p
    rw [hm] at h
    by_cases hu : used ≤ bound
    · simp only [Option.bind_some, ite_eq_left hu, Option.some.injEq] at h
      subst c
      have hlen : ((payload bound a).take used).length = used := by
        simp [payload, Nat.min_eq_left hu]
      rw [hlen]
      exact ⟨⟨rest, readUnary_exact.mp hm⟩, rfl, hu⟩
    · simp [hu] at h

private theorem readUnary_none (w : Word) :
    readUnary w = none ↔ ∀ b ∈ w, b = true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
    cases b
    · simp [readUnary]
    · simp [readUnary, ih]

theorem padded_none {bound : Nat} {a : Nat → Bool} :
    paddedCertificate bound a = none ↔ (flagPrefix (bound + 1)).eval a = true := by
  have hmarkers : (∀ b ∈ markers bound a, b = true) ↔ ∀ i < bound + 1, a i = true := by
    constructor
    · intro h i hi
      exact h (a i) (List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩)
    · intro h b hb
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact h i.val i.isLt
  rw [prefix_eval, ← hmarkers, ← readUnary_none]
  change (readUnary (markers bound a)).bind
      (fun (used, _) => if used ≤ bound then some ((payload bound a).take used) else none) = none ↔ _
  cases hm : readUnary (markers bound a) with
  | none => simp
  | some p =>
    obtain ⟨used, rest⟩ := p
    have hlen := congrArg List.length (readUnary_exact.mp hm)
    have hu : used ≤ bound := by simp [markers, unary] at hlen; omega
    simp [hu]

private theorem markers_at (bound : Nat) (a : Nat → Bool) (i : Nat)
    (hi : i < bound + 1) : (markers bound a)[i]? = some (a i) := by
  unfold markers
  rw [List.getElem?_ofFn, dite_eq_left hi]

theorem payload_presence {bound : Nat} {a : Nat → Bool} {c : Word}
    (h : paddedCertificate bound a = some c) (j : Nat) (hj : j < bound) :
    (flagPrefix (j + 1)).eval a = true ↔ j < c.length := by
  obtain ⟨⟨rest, hm⟩, _, hlen⟩ := padded_parts h
  rw [prefix_eval]
  constructor
  · intro hall
    by_contra! hge
    have he := hall c.length (by omega)
    have hfalse : (markers bound a)[c.length]? = some false := by
      rw [hm]
      unfold unary
      rw [List.append_assoc, List.getElem?_append_right (by simp)]
      simp
    rw [markers_at bound a c.length (by omega), he] at hfalse
    contradiction
  · intro hlt i hi
    have hi' : i < c.length := by omega
    have htrue : (markers bound a)[i]? = some true := by
      rw [hm]
      unfold unary
      rw [List.append_assoc, List.getElem?_append_left (by simpa using hi')]
      simp [hi']
    rw [markers_at bound a i (by omega), Option.some.injEq] at htrue
    exact htrue

theorem payload_bit {bound : Nat} {a : Nat → Bool} {c : Word}
    (h : paddedCertificate bound a = some c) (j : Nat) (hj : j < bound) :
    c[j]? = if j < c.length then some (a (bound + 1 + j)) else none := by
  obtain ⟨_, ht, _⟩ := padded_parts h
  conv_lhs => rw [ht]
  rw [List.getElem?_take]
  simp [payload, hj]

end CertificateSignals

section Indices

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable (tm : FinTM2) [∀ k, Fintype (tm.Γ k)]

theorem slotIndex_control (window : Nat) (r : Option tm.Λ ⊕ tm.σ) :
    (slotIndex tm window (.inl r)).val = (Fintype.equivFin _ r).val :=
  rfl

theorem slotIndex_cell (window : Nat) (i : Fin window) (lane : Σ k, Option (tm.Γ k)) :
    (slotIndex tm window (.inr (i, lane))).val =
      Fintype.card (Option tm.Λ ⊕ tm.σ) +
        ((Fintype.equivFin _ lane).val + Fintype.card (Σ k, Option (tm.Γ k)) * i.val) :=
  rfl

/-- The decoder can use the control prefix test, then quotient and remainder
from the fixed lane count. These are exactly the inverses used by the generator. -/
theorem slotIndex_decode (window : Nat) (j : Fin (registerCount tm window)) :
    let controls := Fintype.card (Option tm.Λ ⊕ tm.σ)
    let lanes := Fintype.card (Σ k, Option (tm.Γ k))
    match (slotIndex tm window).symm j with
    | .inl r => j.val < controls ∧ j.val = (Fintype.equivFin _ r).val
    | .inr (i, lane) => controls ≤ j.val ∧ i.val = (j.val - controls) / lanes ∧
        (Fintype.equivFin _ lane).val = (j.val - controls) % lanes := by
  dsimp only
  cases he : (slotIndex tm window).symm j with
  | inl r =>
    have hj := congrArg Fin.val (congrArg (slotIndex tm window) he)
    rw [Equiv.apply_symm_apply, slotIndex_control] at hj
    exact ⟨hj ▸ (Fintype.equivFin _ r).isLt, hj⟩
  | inr pair =>
    obtain ⟨i, lane⟩ := pair
    have hj := congrArg Fin.val (congrArg (slotIndex tm window) he)
    rw [Equiv.apply_symm_apply, slotIndex_cell] at hj
    have hLane := (Fintype.equivFin _ lane).isLt
    have hp : 0 < Fintype.card (Σ k, Option (tm.Γ k)) := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hj, Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hLane,
        Nat.zero_add]
    · rw [hj, Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLane]

end Indices

namespace Schedule

variable {inputs : Nat} (s : Schedule inputs)

@[simp] theorem row_zero : s.row 0 = List.ofFn (fun i => (s.initial i).map Sum.inl) := by
  simp [row]

theorem row_step {r : Nat} (h₀ : 0 < r) (h : r ≤ s.steps) :
    s.row r = List.ofFn (fun i => (s.transition i).map Sum.inr) := by
  simp [row, Nat.ne_of_gt h₀, h]

@[simp] theorem row_output : s.row (s.steps + 1) = [s.output] := by
  simp [row]

theorem row_outside {r : Nat} (h : s.depth ≤ r) : s.row r = [] := by
  unfold depth at h
  simp [row, show r ≠ 0 by omega, show ¬ r ≤ s.steps by omega, show r ≠ s.steps + 1 by omega]

private theorem sum_transition_nodes (k : Nat) (hk : k ≤ s.steps) :
    ((List.range k).map fun j => ((s.row (j + 1)).map Formula.nodeCount).sum).sum =
      k * (List.ofFn fun i => (s.transition i).nodeCount).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega),
      Nat.succ_mul, List.map_singleton, List.sum_singleton, s.row_step (by omega) hk]
    simp [List.map_ofFn, Function.comp_def]

/-- The closed node count agrees with enumerating all emitted rows. -/
theorem nodes_eq_rowSum :
    s.nodes = ((List.range s.depth).map fun r => ((s.row r).map Formula.nodeCount).sum).sum := by
  unfold depth nodes
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    row_output, List.range_succ_eq_map, List.map_cons, List.sum_cons, row_zero]
  simp only [List.map_map, List.map_ofFn, Function.comp_def, Formula.nodeCount_map,
    List.map_singleton, List.sum_singleton, Nat.succ_eq_add_one]
  rw [sum_transition_nodes _ _ (Nat.le_refl _)]

theorem BoundedBy.row_length {n : Nat} {p : Polynomial Nat} (h : s.BoundedBy n p) (r : Nat) :
    (s.row r).length ≤ p.eval n := by
  rcases h with ⟨hw, ho, _, _, _⟩
  by_cases h₀ : r = 0
  · simpa [h₀] using hw
  by_cases hr : r ≤ s.steps
  · simpa [s.row_step (Nat.pos_of_ne_zero h₀) hr] using hw
  by_cases ht : r = s.steps + 1
  · simpa [ht] using ho
  · simp [s.row_outside (r := r) (by unfold depth; omega)]

theorem BoundedBy.reference_position {n : Nat} {p : Polynomial Nat} (h : s.BoundedBy n p)
    (r : Reference inputs s.width) :
    Sum.elim Fin.val Fin.val r < p.eval n := by
  rcases r with i | i
  · exact i.isLt.trans_le h.2.2.2.2
  · exact i.isLt.trans_le h.1

end Schedule

namespace VerifierBuilder

open StackSimulation SymbolicStep RegisterSignals CertificateSignals

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local instance] labelDecidableEq stateDecidableEq alphabetDecidableEq

noncomputable section

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)

private theorem inputSignal_represents {α : Type} [DecidableEq α] (symbol : Bool → α)
    (i : Nat) (a : Nat → Bool) : Represents a (inputSignal symbol i) (symbol (a i)) := by
  have h := choose_represents (p := Formula.var i) (constant_represents a (symbol true))
    (constant_represents a (symbol false))
  cases ha : a i <;> simpa [inputSignal, Formula.eval, ha] using h

private theorem startCell_represents (bound : Nat) (w c : Word) (a : Nat → Bool)
    (h : paddedCertificate bound a = some c) (k : m.tm.K) (i : Nat) :
    Represents a (startCell m bound w k i)
      ((Turing.initList m.tm ((pairWords w c).map m.inputAlphabet.invFun)).stk k)[i]? := by
  unfold startCell
  by_cases hk : k = m.tm.k₀
  · subst k
    rw [dite_eq_left rfl]
    have hstack (s : List (m.tm.Γ m.tm.k₀)) : (Turing.initList m.tm s).stk m.tm.k₀ = s := by
      simp [Turing.initList]
    rw [hstack, List.getElem?_map]
    have hpair : pairWords w c = pairWords w [] ++ c := by
      simp [TimeModelSpec.pairWords, List.append_assoc]
    rw [hpair]
    by_cases hi : i < (pairWords w []).length
    · rw [ite_eq_left hi, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      exact constant_represents _ _
    · rw [ite_eq_right hi, List.getElem?_append_right (Nat.le_of_not_lt hi)]
      let j := i - (pairWords w []).length
      change Represents a _ (c[j]?.map m.inputAlphabet.invFun)
      by_cases hj : j < bound
      · simp only [ite_eq_left (show i - (pairWords w []).length < bound from hj)]
        rw [payload_bit h j hj]
        have he := choose_represents (p := flagPrefix (j + 1))
          (inputSignal_represents (fun b => some (m.inputAlphabet.invFun b)) (bound + 1 + j) a)
          (constant_represents a none)
        by_cases hc : j < c.length
        · simp only [ite_eq_left hc, Option.map_some]
          exact (by simpa only [(payload_presence h j hj).mpr hc, Bool.cond_true] using he)
        · simp only [ite_eq_right hc, Option.map_none]
          have hn : (flagPrefix (j + 1)).eval a = false :=
            Bool.eq_false_iff.mpr (fun hp => hc ((payload_presence h j hj).mp hp))
          exact (by simpa only [hn, Bool.cond_false] using he)
      · simp only [ite_eq_right (show ¬ (i - (pairWords w []).length < bound) from hj)]
        rw [List.getElem?_eq_none]
        · simp only [Option.map_none]
          exact constant_represents _ _
        · have hlen := (padded_parts h).2.2
          omega
  · rw [dite_eq_right hk]
    simp only [Turing.initList, dite_eq_right hk, List.getElem?_nil]
    exact constant_represents _ _

private theorem startCell_size (bound : Nat) (w : Word) (k : m.tm.K) (i : Nat)
    (t : Option (m.tm.Γ k)) :
    ((startCell m bound w k i) t).nodeCount ≤ 4 * bound + 25 := by
  unfold startCell
  split
  · dsimp only
    split
    · change 1 ≤ 4 * bound + 25; omega
    · split
      · simp only [choose, inputSignal, constant, Formula.select, Formula.or, Formula.nodeCount,
          prefix_size]
        omega
      · change 1 ≤ 4 * bound + 25; omega
  · change 1 ≤ 4 * bound + 25; omega

theorem startFormulas_size (bound : Nat) (w : Word) (width : Nat)
    (r : Address m.tm.Γ m.tm.Λ m.tm.σ width) :
    (startFormulas m bound w width r).nodeCount ≤ 4 * bound + 25 := by
  rcases r with ((l | v) | ⟨i, ⟨k, b⟩⟩)
  · change 1 ≤ 4 * bound + 25; omega
  · change 1 ≤ 4 * bound + 25; omega
  · exact startCell_size m bound w k i.val b

theorem startFormulas_represents (bound : Nat) (w c : Word) (width : Nat) (a : Nat → Bool)
    (h : paddedCertificate bound a = some c) (r : Address m.tm.Γ m.tm.Λ m.tm.σ width) :
    (startFormulas m bound w width r).eval a = true ↔
      actualBit (project width (Turing.initList m.tm ((pairWords w c).map m.inputAlphabet.invFun))) r := by
  rcases r with ((l | v) | ⟨i, ⟨k, b⟩⟩)
  · exact constant_represents a (some m.tm.main) l
  · exact constant_represents a m.tm.initialState v
  · exact startCell_represents m bound w c a h k i.val b

variable [∀ k, Fintype (m.tm.Γ k)]

theorem initialRow_size (b : Nat) (w : Word) (window : Nat)
    (i : Fin (registerCount m.tm window)) :
    (initialRow m b w window i).nodeCount ≤ 4 * b + 25 := by
  rw [initialRow, Formula.nodeCount_restrict]
  exact startFormulas_size m b w window _

theorem transitionRow_size :
    ∃ cap, ∀ window (i : Fin (registerCount m.tm window)),
      (transitionRow m window i).nodeCount ≤ cap := by
  obtain ⟨cap, hcap⟩ := encodeStep_bound m.tm.m 1
  refine ⟨cap, fun window i => ?_⟩
  have h := hcap _ window (symbolicOf (fun r => .var (slotIndex m.tm window r)))
    ⟨fun _ => Nat.le_refl 1, fun _ => Nat.le_refl 1, fun _ _ _ => Nat.le_refl 1⟩
  unfold transitionRow
  generalize (slotIndex m.tm window).symm i = r
  rcases r with ((l | v) | ⟨j, ⟨k, b⟩⟩)
  · exact h.1 l
  · exact h.2.1 v
  · exact h.2.2 k j b

theorem outputRow_size (b window : Nat) (h : 0 < window) :
    (outputRow m b window h).nodeCount ≤ 4 * b + 25 := by
  simp only [outputRow, Formula.nodeCount, Formula.nodeCount_map, Formula.nodeCount_restrict,
    prefix_size]
  omega

/-- The index on each row represents the corresponding one-hot configuration bit. -/
def RegistersRepresent {window : Nat} (bits : Fin (registerCount m.tm window) → Bool)
    (x : Frame m.tm.Γ m.tm.Λ m.tm.σ window) : Prop :=
  ∀ r, bits (slotIndex m.tm window r) = true ↔ actualBit x r

theorem initialRow_represents (b : Nat) (w c : Word) (window : Nat)
    (a : Fin (2 * b + 1) → Bool)
    (ha : paddedCertificate b (extend a) = some c) :
    RegistersRepresent m (fun i => (initialRow m b w window i).eval a)
      (project window (initList m.tm ((pairWords w c).map m.inputAlphabet.invFun))) := by
  intro r
  simp only [initialRow, Formula.eval_restrict, Equiv.symm_apply_apply]
  exact startFormulas_represents m b w c window _ ha r

theorem transitionRow_represents {window : Nat} (bits : Fin (registerCount m.tm window) → Bool)
    (x : Frame m.tm.Γ m.tm.Λ m.tm.σ window) (h : RegistersRepresent m bits x) :
    RegistersRepresent m (fun i => (transitionRow m window i).eval bits) (frameStep m.tm x) := by
  have hin : FrameRepresents bits (symbolicOf (fun r => .var (slotIndex m.tm window r))) x :=
    (symbolicOf_represents _ _ _).2 h
  have hout := (formulasOf_represents _ _ _).1 (encodeStep_represents m.tm.m hin)
  intro r
  cases hlabel : x.label <;>
    simpa only [transitionRow, Equiv.symm_apply_apply, frameStep, hlabel] using hout r

theorem values_represent (q : Polynomial Nat) (w c : Word)
    (a : Fin (inputCount q w) → Bool) (ha : paddedCertificate (q.eval w.length) (extend a) = some c)
    (t : Nat) :
    let window := (stackWindow m.tm m.time q).eval w.length
    RegistersRepresent m ((build m q w).values a t)
      ((frameStep m.tm)^[t] (project window (initList m.tm ((pairWords w c).map m.inputAlphabet.invFun)))) := by
  dsimp only
  induction t with
  | zero => exact initialRow_represents m _ _ _ _ _ ha
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact transitionRow_represents m _ _ ih

theorem build_rows_correct (q : Polynomial Nat) (w : Word) (a : Fin (inputCount q w) → Bool)
    (c : Word) (t : Nat) (r : Slot m.tm ((stackWindow m.tm m.time q).eval w.length))
    (hc : paddedCertificate (q.eval w.length) (extend a) = some c)
    (ht : t ≤ (build m q w).steps) :
    (build m q w).values a t (slotIndex m.tm ((stackWindow m.tm m.time q).eval w.length) r) =
      true ↔ configurationBit m.tm
        ((paddedStep m.tm)^[t] (initList m.tm ((pairWords w c).map m.inputAlphabet.invFun))) r := by
  have hwindow := verifier_window_budget q verify m w c (padded_parts hc).2.2 t ht
  have hr := values_represent m q w c a hc t
  dsimp only at hr
  rw [frameRun_correct m.tm _ _ t hwindow] at hr
  have h := hr r
  rcases r with ((l | v) | ⟨i, ⟨k, x⟩⟩) <;> exact h

omit [∀ k, Fintype (m.tm.Γ k)] in
private theorem finalCell (window : Nat) (h : 0 < window) (b : Bool) :
    configurationBit m.tm (haltList m.tm ((decisionBit b).map m.outputAlphabet.invFun))
      (.inr (⟨0, h⟩, ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩)) ↔ b = true := by
  change some (m.outputAlphabet.invFun true) =
    ((haltList m.tm ((decisionBit b).map m.outputAlphabet.invFun)).stk m.tm.k₁)[0]? ↔ _
  simp [haltList, TimeModelSpec.decisionBit, Equiv.invFun_as_coe]

theorem outputRow_eval (b window : Nat) (h : 0 < window)
    (a : Fin (2 * b + 1) → Bool) (bits : Fin (registerCount m.tm window) → Bool) :
    (outputRow m b window h).eval (Sum.elim a bits) =
      (!(flagPrefix (b + 1)).eval (extend a) &&
        bits (slotIndex m.tm window
          (.inr (⟨0, h⟩, ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩)))) := by
  have he : Sum.elim a bits ∘ Sum.inl = a := rfl
  simp only [outputRow, Formula.eval, Formula.eval_map, he, Formula.eval_restrict, Sum.elim_inr]

theorem build_correct (q : Polynomial Nat) (w : Word) (a : Fin (inputCount q w) → Bool) :
    (build m q w).evaluate a = expectedOutput verify (q.eval w.length) w (extend a) := by
  let b := q.eval w.length
  let window := (stackWindow m.tm m.time q).eval w.length
  let t := (timeBound m.time q).eval w.length
  let hw := stackWindow_positive m q w.length
  let slot := slotIndex m.tm window
    (.inr (⟨0, hw⟩, ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩))
  change ((outputRow m b window hw).eval (Sum.elim a ((build m q w).values a t))) = _
  have hOut := outputRow_eval m b window hw a ((build m q w).values a t)
  refine hOut.trans ?_
  change (!((flagPrefix (b + 1)).eval (extend a)) && (build m q w).values a t slot) = _
  cases hc : paddedCertificate b (extend a) with
  | none =>
    rw [padded_none.mp hc]
    simp [expectedOutput, b, hc]
  | some c =>
    have hg : (flagPrefix (b + 1)).eval (extend a) = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hn := padded_none.mpr h
        rw [hc] at hn
        contradiction
    have hlen := (padded_parts hc).2.2
    have hr := build_rows_correct m q w a c t
      (.inr (⟨0, hw⟩, ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩)) hc (Nat.le_refl t)
    rw [verifier_halt q verify m w c hlen] at hr
    have hv : (build m q w).values a t slot = verify (pairWords w c) :=
      Bool.eq_iff_iff.mpr (hr.trans (finalCell m window hw _))
    rw [hg, hv]
    simp [expectedOutput, b, hc]


private theorem row_nodes_le {ι : Type} {width : Nat} (row : Fin width → Formula ι) (cap : Nat)
    (h : ∀ i, (row i).nodeCount ≤ cap) :
    (List.ofFn fun i => (row i).nodeCount).sum ≤ width * cap := by
  have sum_le (l : List Nat) (hl : ∀ x ∈ l, x ≤ cap) : l.sum ≤ l.length * cap := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (l.length * cap) cap]
      exact Nat.add_le_add (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
  have hlist := sum_le (List.ofFn fun i => (row i).nodeCount) (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i)
  simpa using hlist

private def widthPolynomial (q : Polynomial Nat) : Polynomial Nat :=
  .C (Fintype.card (Option m.tm.Λ ⊕ m.tm.σ)) +
    stackWindow m.tm m.time q * .C (Fintype.card (Σ k, Option (m.tm.Γ k)))

private theorem widthPolynomial_eval (q : Polynomial Nat) (w : Word) :
    (widthPolynomial m q).eval w.length = (build m q w).width := by
  simp only [widthPolynomial, build, registerCount, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C]

theorem build_polynomial (q : Polynomial Nat) :
    ∃ p : Polynomial Nat, ∀ w, (build m q w).BoundedBy w.length p := by
  obtain ⟨cap, hcap⟩ := transitionRow_size m
  let width := widthPolynomial m q
  let time := timeBound m.time q
  let pad := Polynomial.C 4 * q + Polynomial.C 25
  refine ⟨width + (time + Polynomial.C 2) +
    (width * pad + time * (width * Polynomial.C cap) + pad) +
    (Polynomial.C 2 * q + 1) + 1, fun w => ?_⟩
  have hw : width.eval w.length = (build m q w).width := widthPolynomial_eval m q w
  have ht : time.eval w.length = (build m q w).steps := rfl
  have hpad : pad.eval w.length = 4 * q.eval w.length + 25 := by simp [pad]
  have hn : (build m q w).nodes ≤
      (build m q w).width * (4 * q.eval w.length + 25) +
        (build m q w).steps * ((build m q w).width * cap) + (4 * q.eval w.length + 25) := by
    unfold Schedule.nodes
    have hi := row_nodes_le (build m q w).initial _ (initialRow_size m _ _ _)
    have hs := row_nodes_le (build m q w).transition _ (hcap _)
    have ho := outputRow_size m (q.eval w.length) _ (stackWindow_positive m q w.length)
    exact Nat.add_le_add (Nat.add_le_add hi (Nat.mul_le_mul_left _ hs)) ho
  unfold Schedule.BoundedBy
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
    hw, ht, hpad, Schedule.depth, inputCount]
  refine ⟨by omega, by omega, by omega, hn.trans ?_, by omega⟩
  omega

/-- A concrete construction for the given verifier and its finite alphabets. -/
def compile (q : Polynomial Nat) : Compiler q verify m where
  build := build m q
  build_eq _ := rfl
  width_eq _ := rfl
  steps_eq _ := rfl
  rows_correct w a c t r hc ht := by
    change (build m q w).values a t
      (slotIndex m.tm ((stackWindow m.tm m.time q).eval w.length) r) = true ↔ _
    exact build_rows_correct m q w a c t r hc ht
  correct := build_correct m q
  polynomial := build_polynomial m q

end

end VerifierBuilder

theorem verifierTableau : VerifierCompilation := by
  intro q verify m alphabets
  exact ⟨@VerifierBuilder.compile verify m alphabets q⟩

end TopicsUA.CSP.Tableau
