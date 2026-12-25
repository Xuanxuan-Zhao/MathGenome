import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Counters
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Stacks

namespace JointGeometry.CounterMachine.Stack

open CounterMachine (Program Configuration)

section Trace

variable {Q : Type} [Finite Q] {p : Program Q} {I : Configuration Q → Prop}

theorem Trace.append {bound : Option Nat} {a b c : Configuration Q}
    (h : Trace p bound I a b) (h' : Trace p bound I b c) : Trace p bound I a c := by
  induction h with
  | refl => exact h'
  | step hi hs _ ih => exact .step hi hs (ih h')

theorem Trace.last {bound : Option Nat} {a b : Configuration Q}
    (h : Trace p bound I a b) : I b := by
  induction h with
  | refl hi => exact hi
  | step _ _ _ ih => exact ih

private theorem Trace.withBound {cap : Nat} {bound : Option Nat}
    {a b : Configuration Q} (h : Trace p none I a b)
    (hI : ∀ c, I c → CounterMachine.Spec.bounded c cap) (hcap : Allows bound cap) :
    Trace p bound I a b := by
  cases bound with
  | none => exact h
  | some E =>
    have hle := hcap E rfl
    induction h with
    | refl hi => exact .refl hi
    | @step c d e hi hs tail ih =>
      have hc : CounterMachine.Spec.valid (some E) c :=
        fun k => (hI c hi k).trans hle
      have hd := hI d (by cases tail with | refl h => exact h | step h _ _ => exact h)
      refine .step hi ⟨hc, ?_⟩ ih
      cases hi' : p.instruction c.state with
      | none =>
        have hh := hs.2
        simp only [hi'] at hh
      | some cmd =>
        cases cmd with
        | increment k q =>
          have hh := hs.2
          simp only [hi', CounterMachine.Spec.canIncrement] at hh
          obtain ⟨_, rfl⟩ := hh
          have hk := hd k
          change Function.update c.counts k (c.counts k + 1) k ≤ cap at hk
          rw [Function.update_self] at hk
          exact ⟨by change c.counts k < E; omega, rfl⟩
        | decrement k q => simpa only [hi'] using hs.2
        | branch k q₀ q₁ => simpa only [hi'] using hs.2

end Trace

section Instructions

variable {Q : Type} [Finite Q] {p : Program Q}
variable {i j : Fin 3} {o : Fin 3 → Nat} {cap : Nat}
variable {q q' q₀ q₁ : Q} {v t : Nat}

local notation "C" => config i j o
local notation "Run" => Trace p none (KeepsOtherAndBound i j o cap)

omit [Finite Q] in
private theorem config_invariant (ho : OtherBounded i j o cap) (hv : v ≤ cap) (ht : t ≤ cap) :
    KeepsOtherAndBound i j o cap (C q v t) := by
  constructor
  · intro k
    change (if k = i then v else if k = j then t else o k) ≤ cap
    split
    · exact hv
    · next hi =>
      split
      · exact ht
      · next hj => exact ho k hi hj
  · intro k hi hj
    simp [config, hi, hj]

omit [Finite Q] in
private theorem update_stack (v' : Nat) :
    Function.update (C q v t).counts i v' = (C q' v' t).counts := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [config]
  · simp [config, hi]

omit [Finite Q] in
private theorem update_scratch (hij : i ≠ j) (t' : Nat) :
    Function.update (C q v t).counts j t' = (C q' v t').counts := by
  funext k
  by_cases hj : k = j
  · subst k
    simp [config, Ne.symm hij]
  · simp [config, hj]

omit [Finite Q] in
private theorem config_state : (C q v t).state = q := rfl

omit [Finite Q] in
private theorem config_stack : (C q v t).counts i = v := by simp [config]

omit [Finite Q] in
private theorem config_scratch (hij : i ≠ j) : (C q v t).counts j = t := by
  simp [config, Ne.symm hij]

private theorem branch (ho : OtherBounded i j o cap) {k : Fin 3}
    (h : p.instruction q = some (.branch k q₀ q₁)) (hv : v ≤ cap) (ht : t ≤ cap)
    (hout : ((C q v t).counts k = 0 ∧ q' = q₀) ∨
      (0 < (C q v t).counts k ∧ q' = q₁)) :
    Run (C q v t) (C q' v t) := by
  refine .step (config_invariant ho hv ht) ⟨trivial, ?_⟩ (.refl (config_invariant ho hv ht))
  simp only [config_state, h]
  rcases hout with ⟨hz, rfl⟩ | ⟨hp, rfl⟩
  · exact Or.inl ⟨hz, rfl⟩
  · exact Or.inr ⟨hp, rfl⟩

private theorem inc_stack (ho : OtherBounded i j o cap)
    (h : p.instruction q = some (.increment i q')) (hv : v + 1 ≤ cap) (ht : t ≤ cap) :
    Run (C q v t) (C q' (v + 1) t) := by
  refine .step (config_invariant ho (by omega) ht) ⟨trivial, ?_⟩
    (.refl (config_invariant ho hv ht))
  simp only [config_state, h]
  refine ⟨trivial, ?_⟩
  have he := update_stack (i := i) (q := q) (q' := q') (o := o) (j := j) (v := v)
    (t := t) (v + 1)
  rw [config_stack]
  simp only [config] at he ⊢
  rw [he]

private theorem inc_scratch (hij : i ≠ j) (ho : OtherBounded i j o cap)
    (h : p.instruction q = some (.increment j q')) (hv : v ≤ cap) (ht : t + 1 ≤ cap) :
    Run (C q v t) (C q' v (t + 1)) := by
  refine .step (config_invariant ho hv (by omega)) ⟨trivial, ?_⟩
    (.refl (config_invariant ho hv ht))
  simp only [config_state, h]
  refine ⟨trivial, ?_⟩
  have he := update_scratch (q := q) (q' := q') (o := o) (v := v) (t := t) hij (t + 1)
  rw [config_scratch hij]
  simp only [config] at he ⊢
  rw [he]

private theorem dec_stack (ho : OtherBounded i j o cap)
    (h : p.instruction q = some (.decrement i q')) (hv : v + 1 ≤ cap) (ht : t ≤ cap) :
    Run (C q (v + 1) t) (C q' v t) := by
  refine .step (config_invariant ho hv ht) ⟨trivial, ?_⟩
    (.refl (config_invariant ho (by omega) ht))
  simp only [config_state, h]
  refine ⟨by simp [config], ?_⟩
  have he := update_stack (i := i) (q := q) (q' := q') (o := o) (j := j)
    (v := v + 1) (t := t) v
  rw [config_stack, Nat.add_sub_cancel]
  simp only [config] at he ⊢
  rw [he]

private theorem dec_scratch (hij : i ≠ j) (ho : OtherBounded i j o cap)
    (h : p.instruction q = some (.decrement j q')) (hv : v ≤ cap) (ht : t + 1 ≤ cap) :
    Run (C q v (t + 1)) (C q' v t) := by
  refine .step (config_invariant ho hv ht) ⟨trivial, ?_⟩
    (.refl (config_invariant ho hv (by omega)))
  simp only [config_state, h]
  refine ⟨by simp [config, Ne.symm hij], ?_⟩
  have he := update_scratch (q := q) (q' := q') (o := o) (v := v) (t := t + 1) hij t
  rw [config_scratch hij, Nat.add_sub_cancel]
  simp only [config] at he ⊢
  rw [he]

/-- Transfer the scratch contents by repeatedly decrementing it and
incrementing the stack. Each iteration decreases the scratch count. -/
private theorem transfer (hij : i ≠ j) (ho : OtherBounded i j o cap)
    (loop dec inc done : Q)
    (hloop : p.instruction loop = some (.branch j done dec))
    (hdec : p.instruction dec = some (.decrement j inc))
    (hinc : p.instruction inc = some (.increment i loop))
    (v t : Nat) (hvt : v + t ≤ cap) :
    Run (C loop v t) (C done (v + t) 0) := by
  induction t generalizing v with
  | zero =>
    exact branch ho hloop (by omega) (Nat.zero_le _)
      (Or.inl ⟨by simp [config, Ne.symm hij], rfl⟩)
  | succ t ih =>
    have h₁ := branch (p := p) (v := v) (t := t + 1) (q' := dec) ho hloop
      (by omega) (by omega) (Or.inr ⟨by simp [config, Ne.symm hij], rfl⟩)
    have h₂ := dec_scratch (v := v) (t := t) hij ho hdec (by omega) (by omega)
    have h₃ := inc_stack (v := v) (t := t) ho hinc (by omega) (by omega)
    have h₄ := ih (v + 1) (by omega)
    rw [show v + 1 + t = v + (t + 1) by omega] at h₄
    exact h₁.append (h₂.append (h₃.append h₄))

private theorem countUp {c : Q → Nat → Configuration Q} {I : Configuration Q → Prop}
    (states : Nat → Q) (n x : Nat) (h : x + n ≤ cap)
    (hInv : ∀ q x, x ≤ cap → I (c q x))
    (hStep : ∀ k < n, ∀ y, y + 1 ≤ cap →
      Trace p none I (c (states (k + 1)) y) (c (states k) (y + 1))) :
    Trace p none I (c (states n) x) (c (states 0) (x + n)) := by
  induction n generalizing x with
  | zero => exact .refl (hInv _ _ h)
  | succ n ih =>
    have ha := hStep n (by omega) x (by omega)
    have hb := ih (x + 1) (by omega) (fun k hk => hStep k (by omega))
    rw [show x + 1 + n = x + (n + 1) by omega] at hb
    exact ha.append hb

end Instructions


theorem alphabetDigit_injective {a b : Nat} (h : a < b) :
    Function.Injective (alphabetDigit h) := by
  intro x y hxy
  apply Fin.ext
  exact Nat.succ.inj (congrArg Subtype.val hxy)

theorem value_lt_pow {b : Nat} (xs : List (Digit b)) :
    value xs < b ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons d xs ih =>
    have hm := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at hm
    have hd := d.property.2
    simp only [value, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (b ^ xs.length) b]
    omega

/-- With `k+1` increments left, use the finite-control label for `k`. -/
private def incrementState {b : Nat} {Q : Type} (label : Fin b → Q) (done : Q) :
    Nat → Q
  | 0 => done
  | k + 1 => if h : k < b then label ⟨k, h⟩ else done

/-- The push phases, including the finite chains of unit increments. -/
inductive PushState (b : Nat)
  | drain | take
  | addScratch (left : Fin b)
  | transfer | lower | raise
  | addDigit (left : Fin b)
  | done
  deriving Fintype

/-- Drain the stack, adding `b` units to scratch for each unit removed,
transfer the scratch back, and add the pushed digit. -/
def pushProgram {b : Nat} (d : Digit b) (i j : Fin 3) : Program (PushState b) where
  initial := .drain
  accepting := .done
  initial_ne_accepting := by intro h; cases h
  instruction
    | .drain => some (.branch i .transfer .take)
    | .take => some (.decrement i (incrementState .addScratch .drain b))
    | .addScratch k => some (.increment j (incrementState .addScratch .drain k.val))
    | .transfer => some (.branch j (incrementState .addDigit .done d.val) .lower)
    | .lower => some (.decrement j .raise)
    | .raise => some (.increment i .transfer)
    | .addDigit k => some (.increment i (incrementState .addDigit .done k.val))
    | .done => none
  accepting_halts := rfl

section PushProof

variable {b : Nat} {d : Digit b} {i j : Fin 3} {o : Fin 3 → Nat} {cap : Nat}

local notation "C" => config i j o
local notation "Push" => pushProgram d i j
local notation "Run" => Trace Push none (KeepsOtherAndBound i j o cap)

private theorem pushDrain (hij : i ≠ j) (ho : OtherBounded i j o cap)
    (n t : Nat) (h : b * n + t + d.val ≤ cap) :
    Run (C .drain n t) (C .transfer 0 (b * n + t)) := by
  have hb : 0 < b := Nat.zero_lt_of_lt d.property.2
  induction n generalizing t with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
    exact branch ho rfl (Nat.zero_le _) (by omega) (Or.inl ⟨config_stack, rfl⟩)
  | succ n ih =>
    have hn := Nat.le_mul_of_pos_left (n + 1) hb
    have h₁ : Run (C .drain (n + 1) t) (C .take (n + 1) t) :=
      branch ho rfl (by omega) (by omega) (Or.inr ⟨by rw [config_stack]; omega, rfl⟩)
    let states : Nat → PushState b := incrementState .addScratch .drain
    have h₂ : Run (C .take (n + 1) t) (C (states b) n t) :=
      dec_stack ho rfl (by omega) (by omega)
    have h' : b * n + (t + b) + d.val ≤ cap := by
      rw [Nat.mul_succ] at h
      omega
    have h₃ : Run (C (states b) n t) (C .drain n (t + b)) :=
      countUp (p := Push) (c := fun q y => C q n y) states b t (by omega)
        (fun _ _ hx => config_invariant ho (by omega) hx) (fun k hk y hy =>
          inc_scratch hij ho (by simp [states, incrementState, hk, pushProgram]) (by omega) hy)
    have h₄ := ih (t + b) h'
    rw [Nat.mul_succ, show b * n + b + t = b * n + (t + b) by omega]
    exact h₁.append (h₂.append (h₃.append h₄))

/-- Push correctness for the concrete instruction table. -/
theorem pushProgram_correct (hij : i ≠ j) (xs : List (Digit b)) (s : Nat)
    (bound : Option Nat) (hlen : xs.length ≤ s)
    (ho : OtherBounded i j o (b ^ (s + 1))) (ha : Allows bound (b ^ (s + 1))) :
    Trace Push bound (KeepsOtherAndBound i j o (b ^ (s + 1)))
      (C (Push).initial (value xs) 0) (C (Push).accepting (value (d :: xs)) 0) := by
  have hb : 0 < b := Nat.zero_lt_of_lt d.property.2
  have hfit := (value_lt_pow (d :: xs)).le.trans
    (Nat.pow_le_pow_right hb (Nat.succ_le_succ hlen))
  change b * value xs + d.val ≤ b ^ (s + 1) at hfit
  let states : Nat → PushState b := incrementState .addDigit .done
  have h₁ := pushDrain (d := d) hij ho (value xs) 0 (by simpa using hfit)
  have h₂ := transfer (p := Push) hij ho .transfer .lower .raise (states d.val) rfl rfl rfl
    0 (b * value xs) (by omega)
  have h₃ : Trace Push none (KeepsOtherAndBound i j o (b ^ (s + 1)))
      (C (states d.val) (b * value xs) 0) (C .done (b * value xs + d.val) 0) :=
    countUp (p := Push) (c := fun q y => C q y 0) states d.val (b * value xs) hfit
      (fun _ _ hv => config_invariant ho hv (Nat.zero_le _)) (fun k hk y hy =>
        inc_stack ho (by simp [states, incrementState, hk.trans d.property.2, pushProgram])
          hy (Nat.zero_le _))
  simp only [Nat.add_zero] at h₁
  simp only [Nat.zero_add] at h₂
  exact (h₁.append (h₂.append h₃)).withBound (fun _ hc => hc.1) ha

end PushProof

theorem push_correct : Spec.push_correct := by
  intro b d i j hij
  refine ⟨PushState b, inferInstance, pushProgram d i j, ?_⟩
  intro xs s other bound hs ho ha
  exact pushProgram_correct hij xs s bound hs ho ha


/-- The pop phases. The scan and transfer states carry the current remainder. -/
inductive PopState (b : Nat)
  | entry
  | scan (remainder : Fin b)
  | take (remainder : Fin b)
  | tick
  | transfer (remainder : Fin b)
  | lower (remainder : Fin b)
  | raise (remainder : Fin b)
  | exit (remainder : Option (Fin b))
  deriving Fintype

private def zeroRemainder {b : Nat} (hb : 0 < b) : Fin b := ⟨0, hb⟩

private def remainder {b : Nat} (hb : 0 < b) (n : Nat) : Fin b := ⟨n % b, Nat.mod_lt _ hb⟩

/-- Read a unit at a time, advancing the finite-control remainder. Increment
scratch on a wrap and move the resulting quotient back when the scan ends. -/
def popProgram {b : Nat} (hb : 0 < b) (i j : Fin 3) : Program (PopState b) where
  initial := .entry
  accepting := .exit none
  initial_ne_accepting := by intro h; cases h
  instruction
    | .entry => some (.branch i (.exit none) (.scan (zeroRemainder hb)))
    | .scan r => some (.branch i (.transfer r) (.take r))
    | .take r => some (.decrement i (if h : r.val + 1 < b then .scan ⟨r.val + 1, h⟩ else .tick))
    | .tick => some (.increment j (.scan (zeroRemainder hb)))
    | .transfer r => some (.branch j (.exit (some r)) (.lower r))
    | .lower r => some (.decrement j (.raise r))
    | .raise r => some (.increment i (.transfer r))
    | .exit _ => none
  accepting_halts := rfl

section PopProof

variable {b : Nat} {hb : 0 < b} {i j : Fin 3} {o : Fin 3 → Nat} {cap : Nat}

local notation "C" => config i j o
local notation "Pop" => popProgram hb i j
local notation "Run" => Trace Pop none (KeepsOtherAndBound i j o cap)

private theorem popScan (hij : i ≠ j) (ho : OtherBounded i j o cap)
    (n t : Nat) (r : Fin b) (h : b * t + r.val + n ≤ cap) :
    Run (C (.scan r) n t)
      (C (.exit (some (remainder hb (b * t + r.val + n)))) ((b * t + r.val + n) / b) 0) := by
  induction n generalizing t r with
  | zero =>
    have hmul := Nat.le_mul_of_pos_left t hb
    have h₁ : Run (C (.scan r) 0 t) (C (.transfer r) 0 t) :=
      branch ho rfl (Nat.zero_le _) (by omega) (Or.inl ⟨config_stack, rfl⟩)
    have h₂ := transfer (p := Pop) hij ho (.transfer r) (.lower r) (.raise r)
      (.exit (some r)) rfl rfl rfl 0 t (by omega)
    have hrem : remainder hb (b * t + r.val) = r :=
      Fin.ext (by simp [remainder, Nat.mod_eq_of_lt r.isLt])
    rw [Nat.add_zero, hrem, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    simpa only [Nat.zero_add] using h₁.append h₂
  | succ n ih =>
    have hmul := Nat.le_mul_of_pos_left t hb
    have h₁ : Run (C (.scan r) (n + 1) t) (C (.take r) (n + 1) t) :=
      branch ho rfl (by omega) (by omega) (Or.inr ⟨by rw [config_stack]; omega, rfl⟩)
    by_cases hnext : r.val + 1 < b
    · let r' : Fin b := ⟨r.val + 1, hnext⟩
      have he : b * t + r'.val + n = b * t + r.val + (n + 1) := by
        dsimp [r']
        omega
      have h₂ : Run (C (.take r) (n + 1) t) (C (.scan r') n t) :=
        dec_stack ho (by simp [popProgram, hnext, r']) (by omega) (by omega)
      have h₃ := ih t r' (he ▸ h)
      rw [he] at h₃
      exact h₁.append (h₂.append h₃)
    · have hr := r.isLt
      have he : b * (t + 1) + (zeroRemainder hb).val + n = b * t + r.val + (n + 1) := by
        simp only [Nat.mul_succ, zeroRemainder]
        omega
      have h₂ : Run (C (.take r) (n + 1) t) (C .tick n t) :=
        dec_stack ho (by simp [popProgram, hnext]) (by omega) (by omega)
      have hmul' := Nat.le_mul_of_pos_left (t + 1) hb
      have hfit : b * (t + 1) + (zeroRemainder hb).val + n ≤ cap := he ▸ h
      have h₃ : Run (C .tick n t) (C (.scan (zeroRemainder hb)) n (t + 1)) :=
        inc_scratch hij ho rfl (by omega) (by omega)
      have h₄ := ih (t + 1) (zeroRemainder hb) hfit
      rw [he] at h₄
      exact h₁.append (h₂.append (h₃.append h₄))

private theorem popRun (hij : i ≠ j) (ho : OtherBounded i j o cap) (v : Nat) (hv : v ≤ cap) :
    Run (C (Pop).initial v 0)
      (C (.exit (if v = 0 then none else some (remainder hb v))) (v / b) 0) := by
  by_cases hz : v = 0
  · subst v
    simp only [Nat.zero_div, ite_true]
    exact branch ho rfl (Nat.zero_le _) (Nat.zero_le _) (Or.inl ⟨config_stack, rfl⟩)
  · rw [ite_eq_right hz]
    have h₁ : Run (C .entry v 0) (C (.scan (zeroRemainder hb)) v 0) :=
      branch ho rfl hv (Nat.zero_le _) (Or.inr ⟨by rw [config_stack]; omega, rfl⟩)
    have h₂ := popScan (hb := hb) hij ho v 0 (zeroRemainder hb)
      (by simpa [zeroRemainder] using hv)
    simp only [Nat.mul_zero, zeroRemainder, Nat.zero_add] at h₂
    exact h₁.append h₂

/-- Pop correctness for the concrete instruction table, with a distinct halt
for the empty stack and for each digit returned. -/
theorem popProgram_correct (hij : i ≠ j) (xs : List (Digit b)) (s : Nat)
    (bound : Option Nat) (hlen : xs.length ≤ s)
    (ho : OtherBounded i j o (b ^ (s + 1))) (ha : Allows bound (b ^ (s + 1))) :
    let out := if value xs = 0 then none else
      some (⟨value xs % b, Nat.mod_lt _ hb⟩ : Fin b)
    out = xs.head?.map Digit.toFin ∧ value xs / b = value xs.tail ∧
      Trace Pop bound (KeepsOtherAndBound i j o (b ^ (s + 1)))
        (C (Pop).initial (value xs) 0) (C (.exit out) (value xs / b) 0) := by
  dsimp only
  have hfit := (value_lt_pow xs).le.trans (Nat.pow_le_pow_right hb
    (show xs.length ≤ s + 1 by omega))
  refine ⟨?_, ?_, (popRun (hb := hb) hij ho (value xs) hfit).withBound (fun _ hc => hc.1) ha⟩
  · cases xs with
    | nil => simp [value]
    | cons d xs =>
      simp [value, Nat.ne_of_gt d.property.1, Nat.mod_eq_of_lt d.property.2, Digit.toFin]
  · cases xs with
    | nil => simp [value]
    | cons d xs =>
      simp [value, Nat.mul_add_div hb, Nat.div_eq_of_lt d.property.2]

end PopProof

theorem pop_correct : Spec.pop_correct := by
  intro b hb i j hij
  refine ⟨PopState b, inferInstance, popProgram hb i j, PopState.exit,
    fun _ _ h => PopState.exit.inj h, rfl, fun _ => rfl, ?_⟩
  intro xs s other bound hs ho ha
  exact popProgram_correct (hb := hb) hij xs s bound hs ho ha

end JointGeometry.CounterMachine.Stack
