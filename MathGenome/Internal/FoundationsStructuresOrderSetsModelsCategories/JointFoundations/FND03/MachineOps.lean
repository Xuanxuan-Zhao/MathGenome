import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Machines
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

namespace JointFoundations.FND03
open Specs.JointFoundations.FND03 Control
namespace Control
variable {S U A B : Type} {f : Row S A} {s z y : S} {p q n m l : ℕ} {t u v : ℕ → A}

theorem Run.trans (h : Run f s p t n z q u) (j : Run f z q u m y l v) :
    Run f s p t (n+m) y l v := by
  induction h with
  | refl => simpa using j
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih j)

theorem Run.lift (g : Row U A) (i : S → U)
    (H : ∀ s a r x d, f s a = .inr (r,x,d) → g (i s) a = .inr (i r,x,d))
    (h : Run f s p t n z q u) : Run g (i s) p t n (i z) q u := by
  induction h with
  | refl => exact .refl ..
  | cons e _ ih => exact .cons (H _ _ _ _ _ e) ih

theorem Run.thenReturn {b} (h : Run f s p t n z q u) (j : Returns f z q u m b) :
    Returns f s p t (n+m) b := by
  obtain ⟨y,l,v,hv,e⟩ := j
  exact ⟨y,l,v,h.trans hv,e⟩

end Control

theorem sequenceRun : sequenceRun_type := by
  intro S U A f g k s p t n z q u b m c h e j
  obtain ⟨y,l,v,hv,ev⟩ := j
  have H := h.lift (Control.seq f g k) Sum.inl (by intros; simp [Control.seq, *])
  have J := hv.lift (Control.seq f g k) Sum.inr (by intros; simp [Control.seq, *])
  rw [Nat.add_assoc]
  refine ⟨Sum.inr y,l,v,H.trans (.cons (r := Sum.inr (k b)) (x := u q) (d := 1) ?_ ?_),?_⟩
  · simp [Control.seq,e]
  · simpa [move] using J
  · simp [Control.seq,ev]

theorem trackRun : trackRun_type := by
  intro S A B f v s p t n z q u h
  induction h with
  | refl => exact .refl ..
  | @cons s p t r x d n z q u e _ ih =>
    refine .cons (r := r) (x := (x,v p)) (d := d) (by simp [track,e]) ?_
    convert ih using 1
    funext i
    by_cases hi : i = p <;> simp [hi]

theorem scanRun : scanRun_type := by
  intro A test edit p n
  induction n generalizing p with
  | zero =>
    intro t _
    simpa [show ∀ i, ¬(p ≤ i ∧ i < p) by omega] using Run.refl (f := scan test edit) () p t
  | succ n ih =>
    intro t h
    refine .cons (r := ()) (x := edit (t p)) (d := 2)
      (by simp [scan,h p le_rfl (by omega)]) ?_
    have H := ih (p+1) (Function.update t p (edit (t p))) (by
      intro i hi hj
      rw [Function.update_of_ne (by omega : i ≠ p)]
      exact h i (by omega) (by omega))
    change Run _ _ (p+1) _ _ _ _ _
    rw [show p + (n+1) = p+1+n by omega]
    convert H using 1
    funext i
    by_cases hi : i = p
    · subst i; simp; omega
    rw [Function.update_of_ne hi]
    split <;> split <;> first | rfl | omega

namespace Control
variable {S A : Type} {q a : ℕ}
def number {X : Type} {k : ℕ} (e : X ≃ Fin k) (c : ℕ) (x : X) : Fin (k+c) :=
  ⟨(e x).val+c, Nat.add_lt_add_right (e x).isLt _⟩
def decode {X : Type} {k : ℕ} (e : X ≃ Fin k) (c : ℕ) (fallback : Fin (k+c) → X)
    (j : Fin (k+c)) : X :=
  if h : c ≤ j.val then e.symm ⟨j.val-c, by omega⟩ else fallback j

@[simp] theorem decode_number {X : Type} {k : ℕ} (e : X ≃ Fin k) c fallback x :
    decode e c fallback (number e c x) = x := by simp [decode,number]

def input (read : Option Bool → A) (x : Letter a) : A :=
  read (if x.val = 0 then none else some (x.val == 2))

variable (E : S ≃ Fin q) (D : A ≃ Fin a) (f : Row S A) (s : S) (read : Option Bool → A)
def emit (x : Letter a) : Bool ⊕ (S × A × Fin 3) → Instruction q a
  | .inl b => (if b then 0 else 1,x,1)
  | .inr (r,y,d) => (number E 2 r, number D 3 y,d)

abbrev compile : Machine :=
  ⟨q,a,number E 2 s,fun j x =>
    [emit E D x (f (decode E 2 (fun _ => s) j) (decode D 3 (input read) x))]⟩

theorem live (r : S) : ¬ (number E 2 r = 0 ∨ number E 2 r = 1) := by
  have h : 2 ≤ (number E 2 r).val := Nat.le_add_left _ _
  rintro (e|e) <;> rw [e] at h <;> exact absurd h (by simp)

abbrev C := compile E D f s read

theorem nextStep (c c' : Config (C E D f s read)) (r : S) (h : c.state = number E 2 r)
    (j : step _ c c') :
    c' = execute (C E D f s read) c
      (emit E D (c.tape c.pos) (f r (decode D 3 (input read) (c.tape c.pos)))) := by
  obtain ⟨i,hi,rfl⟩ := j
  rw [h] at hi
  simp only [instructions_value, ite_eq_right (live E r), C, compile, decode_number, List.mem_singleton] at hi
  rw [hi]

theorem simulate (r : ℕ → Config (C E D f s read)) (hr : ∀ i, step _ (r i) (r (i+1)))
    {y p t n z l u} (h : Run f y p t n z l u) (i : ℕ)
    (hs : (r i).state = number E 2 y) (hp : (r i).pos = p)
    (ht : ∀ j, decode D 3 (input read) ((r i).tape j) = t j) :
    (r (i+n)).state = number E 2 z ∧ (r (i+n)).pos = l ∧
    ∀ j, decode D 3 (input read) ((r (i+n)).tape j) = u j := by
  induction h generalizing i with
  | refl => exact ⟨hs,hp,ht⟩
  | @cons y p t a x d n z l u e _ ih =>
    have H := nextStep E D f s read _ _ y hs (hr i)
    rw [hp,ht,e] at H
    rw [show i+(n+1) = i+1+n by omega]
    apply ih (i+1)
    · rw [H]; rfl
    · rw [H]; simp only [execute,execute_value,hp,emit,move]
    · intro j
      rw [H]
      by_cases hj : j = p <;> simp [execute,execute_value,hp,emit,hj,ht]

end Control

theorem compileNumbered {S A : Type} {q a : ℕ} (E : S ≃ Fin q) (D : A ≃ Fin a)
    (f : Row S A) (s : S) (read : Option Bool → A) :
    let T := Control.compile E D f s read
    deterministic T ∧
      (∀ w n b, Returns f s 0 (fun i => read w[i]?) n b →
        ∀ r, branch T w r → (r (n+1)).state = if b then 0 else 1) ∧
      ∀ w n z l u, Run f s 0 (fun i => read w[i]?) n z l u →
        ∀ r, branch T w r → ¬ halting T (r n) := by
  let T := Control.compile E D f s read
  have H (w : Word) (r : ℕ → Config T) (hr : branch T w r) {n z l u}
      (h : Run f s 0 (fun i => read w[i]?) n z l u) :
      (r n).state = number E 2 z ∧ (r n).pos = l ∧
      ∀ j, decode D 3 (input read) ((r n).tape j) = u j := by
    have L := simulate E D f s read r hr.2 h 0
    rw [Nat.zero_add] at L
    apply L
    · rw [hr.1]; rfl
    · rw [hr.1]; rfl
    · intro j
      rw [hr.1]
      simp only [initial_value]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
  refine ⟨?_,?_,?_⟩
  · intro j x
    unfold instructions_value
    split <;> exact ⟨_,rfl⟩
  · rintro w n b ⟨z,l,u,h,e⟩ r hr
    obtain ⟨hs,hp,ht⟩ := H w r hr h
    have L := nextStep E D f s read _ _ z hs (hr.2 n)
    rw [hp,ht,e] at L
    rw [L]; rfl
  · intro w n z l u h r hr
    unfold halting halting_value
    rw [(H w r hr h).1]
    exact live E z

theorem compileControl : compileControl_type := by
  intro S A _ _ f s read
  exact ⟨_,compileNumbered (Fintype.equivFin S) (Fintype.equivFin A) f s read⟩

theorem polyOps : polyOps_type := by
  have mul {f g} (hf : poly f) (hg : poly g) : poly (fun n => f n * g n) := by
    obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,j⟩ := hg
    refine ⟨a*c,b+d,fun n => (Nat.mul_le_mul (h n) (j n)).trans ?_⟩
    rw [pow_add, mul_mul_mul_comm a]
  refine ⟨fun c => ⟨c,0,by simp⟩,⟨1,1,by simp⟩,?_⟩
  intro f g hf hg
  refine ⟨?_,mul hf hg,?_,?_⟩
  · obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,j⟩ := hg
    refine ⟨a+c,max b d,fun n => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (le_max_left ..)))) ((j n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_right ..))))
  · obtain ⟨a,b,h⟩ := hf
    obtain ⟨c,d,j⟩ := hg
    refine ⟨a*(c+1)^b,d*b,fun n => (h (g n)).trans ?_⟩
    rw [mul_assoc, pow_mul, ← mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [add_mul,one_mul]
    exact Nat.add_le_add (j n) (Nat.one_le_pow _ _ (by omega))
  · intro h hh
    obtain ⟨a,b,H⟩ := mul hf hg
    refine ⟨a,b,fun n => le_trans ?_ (H n)⟩
    simpa using Finset.sum_le_sum (s := Finset.range (f n))
      (fun i hi => hh n i (Finset.mem_range.mp hi))

namespace Control
variable (T : Machine)
def pick (s : State T.q) (x : Letter T.a) : Instruction T.q T.a :=
  (instructions T s x).headD (1,x,1)

theorem pick_step (h : deterministic T) (c c' : Config T) (e : step T c c') :
    execute T c (pick T c.state (c.tape c.pos)) = c' := by
  obtain ⟨i,hi,rfl⟩ := e
  obtain ⟨j,hj⟩ := h c.state (c.tape c.pos)
  rw [hj,List.mem_singleton] at hi
  subst i
  unfold pick instructions
  rw [hj]; rfl

theorem branch_unique (h : deterministic T) {w r r'} (e : branch T w r)
    (e' : branch T w r') (n : ℕ) : r n = r' n := by
  induction n with
  | zero => exact e.1.trans e'.1.symm
  | succ n ih =>
    rw [← pick_step T h _ _ (e.2 n), ← pick_step T h _ _ (e'.2 n), ih]

theorem later {w r} (e : branch T w r) {n} (h : halting T (r n)) {m} (l : n ≤ m) :
    r m = r n := by
  induction l with
  | refl => rfl
  | @step m _ ih =>
    exact (step_absorbing T _ _ (ih.symm ▸ h : halting T (r m)) (e.2 m)).trans ih

def emulate : Row (State T.q) (Letter T.a) :=
  fun s a => if s = 0 then .inl true else if s = 1 then .inl false else .inr (pick T s a)

theorem emulateRun (h : deterministic T) {w r} (e : branch T w r) (n : ℕ)
    (hn : ∀ i, i < n → ¬ halting T (r i)) :
    Run (emulate T) T.start 0 (initial T w).tape n (r n).state (r n).pos (r n).tape := by
  induction n with
  | zero => rw [e.1]; exact .refl ..
  | succ n ih =>
    apply (ih fun i hi => hn i (by omega)).trans (m := 1)
    rw [← pick_step T h _ _ (e.2 n)]
    let j := pick T (r n).state ((r n).tape (r n).pos)
    refine .cons (r := j.1) (x := j.2.1) (d := j.2.2)
      (by
        obtain ⟨a,b⟩ := not_or.mp (hn n (by omega))
        simp [emulate,a,b,j]) ?_
    have eq : Function.update (r n).tape (r n).pos j.2.1 =
        (execute T (r n) j).tape := by
      funext i
      by_cases hi : i = (r n).pos <;> simp [hi,execute,execute_value]
    rw [eq]; exact .refl ..

variable (w : Word)
abbrev Index := Fin (w.length+1)
def loader : Row (Index w ⊕ Index w) (Letter T.a)
  | .inl i, a =>
    if h : i.val < w.length then .inr (.inl ⟨i.val+1,by omega⟩,(initial T w).tape i.val,2)
    else .inr (.inr i,a,1)
  | .inr i, a =>
    if h : i.val = 0 then .inl true else .inr (.inr ⟨i.val-1,by omega⟩,a,0)

def partialTape (n i : ℕ) : Letter T.a := if i < n then (initial T w).tape i else 0

theorem loadRun :
    Run (loader T w) (.inl 0) 0 (fun _ => 0) (w.length + 1 + w.length)
      (.inr 0) 0 (initial T w).tape := by
  have write (n : ℕ) (h : n ≤ w.length) :
      Run (loader T w) (.inl 0) 0 (fun _ => 0) n (.inl ⟨n,by omega⟩) n
        (partialTape T w n) := by
    induction n with
    | zero => unfold partialTape; simp; exact .refl ..
    | succ n ih =>
      apply (ih (by omega)).trans (m := 1)
      refine .cons (r := .inl ⟨n+1,by omega⟩) (x := (initial T w).tape n)
        (d := 2) (by simp [loader,show n < w.length by omega]) ?_
      have eq : Function.update (partialTape T w n) n ((initial T w).tape n) =
          partialTape T w (n+1) := by
        funext i
        by_cases hi : i = n
        · simp [hi,partialTape]
        rw [Function.update_of_ne hi]
        simp [partialTape,show i < n+1 ↔ i < n by omega]
      rw [eq]; exact .refl ..
  have back (n : ℕ) (h : n ≤ w.length) :
      Run (loader T w) (.inr ⟨n,by omega⟩) n (initial T w).tape n (.inr 0) 0
        (initial T w).tape := by
    induction n with
    | zero => exact .refl ..
    | succ n ih =>
      refine .cons (r := .inr ⟨n,by omega⟩) (x := (initial T w).tape (n+1))
        (d := 0) (by simp [loader]) ?_
      rw [Function.update_eq_self]; exact ih (by omega)
  have eq : partialTape T w w.length = (initial T w).tape := by
    funext i
    unfold partialTape
    split
    · rfl
    · next h => simp [initial,initial_value,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  have W := write w.length le_rfl
  rw [eq] at W
  rw [Nat.add_assoc, Nat.add_comm 1]
  apply W.trans
  refine .cons (r := .inr ⟨w.length,by omega⟩) (x := (initial T w).tape w.length)
    (d := 1) (by simp [loader]) ?_
  rw [Function.update_eq_self]; exact back _ le_rfl
end Control

def hardcode (T : Machine) (w : Word) : Machine :=
  let f := Control.seq (loader T w) (emulate T) (fun _ => T.start)
  let s : (Index w ⊕ Index w) ⊕ State T.q := .inl (.inl 0)
  let E : ((Index w ⊕ Index w) ⊕ State T.q) ≃
      Fin (w.length+1+(w.length+1)+(T.q+2)) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let D := Equiv.refl (Letter T.a)
  Control.compile E D f s (fun _ => 0)

theorem hardcode_correct (T : Machine) (h : deterministic T) (w : Word) :
    deterministic (hardcode T w) ∧ (accepts (hardcode T w) [] ↔ accepts T w) := by
  let f := Control.seq (loader T w) (emulate T) (fun _ => T.start)
  let s : (Index w ⊕ Index w) ⊕ State T.q := .inl (.inl 0)
  let E : ((Index w ⊕ Index w) ⊕ State T.q) ≃
      Fin (w.length+1+(w.length+1)+(T.q+2)) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let D := Equiv.refl (Letter T.a)
  let M := Control.compile E D f s (fun _ => 0)
  obtain ⟨d,H,L⟩ := compileNumbered E D f s (fun _ => 0)
  let n := w.length + 1 + w.length
  have start : Run f s 0 (fun _ => 0) (n+1) (.inr T.start) 0 (initial T w).tape := by
    apply ((loadRun T w).lift f Sum.inl (by intros; simp [f,Control.seq, *])).trans (m := 1)
    refine .cons (r := .inr T.start) (x := (initial T w).tape 0) (d := 1)
      (by simp [f,Control.seq,loader]) ?_
    rw [Function.update_eq_self]; exact .refl ..
  have sim {r} (e : branch T w r) i (hi : ∀ j, j < i → ¬ halting T (r j)) :=
    start.trans ((emulateRun T h e i hi).lift f Sum.inr (by intros; simp [f,Control.seq, *]))
  classical
  refine ⟨d,?_,?_⟩
  · rintro ⟨r,e,i,hi⟩
    obtain ⟨v,hv⟩ := branch_exists T w
    by_cases halt : ∃ l, halting T (v l)
    · have j := sim hv (Nat.find halt) (fun _ hj => Nat.find_min halt hj)
      rcases Nat.find_spec halt with yes|no
      · exact ⟨v,hv,_,yes⟩
      have h1 : (r (n+1+Nat.find halt+1)).state = 1 :=
        H [] _ false ⟨_,_,_,j,by simp [f,Control.seq,emulate,no]⟩ r e
      rcases le_total i (n+1+Nat.find halt+1) with hl|hl
      · rw [later M e (.inl hi) hl,hi] at h1
        exact absurd h1 zero_ne_one
      · rw [later M e (.inr h1) hl,h1] at hi
        exact absurd hi one_ne_zero
    · have j := sim hv i (fun l _ he => halt ⟨l,he⟩)
      exfalso
      apply L [] _ _ _ _ j r e
      rw [later M e (Or.inl hi) (Nat.le_add_left i (n+1))]
      exact Or.inl hi
  · rintro ⟨v,hv,ha⟩
    obtain ⟨r,e⟩ := branch_exists M []
    have j := sim hv (Nat.find ha) (by
      intro l hl he
      apply Nat.find_min ha hl
      rw [← later T hv he hl.le]
      exact Nat.find_spec ha)
    exact ⟨r,e,_,H [] _ true ⟨_,_,_,j,by simp [f,Control.seq,emulate,Nat.find_spec ha]⟩ r e⟩

theorem blankInit : blankInit_type := fun T h w => ⟨_,hardcode_correct T h w⟩

namespace Race
def arrow (p i : ℕ) : Fin 3 := if i < p then 2 else if i = p then 1 else 0

theorem seek {A S : Type} (f : Row S A) (s : S) (t : ℕ → A) (p : ℕ)
    (h : ∀ i, i ≠ p → f s (t i) = .inr (s,t i,arrow p i)) (i : ℕ) :
    ∃ n, Run f s i t n s p t := by
  suffices ∀ k j, j - p + (p - j) ≤ k → ∃ n, Run f s j t n s p t from this _ i le_rfl
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = p := by omega
    exact ⟨0,.refl ..⟩
  | succ k ih =>
    intro j hj
    by_cases e : j = p
    · subst j; exact ⟨0,.refl ..⟩
    obtain ⟨n,H⟩ := ih (move j (arrow p j)) (by
      by_cases l : j < p <;> simp [move,arrow,l,e] <;> omega)
    exact ⟨n+1,.cons (h j e) (by rw [Function.update_eq_self]; exact H)⟩

variable (T U : Machine)
abbrev Cell := Letter T.a × Fin 3
abbrev Tape := Cell T × Cell U
abbrev Label := Option (Bool × Bool × State T.q × State U.q)

def marked (c : Config T) (i : ℕ) : Cell T := (c.tape i, arrow c.pos i)
def pair (c : Config T) (v : Config U) (i : ℕ) : Tape T U := (marked T c i, marked U v i)

def race : Row (Label T U) (Tape T U)
  | none, (x,y) => .inr (some (true,false,T.start,U.start),((x.1,1),(y.1,1)),1)
  | some (true,true,s,r), (x,y) => .inr (some (false,false,s,r),((x.1,1),y),1)
  | some (false,true,s,r), (x,y) => .inr (some (true,false,s,r),(x,(y.1,1)),1)
  | some (true,false,s,r), (x,y) =>
    if s = 0 then .inl true else if x.2 = 1 then
      let j := pick T s x.1
      .inr (some (true,true,j.1,r),((j.2.1,j.2.2),y),j.2.2)
    else .inr (some (true,false,s,r),(x,y),x.2)
  | some (false,false,s,r), (x,y) =>
    if r = 0 then .inl false else if y.2 = 1 then
      let j := pick U r y.1
      .inr (some (false,true,s,j.1),(x,(j.2.1,j.2.2)),j.2.2)
    else .inr (some (false,false,s,r),(x,y),y.2)

theorem repair (c : Config T) (j : Instruction T.q T.a) :
    let t := Function.update (marked T c) c.pos (j.2.1,j.2.2)
    let q := move c.pos j.2.2
    Function.update t q ((t q).1,1) = marked T (execute T c j) := by
  intro t q
  funext i
  have hp : (execute T c j).pos = q := rfl
  have ht (l : ℕ) : (t l).1 = (execute T c j).tape l := by
    by_cases h : l = c.pos <;> simp [t,h,marked,execute,execute_value]
  by_cases e : i = q
  · subst i; simp [marked,hp,arrow,ht]
  rw [Function.update_of_ne e]
  apply Prod.ext (ht i)
  change (t i).2 = arrow (execute T c j).pos i
  rw [hp]
  by_cases h : i = c.pos
  · subst i
    simp only [t,Function.update_self]
    unfold arrow
    unfold q move at *
    split_ifs at * <;> apply Fin.ext <;> simp_all <;> omega
  unfold t
  rw [Function.update_of_ne h]
  change arrow c.pos i = arrow q i
  unfold arrow
  unfold q move at *
  split_ifs at * <;> first | rfl | omega

theorem tickT (h : deterministic T) (c c' : Config T) (v : Config U)
    (e : step T c c') (hs : c.state ≠ 0) (i : ℕ) :
    ∃ n, Run (race T U) (some (true,false,c.state,v.state)) i (pair T U c v) n
      (some (false,false,c'.state,v.state)) c'.pos (pair T U c' v) := by
  obtain ⟨n,H⟩ := seek (race T U) (some (true,false,c.state,v.state)) (pair T U c v) c.pos
    (by
      intro j hj
      have hne : arrow c.pos j ≠ 1 := by
        unfold arrow
        split <;> simp
      simp [race,pair,marked,hs,hne]) i
  rw [← pick_step T h _ _ e]
  let j := pick T c.state (c.tape c.pos)
  let q := move c.pos j.2.2
  let t := Function.update (marked T c) c.pos (j.2.1,j.2.2)
  let u := fun k => (t k,marked U v k)
  have first : Function.update (pair T U c v) c.pos
      ((j.2.1,j.2.2),marked U v c.pos) = u := by
    funext k
    by_cases hk : k = c.pos <;> simp [u,t,hk,pair]
  have last : Function.update u q (((t q).1,1),marked U v q) =
      pair T U (execute T c j) v := by
    have eq : Function.update t q ((t q).1,1) = marked T (execute T c j) := repair T c j
    funext k
    unfold pair
    rw [← eq]
    by_cases hk : k = q <;> simp [u,hk]
  refine ⟨n+2,H.trans ?_⟩
  refine .cons (r := some (true,true,j.1,v.state))
    (x := ((j.2.1,j.2.2),marked U v c.pos)) (d := j.2.2)
    (by simp [race,pair,marked,hs,arrow,j]) ?_
  rw [first]
  refine .cons (r := some (false,false,j.1,v.state))
    (x := (((t q).1,1),marked U v q)) (d := 1) rfl ?_
  change Run _ _ q (Function.update u q _) 0 _ _ _
  rw [last]; exact .refl ..


theorem tickU (h : deterministic U) (c c' : Config U) (v : Config T)
    (e : step U c c') (hs : c.state ≠ 0) (i : ℕ) :
    ∃ n, Run (race T U) (some (false,false,v.state,c.state)) i (pair T U v c) n
      (some (true,false,v.state,c'.state)) c'.pos (pair T U v c') := by
  obtain ⟨n,H⟩ := seek (race T U) (some (false,false,v.state,c.state)) (pair T U v c) c.pos
    (by
      intro j hj
      have hne : arrow c.pos j ≠ 1 := by
        unfold arrow
        split <;> simp
      simp [race,pair,marked,hs,hne]) i
  rw [← pick_step U h _ _ e]
  let j := pick U c.state (c.tape c.pos)
  let q := move c.pos j.2.2
  let t := Function.update (marked U c) c.pos (j.2.1,j.2.2)
  let u := fun k => (marked T v k,t k)
  have first : Function.update (pair T U v c) c.pos
      (marked T v c.pos,(j.2.1,j.2.2)) = u := by
    funext k
    by_cases hk : k = c.pos <;> simp [u,t,hk,pair]
  have last : Function.update u q (marked T v q,((t q).1,1)) =
      pair T U v (execute U c j) := by
    have eq : Function.update t q ((t q).1,1) = marked U (execute U c j) := repair U c j
    funext k
    unfold pair
    rw [← eq]
    by_cases hk : k = q <;> simp [u,hk]
  refine ⟨n+2,H.trans ?_⟩
  refine .cons (r := some (false,true,v.state,j.1))
    (x := (marked T v c.pos,(j.2.1,j.2.2))) (d := j.2.2)
    (by simp [race,pair,marked,hs,arrow,j]) ?_
  rw [first]
  refine .cons (r := some (true,false,v.state,j.1))
    (x := (marked T v q,((t q).1,1))) (d := 1) rfl ?_
  change Run _ _ q (Function.update u q _) 0 _ _ _
  rw [last]; exact .refl ..


def readBit (x : Option Bool) : Letter T.a :=
  match x with
  | none => 0
  | some false => 1
  | some true => 2
def readPair (x : Option Bool) : Tape T U := ((readBit T x,0),(readBit U x,0))

theorem beginRace (w : Word) :
    Run (race T U) none 0 (fun i => readPair T U w[i]?) 1
      (some (true,false,T.start,U.start)) 0 (pair T U (initial T w) (initial U w)) := by
  let x : Tape T U := ((readBit T w[0]?,1),(readBit U w[0]?,1))
  refine .cons (r := some (true,false,T.start,U.start)) (x := x) (d := 1) rfl ?_
  have he : Function.update (fun i => readPair T U w[i]?) 0 x =
      pair T U (initial T w) (initial U w) := by
    funext i
    by_cases hi : i = 0
    · subst i; rw [Function.update_self]; rfl
    rw [Function.update_of_ne hi]
    simp [pair,marked,initial,initial_value,arrow,hi,readPair,readBit]
    exact ⟨rfl,rfl⟩
  rw [he]; exact .refl ..

theorem finish (h : deterministic T) (g : deterministic U) {w r v}
    (e : branch T w r) (a : branch U w v) {n : ℕ}
    (done : (r n).state = 0 ∨ (v n).state = 0) :
    ∃ b m, Returns (race T U) none 0 (fun i => readPair T U w[i]?) m b ∧
      (if b then accepts T w else accepts U w) := by
  have loop (k i : ℕ) (hk : i+k = n) (p : ℕ) :
      ∃ b m, Returns (race T U) (some (true,false,(r i).state,(v i).state))
        p (pair T U (r i) (v i)) m b ∧ (if b then accepts T w else accepts U w) := by
    induction k generalizing i p
    all_goals
      by_cases hs : (r i).state = 0
      · exact ⟨true,0,⟨_,_,_,.refl ..,by simp [race,hs]⟩,⟨r,e,i,hs⟩⟩
      obtain ⟨l,H⟩ := tickT T U h _ _ (v i) (e.2 i) hs p
      by_cases hv : (v i).state = 0
      · exact ⟨false,l,⟨_,_,_,H,by simp [race,hv]⟩,⟨v,a,i,hv⟩⟩
    · subst n; exact False.elim (done.elim hs hv)
    obtain ⟨j,J⟩ := tickU T U g _ _ (r (i+1)) (a.2 i) hv (r (i+1)).pos
    rename_i k ih
    obtain ⟨b,m,R,B⟩ := ih (i+1) (by omega) (v (i+1)).pos
    exact ⟨b,_,(H.trans J).thenReturn R,B⟩
  obtain ⟨b,m,R,B⟩ := loop n 0 (by omega) 0
  rw [e.1,a.1] at R
  exact ⟨b,_,(beginRace T U w).thenReturn R,B⟩
end Race

theorem dovetail : dovetail_type := by
  rintro P ⟨T,h,H⟩ ⟨U,g,G⟩
  obtain ⟨M,d,L,_⟩ := compileControl (Race.race T U) none (Race.readPair T U)
  have ends (w : Word) :
      ∃ b : Bool, (b = true ↔ P w) ∧ ∃ m, ∀ r, branch M w r →
        (r m).state = if b then 0 else 1 := by
    obtain ⟨r,v,e,a,n,done⟩ :
        ∃ r v, branch T w r ∧ branch U w v ∧ ∃ n, (r n).state = 0 ∨ (v n).state = 0 := by
      by_cases hw : P w
      · obtain ⟨r,e,n,hn⟩ := (H w).mpr hw
        obtain ⟨v,a⟩ := branch_exists U w
        exact ⟨r,v,e,a,n,.inl hn⟩
      · obtain ⟨v,a,n,hn⟩ := (G w).mpr hw
        obtain ⟨r,e⟩ := branch_exists T w
        exact ⟨r,v,e,a,n,.inr hn⟩
    obtain ⟨b,m,R,B⟩ := Race.finish T U h g e a done
    refine ⟨b,?_,m+1,L w m b R⟩
    cases b
    · simp [(G w).mp B]
    · simp [(H w).mp B]
  refine ⟨M,d,?_,?_⟩
  · intro w r hr
    obtain ⟨b,_,m,j⟩ := ends w
    refine ⟨m,?_⟩
    unfold halting_value
    rw [j r hr]
    cases b <;> simp
  · intro w
    obtain ⟨b,hb,m,j⟩ := ends w
    rw [← hb]
    constructor
    · rintro ⟨r,e,n,hn⟩
      have hm := j r e
      cases b
      · have h1 : (r m).state = 1 := hm
        have eq : (r m).state = (r n).state := by
          rcases le_total n m with l|l
          · rw [later M e (.inl hn) l]
          · rw [later M e (.inr h1) l]
        rw [h1,hn] at eq
        exact absurd eq one_ne_zero
      · rfl
    · rintro rfl
      obtain ⟨r,e⟩ := branch_exists M w
      exact ⟨r,e,m,j r e⟩

theorem insertRun (pre post : Word) (b : Bool) :
    Run insertBit (some b) pre.length (fun i => (pre ++ post)[i]?)
      (post.length+1) none (pre.length + post.length + 1) (fun i => (pre ++ b :: post)[i]?) := by
  have update (u v : Word) (x : Bool) :
      Function.update (fun i => (u ++ v)[i]?) u.length (some x) =
        (fun i => (u ++ x :: v.tail)[i]?) := by
    funext i
    by_cases hi : i = u.length
    · simp [hi]
    rw [Function.update_of_ne hi]
    by_cases l : i < u.length
    · rw [List.getElem?_append_left l,List.getElem?_append_left l]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)]
    obtain ⟨n,hn⟩ : ∃ n, i - u.length = n+1 := ⟨i-u.length-1,by omega⟩
    rw [hn]
    cases v <;> simp
  induction post generalizing pre b with
  | nil =>
    refine .cons (r := none) (x := some b) (d := 2) (by simp [insertBit]) ?_
    rw [update]; exact .refl ..
  | cons y v ih =>
    refine .cons (r := some y) (x := some b) (d := 2) (by simp [insertBit]) ?_
    rw [update]
    have H := ih (pre ++ [b]) y
    simp only [List.length_append,List.length_singleton,List.append_assoc,
      List.cons_append,List.nil_append] at H
    rw [List.length_cons,show pre.length + (v.length + 1) + 1 =
      pre.length + 1 + v.length + 1 by omega]
    exact H

theorem renumberField : renumberField_type := by
  intro pre rest j w v
  have h : fieldBits (j+1) = true :: fieldBits j := by
    simp [fieldBits,List.replicate_succ]
  simpa [w,v,h,List.append_assoc, Nat.add_assoc] using insertRun pre (fieldBits j ++ rest) true

theorem tablePass : tablePass_type := by
  intro A B op a b n t f u
  constructor
  · have H := scanRun (fun x : Bool × A × B => x.1)
      (fun x => (x.1,x.2.1,op x.2.1 x.2.2)) 0 n t (by simp [t])
    rw [Nat.zero_add] at H
    convert H using 1
    funext i
    by_cases h : i < n <;> simp [u,t,h]
  · simp [f,u,scan]

theorem loopRun : loopRun_type := by
  intro S A f s p t cost N
  induction N with
  | zero => intro; simp; exact .refl ..
  | succ n ih =>
    intro h
    obtain ⟨z,H,e⟩ := h n (by omega)
    rw [Finset.sum_range_succ]
    apply (ih fun i hi => h i (by omega)).trans
    have J := H.lift (restart f s) id (by intros; simp [restart, *])
    apply J.trans (m := 1)
    refine .cons (r := s) (x := t (n+1) (p (n+1))) (d := 1)
      (by simp [restart,e]) ?_
    rw [Function.update_eq_self]; exact .refl ..

namespace Binary
variable {S A : Type} {q a : ℕ} (E : S ≃ Fin q) (D : A ≃ Fin a)
    (f : Bool → Row S A) (s : S) (read : Option Bool → A)

def instr (j : State q) (x : Letter a) (b : Bool) : Instruction q a :=
  emit E D x (f b (decode E 2 (fun _ => s) j) (decode D 3 (input read) x))

abbrev machine : Machine :=
  ⟨q,a,number E 2 s,fun j x =>
    [instr E D f s read j x false,instr E D f s read j x true]⟩

local notation "M" => machine E D f s read

def advance (c : Config M) (b : Bool) : Config M :=
  execute M c (if c.state = 0 ∨ c.state = 1 then (c.state,c.tape c.pos,1)
    else instr E D f s read c.state (c.tape c.pos) b)

theorem choices (c v : Config M) :
    step M c v ↔ ∃ b, advance E D f s read c b = v := by
  by_cases h : c.state = 0 ∨ c.state = 1
  · simp only [step,step_value,instructions_value,advance,ite_eq_left h,
      List.mem_singleton,exists_eq_left,exists_const,execute]
  simp only [step,step_value,instructions_value,advance,ite_eq_right h,machine,
    List.mem_cons,List.not_mem_nil,or_false,Bool.exists_bool]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases hj with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (e|e)
    · exact ⟨_,.inl rfl,e⟩
    · exact ⟨_,.inr rfl,e⟩

theorem matchesRun (w : Word) (σ : ℕ → Bool) (r : ℕ → Config M)
    (init : r 0 = initial M w)
    (hr : ∀ n, advance E D f s read (r n) (σ n) = r (n+1)) :
    Matches f s read M w σ r := by
  have next (n z p) (u : ℕ → A) (hs : (r n).state = number E 2 z) (hp : (r n).pos = p)
      (ht : ∀ j, decode D 3 (input read) ((r n).tape j) = u j) :
      r (n+1) = execute M (r n) (emit E D ((r n).tape p) (f (σ n) z (u p))) := by
    rw [← hr]
    unfold advance instr
    rw [hs,hp,ite_eq_right (live E z),decode_number,ht]
  intro n z p u h
  have sim : (r n).state = number E 2 z ∧ (r n).pos = p ∧
      ∀ j, decode D 3 (input read) ((r n).tape j) = u j := by
    induction h with
    | start =>
      rw [init]
      refine ⟨rfl,rfl,fun j => ?_⟩
      simp only [initial,initial_value]
      cases w[j]? with
      | none => rfl
      | some b => cases b <;> rfl
    | @next n y p t z x d _ e ih =>
      obtain ⟨hs,hp,ht⟩ := ih
      rw [next n y p t hs hp ht,e]
      refine ⟨rfl,?_,?_⟩
      · simp only [execute,execute_value,hp,emit,move]
      · intro j
        by_cases hj : j = p <;> simp [execute,execute_value,hp,emit,hj,ht]
  obtain ⟨hs,hp,ht⟩ := sim
  constructor
  · rw [hs]; exact not_or.mp (live E z)
  · intro b e
    rw [next n z p u hs hp ht,e]; rfl

end Binary

theorem compileBinary : compileBinary_type := by
  intro S A _ _ f s read
  let E := Fintype.equivFin S
  let D := Fintype.equivFin A
  let T := Binary.machine E D f s read
  refine ⟨T,fun w => ⟨?_,?_⟩⟩
  · intro σ
    let r := Nat.rec (motive := fun _ => Config T) (initial T w)
      (fun n c => Binary.advance E D f s read c (σ n))
    exact ⟨r,⟨rfl,fun n => (Binary.choices E D f s read _ _).mpr ⟨σ n,rfl⟩⟩,
      Binary.matchesRun E D f s read w σ r rfl (fun _ => rfl)⟩
  · intro r hr
    choose σ h using fun n => (Binary.choices E D f s read _ _).mp (hr.2 n)
    exact ⟨σ,Binary.matchesRun E D f s read w σ r hr.1 h⟩

end JointFoundations.FND03
