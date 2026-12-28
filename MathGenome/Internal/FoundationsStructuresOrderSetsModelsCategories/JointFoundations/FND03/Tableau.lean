import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Effective
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tableau

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.Tableau
namespace JointFoundations.FND03
namespace Tableau
/-!
The same tuple sort indexes times and cells. First decode total, single-valued
tables on an initial interval. Then interpret the FO sentence via an increasing
enumeration of the tuple sort. Finally generate its exact prefix code using
primitive recursion on the machine word.
-/
open Effective Primrec

variable {T : Machine} {k n : ℕ} {M : Type}

structure Tables (T : Machine) (X : Type) where
  Q : X → State T.q → Prop
  H : X → X → Prop
  S : X → X → Letter T.a → Prop
  I : X → Letter T.a → Prop

def one {α : Type} (P : α → Prop) := ∃ i, ∀ j, P j ↔ i = j

def move (d : Fin 3) (p q : Index n) :=
  q.val = if d = 0 then p.val - 1 else if d = 1 then p.val else p.val + 1

def Valid (D : Tables T (Index n)) :=
  (∀ t, one (D.Q t)) ∧ (∀ t, one (D.H t)) ∧ (∀ t p, one (D.S t p)) ∧
  (D.Q 0 T.start ∧ D.H 0 0 ∧ ∀ p a, D.S 0 p a ↔ D.I p a) ∧
  D.Q (Fin.last n) 0 ∧
  ∀ t : Fin n, ∀ p q j a,
    D.Q t.castSucc j → D.H t.castSucc p → D.S t.castSucc p a → D.H t.succ q →
    ∃ i ∈ instructions T j a, D.Q t.succ i.1 ∧ D.S t.succ p i.2.1 ∧ move i.2.2 p q ∧
      ∀ u, u ≠ p → ∀ b, D.S t.castSucc u b ↔ D.S t.succ u b

def Fits (D : Tables T (Index n)) (r : Index n → Config T) :=
  (∀ t j, D.Q t j ↔ (r t).state = j) ∧
  (∀ t p, D.H t p ↔ (r t).pos = p.val) ∧
  ∀ t p a, D.S t p a ↔ (r t).tape p.val = a

theorem extractPath (D : Tables T (Index n)) (tail : ℕ → Letter T.a) :
    Valid D → ∃ w r, (∀ p : Index n, ∀ a, D.I p a ↔ w p.val = a) ∧
      Path T w r ∧ Fits D r ∧ (∀ i, n < i → w i = tail i) := by
  · rintro ⟨hQ,hH,hS,⟨hj,hp,hw⟩,hf,hs⟩
    unfold one at hQ hH hS
    choose J hJ using hQ
    choose P hP using hH
    choose A hA using hS
    let tape (t : Index n) (p : ℕ) : Letter T.a := if h : p < n+1 then A t ⟨p,h⟩ else tail p
    let r (t : Index n) : Config T := ⟨J t, (P t).val, tape t⟩
    have get (t p : Index n) : tape t p.val = A t p := dite_eq_left p.isLt
    refine ⟨tape 0,r,fun p a => (hw p a).symm.trans ((hA 0 p a).trans (by rw [get])),
      ⟨?_,(hJ _ _).mp hf,fun t => Nat.le_of_lt_succ (P t).isLt,?_⟩,
      ⟨hJ,fun t p => (hP t p).trans Fin.val_inj.symm, fun t p a => ?_⟩,fun i hi => dite_eq_right (by omega)⟩
    · simp only [r,(hJ _ _).mp hj,(hP _ _).mp hp,Fin.val_zero]
    · intro t
      obtain ⟨i,hi,hiJ,hiA,hiP,hcopy⟩ := hs t (P t.castSucc) (P t.succ) _ _
        ((hJ _ _).mpr rfl) ((hP _ _).mpr rfl) ((hA _ _ _).mpr rfl) ((hP _ _).mpr rfl)
      refine ⟨i,by simpa only [r,get] using hi,?_⟩
      simp only [r,execute_value]
      rw [(hJ _ _).mp hiJ, show (P t.succ).val = _ from hiP]
      congr 1
      funext u
      split
      · next h => subst u; rw [get,(hA _ _ _).mp hiA]
      · next h =>
        by_cases hu : u < n+1
        · let v : Index n := ⟨u,hu⟩
          change tape _ v.val = tape _ v.val
          rw [get,get]
          exact ((hA _ _ _).mp ((hcopy v (fun e => h (congrArg Fin.val e)) _).mp
            ((hA _ _ _).mpr rfl))).symm
        · simp only [tape,hu,↓reduceDIte]
    · simp only [r,get,hA]

theorem valid_iff (D : Tables T (Index n)) :
    Valid D ↔ ∃ w r, (∀ p : Index n, ∀ a, D.I p a ↔ w p.val = a) ∧
      Path T w r ∧ Fits D r := by
  constructor
  · intro h
    obtain ⟨w,r,g,u,v,_⟩ := extractPath D (fun _ => 0) h
    exact ⟨w,r,g,u,v⟩
  · rintro ⟨w,r,hw,⟨h0,hf,hb,hs⟩,hQ,hH,hS⟩
    refine ⟨fun t => ⟨_,hQ t⟩,fun t => ⟨⟨_,Nat.lt_succ_of_le (hb t)⟩,
      fun p => (hH t p).trans ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩⟩,fun t p => ⟨_,hS t p⟩,?_,(hQ _ _).mpr hf,?_⟩
    · simp only [hQ,hH,hS,hw,h0,Fin.val_zero]; simp
    · intro t p q j a hj hp ha hq
      obtain ⟨i,hi,he⟩ := hs t
      have ep := (hH _ _).mp hp
      rw [(hQ _ _).mp hj,ep,(hS _ _ _).mp ha] at hi
      refine ⟨i,hi,(hQ _ _).mpr (by rw [← he]; rfl),(hS _ _ _).mpr ?_,?_,?_⟩
      · simp [← he,execute_value,ep]
      · have eq := (hH _ _).mp hq
        rw [← he] at eq
        simpa only [move,execute_value,ep] using eq.symm
      · intro u hu b
        simp [hS,← he,execute_value,ep,show u.val ≠ p.val from fun h => hu (Fin.ext h)]

abbrev F (T : Machine) (k m : ℕ) := (lang T k).BoundedFormula Empty m
abbrev V (k m : ℕ) := Fin k → Fin m
variable {m l : ℕ}

def neg (p : F T k m) : F T k m := .imp p .falsum
def both (p q : F T k m) := neg (.imp p (neg q))
def iffF (p q : F T k m) := both (.imp p q) (.imp q p)
def bit (b : Bool) : F T k m := if b then neg .falsum else .falsum
def every {α : Type} (xs : List α) (f : α → F T k m) :=
  xs.foldr (fun i p => both (f i) p) (neg .falsum)
def someF {α : Type} (xs : List α) (f : α → F T k m) :=
  neg (every xs fun i => neg (f i))
def each (f : Fin l → F T k m) := every (List.finRange l) f
def single (f : Fin l → F T k m) := someF (List.finRange l) fun i =>
  each fun j => iffF (f j) (bit (decide (i = j)))

def block : (l : ℕ) → F T k (m+l) → F T k m
  | 0, p => p
  | l+1, p => block l (.all p)

def atom (R : Sym T k l) (x : V l m) : F T k m :=
  .rel R fun i => .var (.inr (x i))
def eqF (i j : Fin m) : F T k m := .equal (.var (.inr i)) (.var (.inr j))
def less (i j : Fin m) : F T k m := atom .lt ![i,j]

def same (x y : V k m) : F T k m := each fun i => eqF (x i) (y i)
def lexF (x y : V k m) : F T k m :=
  someF (List.finRange k) fun i => both
    (each fun j => .imp (bit (decide (j < i))) (eqF (x j) (y j))) (less (x i) (y i))

def up (x : V k m) : V k (m+k) := Fin.castAdd k ∘ x
def newV : V k (m+k) := Fin.natAdd m
def fstF (x : V k m) : F T k m := block k (neg (lexF newV (up x)))
def lastF (x : V k m) : F T k m := block k (neg (lexF (up x) newV))
def nextF (x y : V k m) : F T k m := both (lexF x y)
  (block k (neg (both (lexF (up x) newV) (lexF newV (up y)))))
def motion (d : Fin 3) (x y : V k m) : F T k m :=
  if d = 0 then neg (both (neg (nextF y x)) (neg (both (fstF x) (same x y))))
  else if d = 1 then same x y else nextF x y

def orderF (T : Machine) (k : ℕ) : F T k 0 :=
  .all (.all (.all (both (.imp (neg (less 0 1)) (.imp (neg (less 1 0)) (eqF 0 1)))
    (both (neg (less 0 0)) (.imp (less 0 1) (.imp (less 1 2) (less 0 2)))))))

section
variable [(lang T k).Structure M] {v : Empty → M} {xs : Fin m → M} {p q : F T k m}
open BoundedFormula
theorem rNeg : (neg p).Realize v xs ↔ ¬p.Realize v xs := Iff.rfl
theorem rBoth : (both p q).Realize v xs ↔ p.Realize v xs ∧ q.Realize v xs := by
  simp [both,rNeg,realize_imp]
theorem rIff : (iffF p q).Realize v xs ↔ (p.Realize v xs ↔ q.Realize v xs) := by
  rw [iffF,rBoth,realize_imp,realize_imp]; exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
theorem rBit {b} : (bit (T := T) (k := k) b).Realize v xs ↔ b = true := by
  cases b
  · exact iff_of_false id Bool.false_ne_true
  · exact iff_of_true (fun h => h) rfl
theorem rEvery {α : Type} {is : List α} {f : α → F T k m} :
    (every is f).Realize v xs ↔ ∀ i ∈ is, (f i).Realize v xs := by
  induction is with
  | nil => exact iff_of_true (fun h => h) (by simp)
  | cons i is ih =>
    change (both (f i) (every is f)).Realize v xs ↔ _
    simp only [rBoth,ih,List.forall_mem_cons]
theorem rSome {α : Type} {is : List α} {f : α → F T k m} :
    (someF is f).Realize v xs ↔ ∃ i ∈ is, (f i).Realize v xs := by
  simp [someF,rNeg,rEvery]
theorem rEach {f : Fin l → F T k m} :
    (each f).Realize v xs ↔ ∀ i, (f i).Realize v xs := by simp [each,rEvery]
theorem rSingle {f : Fin l → F T k m} :
    (single f).Realize v xs ↔ ∃ i, ∀ j, (f j).Realize v xs ↔ i = j := by
  simp [single,rSome,rEach,rIff,rBit]

theorem rBlock {p : F T k (m+l)} :
    (block l p).Realize v xs ↔ ∀ y : Fin l → M, p.Realize v (Fin.append xs y) := by
  induction l with
  | zero =>
    have h (y : Fin 0 → M) : Fin.append xs y = xs := by
      funext i
      exact Fin.append_left xs y i
    simp [block,h]
  | succ l ih =>
    rw [block,ih]
    simp only [realize_all]
    constructor
    · intro h y
      simpa only [Fin.append_snoc,Fin.snoc_init_self] using
        (show p.Realize v (Fin.append xs (Fin.snoc (Fin.init y) (y (Fin.last l)))) by
          rw [Fin.append_snoc]; exact h _ _)
    · intro h y a
      rw [← Fin.append_snoc]
      exact h _

theorem rLess {i j : Fin m} : (less (T := T) (k := k) i j).Realize v xs ↔
    before T k (xs i) (xs j) := by
  change holds (Sym.lt (T := T) (k := k)) (xs ∘ ![i,j]) ↔ _
  unfold before
  rw [show xs ∘ ![i,j] = ![xs i,xs j] by funext a; fin_cases a <;> rfl]
theorem rEq {i j : Fin m} : (eqF (T := T) (k := k) i j).Realize v xs ↔ xs i = xs j := Iff.rfl

theorem rOrder [Nonempty M] : (orderF T k).Realize v (Fin.elim0 : Fin 0 → M) ↔
    Ordered (M := M) T k := by
  simp only [orderF,realize_all,rBoth,rNeg,realize_imp,rLess,rEq]
  change (∀ a b c : M, (¬before T k a b → ¬before T k b a → a = b) ∧
    ¬before T k a a ∧ (before T k a b → before T k b c → before T k a c)) ↔ _
  exact ⟨fun h => { trichotomous := fun a b => (h a b a).1
                    irrefl := fun a => (h a a a).2.1
                    trans := fun a b c => (h a b c).2.2 },
    fun h a b c => ⟨h.trichotomous a b,h.irrefl a,h.trans a b c⟩⟩
end

section
variable [(lang T k).Structure M] {v : Empty → M} {xs : Fin m → M}
  (e : Index n ≃ (Fin k → M)) (he : Sorted T e) {x y : V k m}

def readV (xs : Fin m → M) (x : V k m) := e.symm (xs ∘ x)
theorem rNew {i : Index n} : readV e (Fin.append xs (e i)) newV = i := by
  unfold readV newV
  rw [show Fin.append xs (e i) ∘ Fin.natAdd m = e i from funext (Fin.append_right xs _)]
  exact e.symm_apply_apply _
theorem rUp {i : Index n} : readV e (Fin.append xs (e i)) (up x) = readV e xs x := by
  simp [readV,up,Function.comp_def]
theorem rBlockE {p : F T k (m+k)} :
    (block k p).Realize v xs ↔ ∀ i, p.Realize v (Fin.append xs (e i)) :=
  rBlock.trans e.forall_congr_right.symm
theorem rSame : (same (T := T) x y).Realize v xs ↔ readV e xs x = readV e xs y := by
  simp only [same,rEach,rEq,readV,Equiv.apply_eq_iff_eq,funext_iff,Function.comp_apply]

include he
theorem rLex : (lexF (T := T) x y).Realize v xs ↔ readV e xs x < readV e xs y := by
  rw [← he]
  simp only [lexF,rSome,List.mem_finRange,true_and,rBoth,rEach,BoundedFormula.realize_imp,
    rBit,decide_eq_true_eq,rEq,rLess,readV,Equiv.apply_symm_apply,Pi.Lex,Function.comp_apply]
theorem rFst : (fstF (T := T) x).Realize v xs ↔ readV e xs x = 0 := by
  simp only [fstF,rBlockE e,rNeg,rLex e he,rNew,rUp,Fin.lt_def,← Fin.val_inj,Fin.val_zero]
  exact ⟨fun h => by have := h 0; rw [Fin.val_zero] at this; omega,fun h i => by omega⟩
theorem rLast : (lastF (T := T) x).Realize v xs ↔ readV e xs x = Fin.last n := by
  simp only [lastF,rBlockE e,rNeg,rLex e he,rNew,rUp,Fin.lt_def,← Fin.val_inj,Fin.val_last]
  exact ⟨fun h => by have := h (Fin.last n); rw [Fin.val_last] at this; omega,fun h i => by omega⟩
theorem rNext : (nextF (T := T) x y).Realize v xs ↔
    (readV e xs y).val = (readV e xs x).val + 1 := by
  simp only [nextF,rBoth,rLex e he,rBlockE e,rNeg,rNew,rUp,Fin.lt_def]
  constructor
  · rintro ⟨h,g⟩
    have := g ⟨(readV e xs x).val + 1,by omega⟩
    dsimp only at this
    omega
  · intro h
    exact ⟨by omega,fun i => by omega⟩
theorem rMotion {d} : (motion (T := T) d x y).Realize v xs ↔
    move d (readV e xs x) (readV e xs y) := by
  unfold motion move
  split
  · simp only [rNeg,rBoth,rNext e he,rSame e,rFst e he,← Fin.val_inj,Fin.val_zero]; omega
  · split
    · rw [rSame e,← Fin.val_inj]; omega
    · exact rNext e he
end

def Q (x : V k m) (j : State T.q) : F T k m := atom (.state j) x
def H (x y : V k m) : F T k m := atom .head (Fin.append x y)
def S (x y : V k m) (a : Letter T.a) : F T k m := atom (.cell a) (Fin.append x y)
def I (blank : Bool) (x : V k m) (a : Letter T.a) : F T k m :=
  if blank then bit (decide (a = 0)) else atom (.input a) x

def update (x y p q : V k m) (i : Instruction T.q T.a) : F T k m :=
  both (Q y i.1) (both (S y p i.2.1) (both (motion i.2.2 p q)
    (block k (.imp (neg (same newV (up p)))
      (each fun b => iffF (S (up x) newV b) (S (up y) newV b))))))

def transition (T : Machine) (x y p q : V k m) : F T k m :=
  each fun j => each fun a =>
    .imp (Q x j) (.imp (H x p) (.imp (S x p a) (.imp (H y q)
      (someF (instructions T j a) (update x y p q)))))

def rules (T : Machine) (k : ℕ) : F T k 0 :=
  block k (block k (.imp (nextF (up newV) newV)
    (block k (block k (transition T (up (up (up newV))) (up (up newV)) (up newV) newV)))))

def uniqueF (T : Machine) (k : ℕ) : F T k 0 :=
  both (block k (single (Q newV)))
    (both (block k (neg (block k (neg (block k (iffF
      (H (up (up newV)) newV) (same (up newV) newV)))))))
      (block k (block k (single (S (up newV) newV)))))

def ends (T : Machine) (k : ℕ) (b : Bool) : F T k 0 :=
  both (block k (.imp (fstF newV)
    (both (Q newV T.start) (both (block k (.imp (fstF newV) (H (up newV) newV)))
      (block k (each fun a => iffF (S (up newV) newV a) (I b newV a)))))))
    (block k (.imp (lastF newV) (Q newV 0)))

def sentence (T : Machine) (k : ℕ) (b : Bool) : (lang T k).Sentence :=
  both (orderF T k) (both (uniqueF T k) (both (ends T k b) (rules T k)))

section
variable [(lang T k).Structure M] {v : Empty → M} {xs : Fin m → M}
  (e : Index n ≃ (Fin k → M)) (he : Sorted T e) {x y : V k m}
  (b : Bool)
def dataOf (T : Machine) {M : Type} [(lang T k).Structure M]
    (e : Index n ≃ (Fin k → M)) (b : Bool) : Tables T (Index n) where
  Q t j := holds (Sym.state (T := T) (k := k) j) (e t)
  H t p := holds (Sym.head (T := T) (k := k)) (Fin.append (e t) (e p))
  S t p a := holds (Sym.cell (T := T) (k := k) a) (Fin.append (e t) (e p))
  I p a := if b then a = 0 else holds (Sym.input (T := T) (k := k) a) (e p)

theorem compose (x y : V k m) (xs : Fin m → M) :
    xs ∘ Fin.append x y = Fin.append (xs ∘ x) (xs ∘ y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
theorem rQ {j} : (Q (T := T) x j).Realize v xs ↔ (dataOf T e b).Q (readV e xs x) j := by
  simp only [dataOf,readV,Equiv.apply_symm_apply]; rfl
theorem rH : (H (T := T) x y).Realize v xs ↔
    (dataOf T e b).H (readV e xs x) (readV e xs y) := by
  simp only [dataOf,readV,Equiv.apply_symm_apply,← compose]; rfl
theorem rS {a} : (S (T := T) x y a).Realize v xs ↔
    (dataOf T e b).S (readV e xs x) (readV e xs y) a := by
  simp only [dataOf,readV,Equiv.apply_symm_apply,← compose]; rfl
theorem rI {a} : (I (T := T) b x a).Realize v xs ↔ (dataOf T e b).I (readV e xs x) a := by
  cases b <;> simp only [I,dataOf,readV,Equiv.apply_symm_apply,Bool.false_eq_true,
    ↓reduceIte,rBit,decide_eq_true_eq]
  rfl

theorem consecutive (P : Index n → Index n → Prop) :
    (∀ x y : Index n, y.val = x.val + 1 → P x y) ↔ ∀ i : Fin n, P i.castSucc i.succ := by
  refine ⟨fun h i => h _ _ rfl,fun h x y hy => ?_⟩
  let i : Fin n := ⟨x.val,by omega⟩
  have ey : y = i.succ := Fin.ext hy
  rw [ey]
  exact h i

set_option maxHeartbeats 1000000 in
theorem correct : Correct T k b (sentence T k b) := by
  constructor
  · intro N inst _ _
    exact fun h => rOrder.mp (rBoth.mp h).1
  intro N inst _ _ ho l f hf
  unfold Sentence.Realize Formula.Realize sentence
  rw [show (default : Fin 0 → N) = Fin.elim0 from Subsingleton.elim _ _]
  rw [rBoth,rOrder,and_iff_right ho]
  change _ ↔ ∃ w r, (∀ p : Index l, ∀ a, (dataOf T f b).I p a ↔ w p.val = a) ∧
    Path T w r ∧ Fits (dataOf T f b) r
  rw [← valid_iff]
  simp only [uniqueF,ends,rules,transition,update,rBoth,rNeg,rBlockE f,rIff,rSingle,
    rQ f b,rS f b,rH f b,rI f,rEach,rSome,BoundedFormula.realize_imp,
    rFst f hf,rLast f hf,rNext f hf,rMotion f hf,rSame f,rNew,rUp,not_forall,
    not_exists,not_not,forall_eq,consecutive,Valid,one,ne_eq,and_assoc]
end

theorem enumerateOrder [LinearOrder M] [Fintype M] (h : Fintype.card M ^ k = n+1) :
    ∃ e : Index n ≃ (Fin k → M), ∀ i j, Pi.Lex (· < ·) (· < ·) (e i) (e j) ↔ i < j := by
  let f := Fintype.orderIsoFinOfCardEq (Lex (Fin k → M)) (k := n+1)
    (by rw [Fintype.card_congr ofLex,Fintype.card_fun,Fintype.card_fin,h])
  exact ⟨f.toEquiv.trans ofLex,fun i j => f.lt_iff_lt⟩

theorem sortedExists [Fintype M] [Nonempty M] [(lang T k).Structure M]
    (h : Ordered (M := M) T k) : ∃ n, ∃ e : Index n ≃ (Fin k → M), Sorted T e := by
  classical
  have : IsStrictTotalOrder M (before T k) := h
  let := linearOrderOfSTO (before (M := M) T k)
  have hp := pow_pos (Fintype.card_pos (α := M)) k
  exact ⟨_,enumerateOrder (M := M) (k := k) (Nat.sub_add_cancel hp).symm⟩

@[instance_reducible] def model [LinearOrder M] (e : Index n ≃ (Fin k → M)) (r : Index n → Config T) :
    (lang T k).Structure M where
  RelMap := fun {l} (R : Sym T k l) =>
    match R with
    | .lt => fun x => x 0 < x 1
    | .state j => fun x => (r (e.symm x)).state = j
    | .input a => fun x => (r 0).tape (e.symm x).val = a
    | .head => fun x => (r (e.symm (x ∘ Fin.castAdd k))).pos = (e.symm (x ∘ Fin.natAdd k)).val
    | .cell a => fun x => (r (e.symm (x ∘ Fin.castAdd k))).tape (e.symm (x ∘ Fin.natAdd k)).val = a

theorem displayed [LinearOrder M] (e : Index n ≃ (Fin k → M)) (r : Index n → Config T) :
    letI := model e r
    Displays e r := by
  have left (x y : Fin k → M) : Fin.append x y ∘ Fin.castAdd k = x :=
    funext (Fin.append_left _ _)
  have right (x y : Fin k → M) : Fin.append x y ∘ Fin.natAdd k = y :=
    funext (Fin.append_right _ _)
  refine ⟨fun t j => ?_,fun t p => ?_,fun t p a => ?_⟩
  · change (r (e.symm (e t))).state = j ↔ _
    rw [Equiv.symm_apply_apply]
  · let z := Fin.append (e t) (e p)
    change (r (e.symm (z ∘ Fin.castAdd k))).pos = (e.symm (z ∘ Fin.natAdd k)).val ↔ _
    simp only [z,left,right,Equiv.symm_apply_apply]
  · let z := Fin.append (e t) (e p)
    change (r (e.symm (z ∘ Fin.castAdd k))).tape (e.symm (z ∘ Fin.natAdd k)).val = a ↔ _
    simp only [z,left,right,Equiv.symm_apply_apply]

/-- The unrepresented part of any prescribed tape is carried unchanged. -/
theorem fixedTape [Finite M] [Nonempty M] [(lang T k).Structure M]
    (ho : Ordered (M := M) T k) (e : Index n ≃ (Fin k → M)) (he : Sorted T e)
    (b : Bool) (w : ℕ → Letter T.a) (hw : Prescribed (T := T) b e w) :
    Sentence.Realize M (sentence T k b) ↔ ∃ r, Path T w r ∧ Displays e r := by
  rw [(correct b).2 M ho e he]
  constructor
  · intro h
    have hv := (valid_iff (dataOf T e b)).mpr h
    obtain ⟨v,r,hv,hr,hd,hz⟩ := extractPath _ w hv
    have eq : v = w := by
      funext i
      by_cases hi : i < n+1
      · exact (hv ⟨i,hi⟩ _).mp ((hw ⟨i,hi⟩ _).mpr rfl)
      · exact hz i (by omega)
    exact ⟨r,eq ▸ hr,hd⟩
  · rintro ⟨r,hr,hd⟩
    exact ⟨w,r,hw,hr,hd⟩

theorem inputModel [LinearOrder M] [Finite M] [Nonempty M]
    (e : Index n ≃ (Fin k → M)) (he : ∀ i j, Pi.Lex (· < ·) (· < ·) (e i) (e j) ↔ i < j)
    (w : ℕ → Letter T.a) (r : Index n → Config T) (hr : Path T w r) :
    letI := model e r
    Prescribed (T := T) false e w ∧ Sentence.Realize M (sentence T k false) := by
  let inst := model e r
  have ho : Ordered (M := M) T k := inferInstanceAs (IsStrictTotalOrder M (· < ·))
  have hw : Prescribed (T := T) false e w := by
    intro i a
    change (r 0).tape (e.symm (e i)).val = a ↔ _
    rw [hr.1,Equiv.symm_apply_apply]
  exact ⟨hw,(fixedTape ho e he false w hw).mpr ⟨r,hr,displayed e r⟩⟩

theorem acceptStay (c : Config T) (h : c.state = 0) : step T c c := by
  have hi : (c.state,c.tape c.pos,(1 : Fin 3)) ∈ instructions T c.state (c.tape c.pos) := by
    simp [instructions,instructions_value,h]
  have g : step T c (execute T c (c.state,c.tape c.pos,1)) := ⟨_,hi,rfl⟩
  rwa [step_absorbing T c _ (.inl h) g] at g

theorem padded (h : accepts T []) : ∃ t, ∀ n ≥ t, ∃ r : Index n → Config T,
    Path T (fun _ => 0) r := by
  obtain ⟨r,⟨h0,hs⟩,t,ht⟩ := h
  have hb (i : ℕ) : (r i).pos ≤ i := by
    induction i with
    | zero => rw [h0]; exact Nat.le_refl _
    | succ i ih =>
      obtain ⟨u,_,hu⟩ := hs i
      rw [← hu]
      simp only [execute_value]
      split_ifs <;> omega
  have ha (i : ℕ) (hi : t ≤ i) : (r i).state = 0 := by
    induction i,hi using Nat.le_induction with
    | base => exact ht
    | succ i _ ih => rw [step_absorbing T _ _ (.inl ih) (hs i),ih]
  exact ⟨t,fun n hn => ⟨fun i => r i.val,h0,ha n hn,
    fun i => le_trans (hb i.val) (Nat.le_of_lt_succ i.isLt),fun i => hs i.val⟩⟩

theorem blankAccept (r : Index n → Config T) (h : Path T (fun _ => 0) r) : accepts T [] := by
  let f (i : ℕ) : Index n := ⟨min i n,by omega⟩
  have last (i) (hi : n ≤ i) : f i = Fin.last n := Fin.ext (min_eq_right hi)
  refine ⟨fun i => r (f i),⟨?_,?_⟩,n,?_⟩
  · change r (f 0) = _
    rw [show f 0 = 0 from Fin.ext (Nat.zero_min n)]
    exact h.1
  · intro i
    change step T (r (f i)) (r (f (i+1)))
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      rw [show f i = j.castSucc from Fin.ext (min_eq_left hi.le),
        show f (i+1) = j.succ from Fin.ext (min_eq_left hi)]
      exact h.2.2.2 j
    · rw [last i (by omega),last (i+1) (by omega)]
      exact acceptStay _ h.2.1
  · change (r (f n)).state = 0
    rw [last n le_rfl]
    exact h.2.1

theorem finiteBlank (T : Machine) (hk : 0 < k) :
    accepts T [] ↔ ∃ n, ∃ _ : (lang T k).Structure (Index n),
      Sentence.Realize (Index n) (sentence T k true) := by
  have hc := correct (T := T) (k := k) true
  constructor
  · intro h
    obtain ⟨t,ht⟩ := padded h
    have hp := Nat.le_self_pow hk.ne' (t+1)
    let l := (t+1)^k - 1
    obtain ⟨r,hr⟩ := ht l (by unfold l; omega)
    obtain ⟨e,he⟩ := enumerateOrder (M := Index t) (k := k) (n := l)
      (by unfold Index l; rw [Fintype.card_fin]; omega)
    let := model e r
    have ho : Ordered (M := Index t) T k :=
      inferInstanceAs (IsStrictTotalOrder (Index t) (· < ·))
    refine ⟨t,model e r,(hc.2 _ ho e he).mpr ⟨_,r,?_,hr,displayed e r⟩⟩
    intro p a
    exact eq_comm
  · rintro ⟨t,inst,h⟩
    have ho := hc.1 _ h
    obtain ⟨l,e,he⟩ := sortedExists ho
    obtain ⟨r,hr,_⟩ := (fixedTape ho e he true (fun _ => 0) (fun _ _ => eq_comm)).mp h
    exact blankAccept r hr

abbrev count (T : Machine) := 1+(1+((T.q+2)+((T.a+3)+(T.a+3))))
abbrev Names (T : Machine) := Fin 1 ⊕ Fin 1 ⊕ State T.q ⊕ Letter T.a ⊕ Letter T.a

def numbers (T : Machine) : Names T ≃ Fin (count T) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def names (T : Machine) (k : ℕ) : Names T ≃ (Σ l, Sym T k l) where
  toFun
    | .inl _ => ⟨_,.lt⟩
    | .inr (.inl _) => ⟨_,.head⟩
    | .inr (.inr (.inl j)) => ⟨_,.state j⟩
    | .inr (.inr (.inr (.inl a))) => ⟨_,.cell a⟩
    | .inr (.inr (.inr (.inr a))) => ⟨_,.input a⟩
  invFun
    | ⟨_,.lt⟩ => .inl 0
    | ⟨_,.head⟩ => .inr (.inl 0)
    | ⟨_,.state j⟩ => .inr (.inr (.inl j))
    | ⟨_,.cell a⟩ => .inr (.inr (.inr (.inl a)))
    | ⟨_,.input a⟩ => .inr (.inr (.inr (.inr a)))
  left_inv := by
    rintro (a|a|a|a|a) <;> try rfl
    all_goals fin_cases a; rfl
  right_inv := by rintro ⟨_,a⟩; cases a <;> rfl

def listing (T : Machine) (k : ℕ) : Listing (lang T k) (count T) :=
  (numbers T).symm.trans (names T k)

theorem splitNames {α β : Type} {i j : ℕ} (f : α ≃ Fin i) (g : β ≃ Fin j)
    (u : α ⊕ β → ℕ) :
    List.ofFn (fun x => u (((Equiv.sumCongr f g).trans finSumFinEquiv).symm x)) =
      List.ofFn (fun a => u (.inl (f.symm a))) ++ List.ofFn (fun b => u (.inr (g.symm b))) := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext a
    change u (Equiv.sumCongr f g |>.symm <| finSumFinEquiv.symm (Fin.castAdd j a)) = _
    rw [← finSumFinEquiv_apply_left,Equiv.symm_apply_apply]
    rfl
  · apply congrArg List.ofFn
    funext a
    change u (Equiv.sumCongr f g |>.symm <| finSumFinEquiv.symm (Fin.natAdd i a)) = _
    rw [← finSumFinEquiv_apply_right,Equiv.symm_apply_apply]
    rfl

theorem sig (T : Machine) (k : ℕ) : signatureList (listing T k) =
    [2,k+k] ++ (List.replicate (T.q+2) k ++
      (List.replicate (T.a+3) (k+k) ++ List.replicate (T.a+3) k)) := by
  change (List.finRange _).map (fun i => ((names T k) ((numbers T).symm i)).1) = _
  rw [← List.ofFn_eq_map]
  let u := fun x => ((names T k) x).1
  change List.ofFn (fun i => u ((numbers T).symm i)) = _
  unfold numbers
  rw [splitNames,splitNames _ _ (fun z => u (.inr z)),splitNames _ _ (fun z => u (.inr (.inr z)))]
  have last : List.ofFn (fun i : Fin ((T.a+3)+(T.a+3)) =>
      u (.inr (.inr (.inr (finSumFinEquiv.symm i))))) =
      List.replicate (T.a+3) (k+k) ++ List.replicate (T.a+3) k := by
    have h := splitNames (Equiv.refl (Letter T.a)) (Equiv.refl (Letter T.a))
      (fun z => u (.inr (.inr (.inr z))))
    simpa [u,names,List.ofFn_const,List.replicate_succ] using h
  rw [last]
  simp [u,names,List.ofFn_const,List.replicate_succ]

abbrev Triple := ℕ × ℕ × ℕ
def triple {q a} (i : Instruction q a) : Triple := (i.1.val,i.2.1.val,i.2.2.val)
def skipI (w : Word) := rest (rest (rest w))
def skipR (w : Word) := skipI^[first w] (rest w)
def readR (w : Word) := (List.range (first w)).map fun i =>
  let x := skipI^[i] (rest w)
  (first x,first (rest x),first (rest (rest x)))

theorem readSkip {q a} (r : List (Instruction q a)) (w : Word) :
    skipR (rowBits r ++ w) = w ∧ readR (rowBits r ++ w) = r.map triple := by
  simp only [skipR,readR,rowBits,List.append_assoc,first_field,rest_field]
  induction r with
  | nil => simp
  | cons i r ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,Function.iterate_succ_apply,Function.iterate_zero_apply,
      List.flatMap_cons,List.append_assoc, fields,List.flatMap_nil,List.append_nil,
      skipI,first_field,rest_field,triple] at *
    exact ⟨ih.1,congrArg (_ :: ·) ih.2⟩

theorem skipAll (f : Fin n → Word) (s : Word → Word)
    (h : ∀ i w, s (f i ++ w) = w) (w : Word) :
    s^[n] ((List.finRange n).flatMap f ++ w) = w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc,
      Function.iterate_succ_apply,h]
    exact ih (f ∘ Fin.succ) (fun i => h _) 

theorem skipTo (f : Fin n → Word) (s : Word → Word)
    (h : ∀ i w, s (f i ++ w) = w) (w : Word) (i : Fin n) :
    ∃ z, s^[i.val] ((List.finRange n).flatMap f ++ w) = f i ++ z := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.append_assoc]
    cases i using Fin.cases with
    | zero => exact ⟨_,rfl⟩
    | succ j =>
      rw [Fin.val_succ,Function.iterate_succ_apply,h]
      exact ih (f ∘ Fin.succ) (fun i => h _) j

def raw (w : Word) (j a : ℕ) :=
  readR (skipR^[a] ((skipR^[first (rest w)+3])^[j] (skipI w)))

theorem raw_eq (T : Machine) (j : State T.q) (a : Letter T.a) :
    raw (machineCode T) j.val a.val = (T.table j a).map triple := by
  let row (i : State T.q) := (List.finRange (T.a+3)).flatMap fun x => rowBits (T.table i x)
  have hs (i : State T.q) (w : Word) : skipR^[T.a+3] (row i ++ w) = w :=
    skipAll _ _ (fun x y => (readSkip (T.table i x) y).1) _
  obtain ⟨z,hz⟩ := skipTo row _ hs [] j
  rw [List.append_nil] at hz
  obtain ⟨u,hu⟩ := skipTo (fun x => rowBits (T.table j x)) skipR
    (fun x y => (readSkip _ _).1) z a
  unfold raw
  have h : machineCode T = fieldBits T.q ++ fieldBits T.a ++ fieldBits T.start.val ++
      (List.finRange (T.q+2)).flatMap row := by
    simp only [machineCode,machineCode_value,row,rowBits,fields,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [h]
  simp only [List.append_assoc,skipI,first_field,rest_field,hz]
  change readR (skipR^[a.val] (row j ++ z)) = _
  rw [hu]
  exact (readSkip _ _).2

/-- Primitive recursive on the indicated presentations. The input
type need not have a decoding procedure or even a Primcodable instance. -/
def U {X A B : Type} [Primcodable A] [Primcodable B] (c : X → A) (f : X → B) :=
  ∃ g : A → B, Primrec g ∧ ∀ x, g (c x) = f x

variable {X Y A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C]
  [Primcodable D] {c : X → A} {t : X → Machine}
theorem U.const (b : B) : U c (fun _ => b) := ⟨_,.const b,fun _ => rfl⟩
theorem U.self (c : X → A) : U c c := ⟨_,.id,fun _ => rfl⟩
theorem U.map {f : X → B} {g : B → C} (h : U c f) (hg : Primrec g) :
    U c (fun x => g (f x)) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,hg.comp ha,fun x => congrArg g (e x)⟩
theorem U.map₂ {f : X → B} {g : X → C} {p : B → C → D}
    (h : U c f) (hg : U c g) (hp : Primrec₂ p) : U c (fun x => p (f x) (g x)) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,d⟩ := hg
  exact ⟨_,hp.comp ha hb,fun x => congrArg₂ p (e x) (d x)⟩
theorem U.pull {f : X → B} {z : Y → C} (h : U c f) (u : Y → X)
    (hu : U z (fun y => c (u y))) : U z (fun y => f (u y)) := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,d⟩ := hu
  exact ⟨_,ha.comp hb,fun y => (congrArg a (d y)).trans (e _)⟩

theorem U.congr {f g : X → B} (h : U c f) (e : ∀ x, f x = g x) : U c g := funext e ▸ h
theorem U.q (h : U c (fun x => machineCode (t x))) : U c (fun x => (t x).q+2) :=
  (h.map (nat_add.comp firstPR (.const 2))).congr (by intro; simp [machineCode,machineCode_value,List.append_assoc])
theorem U.a (h : U c (fun x => machineCode (t x))) : U c (fun x => (t x).a+3) :=
  (h.map (nat_add.comp (firstPR.comp restPR) (.const 3))).congr
    (by intro; simp [machineCode,machineCode_value,List.append_assoc])
theorem U.start (h : U c (fun x => machineCode (t x))) : U c (fun x => (t x).start.val) :=
  (h.map (firstPR.comp (restPR.comp restPR))).congr
    (by intro; simp [machineCode,machineCode_value,List.append_assoc])

theorem skipIPR : Primrec skipI := restPR.comp (restPR.comp restPR)
theorem skipRPR : Primrec skipR := nat_iterate firstPR restPR (skipIPR.comp snd).to₂
theorem readRPR : Primrec readR := by
  have h := nat_iterate (α := Word × ℕ) snd (restPR.comp fst) (skipIPR.comp snd).to₂
  exact list_map (list_range.comp firstPR)
    ((firstPR.comp h).pair (((firstPR.comp restPR).comp h).pair
      ((firstPR.comp (restPR.comp restPR)).comp h))).to₂

theorem U.instr {j : ∀ x, State (t x).q} {a : ∀ x, Letter (t x).a}
    (h : U c (fun x => machineCode (t x))) (hj : U c (fun x => (j x).val))
    (ha : U c (fun x => (a x).val)) :
    U c (fun x => (instructions (t x) (j x) (a x)).map triple) := by
  obtain ⟨w,hw,ew⟩ := h
  obtain ⟨u,hu,eu⟩ := hj
  obtain ⟨v,hv,ev⟩ := ha
  have hr : Primrec (fun x => raw (w x) (u x) (v x)) := by
    have hs := nat_add.comp (firstPR.comp (restPR.comp hw)) (.const 3)
    exact readRPR.comp (nat_iterate hv (nat_iterate hu (skipIPR.comp hw)
      (nat_iterate (hs.comp fst) snd (skipRPR.comp snd).to₂).to₂) (skipRPR.comp snd).to₂)
  have singlePR {f : A → ℕ} (hf : Primrec f) :
      Primrec (fun x => [((f x,v x,1) : Triple)]) :=
    list_cons.comp (hf.pair (hv.pair (.const _))) (.const [])
  refine ⟨_,Primrec.ite ((Primrec.eq.comp hu (.const 0)).or (Primrec.eq.comp hu (.const 1)))
    (singlePR hu) (Primrec.ite (Primrec.eq.comp hr (.const [])) (singlePR (.const 1)) hr),?_⟩
  intro x
  simp only [ew,eu,ev,raw_eq,instructions,instructions_value]
  have e : (j x).val = 0 ∨ (j x).val = 1 ↔ j x = 0 ∨ j x = 1 :=
    by simp only [← Fin.val_inj,Fin.val_zero,Fin.val_one]
  simp only [e]
  split
  · rfl
  · cases (t x).table (j x) (a x) <;> simp [triple]

def bits (p : F T k m) := formulaBits (listing T k) p
def impW (w z : Word) := fieldBits 3 ++ w ++ z
def negW (w : Word) := impW w (fieldBits 0)
def bothW (w z : Word) := negW (impW w (negW z))
theorem impPR : Primrec₂ impW := constructors.2.2.2.2.2.1
theorem negPR : Primrec negW := impPR.comp .id (.const _)
theorem bothPR : Primrec₂ bothW :=
  (negPR.comp (impPR.comp fst (negPR.comp snd))).to₂

def Gen (c : X → A) (t : X → Machine)
    (p : ∀ x, F (t x) k m) := U c (fun x => bits (p x))

namespace Gen
variable {p q : ∀ x, F (t x) k m}
theorem imp (hp : Gen c t p) (hq : Gen c t q) :
    Gen c t (fun x => .imp (p x) (q x)) := by have h := U.map₂ hp hq impPR; exact h
theorem notF (hp : Gen c t p) : Gen c t (fun x => neg (p x)) := by have h := U.map hp negPR; exact h
theorem andF (hp : Gen c t p) (hq : Gen c t q) :
    Gen c t (fun x => both (p x) (q x)) := by have h := U.map₂ hp hq bothPR; exact h
theorem equivF (hp : Gen c t p) (hq : Gen c t q) :
    Gen c t (fun x => iffF (p x) (q x)) := (hp.imp hq).andF (hq.imp hp)
theorem allF {p : ∀ x, F (t x) k (m+1)} (hp : Gen c t p) :
    Gen c t (fun x => .all (p x)) := U.map hp constructors.2.2.2.2.2.2
theorem blocks {p : ∀ x, F (t x) k (m+l)} (hp : Gen c t p) :
    Gen c t (fun x => block l (p x)) := by
  induction l with
  | zero => exact hp
  | succ l ih => exact ih hp.allF

variable {J : X → Type} {is : ∀ x, List (J x)} {enc : ∀ x, J x → B}
def extend (c : X → A) (enc : ∀ x, J x → B) (z : Σ x, J x) := (c z.1,enc z.1 z.2)
theorem many {f : ∀ x, J x → F (t x) k m}
    (hi : U c (fun x => (is x).map (enc x)))
    (hf : Gen (extend c enc) (fun z => t z.1) (fun z => f z.1 z.2)) :
    Gen c t (fun x => every (is x) (f x)) := by
  obtain ⟨g,hg,eg⟩ := hi
  obtain ⟨u,hu,eu⟩ := hf
  refine ⟨_,list_foldr (list_map hg (g := fun a b => u (a,b)) hu.to₂)
    (.const (negW (fieldBits 0))) (h := fun _ z => bothW z.1 z.2)
    (bothPR.comp (fst.comp snd) (snd.comp snd)).to₂,?_⟩
  intro x
  rw [eg]
  dsimp only
  generalize is x = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change bothW (u (extend c enc ⟨x,i⟩)) _ = bothW (bits (f x i)) (bits (every xs (f x)))
    rw [eu]
    exact congrArg (bothW _) ih

theorem anyF {f : ∀ x, J x → F (t x) k m}
    (hi : U c (fun x => (is x).map (enc x)))
    (hf : Gen (extend c enc) (fun z => t z.1) (fun z => f z.1 z.2)) :
    Gen c t (fun x => someF (is x) (f x)) :=
  (many (f := fun x i => neg (f x i)) hi hf.notF).notF

abbrev more (c : X → A) (l : X → ℕ) :=
  extend (J := fun x => Fin (l x)) c (fun _ => Fin.val)

theorem finList {l : X → ℕ} (h : U c l) :
    U c (fun x => (List.finRange (l x)).map Fin.val) :=
  (h.map list_range).congr (by intro; apply List.ext_getElem <;> simp)

theorem eachF {l : X → ℕ} {f : ∀ x, Fin (l x) → F (t x) k m} (h : U c l)
    (hf : Gen (more c l) (fun z => t z.1) (fun z => f z.1 z.2)) :
    Gen c t (fun x => each (f x)) :=
  many (is := fun x => List.finRange (l x)) (enc := fun _ => Fin.val) (f := f) (finList h) hf
end Gen

namespace Gen
variable {p q : ∀ x, F (t x) k m}
theorem liftGen {z : Y → C} (h : Gen c t p) (u : Y → X)
    (hu : U z (fun y => c (u y))) : Gen z (fun y => t (u y)) (fun y => p (u y)) :=
  U.pull h u hu

theorem boolF {b : X → Bool} (h : U c b) :
    Gen c t (fun x => bit (k := k) (m := m) (b x)) := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨_,Primrec.cond ha (.const (negW (fieldBits 0))) (.const (fieldBits 0)),?_⟩
  intro x
  rw [e]
  dsimp only
  cases b x <;> rfl

theorem test {l : X → ℕ} {i j : ∀ x, Fin (l x)}
    (hi : U c (fun x => (i x).val)) (hj : U c (fun x => (j x).val)) :
    Gen c t (fun x => bit (k := k) (m := m) (decide (i x = j x))) := by
  apply boolF
  exact (hi.map₂ hj Primrec.beq).congr (by intro x; apply Bool.eq_iff_iff.mpr; simp; exact Fin.val_inj)

theorem firstArg {J : X → Type} {enc : ∀ x, J x → B} :
    U (extend c enc) (fun z => c z.1) := ⟨_,fst,fun _ => rfl⟩
theorem secondArg {J : X → Type} {enc : ∀ x, J x → B} :
    U (extend c enc) (fun z => enc z.1 z.2) := ⟨_,snd,fun _ => rfl⟩

theorem singleF {l : X → ℕ} {f : ∀ x, Fin (l x) → F (t x) k m} (h : U c l)
    (hf : Gen (more c l) (fun z => t z.1) (fun z => f z.1 z.2)) :
    Gen c t (fun x => single (f x)) := by
  unfold single
  apply anyF (enc := fun _ => Fin.val) (finList h)
  apply eachF (h.pull Sigma.fst firstArg)
  apply equivF
  · let u := fun z : (Σ y : (Σ x, Fin (l x)), Fin (l y.1)) => (⟨z.1.1,z.2⟩ : Σ x, Fin (l x))
    have hu : U (more (more c l) (fun y => l y.1)) (fun z => more c l (u z)) :=
      ⟨_,(fst.comp fst).pair snd,fun _ => rfl⟩
    have hh := hf.liftGen u hu
    exact hh
  · apply test
    · exact ⟨_,snd.comp fst,fun _ => rfl⟩
    · exact ⟨_,snd,fun _ => rfl⟩

theorem rel {R : ∀ x, Sym (t x) k l} (u : V l m)
    (h : U c (fun x => ((listing (t x) k).symm ⟨l,R x⟩).val)) :
    Gen c t (fun x => atom (R x) u) := by
  let args := (List.finRange l).flatMap fun i => fieldBits (u i).val
  have g := h.map (list_append.comp (list_append.comp (.const (fieldBits 2)) fieldPR)
    (.const args))
  exact g

theorem state (u : V k m) {j : ∀ x, State (t x).q} (hj : U c (fun x => (j x).val)) :
    Gen c t (fun x => Q u (j x)) := by
  apply rel
  have h := hj.map (nat_add.comp (.const 1) (nat_add.comp (.const 1) .id))
  exact h

theorem head (u v : V k m) : Gen c t (fun _ => H u v) := by
  apply rel
  exact U.const 1

theorem cell (u v : V k m) {a : ∀ x, Letter (t x).a}
    (ht : U c (fun x => machineCode (t x))) (ha : U c (fun x => (a x).val)) :
    Gen c t (fun x => S u v (a x)) := by
  apply rel
  have h := (ht.q.map₂ ha nat_add).map (nat_add.comp (.const 1) (nat_add.comp (.const 1) .id))
  exact h

theorem input (b : Bool) (u : V k m) {a : ∀ x, Letter (t x).a}
    (ht : U c (fun x => machineCode (t x))) (ha : U c (fun x => (a x).val)) :
    Gen c t (fun x => I b u (a x)) := by
  cases b
  · simp only [I,Bool.false_eq_true,↓reduceIte]
    apply rel
    have h := (ht.q.map₂ (ht.a.map₂ ha nat_add) nat_add).map
      (nat_add.comp (.const 1) (nat_add.comp (.const 1) .id))
    exact h
  · simp only [I,↓reduceIte]
    exact test ha (U.const 0)

theorem equal (i j : Fin m) : Gen c t (fun _ => eqF (k := k) i j) :=
  U.const (fieldBits 1 ++ fieldBits i.val ++ fieldBits j.val)
theorem lt (i j : Fin m) : Gen c t (fun _ => less (k := k) i j) := by
  apply rel
  exact U.const 0
theorem sameF (u v : V k m) : Gen c t (fun _ => same u v) := by
  unfold same
  -- The bound k and all address variables are fixed.
  suffices ∀ is : List (Fin k), Gen c t (fun _ => every is (fun i => eqF (u i) (v i)) (k := k)) from
    this _
  intro is
  induction is with
  | nil => exact U.const (negW (fieldBits 0))
  | cons i is ih => exact (equal _ _).andF ih

theorem fixed {α : Type} {f : ∀ x, α → F (t x) k m} (is : List α)
    (h : ∀ i, Gen c t (fun x => f x i)) : Gen c t (fun x => every is (f x)) := by
  induction is with
  | nil => exact U.const (negW (fieldBits 0))
  | cons i is ih => exact (h i).andF ih

theorem lex (u v : V k m) : Gen c t (fun _ => lexF u v) := by
  unfold lexF someF each
  apply notF
  apply fixed
  intro i
  apply notF
  apply andF
  · apply fixed
    intro j
    exact (boolF (U.const _)).imp (equal _ _)
  · exact lt _ _

theorem minF (u : V k m) : Gen c t (fun _ => fstF u) :=
  (lex newV (up u)).notF.blocks
theorem maxF (u : V k m) : Gen c t (fun _ => lastF u) :=
  (lex (up u) newV).notF.blocks
theorem succF (u v : V k m) : Gen c t (fun _ => nextF u v) :=
  (lex u v).andF (((lex (up u) newV).andF (lex newV (up v))).notF.blocks)

theorem chooseF {d : X → ℕ} (i : ℕ) (hd : U c d) (hp : Gen c t p) (hq : Gen c t q) :
    Gen c t (fun x => if d x = i then p x else q x) := by
  obtain ⟨a,ha,ea⟩ := hd
  obtain ⟨g,hg,eg⟩ := hp
  obtain ⟨f,hf,ef⟩ := hq
  refine ⟨_,Primrec.ite (Primrec.eq.comp ha (.const i)) hg hf,?_⟩
  intro x
  dsimp only
  rw [ea,eg,ef]
  split <;> rfl

theorem motionF (u v : V k m) {d : X → Fin 3} (hd : U c (fun x => (d x).val)) :
    Gen c t (fun x => motion (d x) u v) := by
  simp only [motion,← Fin.val_inj,Fin.val_zero,Fin.val_one]
  apply chooseF 0 hd
  · exact ((succF v u).notF.andF (((minF u).andF (sameF u v)).notF)).notF
  · exact chooseF 1 hd (sameF u v) (succF u v)

theorem order (k : ℕ) : Gen c t (fun x => orderF (t x) k) := by
  unfold orderF
  apply allF; apply allF; apply allF
  apply andF
  · exact (lt _ _).notF.imp ((lt _ _).notF.imp (equal _ _))
  · exact (lt _ _).notF.andF ((lt _ _).imp ((lt _ _).imp (lt _ _)))

theorem updateF (u v p q : V k m) {i : ∀ x, Instruction (t x).q (t x).a}
    (ht : U c (fun x => machineCode (t x))) (hi : U c (fun x => triple (i x))) :
    Gen c t (fun x => update u v p q (i x)) := by
  unfold update
  apply andF
  · apply state
    exact hi.map fst
  apply andF
  · apply cell _ _ ht
    exact hi.map (fst.comp snd)
  apply andF
  · apply motionF
    exact hi.map (snd.comp snd)
  apply blocks
  apply imp (sameF _ _).notF
  apply eachF ht.a
  apply equivF <;> apply cell _ _ (ht.pull Sigma.fst firstArg) <;> exact ⟨_,snd,fun _ => rfl⟩

theorem transitionF (u v p q : V k m) (ht : U c (fun x => machineCode (t x))) :
    Gen c t (fun x => transition (t x) u v p q) := by
  unfold transition
  apply eachF ht.q
  apply eachF (ht.a.pull Sigma.fst firstArg)
  have ht' := ht.pull (fun z : (Σ y : (Σ x, State (t x).q), Letter (t y.1).a) => z.1.1)
    (z := more (more c (fun x => (t x).q+2)) (fun y => (t y.1).a+3))
    ⟨_,fst.comp fst,fun _ => rfl⟩
  apply imp
  · apply state
    exact ⟨_,snd.comp fst,fun _ => rfl⟩
  apply imp (head _ _)
  apply imp
  · apply cell _ _ ht'
    exact ⟨_,snd,fun _ => rfl⟩
  apply imp (head _ _)
  apply anyF (enc := fun _ => triple)
  · apply U.instr ht'
    · exact ⟨_,snd.comp fst,fun _ => rfl⟩
    · exact ⟨_,snd,fun _ => rfl⟩
  · apply updateF _ _ _ _ (ht'.pull Sigma.fst firstArg)
    exact ⟨_,snd,fun _ => rfl⟩

theorem unique (k : ℕ) (ht : U c (fun x => machineCode (t x))) :
    Gen c t (fun x => uniqueF (t x) k) := by
  unfold uniqueF
  apply andF
  · apply blocks
    apply singleF ht.q
    apply state
    exact ⟨_,snd,fun _ => rfl⟩
  apply andF
  · apply blocks
    apply notF
    apply blocks
    apply notF
    apply blocks
    exact (head _ _).equivF (sameF _ _)
  · apply blocks
    apply blocks
    apply singleF ht.a
    apply cell _ _ (ht.pull Sigma.fst firstArg)
    exact ⟨_,snd,fun _ => rfl⟩

theorem endpoints (k : ℕ) (b : Bool) (ht : U c (fun x => machineCode (t x))) :
    Gen c t (fun x => ends (t x) k b) := by
  unfold ends
  apply andF
  · apply blocks
    apply imp (minF _)
    apply andF
    · apply state
      exact ht.start
    apply andF
    · apply blocks
      exact (minF _).imp (head _ _)
    apply blocks
    apply eachF ht.a
    apply equivF
    · apply cell _ _ (ht.pull Sigma.fst firstArg)
      exact ⟨_,snd,fun _ => rfl⟩
    · apply input _ _ (ht.pull Sigma.fst firstArg)
      exact ⟨_,snd,fun _ => rfl⟩
  · apply blocks
    apply imp (maxF _)
    apply state
    exact U.const 0

theorem payload (k : ℕ) (b : Bool) :
    Gen machineCode id (fun T => sentence T k b) := by
  have ht : U machineCode (fun x => machineCode (id x)) := U.self _
  unfold sentence rules
  apply andF (order _)
  apply andF (unique _ ht)
  apply andF (endpoints _ _ ht)
  apply blocks
  apply blocks
  apply imp (succF _ _)
  apply blocks
  apply blocks
  exact transitionF _ _ _ _ ht
end Gen

theorem vocab (k : ℕ) : U machineCode (fun T => vocabularyCode (listing T k)) := by
  have ht : U machineCode (fun x => machineCode (id x)) := U.self _
  have hq := ht.q.map (repeatPR k)
  have ha := (ht.a.map (repeatPR (k+k))).map₂ (ht.a.map (repeatPR k)) list_append
  have h := ((U.const [2,k+k]).map₂ (hq.map₂ ha list_append) list_append).map headerPR
  apply h.congr
  intro T
  rw [vocabularyCode,header_eq,sig]
  rfl

end Tableau

open Tableau in
theorem tableau : tableau_type := by
  intro k b
  obtain ⟨g,hg,eg⟩ := U.map₂ (vocab k) (Gen.payload k b) Primrec.list_append
  refine ⟨g,hg,fun T => ⟨_,listing T k,sentence T k b,eg T,correct b,?_⟩⟩
  rintro hk rfl
  exact finiteBlank T hk

end JointFoundations.FND03
