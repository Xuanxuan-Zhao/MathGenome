import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LfpRun
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PolyInput

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03 Specs.JointFoundations.FND03.PolyInput
open Specs.JointFoundations.FND03.LfpRun
universe u v w
namespace JointFoundations.FND03.LfpRun
open JointFoundations.FND03.PolyInput
noncomputable section
open scoped Classical
variable {L : Language.{u,v}} [L.IsRelational] {M : Type w} [L.Structure M]
  {m n k l d r : ℕ} {a : Fin r → ℕ} {p : Fin r → Bool}
variable {α : Type*}
def idx (f : α → Fin m) : L.Term α → Fin m
  | .var x => f x
  | .func g _ => isEmptyElim g

lemma idx_ok (f : α → Fin m) (t : L.Term α) (z : Fin m → M) :
    z (idx f t) = t.realize (z ∘ f) := by
  cases t with
  | var => rfl
  | func g => exact isEmptyElim g

/-- Translate relational first-order tests at any polarity. Bound variables in
Mathlib are appended, while LfpFormula quantifiers prepend their variable. -/
def embed : ∀ {l m} {p : Fin r → Bool}, L.BoundedFormula α l → (α → Fin m) → (Fin l → Fin m) →
    LfpFormula L a p m
  | _, _, _, .falsum, _, _ => .bot
  | _, _, _, .equal x y, f, g => .equal (idx (Sum.elim f g) x) (idx (Sum.elim f g) y)
  | _, _, _, .rel R t, f, g => .input R (fun i => idx (Sum.elim f g) (t i))
  | _, _, _, .imp φ ψ, f, g => .neg (.conj (embed φ f g) (.neg (embed ψ f g)))
  | _, _, _, .all φ, f, g => .all (embed φ (Fin.succ ∘ f) (Fin.snoc (Fin.succ ∘ g) 0))

lemma compSum (z : Fin m → M) (f : α → Fin m) (g : Fin l → Fin m) :
    z ∘ Sum.elim f g = Sum.elim (z ∘ f) (z ∘ g) := by funext i; cases i <;> rfl
lemma embed_ok (φ : L.BoundedFormula α l) (f : α → Fin m) (g : Fin l → Fin m)
    (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (embed (p := p) φ f g) T z ↔ φ.Realize (z ∘ f) (z ∘ g) := by
  induction φ generalizing m p with
  | falsum => rw [embed,lfpSat_value]; rfl
  | equal x y =>
    rw [embed,lfpSat_value,idx_ok _ x z,idx_ok _ y z,compSum]
    rfl
  | rel R t =>
    rw [embed,lfpSat_value]
    change RelMap R (fun i => z (idx _ (t i))) ↔ _
    simp only [idx_ok,compSum]
    rfl
  | imp φ ψ ih jh =>
    simp only [embed,lfpSat_value,ih,jh]
    change (¬ (_ ∧ ¬ _)) ↔ (_ → _)
    tauto
  | all φ ih =>
    rw [embed,lfpSat_value,BoundedFormula.realize_all]
    apply forall_congr'
    intro x
    rw [ih]
    have h : (Fin.cons x z : Fin (m+1) → M) ∘ Fin.snoc (Fin.succ ∘ g) 0 =
        Fin.snoc (z ∘ g) x := by
      funext i
      cases i using Fin.lastCases <;> simp
    rw [h]
    rfl

def fo (φ : L.Formula α) (f : α → Fin m) : LfpFormula L a p m := embed φ f Fin.elim0
lemma fo_ok (φ : L.Formula α) (f : α → Fin m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (fo (p := p) φ f) T z ↔ φ.Realize (z ∘ f) := by
  rw [fo,embed_ok,Subsingleton.elim (z ∘ (Fin.elim0 : Fin 0 → Fin m)) (Fin.elim0 : Fin 0 → M)]
  rfl

def twice (φ : LfpFormula L a p m) : LfpFormula L a (fun i => !!p i) m := (show p = fun i => !!p i by funext i; simp) ▸ φ
omit [L.IsRelational] in
lemma twice_ok (φ : LfpFormula L a p m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (twice φ) T z ↔ lfpSat_value φ T z := by
  have h (q : Fin r → Bool) (e : p = q) : lfpSat_value (e ▸ φ : LfpFormula L a q m) T z ↔ lfpSat_value φ T z := by subst q; rfl
  apply h
def either (φ ψ : LfpFormula L a p m) : LfpFormula L a p m :=
  .neg (.conj (.neg (twice φ)) (.neg (twice ψ)))

omit [L.IsRelational] in
lemma either_ok (φ ψ : LfpFormula L a p m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (either φ ψ) T z ↔ lfpSat_value φ T z ∨ lfpSat_value ψ T z := by
  simp only [either,lfpSat_value,twice_ok]
  tauto

def disj (l : List α) (f : α → LfpFormula L a p m) :=
  l.foldr (fun i φ => either (f i) φ) LfpFormula.bot

omit [L.IsRelational] in
lemma disj_ok (l : List α) (f : α → LfpFormula L a p m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (disj l f) T z ↔ ∃ i ∈ l, lfpSat_value (f i) T z := by
  unfold disj
  induction l with
  | nil => simp [lfpSat_value]
  | cons i l ih => simp only [List.foldr_cons,either_ok,ih,List.mem_cons]; grind

/-- Existential tuple quantification. The new coordinates precede the old ones
in the environment, with indices supplied by fresh and old. -/
def block : (k : ℕ) → LfpFormula L a p (m+k) → LfpFormula L a p m
  | 0, φ => φ
  | k+1, φ => block k (.neg (.all (.neg (twice φ))))

def env (z : Fin m → α) : {k : ℕ} → (Fin k → α) → Fin (m+k) → α
  | 0, _ => z
  | _+1, x => Fin.cons (x 0) (env z (Fin.tail x))

def old (m : ℕ) : (k : ℕ) → Fin m → Fin (m+k)
  | 0 => id
  | k+1 => Fin.succ ∘ old m k
def fresh (m : ℕ) : (k : ℕ) → Fin k → Fin (m+k)
  | 0 => Fin.elim0
  | k+1 => Fin.cons 0 (Fin.succ ∘ fresh m k)

omit [L.IsRelational] in
lemma block_ok (φ : LfpFormula L a p (m+k)) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (block k φ) T z ↔ ∃ x : Fin k → M, lfpSat_value φ T (env z x) := by
  induction k with
  | zero => simp [block,env]
  | succ k ih =>
    rw [block,ih]
    simp only [lfpSat_value,twice_ok,not_forall,not_not,env]
    constructor
    · rintro ⟨x,y,h⟩
      exact ⟨Fin.cons y x,by simpa using h⟩
    · exact fun ⟨x,h⟩ => ⟨Fin.tail x,x 0,h⟩

lemma env_old (z : Fin m → M) (x : Fin k → M) :
    env z x ∘ old m k = z := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail x)
lemma env_new (z : Fin m → M) (x : Fin k → M) :
    env z x ∘ fresh m k = x := by
  induction k with
  | zero => exact Subsingleton.elim ..
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (Fin.tail x)) i

lemma env_map (e : Fin n ≃ M) (z : Fin m → Fin n) (x : Fin k → Fin n) :
    env (e ∘ z) (e ∘ x) = e ∘ env z x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrFun (ih (Fin.tail x)) i

omit [L.IsRelational] in
lemma blockE (φ : LfpFormula L a p (m+k)) (T : Tables M a) (e : Fin n ≃ M)
    (z : Fin m → Fin n) :
    lfpSat_value (block k φ) T (e ∘ z) ↔
      ∃ x : Fin k → Fin n, lfpSat_value φ T (e ∘ env z x) := by
  rw [block_ok]
  simp only [← env_map]
  constructor
  · rintro ⟨x,h⟩; exact ⟨e.symm ∘ x,by simpa [← Function.comp_assoc]⟩
  · exact fun ⟨x,h⟩ => ⟨_,h⟩

def ti (x : Fin (width k) → α) := Fin.tail x ∘ Fin.castAdd k
def po (x : Fin (width k) → α) := Fin.tail x ∘ Fin.natAdd k
lemma existsCode (j t i : ℕ) (hj : j < n) (ht : t < n^k) (hi : i < n^k) :
    ∃ x : Fin (width k) → Fin n, tag x = j ∧ time x = t ∧ pos x = i := by
  obtain ⟨u,hu⟩ := (addrEx (n := n) (k := k) (· = t)).mpr ⟨t,ht,rfl⟩
  obtain ⟨v,hv⟩ := (addrEx (n := n) (k := k) (· = i)).mpr ⟨i,hi,rfl⟩
  refine ⟨Fin.cons ⟨j,hj⟩ (Fin.append u v),rfl,?_⟩
  simp only [time,pos,Fin.tail_cons,Function.comp_def,Fin.append_left,Fin.append_right]; exact ⟨hu,hv⟩

abbrev Form (L : Language.{u,v}) (k m : ℕ) :=
  LfpFormula L (Fin.cons (width k) (Fin.elim0 : Fin 0 → ℕ)) (Fin.cons true Fin.elim0) m
def tab (S : Set (Fin (width k) → M)) := pushTable S (a := (Fin.elim0 : Fin 0 → ℕ)) (fun i => Fin.elim0 i)
def Has (e : Fin n ≃ M) (S : Set (Fin (width k) → M)) (j t i : ℕ) :=
  ∃ x : Fin (width k) → Fin n, e ∘ x ∈ S ∧ tag x = j ∧ time x = t ∧ pos x = i
variable (O : L.Relations 2)
def rank (x : Fin m) (j : ℕ) : LfpFormula L a p m := fo (rankF O j) (fun _ => x)
def zero (x : Fin k → Fin m) : LfpFormula L a p m := fo (extremal O x false) id
def nextF (x y : Fin k → Fin m) : LfpFormula L a p m := fo (noBetween O x y) id
def same (x y : Fin k → Fin m) : LfpFormula L a p m :=
  fo ((less O k x y ⊔ less O k y x).not) id
def diff (x y : Fin k → Fin m) : LfpFormula L a p m :=
  fo (less O k x y ⊔ less O k y x) id
variable {O} {e : Fin n ≃ M} (h : Ordered O e)
include h in
lemma rank_ok' (x : Fin m) (j : ℕ) (T : Tables M a) (z : Fin m → Fin n) :
    lfpSat_value (rank (p := p) O x j) T (e ∘ z) ↔ (z x).val = j := by
  rw [rank,fo_ok,Function.comp_assoc,rank_ok h]
  rfl
include h in
lemma zero_ok (x : Fin k → Fin m) (T : Tables M a) (z : Fin m → Fin n) :
    lfpSat_value (zero (p := p) O x) T (e ∘ z) ↔ addr (z ∘ x) = 0 := by
  rw [zero,fo_ok,Function.comp_id,ext_ok h]; rfl
include h in
lemma succ_ok (x y : Fin k → Fin m) (T : Tables M a) (z : Fin m → Fin n) :
    lfpSat_value (nextF (p := p) O x y) T (e ∘ z) ↔ addr (z ∘ x) + 1 = addr (z ∘ y) := by
  rw [nextF,fo_ok,Function.comp_id,next_ok h]
include h in
lemma same_ok (x y : Fin k → Fin m) (T : Tables M a) (z : Fin m → Fin n) :
    lfpSat_value (same (p := p) O x y) T (e ∘ z) ↔ addr (z ∘ x) = addr (z ∘ y) := by
  rw [same,fo_ok,Function.comp_id,Formula.realize_not,Formula.realize_sup,less_ok h,less_ok h]
  omega
include h in
lemma diff_ok (x y : Fin k → Fin m) (T : Tables M a) (z : Fin m → Fin n) :
    lfpSat_value (diff (p := p) O x y) T (e ∘ z) ↔ addr (z ∘ x) ≠ addr (z ∘ y) := by
  rw [diff,fo_ok,Function.comp_id,Formula.realize_sup,less_ok h,less_ok h]
  omega

variable (O)
/-- A positive lookup with a fixed tag. The absent position argument denotes
the minimum tuple used to pad state facts. -/
def get (j : ℕ) (t : Fin k → Fin m) (i : Option (Fin k → Fin m)) : Form L k m :=
  let y := fresh m (width k)
  let f := old m (width k)
  block (width k) (.conj (.read 0 rfl y) (.conj (rank O (y 0) j)
    (.conj (same O (ti y) (f ∘ t)) (match i with
      | none => zero O (po y)
      | some x => same O (po y) (f ∘ x)))))

variable {O} (S : Set (Fin (width k) → M))
lemma env_lift (z : Fin m → Fin n) (x : Fin l → Fin n) (t : Fin k → Fin m) :
    env z x ∘ (old m l ∘ t) = z ∘ t := by rw [← Function.comp_assoc,env_old]
lemma ti_map (z : Fin m → Fin n) (x : Fin (width k) → Fin m) :
    addr (z ∘ ti x) = time (z ∘ x) := rfl
lemma po_map (z : Fin m → Fin n) (x : Fin (width k) → Fin m) :
    addr (z ∘ po x) = pos (z ∘ x) := rfl
omit [L.IsRelational] in
lemma read_gen (i : Fin r) (hi : p i = true) (x : Fin (a i) → Fin m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (L := L) (.read i hi x) T z ↔ z ∘ x ∈ T i := by simp only [lfpSat_value]
omit [L.IsRelational] in
lemma read_ok (x : Fin (width k) → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (L := L) (.read 0 rfl x : Form L k m) (tab S) (e ∘ z) ↔ e ∘ (z ∘ x) ∈ S := by
  exact read_gen 0 rfl x (tab S) (e ∘ z) (p := Fin.cons true Fin.elim0) (L := L)
include h in
lemma get_ok (j : ℕ) (t : Fin k → Fin m) (i : Option (Fin k → Fin m)) (z : Fin m → Fin n) :
    lfpSat_value (get O j t i) (tab S) (e ∘ z) ↔
      Has e S j (addr (z ∘ t)) (i.elim 0 fun x => addr (z ∘ x)) := by
  unfold get
  rw [blockE]
  apply exists_congr
  intro x
  have he := congrFun (env_new z x) 0
  cases i <;> simp only [lfpSat_value.eq_6,read_ok,rank_ok' h,same_ok h,zero_ok h,
    ti_map,po_map,env_new,env_lift] <;>
    simp only [Function.comp_apply] at he <;> rw [he] <;> rfl

def anyF [Fintype α] (f : α → LfpFormula L a p m) := disj Finset.univ.toList f
omit [L.IsRelational] in
lemma any_ok [Fintype α] (f : α → LfpFormula L a p m) (T : Tables M a) (z : Fin m → M) :
    lfpSat_value (anyF f) T z ↔ ∃ i, lfpSat_value (f i) T z := by
  simp [anyF,disj_ok]

variable (O)
def move (b : Fin 3) (i : ℕ) := if b = 0 then i-1 else if b = 1 then i else i+1
def shiftF (b : Fin 3) (i j : Fin k → Fin m) : Form L k m :=
  if b = 0 then either (nextF O j i) (.conj (zero O i) (zero O j))
  else if b = 1 then same O i j else nextF O i j

variable {O}
include h in
lemma shift_ok (b : Fin 3) (i j : Fin k → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (shiftF O b i j) (tab S) (e ∘ z) ↔
      addr (z ∘ j) = move b (addr (z ∘ i)) := by
  unfold shiftF move
  split_ifs <;> simp only [either_ok,lfpSat_value.eq_6,succ_ok h,same_ok h,zero_ok h] <;> omega

variable (O) (U : Machine)
abbrev Delta (U : Machine) := State U.q → Letter U.a → Instruction U.q U.a
def symb (b : Letter U.a) := b.val + (U.q+3)
def emit (R : ℕ → ℕ → ℕ → Prop) (w : Instruction U.q U.a) (t i j y : ℕ) :=
  (j = 0 ∧ y = move w.2.2 i) ∨ (j = w.1.val+1 ∧ y = 0) ∨
  (j = symb U w.2.1 ∧ y = i) ∨
  (y ≠ i ∧ ∃ b, j = symb U b ∧ R (symb U b) t y)

def emitF (w : Instruction U.q U.a) (t i : Fin k → Fin m) (j : Fin m) (y : Fin k → Fin m) :
    Form L k m :=
  either (.conj (rank O j 0) (shiftF O w.2.2 i y))
    (either (.conj (rank O j (w.1.val+1)) (zero O y))
      (either (.conj (rank O j (symb U w.2.1)) (same O y i))
        (.conj (diff O y i) (anyF fun b =>
          .conj (rank O j (symb U b)) (get O (symb U b) t (some y))))))

variable {O U}
include h in
lemma emit_ok (w : Instruction U.q U.a) (t i : Fin k → Fin m) (j : Fin m)
    (y : Fin k → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (emitF O U w t i j y) (tab S) (e ∘ z) ↔
    emit U (Has e S) w (addr (z ∘ t)) (addr (z ∘ i)) (z j).val (addr (z ∘ y)) := by
  simp only [emitF,either_ok,lfpSat_value.eq_6,rank_ok' h,shift_ok h,zero_ok h,
    same_ok h,diff_ok h,any_ok,get_ok h,emit,Option.elim]

variable (O U) (δ : Delta U)
def rule (R : ℕ → ℕ → ℕ → Prop) (t i j y : ℕ) :=
  ∃ (q : State U.q) (b : Letter U.a), R (q.val+1) t 0 ∧ R 0 t i ∧ R (symb U b) t i ∧ emit U R (δ q b) t i j y
def ruleF (t i : Fin k → Fin m) (j : Fin m) (y : Fin k → Fin m) : Form L k m :=
  anyF fun q : State U.q => anyF fun b : Letter U.a =>
    .conj (get O (q.val+1) t none) (.conj (get O 0 t (some i))
      (.conj (get O (symb U b) t (some i)) (emitF O U (δ q b) t i j y)))

variable {O U}
include h in
lemma rule_ok (t i : Fin k → Fin m) (j : Fin m) (y : Fin k → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (ruleF O U δ t i j y) (tab S) (e ∘ z) ↔
    rule U δ (Has e S) (addr (z ∘ t)) (addr (z ∘ i)) (z j).val (addr (z ∘ y)) := by
  simp only [ruleF,any_ok,lfpSat_value.eq_6,get_ok h,emit_ok h,rule,Option.elim]

variable (O U)
/-- Quantify the predecessor time and old head together. The extra coordinate
of this witness is ignored. The output tag is checked by emitF. -/
def stepF (x : Fin (width k) → Fin m) : Form L k m :=
  let f := old m (width k)
  let v := fresh m (width k)
  block (width k) (.conj (nextF O (ti v) (f ∘ ti x))
    (ruleF O U δ (ti v) (po v) (f (x 0)) (f ∘ po x)))

variable {O U}
include h in
lemma step_ok (x : Fin (width k) → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (stepF O U δ x) (tab S) (e ∘ z) ↔
    ∃ v : Fin (width k) → Fin n, time v + 1 = time (z ∘ x) ∧
      rule U δ (Has e S) (time v) (pos v) (tag (z ∘ x)) (pos (z ∘ x)) := by
  unfold stepF
  rw [blockE]
  apply exists_congr
  intro v
  have he := congrFun (env_old z v) (x 0)
  simp only [Function.comp_apply] at he
  simp only [lfpSat_value.eq_6,succ_ok h,rule_ok h,env_lift,ti_map,po_map,env_new,he]
  rfl

variable (O U) (read : Option Cell → Letter U.a) (W : Option Cell → L.Formula (Fin k))
def initF (x : Fin (width k) → Fin m) : Form L k m :=
  .conj (zero O (ti x))
    (either (.conj (rank O (x 0) 0) (zero O (po x)))
      (either (.conj (rank O (x 0) (U.start.val+1)) (zero O (po x)))
        (anyF fun b => .conj (rank O (x 0) (symb U (read b))) (fo (W b) (po x)))))

def update (x : Fin (width k) → Fin m) : Form L k m :=
  either (.read 0 rfl x) (either (initF O U read W x) (stepF O U δ x))

variable {O U read W} {l₀ : List Cell} {c : ℕ → Config U}
def InputOK (e : Fin n ≃ M) (W : Option Cell → L.Formula (Fin k)) (l₀ : List Cell) :=
  ∀ x : Fin k → Fin n, ∀ b, (W b).Realize (e ∘ x) ↔ l₀[addr x]? = b

variable (hw : InputOK e W l₀) (hc : loaded U read l₀ c)
include h hw hc in
lemma init_ok (x : Fin (width k) → Fin m) (z : Fin m → Fin n) :
    lfpSat_value (initF O U read W x) (tab S) (e ∘ z) ↔
    time (z ∘ x) = 0 ∧ row (c 0) (tag (z ∘ x)) (pos (z ∘ x)) := by
  unfold InputOK at hw
  simp only [initF,lfpSat_value.eq_6,zero_ok h,either_ok,rank_ok' h,any_ok,fo_ok,
    Function.comp_assoc,hw,ti_map,po_map,hc.1,row,symb]
  apply and_congr_right; intro _; apply or_congr Iff.rfl; apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,hi,rfl⟩; exact hi
  · exact fun g => ⟨_,g,rfl⟩

def F (φ : body L k) (a₀ : Fin (width k) → M) :=
  lfpUpdate_value φ (fun i => Fin.elim0 i) a₀

variable (a₀ : Fin (width k) → M)
include h hw hc in
lemma update_ok (x : Fin (width k) → Fin n) :
    e ∘ x ∈ F (update O U δ read W (Fin.castAdd (width k))) a₀ S ↔
    e ∘ x ∈ S ∨ (time x = 0 ∧ row (c 0) (tag x) (pos x)) ∨
    ∃ v : Fin (width k) → Fin n, time v + 1 = time x ∧
      rule U δ (Has e S) (time v) (pos v) (tag x) (pos x) := by
  let z := Fin.append x (e.symm ∘ a₀)
  have hz : Fin.append (e ∘ x) a₀ = e ∘ z := by
    funext i
    cases i using Fin.addCases <;> simp only [z,Function.comp_apply,Fin.append_left,Fin.append_right,Equiv.apply_symm_apply]
  have hx : z ∘ Fin.castAdd (width k) = x := by funext i; simp [z]
  change lfpSat_value _ (tab S) (Fin.append (e ∘ x) a₀) ↔ _
  rw [hz,update,either_ok,read_ok,either_ok,init_ok h S hw hc,step_ok h,hx]

lemma rowQ (u : Config U) (q : State U.q) : row u (q.val+1) 0 ↔ q = u.state := by
  unfold row
  have := q.isLt
  rw [← Fin.val_inj]
  omega
lemma rowH (u : Config U) (i : ℕ) : row u 0 i ↔ i = u.pos := by
  unfold row
  omega
lemma rowB (u : Config U) (b : Letter U.a) (i : ℕ) :
    row u (symb U b) i ↔ b = u.tape i := by
  unfold row symb
  have := u.state.isLt
  rw [← Fin.val_inj]
  omega

variable {δ} (hd : ∀ q b, instructions_value U q b = [δ q b])
def advance (δ : Delta U) (u : Config U) :=
  execute_value U u (δ u.state (u.tape u.pos))

include hd hc in
lemma advances (t : ℕ) : c (t+1) = advance δ (c t) := by
  obtain ⟨w,hw',he⟩ := hc.2 t
  rw [hd,List.mem_singleton] at hw'
  subst w
  exact he.symm

lemma emit_sound {R : ℕ → ℕ → ℕ → Prop} {t j y : ℕ} {u : Config U}
    (good : ∀ b, R (symb U b) t y → b = u.tape y)
    (w : Instruction U.q U.a) (g : emit U R w t u.pos j y) :
    row (execute_value U u w) j y := by
  rcases g with g | g | ⟨rfl,rfl⟩ | ⟨hne,b,rfl,hb⟩
  · exact Or.inl g
  · exact Or.inr (.inl g)
  · exact Or.inr (.inr (by simp [symb,execute_value]))
  · exact Or.inr (.inr (by simp [symb,execute_value,hne,good b hb]))

lemma emit_complete {R : ℕ → ℕ → ℕ → Prop} {t j y : ℕ} {u : Config U}
    (good : R (symb U (u.tape y)) t y)
    (w : Instruction U.q U.a) (g : row (execute_value U u w) j y) :
    emit U R w t u.pos j y := by
  rcases g with g | g | g
  · exact Or.inl g
  · exact Or.inr (.inl g)
  · right; right
    by_cases he : y = u.pos
    · left; exact ⟨by simpa [execute_value,he,symb] using g,he⟩
    · right; exact ⟨he,_,by simpa [execute_value,he,symb] using g,good⟩

lemma mem_facts (x : Fin (width k) → Fin n) :
    e ∘ x ∈ facts c e k ↔ row (c (time x)) (tag x) (pos x) := by
  simp [facts,← Function.comp_assoc]

lemma decode {j t i : ℕ} (g : Has e (facts c e k) j t i) : row (c t) j i := by
  obtain ⟨x,hx,rfl,rfl,rfl⟩ := g
  exact (mem_facts _).mp hx

include hd hc in
lemma rule_sound {t i j y : ℕ} (g : rule U δ (Has e (facts c e k)) t i j y) :
    row (c (t+1)) j y := by
  obtain ⟨q,b,hq,hi,hb,ho⟩ := g
  obtain rfl := (rowQ _ _).mp (decode hq)
  have ei := (rowH _ _).mp (decode hi)
  subst i
  obtain rfl := (rowB _ _ _).mp (decode hb)
  rw [advances hc hd]
  exact emit_sound (fun b h' => (rowB _ _ _).mp (decode h')) _ ho

lemma reindex (e : Fin n ≃ M) (y : Fin m → M) : ∃ x, e ∘ x = y :=
  ⟨e.symm ∘ y,by funext i; simp⟩

include h hw hc hd in
lemma sound :
    F (update O U δ read W (Fin.castAdd (width k))) a₀ (facts c e k) ⊆ facts c e k := by
  intro y
  obtain ⟨x,rfl⟩ := reindex e y
  rw [update_ok h _ δ hw hc,mem_facts]
  rintro (hx | ⟨ht,g⟩ | ⟨v,ht,g⟩)
  · exact hx
  · rw [ht]; exact g
  · rw [← ht]; exact rule_sound hc hd g

variable (hn : U.q + U.a + 6 ≤ n) (hp : ∀ t, (c t).pos < n^k)
include h hw hc hd hn hp in
/-- Every pre-fixed table contains every correct fact, by induction on time. -/
lemma complete (hs : F (update O U δ read W (Fin.castAdd (width k))) a₀ S ⊆ S) :
    facts c e k ⊆ S := by
  have allRows (t : ℕ) (ht : t < n^k) (x : Fin (width k) → Fin n)
      (hx : time x = t) (g : row (c t) (tag x) (pos x)) : e ∘ x ∈ S := by
    induction t generalizing x with
    | zero => exact hs ((update_ok h S δ hw hc a₀ x).mpr (.inr (.inl ⟨hx,g⟩)))
    | succ t ih =>
      have prev (j i : ℕ) (hi : i < n^k) (hr : row (c t) j i) : Has e S j t i := by
        have hj : j < n := by
          have := (c t).state.isLt
          have := ((c t).tape i).isLt
          unfold row at hr
          omega
        obtain ⟨y,hy,hy',hy''⟩ := existsCode j t i hj (by omega : t < n^k) hi
        exact ⟨y,ih (by omega) y hy' (by rw [hy,hy'']; exact hr),hy,hy',hy''⟩
      obtain ⟨v,_,vt,vi⟩ := existsCode 0 t (c t).pos (by omega : 0 < n) (by omega : t < n^k) (hp t)
      apply hs
      rw [update_ok h S δ hw hc]
      right; right
      refine ⟨v,by omega,?_⟩
      rw [vt,vi]
      refine ⟨(c t).state,(c t).tape (c t).pos,
        prev _ _ (by omega) ((rowQ ..).mpr rfl),
        prev _ _ (hp t) ((rowH ..).mpr rfl),
        prev _ _ (hp t) ((rowB ..).mpr rfl),?_⟩
      rw [advances hc hd] at g
      exact emit_complete (prev _ _ (addr_lt (po x)) ((rowB ..).mpr rfl)) _ g
  intro y
  obtain ⟨x,rfl⟩ := reindex e y
  rw [mem_facts]
  exact allRows _ (addr_lt (ti x)) x rfl

include h hw hc hd hn hp in
lemma exact_table :
    let G := F (update O U δ read W (Fin.castAdd (width k))) a₀
    (∀ m : ℕ, G^[m] ∅ ⊆ facts c e k) ∧ sInf {S | G S ⊆ S} = facts c e k := by
  intro G
  have hs : G (facts c e k) ⊆ facts c e k := sound h hw hc a₀ hd
  have hm : Monotone G := lfpUpdate_mono _ _ _
  constructor
  · intro m
    induction m with
    | zero => exact Set.empty_subset _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Set.Subset.trans (hm ih) hs
  · exact le_antisymm (sInf_le hs) (le_sInf fun S g => complete h S hw hc a₀ hd hn hp g)

abbrev Outer (L : Language.{u,v}) (m : ℕ) :=
  LfpFormula L (Fin.elim0 : Fin 0 → ℕ) Fin.elim0 m
def emptyT (M : Type w) : Tables M (Fin.elim0 : Fin 0 → ℕ) := fun i => Fin.elim0 i

omit [L.IsRelational] in
lemma closure (φ : Outer L m) :
    ∃ σ : LfpSentence L, ∀ (M : Type w) [L.Structure M],
      lfpHolds_value M σ ↔ ∃ x : Fin m → M, lfpSat_value φ (emptyT M) x := by
  induction m with
  | zero =>
    refine ⟨φ,fun M _ => ⟨fun g => ⟨Fin.elim0,g⟩,?_⟩⟩
    rintro ⟨x,hx⟩
    rw [Subsingleton.elim x Fin.elim0] at hx
    exact hx
  | succ m ih =>
    obtain ⟨σ,hσ⟩ := ih (.neg (.all (.neg (twice φ))))
    refine ⟨σ,fun M _ => ?_⟩
    rw [hσ]
    simp only [lfpSat_value,twice_ok,not_forall,not_not]
    constructor
    · exact fun ⟨x,y,g⟩ => ⟨_,g⟩
    · exact fun ⟨x,g⟩ => ⟨Fin.tail x,x 0,by simpa using g⟩

variable (O)
def query (φ : body L k) : Outer L (width k) :=
  .conj (rank O 0 1) (.conj (zero O (po (id : Fin (width k) → _)))
    (.conj (fo (extremal O (ti (id : Fin (width k) → _)) true) id) (.fix φ id)))

variable {O}
omit [L.IsRelational] in
lemma fix_ok (φ : body L k) (x : Fin (width k) → M) :
    lfpSat_value (.fix φ id : Outer L (width k)) (emptyT M) x ↔
    x ∈ sInf {S | F φ x S ⊆ S} := by
  simp only [lfpSat_value]
  rfl

include h in
lemma query_ok (φ : body L k) (x : Fin (width k) → Fin n) :
    lfpSat_value (query O φ) (emptyT M) (e ∘ x) ↔
    tag x = 1 ∧ pos x = 0 ∧ time x + 1 = n^k ∧
    e ∘ x ∈ sInf {S | F φ (e ∘ x) S ⊆ S} := by
  simp only [query,lfpSat_value.eq_6,rank_ok' h,zero_ok h,fo_ok,Function.comp_id,
    ext_ok h,fix_ok,ti_map,po_map]
  rfl

include h hn in
lemma finalRow (φ : body L k)
    (hf : ∀ x : Fin (width k) → M, sInf {S | F φ x S ⊆ S} = facts c e k) :
    (∃ y, lfpSat_value (query O φ) (emptyT M) y) ↔ (c (n^k-1)).state = 0 := by
  have hpow : 0 < n^k := Nat.pow_pos (by omega)
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := reindex e y
    rw [query_ok h,hf,mem_facts] at hy
    obtain ⟨hj,hi,ht,g⟩ := hy
    rw [hj,hi,show time x = n^k-1 by omega] at g
    exact ((rowQ _ 0).mp g).symm
  · intro g
    obtain ⟨x,hj,ht,hi⟩ := existsCode 1 (n^k-1) 0 (by omega : 1 < n)
      (by omega : n^k-1 < n^k) hpow
    refine ⟨e ∘ x,?_⟩
    rw [query_ok h,hf,mem_facts,hj,hi,ht]
    exact ⟨rfl,rfl,by omega,(rowQ _ 0).mpr g.symm⟩

include hd in
lemma load_exists (read : Option Cell → Letter U.a) (l₀ : List Cell) :
    ∃ c, loaded U read l₀ c := by
  let u : Config U := ⟨U.start,0,fun i => read l₀[i]?⟩
  refine ⟨fun t => (advance δ)^[t] u,rfl,fun t => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  refine ⟨δ _ _,?_,rfl⟩
  rw [hd]; simp

theorem run : run_type.{u,v,w} := by
  intro L inst d s O T det poly
  obtain ⟨r,k,N,U,read,hr,hk,hN,_,hdet,sim⟩ := simulation s T poly
  have du := hdet det
  have singleton : ∀ q b, ∃ i, instructions_value U q b = [i] := du
  choose δ hd using singleton
  obtain ⟨W,hW⟩ := wordFO.{u,v,u,v,w} s (LHom.id L) O r k hr hk
  let φ : body L k := update O U δ read W (Fin.castAdd (width k))
  obtain ⟨σ,hσ⟩ := closure.{u,v,w} (query O φ)
  refine ⟨max N (U.q+U.a+6),r,k,U,read,φ,σ,hr,hk,by omega,du,?_⟩
  intro M str n hn hsize e ho b hb
  obtain ⟨_,bounds,accept⟩ := sim n hn (by omega) b
  have hw : InputOK e W (padded s r n b) := hW (by omega : d+3 ≤ n) e ho b hb
  have enough : U.q + U.a + 6 ≤ n := by omega
  have correct (c) (hc : loaded U read (padded s r n b) c) :
      lfpHolds_value M σ ↔ (c (n^k-1)).state = 0 :=
    (hσ M).trans (finalRow ho enough φ (fun x =>
      (exact_table ho hw hc x hd enough (bounds c hc).2).2))
  obtain ⟨c,hc⟩ := load_exists hd read (padded s r n b)
  refine ⟨?_,⟨c,hc⟩,fun p hp => ⟨correct p hp,fun a =>
    exact_table ho hw hp a hd enough (bounds p hp).2⟩⟩
  rw [accept]
  constructor
  · exact fun g => ⟨c,hc,(correct c hc).mp g⟩
  · rintro ⟨p,hp,g⟩
    exact (correct p hp).mpr g
end
end JointFoundations.FND03.LfpRun
