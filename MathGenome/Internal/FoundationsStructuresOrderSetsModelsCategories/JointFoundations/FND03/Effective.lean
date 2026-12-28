import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Effective
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MachineOps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01

/-!
# Effective finite model theory

The first part uses primitive recursion on finite data. The encodings of
words as natural numbers used by Primrec are internal to the compiler.
All external inputs and outputs use the fields and tables of Machines.

* Effective.cut parses one prefix. Its fuel is bounded by the input length.
  Effective.evalFuel evaluates on a list of assigned values, using the parser
  to locate the second child of implication.
* Circuit.Works describes finite control over parallel tracks. A transition
  updates cells from their neighbours and the first cell. A blank region can
  grow by at most one nonblank cell per transition. Circuit.sweep implements
  this transition by two scans on the one-sided tape.
* Effective.finiteSearch combines the checking and evaluation algorithms
  with unbounded search over positive domain sizes.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03
namespace JointFoundations.FND03
namespace Effective
open Primrec
universe u v

theorem repeatPR {α : Type} [Primcodable α] (a : α) :
    Primrec (fun n : ℕ => List.replicate n a) :=
  (list_map list_range (g := fun _ _ => a) (.const a)).of_eq (by simp)

theorem fieldPR : Primrec fieldBits :=
  list_append.comp (repeatPR true) (.const [false])

theorem fieldsPR : Primrec fields :=
  list_flatMap .id (g := fun _ i => fieldBits i) (fieldPR.comp snd).to₂

theorem headerPR : Primrec header :=
  list_append.comp (fieldPR.comp list_length) fieldsPR

def first (w : Word) : ℕ := (w.takeWhile id).length
def rest (w : Word) : Word := (w.dropWhile id).tail

theorem firstPR : Primrec first := list_length.comp (list_takeWhile .id)
theorem restPR : Primrec rest := list_tail.comp (list_dropWhile .id)

@[simp] theorem first_field (n : ℕ) (w : Word) : first (fieldBits n ++ w) = n := by
  unfold first fieldBits
  induction n <;> simp_all [List.replicate_succ]

@[simp] theorem rest_field (n : ℕ) (w : Word) : rest (fieldBits n ++ w) = w := by
  unfold rest fieldBits
  induction n <;> simp_all [List.replicate_succ]

def readFields (w : Word) (n : ℕ) := (List.range n).map fun i => first (rest^[i] w)
theorem readFieldsPR : Primrec₂ readFields :=
  (list_map (list_range.comp snd) (g := fun p i => first (rest^[i] p.1))
    (fieldPR_aux)).to₂
where
  fieldPR_aux : Primrec₂ (fun p : Word × ℕ => fun i => first (rest^[i] p.1)) :=
    (firstPR.comp (nat_iterate snd (fst.comp fst) (restPR.comp snd).to₂)).to₂

theorem read_fields (xs : List ℕ) (w : Word) :
    readFields (fields xs ++ w) xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold readFields at *
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Function.iterate_succ_apply, Function.iterate_zero_apply]
    change first ((fieldBits x ++ fields xs) ++ w) :: _ = _
    simp only [fields, List.flatMap_cons, List.append_assoc, first_field, rest_field] at *
    exact congrArg (x :: ·) ih

def arities (h : Word) := readFields (rest h) (first h)
theorem aritiesPR : Primrec arities := readFieldsPR.comp restPR firstPR

variable {L : Language.{u,v}} {d : ℕ}
def signatureList (s : Listing L d) := (List.finRange d).map fun i => (s i).1

theorem header_eq (s : Listing L d) : vocabularyCode_value s = header (signatureList s) := by
  simp [header, signatureList, fields, vocabularyCode_value, List.flatMap_map]

@[simp] theorem arities_header (xs : List ℕ) : arities (header xs) = xs := by
  simpa [arities,header] using read_fields xs []

end Effective

open Effective Primrec

theorem constructors : constructors_type := by
  refine ⟨fieldPR,fieldsPR,headerPR,?_,?_,?_,?_⟩
  · exact (fieldsPR.comp (list_cons.comp (.const 1)
      (list_cons.comp fst (list_cons.comp snd (.const []))))).to₂
  · exact (fieldsPR.comp (list_cons.comp (.const 2) (list_cons.comp fst snd))).to₂
  · exact (list_append.comp (list_append.comp (.const _) fst) snd).to₂
  · exact list_append.comp (.const _) .id

theorem tableauHeader : tableauHeader_type := by
  let gen (w : Word) := header ([2,2] ++ List.replicate (first w+2) 1 ++
    List.replicate (first (rest w)+3) 2)
  refine ⟨gen,headerPR.comp (list_append.comp (list_append.comp (.const _)
    ((repeatPR 1).comp (nat_add.comp firstPR (.const 2))))
    ((repeatPR 2).comp (nat_add.comp (firstPR.comp restPR) (.const 3)))),?_⟩
  intro T
  simp [gen, machineCode_value, List.append_assoc]

namespace Effective
universe u v
variable {L : Language.{u,v}} {d : ℕ}

theorem disjointBlocks {α β : Type} {l : List α} (hl : l.Nodup)
    (f : α → List β) (g : β → α) (hn : ∀ a, (f a).Nodup)
    (hg : ∀ a x, x ∈ f a → g x = a) : (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => hn a, hl.imp ?_⟩
  intro a b hab x ha hb
  exact hab ((hg a x ha).symm.trans (hg b x hb))

theorem rowsUnique (n k : ℕ) : (tableRows n k).Nodup := by
  induction k with
  | zero => simp [tableRows]
  | succ k ih =>
    rw [tableRows]
    apply disjointBlocks (List.nodup_finRange n) _ (fun t => t 0)
    · intro a
      apply ih.map
      intro t r e
      funext j
      simpa using congrFun e j.succ
    · intro a x h
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      simp

theorem rowsLength (n k : ℕ) : (tableRows n k).length = n^k := by
  induction k with
  | zero => simp [tableRows]
  | succ k ih =>
    simp [tableRows,List.length_flatMap,ih,pow_succ,Nat.mul_comm]

def positions (s : Listing L d) (n : ℕ) :
    List (Σ i : Fin d, Fin (s i).1 → Fin n) :=
  (List.finRange d).flatMap fun i => (tableRows n (s i).1).map (Sigma.mk i)

theorem positionsUnique (s : Listing L d) (n : ℕ) : (positions s n).Nodup := by
  apply disjointBlocks (List.nodup_finRange d) _ Sigma.fst
  · intro i
    exact (rowsUnique _ _).map (by intro x y h; simpa using h)
  · intro i x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    rfl

theorem assignBits {α : Type} (xs : List α) (hx : xs.Nodup) (w : Word)
    (hw : w.length = xs.length) : ∃ f : α → Bool, xs.map f = w := by
  classical
  induction xs generalizing w with
  | nil => exact ⟨fun _ => false,by simpa using hw⟩
  | cons a xs ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      obtain ⟨ha,hx⟩ := List.nodup_cons.mp hx
      obtain ⟨f,hf⟩ := ih hx w (by simpa using hw)
      refine ⟨Function.update f a b,?_⟩
      rw [List.map_cons,Function.update_self,← hf]
      exact congrArg (b :: ·) (List.map_congr_left fun x h =>
        Function.update_of_ne (by rintro rfl; contradiction) _ _)

def width (n : ℕ) (xs : List ℕ) := (xs.map fun k => n^k).sum
theorem positionsLength (s : Listing L d) (n : ℕ) :
    (positions s n).length = width n (signatureList s) := by
  simp [positions, List.length_flatMap, rowsLength, width, signatureList, Function.comp_def]

theorem codePositions (s : Listing L d) (n : ℕ) (hn : 0 < n)
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool) :
    structureCode_value s n hn b =
      fieldBits n ++ (positions s n).map (fun x => b x.1 x.2) := by
  simp [structureCode_value, positions, List.map_flatMap, Function.comp_def]

def extendWords (ws : List Word) := ws.flatMap fun w => [false :: w, true :: w]
def words (n : ℕ) := extendWords^[n] [ ([] : Word) ]

theorem wordsPR : Primrec words := by
  have e : Primrec extendWords :=
    list_flatMap .id (g := fun _ w => [false :: w,true :: w])
      (list_cons.comp (list_cons.comp (.const false) snd)
        (list_cons.comp (list_cons.comp (.const true) snd) (.const []))).to₂
  exact nat_iterate .id (.const [ ([] : Word) ]) (h := fun _ => extendWords) (e.comp snd).to₂

theorem mem_words (w : Word) (n : ℕ) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    rw [show words (n+1) = extendWords (words n) from Function.iterate_succ_apply' ..]
    cases w with
    | nil => simp [extendWords]
    | cons a w => cases a <;> simp [extendWords,ih]

theorem powerPR : Primrec₂ (fun n k : ℕ => n^k) := by
  refine (nat_rec' (snd (α := ℕ) (β := ℕ)) (.const 1)
    (h := fun p q => q.2 * p.1) (nat_mul.comp (snd.comp snd) (fst.comp fst)).to₂).to₂.of_eq ?_
  intro n k
  induction k <;> simp [*,pow_succ]

theorem widthPR : Primrec₂ width := by
  have su : Primrec (fun xs : List ℕ => xs.sum) := by
    refine (list_foldr .id (.const 0) (h := fun _ p => p.1 + p.2)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
    intro xs
    induction xs <;> simp_all
  exact (su.comp (list_map snd (g := fun p k => p.1^k)
    (powerPR.comp (fst.comp fst) snd).to₂)).to₂

def models (h : Word) (n : ℕ) : List Word :=
  if n = 0 then [] else (words (width n (arities h))).map (fieldBits n ++ ·)

theorem modelsPR : Primrec₂ models := by
  change Primrec (fun p : Word × ℕ => models p.1 p.2)
  exact Primrec.ite (Primrec.eq.comp snd (.const 0)) (.const [])
    (list_map (wordsPR.comp (widthPR.comp snd (aritiesPR.comp fst)))
      (g := fun p w => fieldBits p.2 ++ w)
      (list_append.comp (fieldPR.comp (snd.comp fst)) snd).to₂)

end Effective

theorem enumerate : enumerate_type := by
  refine ⟨models,modelsPR,?_⟩
  intro L d s n w
  rw [models,header_eq,arities_header]
  split
  · subst n; simp
  · next hn =>
    rw [List.mem_map]
    simp only [mem_words, ← positionsLength]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨f,rfl⟩ := assignBits _ (positionsUnique s n) _ hv
      exact ⟨Nat.pos_of_ne_zero hn,fun i t => f ⟨i,t⟩,codePositions ..⟩
    · rintro ⟨hn,b,rfl⟩
      rw [codePositions]
      exact ⟨_,List.length_map _,rfl⟩

namespace Effective

/-- A parser specification with an arbitrary unconsumed suffix. -/
def Reads {α : Type} (code : α → Word) (test : α → Prop)
    (p : Word → Option Word) := ∀ w v, p w = some v ↔
      ∃ a, test a ∧ w = code a ++ v

def scanList {β : Type} (xs : List β) (p : β → Word → Option Word) (w : Word) :=
  xs.foldl (fun u i => u.bind (p i)) (some w)

theorem scan_spec {α β : Type} [Nonempty α] (xs : List β) (hx : xs.Nodup)
    (code : α → Word) (test : β → α → Prop) (p : β → Word → Option Word)
    (hp : ∀ i, Reads code (test i) (p i)) :
    Reads (fun f : β → α => xs.flatMap fun i => code (f i))
      (fun f => ∀ i ∈ xs, test i (f i)) (scanList xs p) := by
  classical
  have fail (ys : List β) : ys.foldl (fun u : Option Word => fun i => u.bind (p i)) none = none := by
    induction ys <;> simp_all only [List.foldl_nil,List.foldl_cons,Option.bind_none]
  induction xs with
  | nil =>
    intro w v
    simp [scanList]
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hx
    intro w v
    have step : scanList (i::xs) p w = (p i w).bind (scanList xs p) := by
      simp only [scanList,List.foldl_cons,Option.bind_some]
      cases p i w
      · exact fail xs
      · rfl
    rw [step, Option.bind_eq_some_iff]
    simp only [hp i _ _, ih hx _ _,List.flatMap_cons,List.append_assoc]
    constructor
    · rintro ⟨u,⟨a,ha,rfl⟩,f,hf,rfl⟩
      refine ⟨Function.update f i a,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa
        · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact hf j hj
      · rw [Function.update_self]
        congr 2
        apply List.flatMap_congr
        intro j hj
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    · rintro ⟨f,hf,rfl⟩
      exact ⟨_,⟨f i,hf i (by simp),rfl⟩,f,fun j hj => hf j (by simp [hj]),rfl⟩

def consume (n : ℕ) (w : Word) := rest^[n] w

theorem consumePR : Primrec₂ consume :=
  (nat_iterate fst snd (h := fun _ => rest) (restPR.comp snd).to₂).to₂

@[simp] theorem consume_fields (xs : List ℕ) (v : Word) :
    consume xs.length (fields xs ++ v) = v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,consume,Function.iterate_succ_apply]
    change rest^[xs.length] (rest ((fieldBits a ++ fields xs) ++ v)) = v
    rw [List.append_assoc,rest_field]
    exact ih

abbrev instrBits {q a} := fun (i : Instruction q a) => fields [i.1.val,i.2.1.val,i.2.2.val]

def checkInstr (q a : ℕ) (w : Word) :=
  let j := first w
  let x := first (rest w)
  let d := first (rest (rest w))
  let v := consume 3 w
  if j < q+2 ∧ x < a+3 ∧ d < 3 ∧ w = fields [j,x,d] ++ v then some v else none

theorem checkInstr_spec (q a : ℕ) :
    Reads (@instrBits q a) (fun _ => True) (checkInstr q a) := by
  intro w v
  constructor
  · simp only [checkInstr]
    split
    · next h =>
      intro e
      exact ⟨(⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2.1⟩), trivial, by
        rw [← Option.some.inj e]; exact h.2.2.2⟩
    · simp
  · rintro ⟨⟨j,x,d⟩,_,rfl⟩
    simp [checkInstr, instrBits, fields, List.append_assoc, consume,
      Function.iterate_succ_apply]

def rowBits {q a} (r : List (Instruction q a)) :=
  fieldBits r.length ++ r.flatMap fun i => fields [i.1.val,i.2.1.val,i.2.2.val]

def checkRow (q a j : ℕ) (w : Word) :=
  let n := first w
  if (j = 0 ∨ j = 1 ∨ n ≤ 1) ∧ w = fieldBits n ++ rest w then
    scanList (List.range n) (fun _ => checkInstr q a) (rest w)
  else none

theorem scanFin {α : Type} [Nonempty α] (n : ℕ)
    (code : α → Word) (test : ℕ → α → Prop) (p : ℕ → Word → Option Word)
    (hp : ∀ i, Reads code (test i) (p i)) :
    Reads (fun f : Fin n → α => (List.finRange n).flatMap fun i => code (f i))
      (fun f => ∀ i, test i.val (f i)) (scanList (List.range n) p) := by
  have e : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  intro w v
  rw [e]
  simp only [scanList,List.foldl_map]
  simpa [scanList,List.foldl_map] using
    scan_spec _ (List.nodup_finRange n) code (fun i => test i.val) (fun i => p i.val)
      (fun i => hp i.val) w v

def rowOK {q a} (j : ℕ) (r : List (Instruction q a)) := j = 0 ∨ j = 1 ∨ r.length ≤ 1

theorem checkRow_spec (q a j : ℕ) : Reads (@rowBits q a) (rowOK j) (checkRow q a j) := by
  intro w v
  have h := fun n => scanFin n (@instrBits q a) (fun _ _ => True) (fun _ => checkInstr q a)
    (fun _ => checkInstr_spec q a)
  constructor
  · simp only [checkRow]
    split
    · next hw =>
      intro e
      obtain ⟨f,_,hf⟩ := (h _ _ _).mp e
      refine ⟨(List.finRange _).map f,by simpa [rowOK] using hw.1,?_⟩
      simpa [rowBits,List.flatMap_map,List.append_assoc] using
        hw.2.trans (congrArg (fieldBits (first w) ++ ·) hf)
    · simp
  · rintro ⟨r,hr,rfl⟩
    rw [rowBits,List.append_assoc,checkRow]
    simp only [first_field,rest_field, and_true, ite_eq_left (show j = 0 ∨ j = 1 ∨ r.length ≤ 1 from hr)]
    apply (h _ _ _).mpr
    refine ⟨r.get,fun _ => trivial,?_⟩
    have hh := congrArg (fun l => l.flatMap instrBits) (List.ofFn_get r)
    rw [List.ofFn_eq_map,List.flatMap_map] at hh
    exact congrArg (· ++ v) hh.symm

def checkTable (q a : ℕ) := scanList (List.range (q+2)) fun j =>
  scanList (List.range (a+3)) fun _ => checkRow q a j

def tableBits {q a} (t : State q → Letter a → List (Instruction q a)) :=
  (List.finRange (q+2)).flatMap fun j =>
    (List.finRange (a+3)).flatMap fun x => rowBits (t j x)

theorem checkTable_spec (q a : ℕ) :
    Reads (@tableBits q a) (fun t => ∀ j x, rowOK j.val (t j x)) (checkTable q a) :=
  scanFin (q+2) (fun t : Letter a → List (Instruction q a) => (List.finRange (a+3)).flatMap fun x => rowBits (t x)) (fun j t => ∀ x, rowOK j (t x))
    (fun j => scanList (List.range (a+3)) fun _ => checkRow q a j)
    (fun j => scanFin (a+3) (@rowBits q a) (fun _ => rowOK j) (fun _ => checkRow q a j)
      (fun _ => checkRow_spec q a j))

theorem det_iff (T : Machine) :
    deterministic_value T ↔ ∀ j x, rowOK j.val (T.table j x) := by
  unfold deterministic_value
  apply forall_congr'
  intro j
  apply forall_congr'
  intro x
  have e0 : j.val = 0 ↔ j = 0 := by rw [Fin.ext_iff]; simp
  have e1 : j.val = 1 ↔ j = 1 := by rw [Fin.ext_iff]; simp
  rw [rowOK,e0,e1,instructions_value]
  split
  · next h => simp [or_assoc.symm,h]
  · next h =>
    obtain ⟨h0,h1⟩ := not_or.mp h
    cases T.table j x <;> simp [h0,h1]

def checkMachine (w : Word) :=
  let q := first w
  let a := first (rest w)
  let j := first (rest (rest w))
  let u := consume 3 w
  decide (j < q+2 ∧ w = fields [q,a,j] ++ u ∧ checkTable q a u = some [])

theorem machine_spec (w : Word) :
    checkMachine w = true ↔ ∃ T, machineCode_value T = w ∧ deterministic_value T := by
  constructor
  · simp only [checkMachine, decide_eq_true_eq]
    rintro ⟨hj,hw,ht⟩
    obtain ⟨t,hok,he⟩ := (checkTable_spec _ _ _ _).mp ht
    rw [List.append_nil] at he
    refine ⟨⟨_,_,⟨_,hj⟩,t⟩,?_,(det_iff _).mpr hok⟩
    rw [he] at hw
    symm
    simpa [fields,machineCode_value,tableBits,rowBits,List.append_assoc] using hw
  · rintro ⟨T,rfl,hT⟩
    have ht := (checkTable_spec T.q T.a (tableBits T.table) []).mpr
      ⟨T.table,(det_iff _).mp hT,by simp⟩
    have he : machineCode_value T = fields [T.q,T.a,T.start.val] ++ tableBits T.table := by
      simp [fields,machineCode_value,tableBits,rowBits,List.append_assoc]
    rw [he]
    simp [checkMachine, fields, List.append_assoc, consume, Function.iterate_succ_apply,ht]

variable {X : Type} [Primcodable X] {q a j : X → ℕ} {w : X → Word}

theorem scanPR {n : X → ℕ} (hn : Primrec n)
    (p : X → ℕ → Word → Option Word)
    (hp : Primrec (fun z : (X × ℕ) × Word => p z.1.1 z.1.2 z.2))
    (hw : Primrec w) : Primrec fun x => scanList (List.range (n x)) (p x) (w x) := by
  exact list_foldl (list_range.comp hn) (option_some.comp hw)
    (h := fun x y => y.1.bind (p x y.2))
    (option_bind (fst.comp snd) (g := fun z v => p z.1 z.2.2 v)
      (hp.comp (((fst.comp fst).pair (snd.comp (snd.comp fst))).pair snd)).to₂).to₂

theorem instrPR (hq : Primrec q) (ha : Primrec a) (hw : Primrec w) :
    Primrec fun x => checkInstr (q x) (a x) (w x) := by
  have hj := firstPR.comp hw
  have hx := firstPR.comp (restPR.comp hw)
  have hd := firstPR.comp (restPR.comp (restPR.comp hw))
  have hv := consumePR.comp (.const 3) hw
  have hc := fieldsPR.comp (list_cons.comp hj (list_cons.comp hx (list_cons.comp hd (.const []))))
  exact Primrec.ite ((nat_lt.comp hj (nat_add.comp hq (.const 2))).and
    ((nat_lt.comp hx (nat_add.comp ha (.const 3))).and ((nat_lt.comp hd (.const 3)).and
      (Primrec.eq.comp hw (list_append.comp hc hv))))) (option_some.comp hv) (.const none)

theorem rowPR (hq : Primrec q) (ha : Primrec a) (hj : Primrec j) (hw : Primrec w) :
    Primrec fun x => checkRow (q x) (a x) (j x) (w x) := by
  have hn := firstPR.comp hw
  exact Primrec.ite (((Primrec.eq.comp hj (.const 0)).or
    ((Primrec.eq.comp hj (.const 1)).or (nat_le.comp hn (.const 1)))).and
    (Primrec.eq.comp hw (list_append.comp (fieldPR.comp hn) (restPR.comp hw))))
    (scanPR hn (fun x _ => checkInstr (q x) (a x))
      (instrPR (hq.comp (fst.comp fst)) (ha.comp (fst.comp fst)) snd) (restPR.comp hw))
    (.const none)

theorem tablePR (hq : Primrec q) (ha : Primrec a) (hw : Primrec w) :
    Primrec fun x => checkTable (q x) (a x) (w x) := by
  refine scanPR (nat_add.comp hq (.const 2)) (fun x j =>
    scanList (List.range (a x + 3)) fun _ => checkRow (q x) (a x) j) ?_ hw
  refine scanPR (nat_add.comp (ha.comp (fst.comp fst)) (.const 3))
    (fun z _ => checkRow (q z.1.1) (a z.1.1) z.1.2) ?_ snd
  exact rowPR (hq.comp ((fst.comp fst).comp (fst.comp fst)))
    (ha.comp ((fst.comp fst).comp (fst.comp fst))) ((snd.comp fst).comp (fst.comp fst)) snd

theorem machinePR : Primrec checkMachine := by
  have ha := firstPR.comp restPR
  have hj := firstPR.comp (restPR.comp restPR)
  have hu := consumePR.comp (.const 3) Primrec.id
  have hc := fieldsPR.comp (list_cons.comp firstPR (list_cons.comp ha (list_cons.comp hj (.const []))))
  exact ((nat_lt.comp hj (nat_add.comp firstPR (.const 2))).and
    ((Primrec.eq.comp Primrec.id (list_append.comp hc hu)).and
      (Primrec.eq.comp (tablePR firstPR ha hu) (.const (some []))))).decide
end Effective

theorem machineCheck : machineCheck_type := ⟨checkMachine,machinePR,machine_spec⟩

namespace Effective
universe u v
variable {L : Language.{u,v}} [L.IsRelational] {d k : ℕ}

def level (k : ℕ) (w : Word) :=
  if first w < k ∧ w = fieldBits (first w) ++ rest w then some (rest w) else none

theorem level_spec (k : ℕ) : Reads fieldBits (fun i => i < k) (level k) := by
  intro w v
  constructor
  · unfold level
    split
    · next h => intro e; exact ⟨_,h.1,by rw [← Option.some.inj e]; exact h.2⟩
    · simp
  · rintro ⟨i,hi,rfl⟩; simp [level,hi]

theorem level_term (w v : Word) :
    level k w = some v ↔ ∃ x : L.Term (Empty ⊕ Fin k), w = variableBits x ++ v := by
  rw [level_spec k w v]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨.var (.inr ⟨i,hi⟩),rfl⟩
  · rintro ⟨x,rfl⟩
    cases x with
    | var i =>
      rcases i with i | i
      · exact isEmptyElim i
      · exact ⟨i.val,i.isLt,rfl⟩
    | func f _ => exact isEmptyElim f

def args (k n : ℕ) := scanList (List.range n) fun _ => level k

theorem args_spec (n : ℕ) (w v : Word) :
    args k n w = some v ↔ ∃ t : Fin n → L.Term (Empty ⊕ Fin k),
      w = ((List.finRange n).flatMap fun i => variableBits (t i)) ++ v := by
  rw [args,scanFin n fieldBits (fun _ i => i < k) (fun _ => level k)
    (fun _ => level_spec k) w v]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨fun i => .var (.inr ⟨f i,hf i⟩),rfl⟩
  · rintro ⟨t,rfl⟩
    have h (i : Fin n) : ∃ j, j < k ∧ variableBits (t i) = fieldBits j := by
      simpa using (level_spec k _ []).mp ((level_term (L := L) _ _).mpr ⟨t i,rfl⟩)
    choose f hf he using h
    exact ⟨f,hf,by simp only [he]⟩

def relation (xs : List ℕ) (k : ℕ) (w : Word) :=
  if first w < xs.length ∧ w = fieldBits (first w) ++ rest w then
    args k (xs.getD (first w) 0) (rest w)
  else none

omit [L.IsRelational] in
theorem arityAt (s : Listing L d) (i : Fin d) :
    (signatureList s).getD i.val 0 = (s i).1 := by
  simp [signatureList,List.getD]

theorem relation_spec (s : Listing L d) (w v : Word) :
    relation (signatureList s) k w = some v ↔
    ∃ (n : ℕ) (R : L.Relations n) (t : Fin n → L.Term (Empty ⊕ Fin k)),
      w = fieldBits (s.symm ⟨n,R⟩).val ++
        ((List.finRange n).flatMap fun i => variableBits (t i)) ++ v := by
  have len : (signatureList s).length = d := by simp [signatureList]
  constructor
  · rw [relation,len]
    split
    · next h =>
      let i : Fin d := ⟨first w,h.1⟩
      rw [arityAt s i,args_spec (L := L)]
      rintro ⟨t,ht⟩
      refine ⟨_,(s i).2,t,?_⟩
      rw [Sigma.eta,s.symm_apply_apply,List.append_assoc,← ht]
      exact h.2
    · simp
  · rintro ⟨n,R,t,rfl⟩
    rw [List.append_assoc,relation,len]
    simp only [first_field,rest_field,Fin.isLt,and_self,ite_true,arityAt]
    rw [s.apply_symm_apply]
    exact (args_spec (L := L) _ _ _).mpr ⟨t,rfl⟩

abbrev Query := ℕ × Word

def body (xs : List ℕ) (k : ℕ) (tag : ℕ) (w : Word) (r : Query → Option Word) :=
  if tag = 0 then some w
  else if tag = 1 then (level k w).bind (level k)
  else if tag = 2 then relation xs k w
  else if tag = 3 then (r (k,w)).bind (fun v => r (k,v))
  else if tag = 4 then r (k+1,w)
  else none

def stepCut (xs : List ℕ) (x : Query) (r : Query → Option Word) :=
  if x.2 = fieldBits (first x.2) ++ rest x.2 then
    body xs x.1 (first x.2) (rest x.2) r
  else none

def cut (xs : List ℕ) : ℕ → Query → Option Word
  | 0, _ => none
  | n+1, x => stepCut xs x (cut xs n)

@[simp] theorem cut_field (xs : List ℕ) (n k tag : ℕ) (w : Word) :
    cut xs (n+1) (k,fieldBits tag ++ w) = body xs k tag w (cut xs n) := by
  simp [cut,stepCut]

theorem sound (s : Listing L d) (n k : ℕ) (w v : Word)
    (h : cut (signatureList s) n (k,w) = some v) :
    ∃ p : L.BoundedFormula Empty k, w = formulaBits s p ++ v := by
  induction n generalizing k w v with
  | zero => simp [cut] at h
  | succ n ih =>
    simp only [cut,stepCut] at h
    split at h
    · next e =>
      rw [e]
      generalize first w = tag, rest w = u at *
      unfold body at h
      split at h
      · next et => subst tag; exact ⟨.falsum,by rw [← Option.some.inj h]; rfl⟩
      split at h
      · next et =>
        subst tag
        obtain ⟨a,hx,hy⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x,hx⟩ := (level_term (L := L) _ _).mp hx
        obtain ⟨y,hy⟩ := (level_term (L := L) _ _).mp hy
        exact ⟨.equal x y,by simp [formulaBits,hx,hy,List.append_assoc]⟩
      split at h
      · next et =>
        subst tag
        obtain ⟨m,R,t,ht⟩ := (relation_spec s _ _).mp h
        exact ⟨.rel R t,by simp [formulaBits,ht,List.append_assoc]⟩
      split at h
      · next et =>
        subst tag
        obtain ⟨a,hx,hy⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x,hx⟩ := ih _ _ _ hx
        obtain ⟨y,hy⟩ := ih _ _ _ hy
        exact ⟨.imp x y,by simp [formulaBits,hx,hy,List.append_assoc]⟩
      split at h
      · next et =>
        subst tag
        obtain ⟨x,hx⟩ := ih _ _ _ h
        exact ⟨.all x,by simp [formulaBits,hx,List.append_assoc]⟩
      · contradiction
    · contradiction

theorem completeCut (s : Listing L d) (p : L.BoundedFormula Empty k)
    (v : Word) (n : ℕ) (hn : (formulaBits s p).length ≤ n) :
    cut (signatureList s) n (k,formulaBits s p ++ v) = some v := by
  induction p generalizing n v with
  | falsum =>
    cases n
    · simp [formulaBits,fieldBits] at hn
    · simp [formulaBits,body]
  | equal x y =>
    cases n
    · simp [formulaBits,fieldBits] at hn
    · simp only [formulaBits,List.append_assoc,cut_field]
      have h := (level_term (L := L) (k := _) _ (variableBits y ++ v)).mpr ⟨x,rfl⟩
      have g := (level_term (L := L) (k := _) _ v).mpr ⟨y,rfl⟩
      simp [body,h,g]
  | rel R t =>
    cases n
    · simp [formulaBits,fieldBits] at hn
    · rw [formulaBits,List.append_assoc,List.append_assoc,cut_field]
      simp only [body, ↓reduceIte]
      apply (relation_spec s _ _).mpr
      exact ⟨_,R,t,by simp [List.append_assoc]⟩
  | imp p q hp hq =>
    simp [formulaBits,fieldBits] at hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [formulaBits,List.append_assoc,cut_field]
      simp [body,hp (formulaBits s q ++ v) n (by omega),hq v n (by omega)]
  | all p hp =>
    simp [formulaBits,fieldBits] at hn
    cases n with
    | zero => omega
    | succ n => simp [formulaBits,List.append_assoc,body,hp v n (by omega)]

def rawLanguage (xs : List ℕ) : Language := ⟨fun _ => Empty,fun k => {i : Fin xs.length // xs.get i = k}⟩
instance (xs : List ℕ) : (rawLanguage xs).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

def listing (xs : List ℕ) : Listing (rawLanguage xs) xs.length where
  toFun i := ⟨xs.get i,i,rfl⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_,i,rfl⟩; rfl

@[simp] theorem listing_signature (xs : List ℕ) : signatureList (listing xs) = xs := by
  change (List.finRange _).map xs.get = xs
  rw [← List.ofFn_eq_map,List.ofFn_get]

theorem suffixCut (xs : List ℕ) (n k : ℕ) (w v : Word)
    (h : cut xs n (k,w) = some v) : ∃ u, w = u ++ v := by
  obtain ⟨p,hp⟩ := sound (listing xs) n k w v (by simpa using h)
  exact ⟨_,hp⟩

/-- Primitive recursion with a finite, computably generated set of subqueries. -/
theorem fuelPR {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (f : A → ℕ → B → C) (kids : A → B → List B)
    (step : A → B → List (B × C) → C)
    (base : Primrec₂ (fun a b => f a 0 b)) (hk : Primrec₂ kids)
    (hs : Primrec (fun z : (A × B) × List (B × C) => step z.1.1 z.1.2 z.2))
    (he : ∀ a n b, step a b ((kids a b).map fun i => (i,f a n i)) = f a (n+1) b) :
    Primrec₂ (fun a (p : ℕ × B) => f a p.1 p.2) := by
  let F (a : A) (p : ℕ × B) := (p.2,f a p.1 p.2)
  let l (a : A) (p : ℕ × B) :=
    if p.1 = 0 then [] else (kids a p.2).map fun b => (p.1-1,b)
  let g (a : A) (z : (ℕ × B) × List (B × C)) :=
    some (z.1.2,if z.1.1 = 0 then f a 0 z.1.2 else step a z.1.2 z.2)
  have hF : Primrec₂ F := by
    refine nat_omega_rec F (m := fun _ p => p.1) (l := l) (g := g)
      (fst.comp snd).to₂ ?_ ?_ ?_ ?_
    · exact (Primrec.ite (Primrec.eq.comp (fst.comp snd) (.const 0)) (.const [])
        (list_map (hk.comp fst (snd.comp snd)) (g := fun z b => (z.2.1-1,b))
          ((nat_sub.comp (fst.comp (snd.comp fst)) (.const 1)).pair snd).to₂)).to₂
    · have hb := snd.comp (fst.comp (snd (α := A) (β := (ℕ × B) × List (B × C))))
      exact (option_some.comp (hb.pair (Primrec.ite
        (Primrec.eq.comp (fst.comp (fst.comp snd)) (.const 0)) (base.comp fst hb)
        (hs.comp ((fst.pair hb).pair (snd.comp snd)))))).to₂
    · rintro a ⟨n,b⟩ x hx
      cases n <;> simp [l] at hx
      obtain ⟨y,_,rfl⟩ := hx
      simp
    · rintro a ⟨n,b⟩
      cases n <;> simp [g,F,l,Function.comp_def,he]
  exact snd.comp₂ hF

def queries (x : Query) : List Query :=
  (x.1+1,rest x.2) :: (List.range ((rest x.2).length+1)).map fun i =>
    (x.1,(rest x.2).drop i)

abbrev Results := List (Query × Option Word)
def answer (t : Results) (x : Query) := (@List.lookup Query _ instBEqOfDecidableEq x t).getD none

theorem stepCut_eq (xs : List ℕ) (n : ℕ) (x : Query) :
    stepCut xs x (answer ((queries x).map fun i => (i,cut xs n i))) = cut xs (n+1) x := by
  let r := answer ((queries x).map fun i => (i,cut xs n i))
  have e (i : Query) (hi : i ∈ queries x) : r i = cut xs n i := by
    let : BEq Query := instBEqOfDecidableEq
    simp only [r,answer,List.lookup_graph (cut xs n) hi, Option.getD_some]
  have ha := e (x.1+1,rest x.2) (List.mem_cons_self ..)
  have hs (v : Word) (h : ∃ u, rest x.2 = u ++ v) : r (x.1,v) = cut xs n (x.1,v) := by
    apply e
    obtain ⟨u,hu⟩ := h
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨u.length,by simp [hu],by simp [hu]⟩
  have h0 := hs (rest x.2) ⟨[],rfl⟩
  change stepCut xs x r = stepCut xs x (cut xs n)
  simp only [stepCut,body,ha,h0]
  cases h : cut xs n (x.1,rest x.2) with
  | none => rfl
  | some v => simp only [Option.bind_some,hs v (suffixCut _ _ _ _ _ h)]

variable {X : Type} [Primcodable X] {w : X → Word}
variable {k' : X → ℕ} {xs : X → List ℕ} {t : X → Results}
theorem levelPR (hk : Primrec k') (hw : Primrec w) :
    Primrec fun x => level (k' x) (w x) :=
  Primrec.ite ((nat_lt.comp (firstPR.comp hw) hk).and
    (Primrec.eq.comp hw (list_append.comp (fieldPR.comp (firstPR.comp hw)) (restPR.comp hw))))
    (option_some.comp (restPR.comp hw)) (.const none)

theorem relationPR (hx : Primrec xs) (hk : Primrec k') (hw : Primrec w) :
    Primrec fun x => relation (xs x) (k' x) (w x) :=
  Primrec.ite ((nat_lt.comp (firstPR.comp hw) (list_length.comp hx)).and
    (Primrec.eq.comp hw (list_append.comp (fieldPR.comp (firstPR.comp hw)) (restPR.comp hw))))
    (scanPR ((list_getD 0).comp hx (firstPR.comp hw)) (fun x _ => level (k' x))
      (levelPR (hk.comp (fst.comp fst)) snd) (restPR.comp hw)) (.const none)

theorem answerPR (ht : Primrec t) (hk : Primrec k') (hw : Primrec w) :
    Primrec fun x => answer (t x) (k' x,w x) :=
  option_getD.comp (listLookup.comp (hk.pair hw) ht) (.const none)

theorem bodyPR {tag : X → ℕ} (hx : Primrec xs) (hk : Primrec k') (hg : Primrec tag)
    (hw : Primrec w) (ht : Primrec t) :
    Primrec fun x => body (xs x) (k' x) (tag x) (w x) (answer (t x)) :=
  Primrec.ite (Primrec.eq.comp hg (.const 0)) (option_some.comp hw)
    (Primrec.ite (Primrec.eq.comp hg (.const 1))
      (option_bind (levelPR hk hw) (g := fun x => level (k' x))
        (levelPR (hk.comp fst) snd).to₂)
    (Primrec.ite (Primrec.eq.comp hg (.const 2)) (relationPR hx hk hw)
    (Primrec.ite (Primrec.eq.comp hg (.const 3))
      (option_bind (answerPR ht hk hw) (g := fun x v => answer (t x) (k' x,v))
        (answerPR (ht.comp fst) (hk.comp fst) snd).to₂)
    (Primrec.ite (Primrec.eq.comp hg (.const 4))
      (answerPR ht (Primrec.succ.comp hk) hw) (.const none)))))

theorem queriesPR : Primrec queries := by
  have hr := restPR.comp (snd (α := ℕ))
  exact list_cons.comp ((Primrec.succ.comp fst).pair hr)
    (list_map (list_range.comp (Primrec.succ.comp (list_length.comp hr)))
      (g := fun x i => (x.1,(rest x.2).drop i))
      ((fst.comp fst).pair (list_drop.comp snd (hr.comp fst))).to₂)

theorem cutPR : Primrec₂ (fun xs (p : ℕ × Query) => cut xs p.1 p.2) := by
  refine fuelPR cut (fun _ => queries) (fun xs x t => stepCut xs x (answer t))
    (.const none) (queriesPR.comp snd).to₂ ?_ stepCut_eq
  have hw := snd.comp (snd.comp (fst (α := List ℕ × Query) (β := Results)))
  exact Primrec.ite (Primrec.eq.comp hw (list_append.comp (fieldPR.comp (firstPR.comp hw))
    (restPR.comp hw))) (bodyPR (fst.comp fst) (fst.comp (snd.comp fst))
      (firstPR.comp hw) (restPR.comp hw) snd) (.const none)


def splitTree (x : Word × Query) :=
  (cut (arities x.1) x.2.2.length x.2).map fun v =>
    (x.2.2.take (x.2.2.length-v.length),v)

theorem splitPR : Primrec splitTree := by
  have hw := snd.comp (snd (α := Word) (β := Query))
  exact option_map (cutPR.comp (aritiesPR.comp fst) ((list_length.comp hw).pair snd))
    (g := fun x v => (x.2.2.take (x.2.2.length-v.length),v))
    ((list_take.comp (nat_sub.comp (list_length.comp (hw.comp fst))
      (list_length.comp snd)) (hw.comp fst)).pair snd).to₂

def payload (w : Word) := consume (first w) (rest w)
theorem payloadPR : Primrec payload := consumePR.comp firstPR restPR

@[simp] theorem payload_header (xs : List ℕ) (v : Word) : payload (header xs ++ v) = v := by
  simp [payload,header,List.append_assoc]

@[simp] theorem signature_header (xs : List ℕ) (v : Word) :
    arities (header xs ++ v) = xs := by
  simp [arities,header,List.append_assoc,read_fields]

def valid (w : Word) :=
  decide (cut (arities w) (payload w).length (0,payload w) = some [])

theorem validPR : Primrec valid :=
  (Primrec.eq.comp (cutPR.comp aritiesPR ((list_length.comp payloadPR).pair
    ((Primrec.const 0).pair payloadPR))) (.const (some []))).decide

end Effective

theorem traversal : traversal_type := by
  refine ⟨splitTree,splitPR,?_⟩
  intro L _ d s k w a b
  rw [header_eq,splitTree]
  simp only [arities_header, Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨v,h,hv,rfl⟩
    obtain ⟨p,rfl⟩ := sound s _ _ _ _ h
    simp at hv
    subst a
    exact ⟨rfl,p,rfl⟩
  · rintro ⟨rfl,p,rfl⟩
    exact ⟨_,completeCut s p b _ (by simp),by simp⟩

theorem sentenceCheck : sentenceCheck_type := by
  refine ⟨valid,validPR,?_⟩
  intro L _ d s w
  simp only [valid,header_eq,signature_header,payload_header,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := sound s _ _ _ _ h
    exact ⟨p,by simpa using hp.symm⟩
  · rintro ⟨p,rfl⟩
    simpa using completeCut s p [] _ le_rfl

namespace Effective
universe u v
variable {L : Language.{u,v}} {d k n : ℕ}

def tuple {m : ℕ} (x : Fin k → Fin m) : List ℕ := (List.finRange k).map fun i => (x i).val

theorem tuple_inj {m : ℕ} : Function.Injective (@tuple k m) := by
  intro x y h
  funext i
  apply Fin.ext
  simpa [tuple] using congrArg (fun l => l[i.val]?) h

@[simp] theorem tuple_get {m : ℕ} (x : Fin k → Fin m) (i : Fin k) :
    (tuple x).getD i.val 0 = (x i).val := by simp [tuple,List.getD]

@[simp] theorem tuple_snoc {m : ℕ} (x : Fin k → Fin m) (a : Fin m) :
    tuple (Fin.snoc x a) = tuple x ++ [a.val] := by
  simp [tuple,List.finRange_succ_last,List.map_append,Function.comp_def]

theorem tuple_cons {m : ℕ} (x : Fin k → Fin m) (a : Fin m) :
    tuple (Fin.cons a x) = a.val :: tuple x := by
  simp [tuple,List.finRange_succ,Function.comp_def]

def nextRows (m : ℕ) (rs : List (List ℕ)) :=
  (List.range m).flatMap fun i => rs.map (i :: ·)

def rows (m k : ℕ) := (nextRows m)^[k] [ ([] : List ℕ) ]

theorem rows_eq (m k : ℕ) : rows m k = (tableRows m k).map tuple := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : List.range m = (List.finRange m).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [show rows m (k+1) = nextRows m (rows m k) from Function.iterate_succ_apply' ..,ih]
    simp only [nextRows,e,tableRows,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,tuple_cons]

theorem rowsPR : Primrec₂ rows := by
  have hn : Primrec₂ nextRows :=
    (list_flatMap (list_range.comp fst) (g := fun (p : ℕ × List (List ℕ)) i => p.2.map (i :: ·))
      (list_map (snd.comp fst) (g := fun z t => z.2 :: t)
        (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact (nat_iterate snd (.const [ ([] : List ℕ) ]) (h := fun p => nextRows p.1)
    (hn.comp (fst.comp fst) snd).to₂).to₂

abbrev Key := ℕ × List ℕ
def keys (xs : List ℕ) (m : ℕ) : List Key :=
  (List.range xs.length).flatMap fun i =>
    (rows m (xs.getD i 0)).map fun t => (i,t)

theorem keysPR : Primrec₂ keys :=
  (list_flatMap (list_range.comp (list_length.comp fst))
    (g := fun p i => (rows p.2 (p.1.getD i 0)).map fun t => (i,t))
    (list_map (rowsPR.comp (snd.comp fst) ((list_getD 0).comp (fst.comp fst) snd))
      (g := fun z t => (z.2,t)) ((snd.comp fst).pair snd).to₂).to₂).to₂

abbrev Pos (s : Listing L d) (m : ℕ) := Σ i : Fin d, Fin (s i).1 → Fin m
def key {s : Listing L d} {m : ℕ} (x : Pos s m) : Key := (x.1.val,tuple x.2)

theorem key_inj (s : Listing L d) (m : ℕ) : Function.Injective (@key _ _ s m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  have h : i = j := Fin.ext (congrArg Prod.fst e)
  subst j
  have h : x = y := tuple_inj (congrArg Prod.snd e)
  rw [h]

theorem keys_eq (s : Listing L d) (m : ℕ) :
    keys (signatureList s) m = (positions s m).map key := by
  have e : List.range (signatureList s).length = (List.finRange d).map Fin.val := by
    apply List.ext_getElem <;> simp [signatureList]
  rw [keys,e,List.flatMap_map,positions,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [arityAt,rows_eq,List.map_map,Function.comp_def,key]

theorem memRows {m : ℕ} (x : Fin k → Fin m) : x ∈ tableRows m k := by
  induction k with
  | zero =>
    rw [tableRows,List.mem_singleton]
    funext i
    exact i.elim0
  | succ k ih =>
    rw [tableRows]
    exact List.mem_flatMap.mpr ⟨x 0,List.mem_finRange _,List.mem_map.mpr
      ⟨Fin.tail x,ih _,by simp⟩⟩

def index {α : Type} [DecidableEq α] (x : α) (l : List α) := l.idxOf x

theorem index_map {α β : Type} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {l : List α} {x : α} (h : x ∈ l) (b : α → Bool) :
    (l.map b).getD (index (f x) (l.map f)) false = b x := by
  have e := List.getElem?_idxOf (List.mem_map_of_mem (f := f) h)
  rw [List.getElem?_map,Option.map_eq_some_iff] at e
  obtain ⟨y,hy,he⟩ := e
  obtain rfl := hf he
  simp only [List.getD,index,List.getElem?_map,hy,Option.map_some,Option.getD_some]

def readRel (xs : List ℕ) (m : Word) (i : ℕ) (t : List ℕ) :=
  (rest m).getD (index (i,t) (keys xs (first m))) false

theorem readRel_spec (s : Listing L d) (hn : 0 < n)
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool)
    (i : Fin d) (t : Fin (s i).1 → Fin n) :
    readRel (signatureList s) (structureCode_value s n hn b) i.val (tuple t) = b i t := by
  have h : (⟨i,t⟩ : Pos s n) ∈ positions s n :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨t,memRows _,rfl⟩⟩
  rw [readRel,codePositions,rest_field,first_field,keys_eq]
  exact index_map (key_inj s n) h (fun x => b x.1 x.2)

variable [L.IsRelational]

def vals (env : List ℕ) (w : Word) (l : ℕ) :=
  (readFields w l).map fun i => env.getD i 0

def atom (xs : List ℕ) (m : Word) (env : List ℕ) (w : Word) :=
  readRel xs m (first w) (vals env (rest w) (xs.getD (first w) 0))

theorem termBits (x : L.Term (Empty ⊕ Fin k)) :
    variableBits x = fieldBits (first (variableBits x)) := by
  cases x with
  | var i =>
    rcases i with i | i
    · exact isEmptyElim i
    · have h := first_field i.val []
      simp [variableBits, show first (fieldBits i.val) = i.val by simpa using h]
  | func f _ => exact isEmptyElim f

theorem termLookup [L.Structure (Fin n)] (env : Fin k → Fin n)
    (x : L.Term (Empty ⊕ Fin k)) (v : Word) :
    (tuple env).getD (first (variableBits x ++ v)) 0 =
      (x.realize (Sum.elim default env)).val := by
  cases x with
  | var i =>
    rcases i with i | i
    · exact isEmptyElim i
    · rw [variableBits,first_field,tuple_get]; rfl
  | func f _ => exact isEmptyElim f

theorem vals_spec [L.Structure (Fin n)] (env : Fin k → Fin n) {l : ℕ}
    (t : Fin l → L.Term (Empty ⊕ Fin k)) (v : Word) :
    vals (tuple env) (((List.finRange l).flatMap fun j => variableBits (t j)) ++ v) l =
      tuple (fun j => (t j).realize (Sum.elim default env)) := by
  let xs := (List.finRange l).map fun j => first (variableBits (t j))
  have he : ((List.finRange l).flatMap fun j => variableBits (t j)) = fields xs := by
    simp only [fields,xs,List.flatMap_map]
    exact List.flatMap_congr fun i _ => termBits _
  have hl : xs.length = l := by simp [xs]
  have hh := read_fields xs v
  rw [hl] at hh
  rw [vals,he,hh,tuple]
  simp only [xs,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  simpa [tuple] using termLookup env (t i) []

theorem atom_spec (s : Listing L d) (hn : 0 < n) [L.Structure (Fin n)]
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool)
    (hb : ∀ i t, b i t = true ↔ RelMap (s i).2 t)
    (env : Fin k → Fin n) (r : Σ j, L.Relations j)
    (t : Fin r.1 → L.Term (Empty ⊕ Fin k)) (v : Word) :
    atom (signatureList s) (structureCode_value s n hn b) (tuple env)
      (fieldBits (s.symm r).val ++ (((List.finRange r.1).flatMap fun j => variableBits (t j)) ++ v)) =
      true ↔ RelMap r.2 (fun i => (t i).realize (Sum.elim default env)) := by
  obtain ⟨i,rfl⟩ := s.surjective r
  rw [atom,first_field,rest_field,s.symm_apply_apply,arityAt,vals_spec,readRel_spec,hb]


abbrev EvalInput := List ℕ × Word
abbrev EvalQuery := List ℕ × Word

def rightPart (xs env : List ℕ) (w : Word) : Word :=
  (cut xs w.length (env.length,w)).getD []

theorem right_eq (s : Listing L d) (p : L.BoundedFormula Empty k)
    (env : Fin k → Fin n) (v : Word) :
    rightPart (signatureList s) (tuple env) (formulaBits s p ++ v) = v := by
  rw [rightPart,show (tuple env).length = k by simp [tuple],completeCut s p v _ (by simp)]
  rfl

def eqTest (env : List ℕ) (w : Word) :=
  decide (env.getD (first w) 0 = env.getD (first (rest w)) 0)

theorem eqTest_spec [L.Structure (Fin n)] (env : Fin k → Fin n)
    (x y : L.Term (Empty ⊕ Fin k)) (v : Word) :
    eqTest (tuple env) (variableBits x ++ (variableBits y ++ v)) = true ↔
      x.realize (Sum.elim default env) = y.realize (Sum.elim default env) := by
  have hx : rest (variableBits x ++ (variableBits y ++ v)) = variableBits y ++ v := by
    rw [termBits x,rest_field]
  rw [eqTest,hx,termLookup,termLookup,decide_eq_true_eq,Fin.ext_iff]

def branches (a : EvalInput) (x : EvalQuery) : List EvalQuery :=
  let u := rest x.2
  (x.1,u) :: (x.1,rightPart a.1 x.1 u) ::
    (List.range (first a.2)).map fun i => (x.1 ++ [i],u)

def combine (a : EvalInput) (x : EvalQuery) (bs : List Bool) : Bool :=
  let tag := first x.2
  let w := rest x.2
  if tag = 1 then eqTest x.1 w
  else if tag = 2 then atom a.1 a.2 x.1 w
  else if tag = 3 then !bs.getD 0 false || bs.getD 1 false
  else if tag = 4 then (bs.drop 2).all id
  else false

def evalFuel (a : EvalInput) : ℕ → EvalQuery → Bool
  | 0, _ => false
  | m+1, x => combine a x ((branches a x).map (evalFuel a m))

theorem eval_spec (s : Listing L d) (hn : 0 < n) [L.Structure (Fin n)]
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool)
    (hb : ∀ i t, b i t = true ↔ RelMap (s i).2 t)
    (p : L.BoundedFormula Empty k) (env : Fin k → Fin n)
    (v : Word) (m : ℕ) (hm : (formulaBits s p).length ≤ m) :
    evalFuel (signatureList s,structureCode_value s n hn b) m
      (tuple env,formulaBits s p ++ v) = true ↔ p.Realize default env := by
  induction p generalizing v m with
  | falsum =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · simp [evalFuel,combine,formulaBits,BoundedFormula.Realize]
  | equal x y =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · simp only [evalFuel,combine,formulaBits,List.append_assoc,first_field,rest_field,
        ↓reduceIte,eqTest_spec,BoundedFormula.Realize]
  | @rel k l R t =>
    cases m
    · simp [formulaBits,fieldBits] at hm
    · simp only [evalFuel,combine,formulaBits,List.append_assoc,first_field,rest_field,
        ↓reduceIte,BoundedFormula.Realize]
      exact atom_spec s hn b hb env ⟨_,R⟩ t v
  | imp p q hp hq =>
    simp [formulaBits,fieldBits] at hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [evalFuel,combine,branches,formulaBits,List.append_assoc,first_field,rest_field,
        ↓reduceIte,BoundedFormula.Realize,List.map_cons,right_eq]
      have H := hp env (formulaBits s q ++ v) m (by omega)
      have G := hq env v m (by omega)
      rw [← H,← G]
      simp [List.getD,imp_iff_not_or]
  | all p hp =>
    simp [formulaBits,fieldBits] at hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [evalFuel,combine,branches,formulaBits,List.append_assoc,first_field,rest_field,
        ↓reduceIte,BoundedFormula.Realize,List.map_cons,List.drop_succ_cons,List.drop_zero,
        show (4:ℕ) ≠ 1 by decide, show (4:ℕ) ≠ 2 by decide, show (4:ℕ) ≠ 3 by decide, List.all_eq_true,List.forall_mem_map,id_eq,List.mem_range]
      generalize h : structureCode_value s n hn b = w at *
      have hw : first w = n := by rw [← h,structureCode_value,first_field]
      rw [hw]
      constructor
      · intro H a
        apply (hp (Fin.snoc env a) v m (by omega)).mp
        rw [tuple_snoc]
        exact H a.val a.isLt
      · intro H i hi
        simpa only [tuple_snoc] using (hp (Fin.snoc env ⟨i,hi⟩) v m (by omega)).mpr (H ⟨i,hi⟩)

variable {X : Type} [Primcodable X] {xs : X → List ℕ} {w : X → Word}
variable {e : X → List ℕ} {m : X → Word}

theorem atomPR (hx : Primrec xs) (hm : Primrec m) (he : Primrec e) (hw : Primrec w) :
    Primrec fun x => atom (xs x) (m x) (e x) (w x) := by
  have hi := firstPR.comp hw
  have hv := list_map (readFieldsPR.comp (restPR.comp hw) ((list_getD 0).comp hx hi))
    (g := fun x i => (e x).getD i 0) ((list_getD 0).comp (he.comp fst) snd).to₂
  exact (list_getD false).comp (restPR.comp hm)
    (list_idxOf.comp (hi.pair hv) (keysPR.comp hx (firstPR.comp hm)))

theorem rightPR (hx : Primrec xs) (he : Primrec e) (hw : Primrec w) :
    Primrec fun x => rightPart (xs x) (e x) (w x) :=
  option_getD.comp (cutPR.comp hx ((list_length.comp hw).pair ((list_length.comp he).pair hw)))
    (.const [])

theorem branchesPR : Primrec₂ branches := by
  have he := fst.comp (snd (α := EvalInput) (β := EvalQuery))
  have hu := restPR.comp (snd.comp (snd (α := EvalInput) (β := EvalQuery)))
  exact (list_cons.comp (he.pair hu) (list_cons.comp (he.pair (rightPR (fst.comp fst) he hu))
    (list_map (list_range.comp (firstPR.comp (snd.comp fst)))
      (g := fun z i => (z.2.1 ++ [i],rest z.2.2))
      ((list_concat.comp (he.comp fst) snd).pair (hu.comp fst)).to₂))).to₂

theorem allPR : Primrec (fun bs : Word => bs.all id) := by
  refine (list_foldr Primrec.id (.const true) (h := fun _ p => p.1 && p.2)
    (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro l
  induction l <;> simp_all

theorem combinePR {a : X → EvalInput} {x : X → EvalQuery} {bs : X → Word}
    (ha : Primrec a) (hx : Primrec x) (hb : Primrec bs) :
    Primrec fun z => combine (a z) (x z) (bs z) := by
  have ht := firstPR.comp (snd.comp hx)
  have hu := restPR.comp (snd.comp hx)
  have he := fst.comp hx
  exact Primrec.ite (Primrec.eq.comp ht (.const 1))
    (Primrec.eq.comp ((list_getD 0).comp he (firstPR.comp hu))
      ((list_getD 0).comp he (firstPR.comp (restPR.comp hu)))).decide
    (Primrec.ite (Primrec.eq.comp ht (.const 2)) (atomPR (fst.comp ha) (snd.comp ha) he hu)
    (Primrec.ite (Primrec.eq.comp ht (.const 3))
      (Primrec.or.comp (Primrec.not.comp ((list_getD false).comp hb (.const 0)))
        ((list_getD false).comp hb (.const 1)))
    (Primrec.ite (Primrec.eq.comp ht (.const 4))
      (allPR.comp (list_drop.comp (.const 2) hb)) (.const false))))

theorem evalPR : Primrec₂ (fun a (p : ℕ × EvalQuery) => evalFuel a p.1 p.2) := by
  refine fuelPR evalFuel branches (fun a x ys => combine a x (ys.map Prod.snd))
    (.const false) branchesPR ?_ ?_
  · exact combinePR (fst.comp fst) (snd.comp fst)
      (list_map snd (g := fun _ (y : EvalQuery × Bool) => y.2) (snd.comp snd).to₂)
  · intros
    simp only [evalFuel,List.map_map,Function.comp_def]

def evaluateCode (w m : Word) :=
  evalFuel (arities w,m) (payload w).length ([],payload w)
theorem evaluatePR : Primrec₂ evaluateCode :=
  (evalPR.comp ((aritiesPR.comp fst).pair snd)
    ((list_length.comp (payloadPR.comp fst)).pair ((Primrec.const []).pair (payloadPR.comp fst)))).to₂
end Effective

theorem truth : truth_type := by
  refine ⟨evaluateCode,evaluatePR,?_⟩
  intro L _ d s p n hn _ b hb
  rw [evaluateCode,sentenceCode_value,header_eq,payload_header,signature_header]
  simpa only [Sentence.Realize,Formula.Realize,List.append_nil,tuple,List.finRange_zero,List.map_nil] using
    eval_spec s hn b hb p (default : Fin 0 → Fin n) [] _ le_rfl


namespace Circuit

abbrev Tape (A : Type) := ℕ → A

variable {A B C D S U X Y : Type}

def prev (t : Tape A) : ℕ → Option A
  | 0 => none
  | i+1 => some (t i)

/-- Finite control when both parameters are finite. A missing next state
halts without changing the tape. The left input is absent at position zero. -/
structure Net (S A : Type) [Inhabited A] where
  next : S → A → Option S
  gate : S → A → Option A → A → A → A
  quiet : ∀ s h, gate s h (some default) default default = default

variable [Inhabited A] [Inhabited B] [Inhabited C] [Inhabited D]

def tick (m : Net S A) (s : S) (t : Tape A) : Tape A :=
  fun i => m.gate s (t 0) (prev t i) (t i) (t (i+1))

inductive Ends (m : Net S A) : S → Tape A → Tape A → Prop where
  | halt {s t} : m.next s (t 0) = none → Ends m s t t
  | step {s t z u} : m.next s (t 0) = some z → Ends m z (tick m s t) u → Ends m s t u

/-- A single network works for an entire indexed family of input-output
pairs. The index is used only in the correctness statement. -/
def Works (a : X → Tape A) (b : X → Tape B) : Prop :=
  ∃ (S C : Type) (_ : Fintype S) (_ : Fintype C) (_ : Inhabited C)
    (m : Net S C) (s : S) (i : A → C) (o : C → B),
    i default = default ∧ o default = default ∧
    ∀ x, ∃ u, Ends m s (i ∘ a x) u ∧ o ∘ u = b x

variable {a : X → Tape A} {b : X → Tape B} {c : X → Tape C}

theorem Works.reindex (h : Works a b) (f : Y → X) :
    Works (fun y => a (f y)) (fun y => b (f y)) := by
  obtain ⟨S,C,i,j,k,m,s,r,o,hr,ho,H⟩ := h
  exact ⟨S,C,i,j,k,m,s,r,o,hr,ho,fun y => H (f y)⟩

theorem Works.change (h : Works a b) {b' : X → Tape B} (e : ∀ x i, b x i = b' x i) :
    Works a b' := (show b = b' from funext fun x => funext (e x)) ▸ h

def both (t : Tape A) (u : Tape B) : Tape (A × B) := fun i => (t i,u i)

def combine (m : Net S C) (g : Net U D) (z : U) (f : C → D) (hf : f default = default) :
    Net (S ⊕ U) (C × D) where
  next
    | .inl s, h => some (((m.next s h.1).map Sum.inl).getD (.inr z))
    | .inr s, h => (g.next s h.2).map Sum.inr
  gate
    | .inl s, h, l, x, r =>
      if (m.next s h.1).isSome then
        (m.gate s h.1 (l.map Prod.fst) x.1 r.1,default)
      else (default,f x.1)
    | .inr s, h, l, x, r => (default,g.gate s h.2 (l.map Prod.snd) x.2 r.2)
  quiet := by
    rintro (s|s) h
    · change (if _ then (m.gate s h.1 (some default) default default,default)
        else (default,f default)) = (default,default)
      rw [m.quiet,hf];simp
    · exact congrArg (fun a => (default,a)) (g.quiet s h.2)

theorem Works.trans (h : Works a b) (j : Works b c) : Works a c := by
  obtain ⟨S,V,i₁,i₂,i₃,m,s,r,o,hr,ho,H⟩ := h
  obtain ⟨U,W,j₁,j₂,j₃,g,z,r',o',hr',ho',G⟩ := j
  let f := r' ∘ o
  let M := combine m g z f (by simp [f,ho,hr'])
  let L (t : Tape V) := both t (fun _ : ℕ => (default : W))
  let R (t : Tape W) := both (fun _ : ℕ => (default : V)) t
  have right {s t u} (e : Ends g s t u) : Ends M (.inr s) (R t) (R u) := by
    induction e with
    | halt h => exact .halt (by simp [M,combine,R,both,h])
    | @step s t z u h _ ih =>
      refine .step (z := .inr z) (by simp [M,combine,R,both,h]) ?_
      convert ih using 1
      funext i
      cases i <;> rfl
  have left {s t u v} (e : Ends m s t u) (e' : Ends g z (f ∘ u) v) :
      Ends M (.inl s) (L t) (R v) := by
    induction e with
    | halt h =>
      refine .step (z := .inr z) (by simp [M,combine,L,both,h]) ?_
      convert right e' using 1
      funext i
      simp [M,tick,combine,L,R,both,h]
    | @step s t y u h _ ih =>
      refine .step (z := .inl y) (by simp [M,combine,L,both,h]) ?_
      convert ih e' using 1
      funext i
      cases i <;> simp [M,tick,combine,L,both,prev,h]
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,M,.inl s,fun x => (r x,default),
    fun x => o' x.2,congrArg (fun x => (x,default)) hr,ho',?_⟩
  intro x
  obtain ⟨u,e,hu⟩ := H x
  obtain ⟨v,d,hv⟩ := G x
  rw [← hu] at d
  exact ⟨_,left e d,hv⟩

variable [Fintype A] [Fintype B] [Fintype C]

omit [Fintype B] in
theorem point (a : X → Tape A) (f : A → B) (hf : f default = default) :
    Works a (fun x => f ∘ a x) := by
  let m : Net Unit A := ⟨fun _ _ => none,fun _ _ _ x _ => x,by intros;rfl⟩
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,m,(),id,f,rfl,hf,
    fun _ => ⟨_,.halt rfl,rfl⟩⟩

theorem ident (a : X → Tape A) : Works a a := point a id rfl

omit [Fintype A] [Fintype B] in
theorem Works.keep (h : Works a b) (c : X → Tape C) :
    Works (fun x => both (a x) (c x)) (fun x => both (b x) (c x)) := by
  obtain ⟨S,V,i,j,k,m,s,r,o,hr,ho,H⟩ := h
  let M : Net S (V × C) :=
    ⟨fun s h => m.next s h.1,
     fun s h l x y => (m.gate s h.1 (l.map Prod.fst) x.1 y.1,x.2),
     fun s h => congrArg (fun x => (x,default)) (m.quiet s h.1)⟩
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,M,s,Prod.map r id,Prod.map o id,
    congrArg (fun x => (x,default)) hr,congrArg (fun x => (x,default)) ho,?_⟩
  intro x
  obtain ⟨u,e,hu⟩ := H x
  dsimp only
  rw [← hu]
  refine ⟨both u (c x),?_,rfl⟩
  suffices ∀ {s t u}, Ends m s t u → Ends M s (both t (c x)) (both u (c x)) from this e
  intro s t u he
  induction he with
  | halt h => exact .halt h
  | step h _ ih =>
    refine .step h ?_
    convert ih using 1
    funext i
    cases i <;> rfl

omit [Fintype B] in
theorem Works.pair (h : Works a b) (j : Works a c) :
    Works a (fun x => both (b x) (c x)) := by
  exact (point a (fun x => (x,x)) rfl).trans ((j.keep a).trans
    ((point _ Prod.swap rfl).trans (h.keep c)))


theorem localGate (a : X → Tape A) (f : A → Option A → A → A → B)
    (hf : ∀ h, f h (some default) default default = default) :
    Works a (fun x i => f (a x 0) (prev (a x) i) (a x i) (a x (i+1))) := by
  let m : Net Bool (A × B) :=
    ⟨fun s _ => if s then none else some true,
      fun _ h l x r => (default,f h.1 (l.map Prod.fst) x.1 r.1),
      fun _ h => congrArg (fun b => (default,b)) (hf h.1)⟩
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,m,false,fun a => (a,default),Prod.snd,
    rfl,rfl,fun x => ⟨_,.step (z := true) rfl (.halt rfl),?_⟩⟩
  funext i
  cases i <;> rfl

def cycleNet (m : Net S C) (s : S) (r : A → C) (o : C → A)
    (hr : r default = default) (ho : o default = default) (test : A → Bool) :
    Net (Option S) (A × C) where
  next
    | none, h => if test h.1 then some (some s) else none
    | some z, h => some (m.next z h.2)
  gate
    | none, _, _, x, _ => (default,r x.1)
    | some z, h, l, x, y =>
      if (m.next z h.2).isSome then (default,m.gate z h.2 (l.map Prod.snd) x.2 y.2)
      else (o x.2,default)
  quiet := by
    rintro (_|z) h
    · exact congrArg (fun a => (default,a)) hr
    · change (if _ then (default,m.gate z h.2 (some default) default default)
        else (o default,default)) = (default,default)
      rw [m.quiet,ho];simp

def leftTape (C : Type) [Inhabited C] (t : Tape A) := both t (fun _ => (default : C))
def rightTape (A : Type) [Inhabited A] (t : Tape C) := both (fun _ => (default : A)) t

inductive Path (m : Net S A) : S → Tape A → S → Tape A → Prop where
  | refl {s t} : Path m s t s t
  | more {s t y z u} : m.next s (t 0) = some y →
      Path m y (tick m s t) z u → Path m s t z u

omit [Fintype A] in
theorem Path.finish {m : Net S A} {s t z u v}
    (h : Path m s t z u) (e : Ends m z u v) : Ends m s t v := by
  induction h with
  | refl => exact e
  | more h _ ih => exact .step h (ih e)

omit [Fintype A] [Fintype C] in
theorem cyclePath {m : Net S C} {s : S} {r : A → C} {o : C → A}
    {hr : r default = default} {ho : o default = default} {test : A → Bool}
    {z t u} (h : Ends m z t u) :
    Path (cycleNet m s r o hr ho test) (some z) (rightTape A t) none (leftTape C (o ∘ u)) := by
  induction h with
  | halt h =>
    refine .more (y := none) (by simp [cycleNet,rightTape,both,h]) ?_
    have e : ∀ t z, m.next z (t 0) = none →
        tick (cycleNet m s r o hr ho test) (some z) (rightTape A t) = leftTape C (o ∘ t) := by
      intro t z he
      funext i
      simp [tick,cycleNet,rightTape,leftTape,both,he]
    rw [e _ _ h]
    exact .refl
  | @step z t y u h _ ih =>
    refine .more (y := some y) (by simp [cycleNet,rightTape,both,h]) ?_
    convert ih using 1
    funext i
    cases i <;> simp [tick,cycleNet,rightTape,both,prev,h]

theorem loop (t : X → ℕ → Tape A) (N : X → ℕ) (test : A → Bool)
    (guard : ∀ x i, i ≤ N x → (test (t x i 0) = true ↔ i < N x))
    (body : Works (fun p : {p : X × ℕ // p.2 < N p.1} => t p.val.1 p.val.2)
      (fun p => t p.val.1 (p.val.2+1))) :
    Works (fun x => t x 0) (fun x => t x (N x)) := by
  obtain ⟨S,V,i,j,k,m,s,r,o,hr,ho,H⟩ := body
  let M := cycleNet m s r o hr ho test
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,M,none,fun x => (x,default),Prod.fst,
    rfl,rfl,fun x => ⟨leftTape V (t x (N x)),?_,rfl⟩⟩
  suffices ∀ i, i ≤ N x → Ends M none (leftTape V (t x i)) (leftTape V (t x (N x))) from
    this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact .halt (by simp [M,cycleNet,leftTape,both,guard x _ le_rfl])
  | of_succ i hi ih =>
    obtain ⟨u,h,hu⟩ := H ⟨(x,i),hi⟩
    change o ∘ u = t x (i+1) at hu
    rw [← hu] at ih
    refine .step (z := some s) (by simp [M,cycleNet,leftTape,both,(guard x i (by omega)).mpr hi]) ?_
    exact (cyclePath h).finish ih

def unary (n : ℕ) : Tape Bool := fun i => decide (i < n)

def Number (a : X → Tape A) (n : X → ℕ) := Works a (fun x => unary (n x))

theorem zero (a : X → Tape A) : Number a (fun _ => 0) :=
  (point a (fun _ => false) rfl).change (by intros; simp [unary])

omit [Fintype A] in
theorem Number.succ {n : X → ℕ} (h : Number a n) : Number a (fun x => n x + 1) :=
  Works.trans h ((localGate _ (fun _ l _ _ => l.getD true) (by intros;rfl)).change (by
    intro x i
    cases i <;> simp [prev,unary]))

omit [Fintype A] in
theorem Number.pred {n : X → ℕ} (h : Number a n) : Number a (fun x => n x - 1) :=
  Works.trans h ((localGate _ (fun _ _ _ r => r) (by intros;rfl)).change (by
    intro x i
    simp only [unary,decide_eq_decide]
    omega))

open List.Vector

def Represents {n : ℕ} (f : List.Vector ℕ n → ℕ) :=
  ∀ {X A : Type} [Inhabited A] [Fintype A] (a : X → Tape A) (v : X → List.Vector ℕ n),
    (∀ i, Number a fun x => (v x).get i) → Number a (fun x => f (v x))

/-- The four tracks hold the remaining count, loop index, running value
and a copy of the original input. -/
theorem recursion {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Represents f) (hg : Represents g) :
    Represents (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) fun y ih => g (y ::ᵥ ih ::ᵥ v.tail)) := by
  intro X A _ _ a v hv
  let N (x : X) := (v x).head
  let R (x : X) (i : ℕ) := Nat.rec (motive := fun _ => ℕ) (f (v x).tail)
    (fun y ih => g (y ::ᵥ ih ::ᵥ (v x).tail)) i
  let t (x : X) (i : ℕ) := both (unary (N x-i))
    (both (unary i) (both (unary (R x i)) (a x)))
  have hn : Number a N := by simpa [N] using hv 0
  have ht : ∀ i, Number a (fun x => (v x).tail.get i) := by intro i; simp only [get_tail]; exact hv i.succ
  have init : Works a (fun x => t x 0) :=
    Works.pair hn (Works.pair (zero a) (Works.pair (hf a (fun x => (v x).tail) ht) (ident a)))
  have body : Works (fun p : {p : X × ℕ // p.2 < N p.1} => t p.val.1 p.val.2)
      (fun p => t p.val.1 (p.val.2+1)) := by
    let Y := {p : X × ℕ // p.2 < N p.1}
    let u (p : Y) := t p.val.1 p.val.2
    have hc : Number u (fun p => N p.val.1 - p.val.2) := point u Prod.fst rfl
    have hi : Number u (fun p => p.val.2) := point u (fun x => x.2.1) rfl
    have hr : Number u (fun p => R p.val.1 p.val.2) := point u (fun x => x.2.2.1) rfl
    have ha : Works u (fun p => a p.val.1) := point u (fun x => x.2.2.2) rfl
    have hc' : Number u (fun p => N p.val.1 - (p.val.2+1)) := by
      simpa only [Nat.sub_sub] using hc.pred
    refine Works.pair hc' (Works.pair hi.succ (Works.pair
      (hg u (fun p => p.val.2 ::ᵥ R p.val.1 p.val.2 ::ᵥ (v p.val.1).tail) ?_) ha))
    intro i
    cases i using Fin.cases with
    | zero => simpa only [get_cons_zero] using hi
    | succ i =>
      simp only [get_cons_succ]
      cases i using Fin.cases with
      | zero => simpa only [get_cons_zero] using hr
      | succ i =>
        simp only [get_cons_succ]
        exact ha.trans (Works.reindex (ht i) (fun p : Y => p.val.1))
  exact (init.trans (loop t N Prod.fst (by
    intro x i _
    simp [t,both,unary]) body)).trans (point (fun x => t x (N x)) (fun x => x.2.2.1) rfl)

theorem represents {n : ℕ} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) :
    Represents f := by
  induction h with
  | zero => intro X A _ _ a v h; exact zero _
  | succ =>
    intro X A _ _ a v hv
    have h : Number a (fun x => (v x).head) := by simpa using hv 0
    exact h.succ
  | get i => intro X A _ _ a v hv; exact hv i
  | comp g _ _ hf hg =>
    intro X A _ _ a v hv
    apply hf a (fun x => ofFn fun i => g i (v x))
    intro i
    simp only [get_ofFn]
    exact hg i a v hv
  | prec _ _ hf hg => exact recursion hf hg

theorem Number.apply {n : X → ℕ} (h : Number a n) {f : ℕ → ℕ} (hf : Primrec f) :
    Number a (fun x => f (n x)) := by
  have e := represents (Nat.Primrec'.prim_iff₁.mpr hf) a (fun x => n x ::ᵥ nil)
  exact e (by intro i; rw [Subsingleton.elim i 0]; simpa using h)

theorem Number.apply₂ {n m : X → ℕ} (h : Number a n) (j : Number a m)
    {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) : Number a (fun x => f (n x) (m x)) := by
  have e := represents (Nat.Primrec'.prim_iff₂.mpr hf) a (fun x => n x ::ᵥ m x ::ᵥ nil)
  apply e
  intro i
  cases i using Fin.cases with
  | zero => simpa using h
  | succ i =>
    rw [Subsingleton.elim i 0]
    simpa only [get_cons_succ,get_cons_zero] using j

open Encodable

def decodeD (α : Type) [Inhabited α] [Primcodable α] (i : ℕ) :=
  (@Encodable.decode α _ i).getD default

theorem decodePR (α : Type) [Inhabited α] [Primcodable α] : Primrec (decodeD α) :=
  option_getD.comp Primrec.decode (.const default)

@[simp] theorem decodeD_encode {α : Type} [Inhabited α] [Primcodable α] (x : α) :
    decodeD α (encode x) = x := by simp [decodeD]

def Encoded {α : Type} [Primcodable α] (a : X → Tape A) (f : X → α) :=
  Number a (fun x => encode (f x))

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable [Inhabited α] [Inhabited β]

omit [Inhabited β] in
theorem Encoded.use {n : X → α} (h : Encoded a n) {f : α → β} (hf : Primrec f) :
    Encoded a (fun x => f (n x)) := by
  have e := Number.apply h (Primrec.encode.comp (hf.comp (decodePR α)))
  simpa only [Encoded,decodeD_encode] using e

theorem Encoded.use₂ {n : X → α} {m : X → β} (h : Encoded a n) (j : Encoded a m)
    {f : α → β → γ} (hf : Primrec₂ f) :
    Encoded a (fun x => f (n x) (m x)) := by
  have e := Number.apply₂ h j
    (Primrec.encode.comp (hf.comp ((decodePR α).comp fst) ((decodePR β).comp snd))).to₂
  simpa only [Encoded,decodeD_encode] using e

theorem encodedHead (a : X → Tape A) (f : A → Bool) :
    Encoded a (fun x => f (a x 0)) := by
  have h : Number a (fun x => (f (a x 0)).toNat) := by
    refine (localGate a (fun h l _ _ => l.isNone && f h) (by intros;rfl)).change ?_
    intro x i
    cases i <;> cases he : f (a x 0) <;> simp [prev,unary,he]
  have e := h.apply (Primrec.encode.comp (Primrec.eq.comp Primrec.id (.const (1 : ℕ))).decide)
  simpa [Encoded, id] using e

def bits (w : Word) : Tape (Option Bool) := fun i => w[i]?

theorem input : Encoded bits id := by
  let t (w : Word) (i : ℕ) := both (bits (w.drop i)) (unary (encode (w.take i)))
  have init : Works bits (fun w => t w 0) := by
    have h := (zero bits).apply (Primrec.const (encode ([] : Word)))
    simpa [t] using Works.pair (ident bits) h
  have body : Works (fun p : {p : Word × ℕ // p.2 < p.1.length} => t p.val.1 p.val.2)
      (fun p => t p.val.1 (p.val.2+1)) := by
    let Y := {p : Word × ℕ // p.2 < p.1.length}
    let u (p : Y) := t p.val.1 p.val.2
    have e : Encoded u (fun p => p.val.1.take p.val.2) := point u Prod.snd rfl
    have h : Encoded u (fun p => p.val.1[p.val.2]'p.property) := by
      have j := encodedHead u (fun x => x.1.getD false)
      have eq (p : Y) : (u p 0).1.getD false = p.val.1[p.val.2]'p.property := by
        simp [u,t,both,bits,List.getElem?_eq_getElem p.property]
      simpa only [eq] using j
    have h' : Encoded u (fun p => p.val.1.take (p.val.2+1)) := by
      have he (p : Y) := List.take_succ_eq_append_getElem p.property
      simpa only [he] using e.use₂ h list_concat
    refine Works.pair ((localGate u (fun _ _ _ r => r.1) (by intros;rfl)).change ?_) h'
    intro p i
    simp [u,t,both,bits,Nat.add_comm,Nat.add_left_comm]
  have j := init.trans (loop t List.length (fun x => x.1.isSome)
    (by intro w i _;simp [t,both,bits]) body)
  simpa [t,id,Encoded,Number,Function.comp_def,both] using j.trans (point (fun w : Word => t w w.length) Prod.snd rfl)

theorem boolNumber {f : X → Bool} (h : Encoded a f) :
    Number a (fun x => (f x).toNat) := h.use (dom_bool Bool.toNat)

theorem output : Works (fun w : Word => unary (encode w)) bits := by
  let t (w : Word) (i : ℕ) := both (unary (w.length-i))
    (both (unary (encode w)) (bits (w.drop (w.length-i))))
  let u (w : Word) := unary (encode w)
  have hw : Encoded u id := ident u
  have init : Works u (fun w => t w 0) := by
    refine (Works.pair (hw.use list_length) ((ident u).pair
      (point u (fun _ => (none : Option Bool)) rfl))).change ?_
    intro w i
    simp [t,u,both,bits]
  have body : Works (fun p : {p : Word × ℕ // p.2 < p.1.length} => t p.val.1 p.val.2)
      (fun p => t p.val.1 (p.val.2+1)) := by
    let Y := {p : Word × ℕ // p.2 < p.1.length}
    let v (p : Y) := t p.val.1 p.val.2
    have h : Number v (fun p => p.val.1.length-p.val.2) := point v Prod.fst rfl
    have j : Number v (fun p => p.val.1.length-(p.val.2+1)) := by
      simpa only [Nat.sub_sub] using h.pred
    have e : Encoded v (fun p => p.val.1) := point v (fun x => x.2.1) rfl
    have l := boolNumber (e.use₂ (show Encoded v (fun p => p.val.1.length-(p.val.2+1)) from j)
      (list_getD false))
    have g := Works.pair l (point v (fun x => x.2.2) rfl)
    refine Works.pair j (Works.pair e (g.trans ?_))
    refine (localGate _ (fun h l _ _ => l.elim (some h.1) Prod.snd)
      (by intros;rfl)).change ?_
    intro p i
    have hp := p.property
    have hk : p.val.1.length - (p.val.2+1) < p.val.1.length := by omega
    have he : p.val.1.length - p.val.2 = p.val.1.length - (p.val.2+1) + 1 := by omega
    cases i with
    | zero =>
      simp [v,t,both,prev,unary,bits,List.getD,List.getElem?_eq_getElem hk]
      cases p.val.1[p.val.1.length - (p.val.2+1)] <;> rfl
    | succ i =>
      simp [v,t,both,prev,bits,he,Nat.add_assoc,Nat.add_comm]
  have g := init.trans (loop t List.length Prod.fst
    (by intro w i _;simp [t,both,unary]) body)
  exact g.trans ((point (fun w : Word => t w w.length) (fun x => x.2.2) rfl).change
    (by intro w i; simp [t,both]))

open Control

abbrev Cell (A : Type) := Option (Option A × A)
abbrev Label (S A : Type) := S ⊕ ((S × S × A × Option A) ⊕ (S × S × A × A))

def extract (x : Cell A) := (x.getD default).2

/-- The forward sweep records left neighbours and adds one cell. The backward
sweep carries the old right neighbour, updating cells until the origin mark. -/
def sweep (m : Net S A) (accept : A → Bool) : Row (Label S A) (Cell A)
  | .inl s, x =>
    let h := extract x
    match m.next s h with
    | none => .inl (accept h)
    | some z => .inr (.inr (.inl (s,z,h,none)),x,1)
  | .inr (.inl (s,z,h,l)), some (_,x) =>
    .inr (.inr (.inl (s,z,h,some x)), some (l,x),2)
  | .inr (.inl (s,z,h,l)), none =>
    .inr (.inr (.inr (s,z,h,default)),some (l,default),1)
  | .inr (.inr (s,z,h,r)), some (l,x) =>
    let y := m.gate s h l x r
    match l with
    | none => .inr (.inl z,some (none,y),1)
    | some _ => .inr (.inr (.inr (s,z,h,x)),some (none,y),0)
  | .inr (.inr _), none => .inl false

def short (t : Tape A) (n : ℕ) := ∀ i, n ≤ i → t i = default
def pack (t : Tape A) (n : ℕ) : Tape (Cell A) :=
  fun i => if i < n then some (none,t i) else none
def marked (t : Tape A) (i : ℕ) : Cell A := some (prev t i,t i)
def joinAt {α : Type} (i : ℕ) (t u : Tape α) : Tape α :=
  fun j => if j < i then t j else u j

theorem join_zero {α : Type} (t u : Tape α) : joinAt 0 t u = u := by funext i; simp [joinAt]

theorem update_join {α : Type} (i : ℕ) (t u : Tape α) :
    Function.update (joinAt i t u) i (t i) = joinAt (i+1) t u := by
  funext j
  by_cases e : j = i
  · subst j; simp [joinAt]
  rw [Function.update_of_ne e]
  simp only [joinAt]
  split <;> split <;> first | rfl | omega

theorem undo_join {α : Type} (i : ℕ) (t u : Tape α) :
    Function.update (joinAt (i+1) t u) i (u i) = joinAt i t u := by
  funext j
  by_cases e : j = i
  · subst j; simp [joinAt]
  rw [Function.update_of_ne e]
  simp only [joinAt]
  split <;> split <;> first | rfl | omega

omit [Fintype A] in
theorem short_tick (m : Net S A) (s : S) {t : Tape A} {n : ℕ} (h : short t n) :
    short (tick m s t) (n+1) := by
  rintro (_|i) hi
  · omega
  simp only [tick,prev,h i (by omega),h (i+1) (by omega),h (i+1+1) (by omega),m.quiet]

omit [Fintype A] in
theorem backward (m : Net S A) (accept : A → Bool) (s z : S) (t : Tape A) (n i : ℕ)
    (hi : i ≤ n) :
    Run (sweep m accept) (.inr (.inr (s,z,t 0,t (i+1)))) i
      (joinAt (i+1) (marked t) (pack (tick m s t) (n+1)))
      (i+1) (.inl z) 0 (pack (tick m s t) (n+1)) := by
  induction i with
  | zero =>
    refine .cons (r := .inl z) (x := pack (tick m s t) (n+1) 0) (d := 1) ?_ ?_
    · simp [joinAt,marked,sweep,prev,pack,tick]
    · rw [undo_join]
      simpa [join_zero,move] using Run.refl (f := sweep m accept) (.inl z) 0
        (pack (tick m s t) (n+1))
  | succ i ih =>
    refine .cons (r := .inr (.inr (s,z,t 0,t (i+1))))
      (x := pack (tick m s t) (n+1) (i+1)) (d := 0) ?_ ?_
    · simp [joinAt,marked,sweep,prev,pack,tick,show i+1 < n+1 by omega]
    · rw [undo_join]
      exact ih (by omega)

omit [Fintype A] in
theorem forward (m : Net S A) (accept : A → Bool) (s z : S) (t : Tape A) (n : ℕ)
    (ht : short t n) (i : ℕ) (hi : i ≤ n) :
    ∃ l, Run (sweep m accept) (.inr (.inl (s,z,t 0,prev t i))) i
      (joinAt i (marked t) (pack t n)) l (.inl z) 0 (pack (tick m s t) (n+1)) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    refine ⟨n+1+1,.cons (r := .inr (.inr (s,z,t 0,t (n+1)))) (x := marked t n) (d := 1) ?_ ?_⟩
    · simp [joinAt,pack,sweep,marked,ht n le_rfl,ht (n+1) (by omega)]
    · rw [update_join]
      have e : joinAt (n+1) (marked t) (pack t n) =
          joinAt (n+1) (marked t) (pack (tick m s t) (n+1)) := by
        funext j
        by_cases h : j < n+1
        · simp [joinAt,h]
        · simp [joinAt,h,pack,show ¬j < n by omega]
      rw [e]
      exact backward m accept s z t n n le_rfl
  | of_succ i hi ih =>
    obtain ⟨l,h⟩ := ih
    refine ⟨l+1,.cons (r := .inr (.inl (s,z,t 0,prev t (i+1)))) (x := marked t i) (d := 2) ?_ ?_⟩
    · simp [joinAt,pack,sweep,marked,prev,hi]
    · rw [update_join]
      exact h

omit [Fintype A] in
theorem unpack {t : Tape A} {n : ℕ} (ht : short t n) (i : ℕ) : extract (pack t n i) = t i := by
  by_cases h : i < n
  · simp [extract,pack,h]
  · simp [extract,pack,h,ht i (by omega)];rfl

omit [Fintype A] in
theorem simulate {m : Net S A} (accept : A → Bool) {s z t} {n : ℕ}
    (ht : short t n) (e : m.next s (t 0) = some z) :
    ∃ l, 0 < l ∧ Run (sweep m accept) (.inl s) 0 (pack t n) l
      (.inl z) 0 (pack (tick m s t) (n+1)) := by
  obtain ⟨l,h⟩ := forward m accept s z t n ht 0 (Nat.zero_le _)
  refine ⟨l+1,by omega,.cons (r := .inr (.inl (s,z,t 0,none))) (x := pack t n 0) (d := 1) ?_ ?_⟩
  · simp [sweep,unpack ht,e]
  · rw [Function.update_eq_self]
    simpa [join_zero,move,prev] using h


omit [Fintype A] in
theorem Ends.run {m : Net S A} {s t u} (h : Ends m s t u)
    (accept : A → Bool) {n : ℕ} (ht : short t n) :
    ∃ l z k, Run (sweep m accept) (.inl s) 0 (pack t n) l (.inl z) 0 (pack u k) ∧
      short u k ∧ sweep m accept (.inl z) (pack u k 0) = .inl (accept (u 0)) := by
  induction h generalizing n with
  | halt h =>
    exact ⟨0,_,n,.refl ..,ht,by simp [sweep,unpack ht,h]⟩
  | step e _ ih =>
    obtain ⟨l,_,h⟩ := simulate accept ht e
    obtain ⟨j,z,k,hj,hk,he⟩ := ih (short_tick _ _ ht)
    exact ⟨_,z,k,h.trans hj,hk,he⟩

omit [Fintype A] in
theorem Path.run {m : Net S A} {s t z u} (h : Path m s t z u)
    (accept : A → Bool) {n : ℕ} (ht : short t n) :
    ∃ l k, Run (sweep m accept) (.inl s) 0 (pack t n) l (.inl z) 0 (pack u k) ∧ short u k := by
  induction h generalizing n with
  | refl => exact ⟨0,n,.refl ..,ht⟩
  | more e _ ih =>
    obtain ⟨l,_,h⟩ := simulate accept ht e
    obtain ⟨j,k,hj,hk⟩ := ih (short_tick _ _ ht)
    exact ⟨_,k,h.trans hj,hk⟩

def load (r : Option Bool → A) (b : Option Bool) : Cell A :=
  b.map (fun v => (none,r (some v)))

omit [Fintype A] [Inhabited A] in
theorem load_eq (r : Option Bool → A) (w : Word) :
    (fun i => load r w[i]?) = pack (r ∘ bits w) w.length := by
  funext i
  by_cases h : i < w.length
  · simp [load,pack,bits,h]
  · simp [load,pack,h]

omit [Fintype A] in
theorem short_load {r : Option Bool → A} (hr : r default = default) (w : Word) :
    short (r ∘ bits w) w.length := by
  intro i hi
  simp only [Function.comp_apply,bits,List.getElem?_eq_none hi]
  exact hr

end Circuit

open Circuit Control

theorem wordCompiler : wordCompiler_type := by
  intro f hf
  have h : Works bits (fun w => bits (f w)) :=
    Works.trans (input.use hf) (output.reindex f)
  obtain ⟨S,A,i,j,k,m,s,r,o,hr,ho,H⟩ := h
  refine ⟨_,_,inferInstance,inferInstance,sweep m (fun _ => true),.inl s,load r,o ∘ extract,?_⟩
  intro w
  obtain ⟨u,e,hu⟩ := H w
  obtain ⟨l,z,n,h,hk,he⟩ := e.run (fun _ => true) (short_load hr w)
  rw [load_eq]
  refine ⟨_,_,_,h,he,?_⟩
  intro i
  rw [Function.comp_apply,unpack hk]
  exact congrFun hu i

theorem decisionCompiler : decisionCompiler_type := by
  intro f hf
  obtain ⟨S,A,i,j,k,m,s,r,o,hr,ho,H⟩ := boolNumber (input.use hf)
  obtain ⟨T,hT,hb,_⟩ := compileControl (sweep m o) (.inl s) (load r)
  have finish (w : Word) : ∃ l, ∀ v, branch T w v →
      (v l).state = if f w then 0 else 1 := by
    obtain ⟨u,e,hu⟩ := H w
    obtain ⟨l,z,n,h,hk,he⟩ := e.run o (short_load hr w)
    have hf' : o (u 0) = f w := by
      change o ∘ u = unary (f w).toNat at hu
      have eq := congrFun hu 0
      cases hv : f w <;> simpa [unary,hv] using eq
    rw [hf'] at he
    refine ⟨l+1,hb w l _ ?_⟩
    rw [load_eq]
    exact ⟨_,_,_,h,he⟩
  refine ⟨T,hT,?_,?_⟩
  · intro w v hv
    obtain ⟨l,h⟩ := finish w
    refine ⟨l,?_⟩
    rw [halting_value,h v hv]
    cases f w <;> simp
  · intro w
    obtain ⟨l,h⟩ := finish w
    constructor
    · rintro ⟨v,hv,n,hn⟩
      have hl := h v hv
      cases e : f w with
      | true => rfl
      | false =>
        rw [e] at hl
        have h1 : (v l).state = 1 := hl
        have eq : v l = v n := by
          rcases le_total n l with le|le
          · exact later T hv (.inl hn) le
          · exact (later T hv (.inr h1) le).symm
        rw [eq,hn] at h1
        exact absurd h1 zero_ne_one
    · intro he
      obtain ⟨v,hv⟩ := branch_exists T w
      exact ⟨v,hv,l,by simp [h v hv,he]⟩


namespace Circuit

abbrev SearchCell := Option Bool × Bool × Bool

/-- Before trial i, keep the original word, i in unary, and the preceding
answer (initially false). A true answer stops the next cycle. -/
def trial (f : Word → ℕ → Bool) (w : Word) (i : ℕ) : Tape SearchCell :=
  both (bits w) (both (unary i) (unary (if i = 0 then 0 else (f w (i-1)).toNat)))

def again (x : SearchCell) := !x.2.2

theorem trialWorks (f : Word → ℕ → Bool) (hf : Primrec₂ f) :
    Works (fun p : Word × ℕ => trial f p.1 p.2) (fun p => trial f p.1 (p.2+1)) := by
  let a (p : Word × ℕ) := trial f p.1 p.2
  have h : Works a (fun p => bits p.1) := point a Prod.fst rfl
  have j : Number a Prod.snd := point a (fun x => x.2.1) rfl
  have e : Encoded a Prod.fst := h.trans (Works.reindex input (Prod.fst : Word × ℕ → Word))
  have g := boolNumber (e.use₂ (show Encoded a Prod.snd from j) hf)
  refine (h.pair (Works.pair j.succ g)).change ?_
  intro p i
  simp [trial]

@[simp] theorem again_zero (f : Word → ℕ → Bool) (w : Word) :
    again (trial f w 0 0) = true := rfl

@[simp] theorem again_succ (f : Word → ℕ → Bool) (w : Word) (i : ℕ) :
    again (trial f w (i+1) 0) = !f w i := by
  simp [trial,again,both,unary]
  cases f w i <;> rfl

def seed {A : Type} [Inhabited A] (b : Option Bool) : SearchCell × A :=
  ((b,false,false),default)

theorem seed_eq (A : Type) [Inhabited A] (f : Word → ℕ → Bool) (w : Word) :
    seed ∘ bits w = leftTape A (trial f w 0) := by
  funext i
  simp [seed,leftTape,both,trial,unary]

end Circuit

theorem searchCompiler : searchCompiler_type := by
  classical
  intro f hf
  obtain ⟨S,A,i,j,k,m,s,r,o,hr,ho,H⟩ := trialWorks f hf
  let M := cycleNet m s r o hr ho again
  let F := sweep M (fun _ => true)
  let start : Label (Option S) (SearchCell × A) := .inl none
  obtain ⟨T,hT,halt,live⟩ := compileControl F start (load (seed (A := A)))
  refine ⟨T,hT,?_⟩
  intro w
  let t (i : ℕ) := leftTape A (trial f w i)
  let p := fun i : ℕ => load (seed (A := A)) w[i]?
  have reach (n : ℕ) (hn : ∀ i, i+1 < n → f w i ≠ true) :
      ∃ l k, n ≤ l ∧ Run F start 0 p l start 0 (pack (t n) k) ∧ short (t n) k := by
    induction n with
    | zero =>
      have e : seed ∘ bits w = t 0 := seed_eq A f w
      refine ⟨0,w.length,le_rfl,?_,?_⟩
      · unfold p
        rw [load_eq,e]
        exact .refl ..
      · rw [← e]
        exact short_load rfl w
    | succ n ih =>
      obtain ⟨l,k,hl,h,hk⟩ := ih (fun i hi => hn i (by omega))
      have guard : again (trial f w n 0) = true := by
        cases n with
        | zero => rfl
        | succ i => simp [hn i (by omega)]
      have next : M.next none (t n 0) = some (some s) := by
        change (if again (trial f w n 0) then some (some s) else none) = _
        simp [guard]
      obtain ⟨l',hl',h'⟩ := simulate (fun _ => true) hk next
      obtain ⟨u,hu,he⟩ := H (w,n)
      have path : Circuit.Path M (some s) (tick M none (t n)) none (t (n+1)) := by
        change o ∘ u = trial f w (n+1) at he
        change Circuit.Path M (some s) (rightTape SearchCell (r ∘ trial f w n)) none
          (leftTape A (trial f w (n+1)))
        rw [← he]
        exact cyclePath hu
      obtain ⟨l'',k',h'',hk'⟩ := path.run (fun _ => true) (short_tick M none hk)
      exact ⟨l+l'+l'',k',by omega,(h.trans h').trans h'',hk'⟩
  constructor
  · rintro ⟨v,hv,n,ha⟩
    by_contra h
    obtain ⟨l,k,hl,he,_⟩ := reach n (fun i _ hi => h ⟨i,hi⟩)
    apply live w l _ _ _ he v hv
    rw [later T hv (.inl ha) hl]
    exact .inl ha
  · intro hx
    let n := Nat.find hx
    have hn : f w n = true := Nat.find_spec hx
    obtain ⟨l,k,hl,he,hk⟩ := reach (n+1) (by
      intro i hi
      exact Nat.find_min hx (show i < n by omega))
    have done : F start (pack (t (n+1)) k 0) = .inl true := by
      have e : M.next none (t (n+1) 0) = none := by
        change (if again (trial f w (n+1) 0) then some (some s) else none) = _
        simp [hn]
      simp [F,start,sweep,unpack hk,e]
    obtain ⟨v,hv⟩ := branch_exists T w
    exact ⟨v,hv,l+1,halt w l true ⟨_,_,_,he,done⟩ v hv⟩


namespace Effective
universe u v
variable {L : Language.{u,v}} [L.IsRelational] {d : ℕ}

theorem decidePR {P : Word → Prop} (hp : PrimrecPred P) : machineDecidable P := by
  classical
  simpa only [decide_eq_true_eq] using decisionCompiler _ hp.decide

theorem searchPR {P : Word → ℕ → Prop} (hp : PrimrecRel P) :
    recursivelyEnumerable (fun w => ∃ n, P w n) := by
  classical
  simpa only [decide_eq_true_eq] using searchCompiler _ hp.decide

theorem checkMachine_decidable :
    machineDecidable (fun w => ∃ T, machineCode T = w ∧ deterministic T) := by
  apply decidePR
  exact (Primrec.eq.comp machinePR (.const true)).of_eq machine_spec

/-- Require an exact header match, including when the input ends in an
unterminated unary field. The vocabulary argument itself may vary. -/
def matchesHeader (h w : Word) := w = h ++ payload w ∧ valid w = true

theorem matchesPR : PrimrecRel matchesHeader :=
  (Primrec.eq.comp snd (list_append.comp fst (payloadPR.comp snd))).and
    (Primrec.eq.comp (validPR.comp snd) (.const true))

theorem matches_spec (s : Listing L d) (w : Word) :
    matchesHeader (vocabularyCode s) w ↔ ∃ p : L.Sentence, sentenceCode s p = w := by
  constructor
  · rintro ⟨he,hv⟩
    have hc := hv
    rw [he] at hc
    simp only [valid,vocabularyCode,header_eq,payload_header,signature_header,decide_eq_true_eq] at hc
    obtain ⟨p,hp⟩ := sound s _ _ _ _ hc
    rw [List.append_nil] at hp
    rw [hp] at he
    exact ⟨p,he.symm⟩
  · rintro ⟨p,rfl⟩
    simp only [matchesHeader,sentenceCode,sentenceCode_value,vocabularyCode,header_eq,
      payload_header,valid,signature_header,decide_eq_true_eq,true_and]
    simpa using completeCut s p [] _ le_rfl

theorem checkSentence_decidable (s : Listing L d) :
    machineDecidable (fun w => ∃ p : L.Sentence, sentenceCode s p = w) :=
  decidePR ((matchesPR.comp (.const _) Primrec.id).of_eq (matches_spec s))

/-- Check header syntax even if no vocabulary has been fixed in advance. -/
theorem checkAnySentence_decidable :
    machineDecidable (fun w => ∃ xs : List ℕ, ∃ p : (rawLanguage xs).Sentence,
      sentenceCode (listing xs) p = w) := by
  apply decidePR
  apply (matchesPR.comp (headerPR.comp aritiesPR) Primrec.id).of_eq
  intro w
  constructor
  · intro h
    refine ⟨arities w,(matches_spec _ _).mp ?_⟩
    simpa only [vocabularyCode,header_eq,listing_signature,id_eq] using h
  · rintro ⟨xs,p,rfl⟩
    have h := (matches_spec (listing xs) _).mpr ⟨p,rfl⟩
    simpa only [sentenceCode,sentenceCode_value,vocabularyCode,header_eq,listing_signature,
      signature_header,id_eq] using h

omit [L.IsRelational] in
theorem checkStructure (s : Listing L d) :
    machineDecidable (fun w => ∃ (n : ℕ) (hn : 0 < n)
      (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool), structureCode s n hn b = w) := by
  obtain ⟨ms,hms,hm⟩ := enumerate.{u,v}
  apply decidePR
  apply (Primrec.eq.exists_mem_list.comp
    (hms.comp (.const (vocabularyCode s)) firstPR) Primrec.id).of_eq
  intro w
  simp only [id_eq,exists_eq_right]
  rw [hm s]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨n,hn,b,rfl⟩
    have h : first (structureCode s n hn b) = n := by
      rw [structureCode,structureCode_value,first_field]
    rw [h]
    exact ⟨hn,b,rfl⟩

/-- Transport tabulated values from the symbol index to the actual symbol,
retaining the dependent tuple arity. -/
@[instance_reducible] def interpretation (s : Listing L d) {n : ℕ}
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool) : L.Structure (Fin n) where
  RelMap {k} R t := b (s.symm ⟨k,R⟩) (t ∘ Fin.cast (congrArg Sigma.fst
    (s.apply_symm_apply ⟨k,R⟩))) = true

theorem interpretation_spec (s : Listing L d) {n : ℕ}
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool)
    (i : Fin d) (t : Fin (s i).1 → Fin n) :
    letI := interpretation s b
    b i t = true ↔ RelMap (s i).2 t := by
  change b i t = true ↔ b (s.symm (s i)) (t ∘ Fin.cast _) = true
  have aux (j : Fin d) (e : j = i) (h : (s j).1 = (s i).1) :
      b i t = true ↔ b j (t ∘ Fin.cast h) = true := by subst j; rfl
  exact aux _ (s.symm_apply_apply i) _

/-- The complete semidecision on labelled finite domains, with all malformed
words excluded. The size search omits zero through the enumeration theorem. -/
theorem finiteSearch (s : Listing L d) :
    recursivelyEnumerable (fun w => ∃ p : L.Sentence, sentenceCode s p = w ∧
      ∃ n : ℕ, 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ p) := by
  classical
  obtain ⟨ms,hms,hm⟩ := enumerate.{u,v}
  obtain ⟨ev,hev,he⟩ := truth.{u,v}
  have tp : PrimrecRel (fun m w => ev w m = true) :=
    Primrec.eq.comp (hev.comp snd fst) (.const true)
  have test : PrimrecRel (fun w n => matchesHeader (vocabularyCode s) w ∧
      ∃ m ∈ ms (vocabularyCode s) n, ev w m = true) :=
    (matchesPR.comp (.const _) fst).and
      (tp.exists_mem_list.comp (hms.comp (.const _) snd) fst)
  have e (w : Word) :
      (∃ n, matchesHeader (vocabularyCode s) w ∧ ∃ m ∈ ms (vocabularyCode s) n, ev w m = true) ↔
      ∃ p : L.Sentence, sentenceCode s p = w ∧
        ∃ n : ℕ, 0 < n ∧ ∃ _ : L.Structure (Fin n), Fin n ⊨ p := by
    constructor
    · rintro ⟨n,h,m,hm',ht⟩
      obtain ⟨p,rfl⟩ := (matches_spec s w).mp h
      obtain ⟨hn,b,rfl⟩ := (hm s n m).mp hm'
      let := interpretation s b
      exact ⟨p,rfl,n,hn,interpretation s b,(he s p n hn b (interpretation_spec s b)).mp ht⟩
    · rintro ⟨p,rfl,n,hn,I,hp⟩
      let b (i : Fin d) (t : Fin (s i).1 → Fin n) := decide (RelMap (s i).2 t)
      refine ⟨n,(matches_spec s _).mpr ⟨p,rfl⟩,_,(hm s n _).mpr ⟨hn,b,rfl⟩,?_⟩
      exact (he s p n hn b (by simp [b])).mpr hp
  exact (show (fun w => ∃ n, matchesHeader (vocabularyCode s) w ∧
      ∃ m ∈ ms (vocabularyCode s) n, ev w m = true) = _ from
        funext fun w => propext (e w)) ▸ searchPR test

end Effective
end JointFoundations.FND03
