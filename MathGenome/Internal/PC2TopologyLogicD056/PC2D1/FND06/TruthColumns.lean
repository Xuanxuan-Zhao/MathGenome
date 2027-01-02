import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TruthColumns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01

namespace PC2D1.FND06.TruthColumns
open FND05 FND05.Lightface FND05.SequenceTrees FND05.Oracle FND04.PairData
open FND05.C05_01
noncomputable section
open Classical
set_option maxHeartbeats 280000

variable {α : Type} {E : Env α} {f g : α → ℕ} {p q : α → Prop}
variable {m n : ℕ} {z : Base} {P : Lightface.Relation m 1} {F : Table m}

private theorem least_iff (r : ℕ → Prop) (v : ℕ) :
    leastEntry r = v ↔ (v ≠ 0 → r (v-1)) ∧
      ∀ j, r j → v ≠ 0 ∧ ¬ j < v-1 := by
  unfold leastEntry
  split
  next h =>
    constructor
    · rintro rfl
      exact ⟨fun _ => Nat.find_spec h,fun j hj => ⟨Nat.succ_ne_zero _,not_lt.mpr (Nat.find_min' h hj)⟩⟩
    · rintro ⟨a,b⟩
      obtain ⟨c,d⟩ := b _ (Nat.find_spec h)
      have := Nat.find_min' h (a c)
      omega
  next h =>
    push Not at h
    simp [h, eq_comm]

private theorem pos (h : Columns z P F) (a x) : F a x 0 ≠ 0 ↔ P a x := by
  cases h with
  | ex => simp only [node,leastEntry]; split <;> simp_all
  | _ => simp [node,indicator]

private theorem tables (h : Arithmetic z P) : ∃ F, Columns z P F := by
  induction h with
  | atom h => exact ⟨_,.atom h⟩
  | neg _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.neg u⟩
  | conj _ _ ih jh => obtain ⟨_,u⟩ := ih; obtain ⟨_,v⟩ := jh; exact ⟨_,.conj u v⟩
  | ex _ ih => obtain ⟨_,u⟩ := ih; exact ⟨_,.ex u⟩

private theorem ar (h : Columns z P F) : Arithmetic z P := by
  induction h with
  | atom h => exact .atom h
  | neg _ ih => exact .neg ih
  | conj _ _ ih jh => exact .conj ih jh
  | ex _ ih => exact .ex ih

private def D (E : Env α) (p : α → Prop) := C E (fun a => truth (p a))
private theorem D.neg (h : D E p) : D E (fun a => ¬ p a) := C.not h
private theorem D.both (h : D E p) (k : D E q) : D E (fun a => p a ∧ q a) := C.and h k
private theorem D.imp (h : D E p) (k : D E q) : D E (fun a => p a → q a) := by
  simpa using (h.both k.neg).neg
private theorem deq (h : C E f) (k : C E g) : D E (fun a => f a = g a) := by
  simpa only [D,OracleBlocks.Machine.left, OracleBlocks.Machine.right] using
    (h.pair k).map (truthPR (Primrec.eq.comp FND04.Pair.fstT_pr FND04.Pair.sndT_pr))
private theorem dlt (h : C E f) (k : C E g) : D E (fun a => f a < g a) := by
  simpa only [D,OracleBlocks.Machine.left, OracleBlocks.Machine.right] using
    (h.pair k).map (truthPR (Primrec.nat_lt.comp FND04.Pair.fstT_pr FND04.Pair.sndT_pr))
private theorem predC (h : C E f) : C E (fun a => f a - 1) :=
  h.bin (C.const _ 1) Primrec.nat_sub

private def K (E : Env α) (p : α → Prop) :=
  ∃ r : α × ℕ → Prop, D E.more r ∧ ∀ a, p a ↔ ∀ i, r (a,i)

private theorem D.closed (h : D E p) : K E p :=
  ⟨fun a => p a.1,C.lift h,fun _ => by simp⟩
private theorem K.both (h : K E p) (k : K E q) : K E (fun a => p a ∧ q a) := by
  obtain ⟨r,u,v⟩ := h
  obtain ⟨s,b,c⟩ := k
  exact ⟨_,u.both b,fun a => by simp only [v,c,forall_and]⟩
private theorem K.all {r : α → ℕ → Prop} (h : K E.more (fun a => r a.1 a.2)) :
    K E (fun a => ∀ j, r a j) := by
  obtain ⟨s,b,c⟩ := h
  let t := fun a : α × ℕ => ((a.1,fstT a.2),sndT a.2)
  refine ⟨fun a => s (t a), C.pull (D := E.more) b t (fun _ => rfl)
    (((C.input E).lift.pair (C.last E).left).pair (C.last E).right),?_⟩
  intro a
  constructor
  · exact fun h i => (c (a,fstT i)).mp (h _) _
  · intro h j
    apply (c (a,j)).mpr
    intro i
    simpa [t] using h (pairT j i)
private theorem K.iff (h : K E p) (e : ∀ a, p a ↔ q a) : K E q :=
  (funext fun a => propext (e a) : p = q) ▸ h

private theorem tailC {w : α → Baire} (h : RC E w) :
    RC E (fun a i => w a (i+1)) :=
  RC.atIndex (E := E.more) (h.pull Prod.fst (fun _ => rfl) (C.input E).lift)
    ((C.last E).bin (C.const _ 1) Primrec.nat_add)

private theorem nodeEq (w : Baire) (b : ℕ) (t : Baire) :
    w = node b t ↔ b = w 0 ∧ (fun i => w (i+1)) = t := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    funext i
    cases i with
    | zero => exact h.symm
    | succ i => exact congrFun k i

private theorem indC (h : D E p) : C E (fun a => indicator (p a)) := by
  apply C.eq h
  intro a
  by_cases e : p a <;> simp [truth,characteristic,bit,indicator,e]

private theorem pairEq (w t u : Baire) :
    w = (fun i => pairT (t i) (u i)) ↔
      (fun i => fstT (w i)) = t ∧ (fun i => sndT (w i)) = u := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl,rfl⟩
    exact funext fun i => (FND04.Pair.reconstruction (w i)).1.symm

private theorem bundleEq (w : Baire) (t : ℕ → Baire) :
    w = (fun i => t (fstT i) (sndT i)) ↔ ∀ j, column w j = t j := by
  constructor
  · rintro rfl; exact unbundle t
  · intro h
    funext i
    have e := congrFun (h (fstT i)) (sndT i)
    simpa only [column,(FND04.Pair.reconstruction i).1] using e

private theorem minClosed {r : α → ℕ → Prop} (v : C E f)
    (hr : ∀ {g}, C E g → D E (fun a => r a (g a)))
    (hs : D E.more (fun a => r a.1 a.2)) :
    K E (fun a => leastEntry (r a) = f a) := by
  have hn := (deq v (C.const _ 0)).neg
  have hb := (deq v.lift (C.const _ 0)).neg
  have t := hs.imp (hb.both (dlt (C.last E) (predC v.lift)).neg)
  refine ((hn.imp (hr (predC v))).closed.both
    (show K E (fun a => ∀ j, r a j → f a ≠ 0 ∧ ¬ j < f a - 1) from
      ⟨_,t,fun _ => Iff.rfl⟩)).iff ?_
  intro a
  exact (least_iff _ _).symm

private theorem closedTable (h : Columns z P F)
    (a : α → Numbers m) (x : α → Reals 1) (w : α → Baire)
    (ha : C E (fun b => num (a b)))
    (hx : C E.more (fun b => characteristic (inputOracle z (x b.1)) b.2))
    (hw : RC E w) : K E (fun b => w b = F (a b) (x b)) := by
  induction h generalizing α with
  | @atom m P hp =>
    obtain ⟨e,he⟩ := hp
    have ht : D E (fun b => P (a b) (x b)) :=
      (C.const E e).simulate ha hx (fun b => he _ _)
    have hz : K E (fun b => (fun i => w b (i+1)) = fun _ => 0) :=
      ⟨_,deq (tailC hw) (C.const _ 0),fun b => funext_iff⟩
    exact (((deq (indC ht) (hw.atIndex (C.const E 0))).closed).both hz).iff
      fun _ => (nodeEq ..).symm
  | @neg m P F h ih =>
    let t := fun b i => w b (i+1)
    have sub := ih a x t ha hx (tailC hw)
    have top := deq (indC (deq ((tailC hw).atIndex (C.const E 0)) (C.const E 0)))
      (hw.atIndex (C.const E 0))
    apply (top.closed.both sub).iff
    intro b
    rw [nodeEq]
    change (_ ∧ t b = _) ↔ (_ ∧ t b = _)
    by_cases e : t b = F (a b) (x b)
    · change (indicator (t b 0 = 0) = _ ∧ _) ↔ _
      simp only [e, ← pos h, not_not]
    · simp [e]
  | @conj m P Q F G h k ih jh =>
    let t := fun b i => fstT (w b (i+1))
    let u := fun b i => sndT (w b (i+1))
    have ht : RC E t := C.left (tailC hw)
    have hu : RC E u := C.right (tailC hw)
    have sub := (ih a x t ha hx ht).both (jh a x u ha hx hu)
    have d := (deq (ht.atIndex (C.const E 0)) (C.const E 0)).neg
    have c := (deq (hu.atIndex (C.const E 0)) (C.const E 0)).neg
    apply ((deq (indC (d.both c)) (hw.atIndex (C.const E 0))).closed.both sub).iff
    intro b
    rw [nodeEq,pairEq]
    change (_ ∧ t b = _ ∧ u b = _) ↔ (_ ∧ t b = _ ∧ u b = _)
    by_cases e : t b = F (a b) (x b) ∧ u b = G (a b) (x b)
    · simp only [e.1,e.2,pos h,pos k]
    · simp only [e,and_false]
  | @ex m P F h ih =>
    let t := fun b j => column (fun i => w b (i+1)) j
    have ht : RC E.more (fun b => t b.1 b.2) :=
      rcColumn ((tailC hw).pull Prod.fst (fun _ => rfl) (C.input E).lift) (C.last E)
    have hxx := hx.pull (D := E.more.more) (fun b => (b.1.1,b.2)) (fun _ => rfl)
      ((C.input E).lift.lift.pair (C.last E.more))
    have sub := K.all (r := fun b j => t b j = F (Fin.cons j (a b)) (x b))
      (ih (E := E.more) (fun b => Fin.cons b.2 (a b.1)) (fun b => x b.1) (fun b => t b.1 b.2)
        ((C.last E).cons (a := fun b => a b.1) ha.lift) hxx ht)
    have top := minClosed (r := fun b j => t b j 0 ≠ 0) (hw.atIndex (C.const E 0))
      (fun g => (deq ((rcColumn (tailC hw) g).atIndex (C.const E 0)) (C.const E 0)).neg)
      (deq (ht.atIndex (C.const _ 0)) (C.const _ 0)).neg
    apply (top.both sub).iff
    intro b
    rw [nodeEq,bundleEq _ (fun j => F (Fin.cons j (a b)) (x b))]
    change (_ ∧ ∀ j, t b j = _) ↔ (_ ∧ ∀ j, t b j = _)
    by_cases e : ∀ j, t b j = F (Fin.cons j (a b)) (x b)
    · simp only [e,pos h]
    · simp only [e,and_false]

private abbrev Inputs (n : ℕ) := Numbers n × Reals 1
private def A (z : Base) (p : Inputs n → Prop) :=
  Arithmetic (m := n) (r := 1) z (fun a x => p (a,x))

section
variable {p q : Inputs n → Prop} {v i : Inputs n → ℕ}
private theorem A.neg (h : A z p) : A z (fun b => ¬ p b) := Arith.neg h
private theorem A.both (h : A z p) (k : A z q) : A z (fun b => p b ∧ q b) :=
  Arith.conj h k
private theorem A.imp (h : A z p) (k : A z q) : A z (fun b => p b → q b) := by
  simpa using (h.both k.neg).neg
private theorem A.iff (h : A z p) (e : ∀ a, p a ↔ q a) : A z q :=
  (funext fun a => propext (e a) : p = q) ▸ h
private theorem recA (h : D (ctx z n 1) p) : A z p := by
  obtain ⟨e,t⟩ := C.program h
  exact Arith.atom ⟨e,fun a x => t (a,x)⟩
private theorem instA (h : Arithmetic z P) (a : Inputs n → Numbers m)
    (ha : C (ctx z n 1) (fun b => num (a b))) :
    A z (fun b => P (a b) b.2) :=
  arithSub h a Prod.snd ha (combine (fun j => parts z n 1 j))

private theorem nodeA {r : Inputs n → ℕ} {t : Inputs n → Baire}
    (hi : C (ctx z n 1) i)
    (hr : A z (fun b => r b = v b))
    (ht : A z (fun b => t b (i b - 1) = v b)) :
    A z (fun b => node (r b) (t b) (i b) = v b) := by
  have h := recA (deq hi (C.const _ 0))
  apply ((h.imp hr).both (h.neg.imp ht)).iff
  intro b
  cases i b <;> simp [node]

private theorem indA (h : A z p) (hv : C (ctx z n 1) v) :
    A z (fun b => indicator (p b) = v b) := by
  apply ((h.imp (recA (deq (C.const _ 1) hv))).both
    (h.neg.imp (recA (deq (C.const _ 0) hv)))).iff
  intro b
  by_cases e : p b <;> simp [indicator,e]

private theorem leastA {Q : Lightface.Relation (m+1) 1} (h : Arithmetic z Q)
    (a : Inputs n → Numbers m) (ha : C (ctx z n 1) (fun b => num (a b)))
    (hv : C (ctx z n 1) v) :
    A z (fun b => leastEntry (fun j => Q (Fin.cons j (a b)) b.2) = v b) := by
  have r := instA h (fun b => Fin.cons (v b - 1) (a b)) ((predC hv).cons ha)
  let t := fun b : Inputs (n+1) => (Fin.tail b.1,b.2)
  obtain ⟨j,k⟩ := headTail z n 1
  have u := hv.pull t (fun _ => rfl) k
  have s := instA h (fun b : Inputs (n+1) => Fin.cons (b.1 0) (a (t b)))
    (j.cons (a := fun b => a (t b)) (ha.pull t (fun _ => rfl) k))
  have d := s.imp ((recA (deq u (C.const _ 0))).neg.both (recA (dlt j (predC u))).neg)
  have e : A z (fun b : Inputs n => ∀ l, Q (Fin.cons l (a b)) b.2 →
      v b ≠ 0 ∧ ¬ l < v b - 1) := by
    unfold A at *
    simpa [t] using allArith d
  exact (((recA (deq hv (C.const _ 0))).neg.imp r).both e).iff
    (fun b => (least_iff (fun j => Q (Fin.cons j (a b)) b.2) (v b)).symm)
end

private theorem entries (h : Columns z P F)
    (a : Inputs n → Numbers m) (i v : Inputs n → ℕ)
    (ha : C (ctx z n 1) (fun b => num (a b)))
    (hi : C (ctx z n 1) i) (hv : C (ctx z n 1) v) :
    A z (fun b => F (a b) b.2 (i b) = v b) := by
  induction h generalizing i v with
  | atom h =>
    exact nodeA (t := fun _ _ => 0) hi (indA (instA (.atom h) a ha) hv)
      (recA (deq (C.const _ 0) hv))
  | @neg m P F h ih =>
    exact nodeA (t := fun b => F (a b) b.2) hi (indA (instA (ar h) a ha).neg hv)
      (ih a _ v ha (predC hi) hv)
  | @conj m P Q F G h k ih jh =>
    apply nodeA (t := fun b j => pairT (F (a b) b.2 j) (G (a b) b.2 j)) hi
      (indA ((instA (ar h) a ha).both (instA (ar k) a ha)) hv)
    apply ((ih a _ _ ha (predC hi) hv.left).both (jh a _ _ ha (predC hi) hv.right)).iff
    intro b
    constructor
    · rintro ⟨u,t⟩
      rw [u,t]
      exact (FND04.Pair.reconstruction _).1
    · intro e
      rw [← e]
      simp
  | @ex m P F h ih =>
    apply nodeA (t := fun b j => F (Fin.cons (fstT j) (a b)) b.2 (sndT j)) hi
      (leastA (ar h) a ha hv)
    exact ih (fun b => Fin.cons (fstT (i b - 1)) (a b)) _ v
      ((predC hi).left.cons ha) (predC hi).right hv

private theorem graphArith (h : Columns z P F) : Arithmetic z (graphTest F) := by
  obtain ⟨i,t⟩ := headTail z (m+1) 1
  obtain ⟨v,a⟩ := C.splitNum (a := fun b : Inputs (m+2) => Fin.tail b.1) t
  exact entries h (fun b => Fin.tail (Fin.tail b.1)) _ _ a i v

private theorem certificate {R : Lightface.Relation m 2}
    (h : K (ctx z m 2) (fun b => R b.1 b.2)) : ClosedTest z R := by
  obtain ⟨r,d,hr⟩ := h
  obtain ⟨e,he⟩ := C.program d
  refine ⟨e,?_⟩
  intro a x
  have run (i : ℕ) : phi e (inputOracle z x) (pairT (num a) i) =
      Part.some (truth (r ((a,x),i))) := Part.eq_some_iff.mpr (he ((a,x),i))
  have test (i : ℕ) : (∃ s l, verify e (pairT (num a) i) s l 0 = true ∧
        agrees (full (inputOracle z x)) l) ↔ ¬ r ((a,x),i) := by
    rw [← Oracle.exactness.2.2]
    change 0 ∈ phi e (inputOracle z x) (pairT (num a) i) ↔ _
    rw [run]
    by_cases h : r ((a,x),i) <;> simp [truth,characteristic,bit,h]
  have spec : R a x ↔ ∀ i, r ((a,x),i) := hr (a,x)
  refine ⟨fun i => ⟨bit {_t : ℕ | r ((a,x),i)} 0, he ((a,x),i)⟩,?_,?_⟩
  · rw [spec]
    apply forall_congr'
    intro i
    rw [run,Part.mem_some_iff,eq_comm,truthOne]
  · rw [spec]
    simp only [not_forall,test]

private def augmented (F : Table m) : Lightface.Relation m 2 :=
  fun a x => x 0 0 ≠ 0 ∧ x 0 = F a (Fin.tail x)

private theorem checked (h : Columns z P F) : ClosedTest z (augmented F) := by
  have hw := parts z m 2 0
  have hx : RC (ctx z m 2) (fun b => real (r := 1) (Fin.tail b.2)) :=
    combine (E := ctx z m 2) (r := 1) (x := fun b => Fin.tail b.2) (fun j => parts z m 2 j.succ)
  have hy := joinRead (Z := fun _ => oracle z) (w := fun b => real b.2) (fun _ => rfl) hx
  have k := closedTable h (E := ctx z m 2) Prod.fst (fun b => Fin.tail b.2)
    (fun b => b.2 0) (C.input _) hy hw
  exact certificate ((deq (hw.atIndex (C.const _ 0)) (C.const _ 0)).neg.closed.both k)

theorem closing : Expected.closing := by
  intro m z P hp
  obtain ⟨F,h⟩ := tables hp
  have e (a x) (w : Baire) : augmented F a (Fin.cons w x) ↔ P a x ∧ w = F a x := by
    simp only [augmented,Fin.cons_zero,Fin.tail_cons]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨(pos h a x).mp u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(pos h a x).mpr u,rfl⟩
  refine ⟨F,augmented F,h,graphArith h,checked h,e,?_⟩
  intro a x
  constructor
  · intro u
    exact ⟨F a x,(e a x _).mpr ⟨u,rfl⟩,fun w hw => ((e a x w).mp hw).2⟩
  · rintro ⟨w,hw,_⟩
    exact ((e a x w).mp hw).1

end
end PC2D1.FND06.TruthColumns
