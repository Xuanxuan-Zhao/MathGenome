import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C05_01
open Lightface SequenceTrees Oracle OracleBlocks FND04.PairData FND04.Pair StringCodes TreeNormalForm
open private bitJoin bitGraph evenBit oddBit synced packWitness from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
open private flat_rows from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface
open private emptyEval from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RelativeEnumeration
noncomputable section
set_option maxHeartbeats 1200000

theorem streams : Expected.streams := by
  intro A
  refine ⟨(C02_01.presentations A).2.2.1,?_,fun X => (RelativeEnumeration.presentations A X).1⟩
  rw [(RelativeEnumeration.presentations A ∅).1]
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨k,_,h⟩ := OraclePrograms.ordinary
    exact ⟨k e,Set.ext fun i => by
      change (eval _ _ _).Dom ↔ (Register.phi _ _).Dom
      rw [(h e).2]⟩
  · rintro ⟨e,rfl⟩
    obtain ⟨k,_,h⟩ := EnumConversions.uniformIndex emptyEval
    exact ⟨k e,Set.ext fun i => by
      change (Register.phi _ _).Dom ↔ (phi _ _ _).Dom
      rw [h]⟩

structure Env (α : Type) where
  X : α → Set ℕ
  d : α → ℕ
variable {α β : Type} {E : Env α} {D : Env β} {f g : α → ℕ}
def Env.more (E : Env α) : Env (α × ℕ) :=
  ⟨fun p => E.X p.1, fun p => pairT (E.d p.1) p.2⟩
def C (E : Env α) (f : α → ℕ) :=
  ∃ F, Generated F ∧ ∀ a, F (E.X a) (E.d a) = Part.some (f a)

namespace C
theorem input (E : Env α) : C E E.d := ⟨_,.pr id .id,fun _ => rfl⟩
theorem const (E : Env α) (n : ℕ) : C E (fun _ => n) := ⟨_,.pr _ (.const n),fun _ => rfl⟩
theorem map (h : C E f) {u} (hu : Primrec u) : C E (fun a => u (f a)) := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,p.bind (.pr _ hu),fun a => by rw [q,Part.bind_some]⟩
theorem pair (h : C E f) (k : C E g) : C E (fun a => pairT (f a) (g a)) := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r,s⟩ := k
  exact ⟨_,p.pair r,fun a => by rw [q,s,Part.bind_some,Part.map_some]⟩
theorem bin (h : C E f) (k : C E g) {u} (hu : Primrec₂ u) : C E (fun a => u (f a) (g a)) := by
  simpa only [Machine.left,Machine.right] using (h.pair k).map (hu.comp fstT_pr sndT_pr)
theorem left (h : C E f) : C E (fun a => fstT (f a)) := h.map fstT_pr
theorem right (h : C E f) : C E (fun a => sndT (f a)) := h.map sndT_pr
theorem pull (h : C E f) (b : β → α) (hx : ∀ a, D.X a = E.X (b a))
    (hd : C D (fun a => E.d (b a))) : C D (fun a => f (b a)) := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨_,r,s⟩ := hd
  exact ⟨_,r.bind p,fun a => by rw [s,Part.bind_some,hx,q]⟩
theorem lift (h : C E f) : C E.more (fun a => f a.1) :=
  h.pull Prod.fst (fun _ => rfl) (by simpa [Env.more] using (input E.more).left)
theorem last (E : Env α) : C E.more Prod.snd := by simpa [Env.more] using (input E.more).right
theorem query (h : C E f) : C E (fun a => characteristic (E.X a) (f a)) := by
  obtain ⟨_,p,q⟩ := h
  exact ⟨_,p.bind .ask,fun a => by rw [q,Part.bind_some]⟩
theorem run {v} (h : C E f) (k : C E g) (hv : ∀ a, v a ∈ phi (f a) (E.X a) (g a)) :
    C E v := by
  obtain ⟨_,p,q⟩ := h.pair k
  exact ⟨_,p.bind generatedInterpreter,fun a => by
    simp only [q,Part.bind_some,Machine.left,Machine.right,Part.eq_some_iff.mpr (hv a)]⟩
theorem simulate {Y : α → Set ℕ} {v} (h : C E f) (k : C E g)
    (hy : C E.more (fun p => characteristic (Y p.1) p.2))
    (hv : ∀ a, v a ∈ phi (f a) (Y a) (g a)) : C E v := by
  obtain ⟨_,p,q⟩ := hy
  obtain ⟨_,r,s⟩ := simulateWith _ p
  obtain ⟨_,t,u⟩ := (input E).pair (h.pair k)
  exact ⟨_,t.bind r,fun a => by
    rw [u,Part.bind_some,s _ _ (Y a) (fun n => q (a,n)),Part.eq_some_iff.mpr (hv a)]⟩
theorem program (h : C E f) : ∃ e, ∀ a, f a ∈ phi e (E.X a) (E.d a) := by
  obtain ⟨_,p,q⟩ := h
  obtain ⟨e,r⟩ := p.uniform
  exact ⟨e,fun a => Part.eq_some_iff.mp ((r _ _).trans (q a))⟩

theorem tab {w : α → Baire} (h : C E f) (p : C E.more (fun a => w a.1 a.2)) :
    C E (fun a => code ((List.range (f a)).map (w a))) := by
  obtain ⟨_,g₁,g₂⟩ := p
  have step := ((Generated.pr _ (sndT_pr.comp sndT_pr)).pair
    ((Generated.pr _ (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))).bind g₁)).bind
      (.pr _ (concat_pr.comp fstT_pr (cons_pr.comp sndT_pr (.const 0))))
  have it := generatedIteration _ _ (Generated.pr _ (Primrec.const 0)) step
  obtain ⟨_,u,v⟩ := (input E).pair h
  refine ⟨_,u.bind it,fun a => ?_⟩
  simp only [v,Part.bind_some,Machine.left,Machine.right]
  generalize f a = n
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := g₂ (a,n)
    simp only [Env.more] at e
    rw [iteration,ih]
    simp [e,concat,List.range_succ,← show code [w a n] = cons (w a n) 0 from rfl]
end C

variable {m r n t : ℕ} {z : Base}
def ctx (z : Base) (m r : ℕ) : Env (Numbers m × Reals r) :=
  ⟨fun a => inputOracle z a.2,fun a => num a.1⟩

theorem C.eq {v} (h : C E f) (p : ∀ a, f a = v a) : C E v := (funext p : f = v) ▸ h

theorem C.pick (h : C E f) (p : C E g) {v} (q : C E v) :
    C E (fun a => if f a = 0 then g a else v a) := by
  have u : Primrec (fun i => if fstT i = 0 then fstT (sndT i) else sndT (sndT i)) :=
    Primrec.ite (Primrec.eq.comp fstT_pr (.const 0)) (fstT_pr.comp sndT_pr) (sndT_pr.comp sndT_pr)
  simpa only [Machine.left,Machine.right] using (h.pair (p.pair q)).map u

open private push from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
theorem C.cons {a : α → Numbers m} (p : C E f) (q : C E (fun b => num (a b))) :
    C E (fun b => num (m := m+1) (Fin.cons (f b) (a b))) := by
  by_cases h : m = 0
  · exact p.eq fun b => ((push (a b) (f b)).trans (ite_eq_left h)).symm
  · exact (p.pair q).eq fun b => by exact ((push (a b) (f b)).trans (ite_eq_right h)).symm

theorem C.splitNum {a : α → Numbers (m+1)} (p : C E (fun b => num (a b))) :
    C E (fun b => a b 0) ∧ C E (fun b => num (Fin.tail (a b))) := by
  have e (b) : num (a b) = if m = 0 then a b 0 else pairT (a b 0) (num (Fin.tail (a b))) := by
    have hh := push (Fin.tail (a b)) (a b 0)
    rw [Fin.cons_self_tail] at hh
    exact hh
  cases m with
  | zero => exact ⟨p.eq fun b => by simp [e],(C.const _ 0).eq fun b => by simp [num,tupleT]⟩
  | succ m => exact ⟨p.left.eq fun b => by simp [e],p.right.eq fun b => by simp [e]⟩

theorem C.readReal {Z : α → Set ℕ} {w : α → Baire}
    (h : C E f) (he : ∀ a, E.X a = Oracle.join (Z a) (Lightface.graph (w a))) :
    C E (fun a => w a (f a)) := by
  obtain ⟨e,p⟩ := graphConversions.2.1
  apply (C.const E e).simulate (Y := fun a => OracleBlocks.graph (w a)) h _ (fun a => p _ _)
  apply ((C.last E).map Primrec.nat_double_succ).query.eq
  rintro ⟨a,i⟩
  simp only [Env.more,he,characteristic,oddBit,bitGraph]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq,beq_iff_eq]
  rfl

def RC (E : Env α) (w : α → Baire) := C E.more (fun a => w a.1 a.2)
theorem RC.atIndex {w : α → Baire} (h : RC E w) (p : C E f) : C E (fun a => w a (f a)) :=
  C.pull h (fun a => (a,f a)) (fun _ => rfl) ((C.input E).pair p)
theorem RC.pull {w : α → Baire} (h : RC E w) (b : β → α) (hx : ∀ a, D.X a = E.X (b a))
    (hd : C D (fun a => E.d (b a))) : RC D (fun a => w (b a)) :=
  C.pull (D := D.more) h (fun a => (b a.1,a.2)) (fun _ => hx _) (hd.lift.pair (C.last D))

theorem parts (z m r) (j : Fin r) : RC (ctx z m r) (fun a => a.2 j) := by
  have h := ((C.last (ctx z m r)).bin (C.const _ r) Primrec.nat_mul).bin
    (C.const _ j.val) Primrec.nat_add
  apply (h.readReal (Z := fun _ => oracle z) (w := fun a => real a.1.2) (fun _ => rfl)).eq
  intro a
  simpa only [columns,address,Nat.zero_add] using congrFun (congrFun (unpack (m := 0) Fin.elim0 a.1.2).2 j) a.2

theorem combine {x : α → Reals r} (h : ∀ j, RC E (fun a => x a j)) :
    RC E (fun a => real (x a)) := by
  by_cases hr : 0 < r
  · have sel {k} (y : α → Reals k) (hy : ∀ j, RC E (fun a => y a j))
        (i : α × ℕ → ℕ) (hi : C E.more i) :
        C E.more (fun a => (List.ofFn (fun j => y a.1 j (a.2/r))).getD (i a) 0) := by
      induction k generalizing i with
      | zero => simpa using C.const E.more 0
      | succ k ih =>
        have p := C.pull (hy 0) (fun a : α × ℕ => (a.1,a.2/r)) (D := E.more)
          (fun _ => rfl) ((C.input E).lift.pair ((C.last E).bin (C.const _ r) Primrec.nat_div))
        have q := ih (fun a => Fin.tail (y a)) (fun j => hy j.succ) _
          (hi.bin (C.const _ 1) Primrec.nat_sub)
        apply (hi.pick p q).eq
        intro a
        rw [List.ofFn_succ]
        cases i a <;> simp [Fin.tail,List.getD]
    apply (sel x h _ ((C.last E).bin (C.const _ r) Primrec.nat_mod)).eq
    intro a
    simp [real,interleave,hr,List.getD,Nat.mod_lt _ hr]
  · exact (C.const _ 0).eq (fun a => by simp [real,interleave,hr])

theorem joinRead {Z : α → Set ℕ} {w y : α → Baire}
    (he : ∀ a, E.X a = Oracle.join (Z a) (Lightface.graph (w a))) (h : RC E y) :
    C E.more (fun a => characteristic (Oracle.join (Z a.1) (Lightface.graph (y a.1))) a.2) := by
  have i := C.last E
  have t := i.bin (C.const _ 2) Primrec.nat_div
  have b := C.pull (D := E.more) h (fun a => (a.1,fstT (a.2/2))) (fun _ => rfl)
    ((C.input E).lift.pair t.left)
  have cmp : Primrec₂ (fun x y : ℕ => (x == y).toNat) := by
    exact (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
      (.const (1 : ℕ)) (.const 0)).to₂.of_eq (by intros; simp [Bool.toNat])
  apply ((i.bin (C.const _ 2) Primrec.nat_mod).pick
    ((t.map Primrec.nat_double).query) (b.bin t.right cmp)).eq
  rintro ⟨a,j⟩
  simp only [Env.more,he,characteristic,evenBit]
  rw [bitJoin _ (Lightface.graph (y a)) j,bitGraph]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with e|e <;> simp [e]

theorem C.subst {v : β → ℕ}
    (h : C D v) (b : α → β) (hd : C E (fun a => D.d (b a)))
    (hy : C E.more (fun a => characteristic (D.X (b a.1)) a.2)) :
    C E (fun a => v (b a)) := by
  obtain ⟨e,p⟩ := h.program
  exact (C.const E e).simulate hd hy (fun a => p _)

theorem RC.subst {v : β → Baire}
    (h : RC D v) (b : α → β) (hd : C E (fun a => D.d (b a)))
    (hy : C E.more (fun a => characteristic (D.X (b a.1)) a.2)) :
    RC E (fun a => v (b a)) := by
  apply C.subst (E := E.more) h (fun a => (b a.1,a.2)) (hd.lift.pair (C.last E))
  exact hy.pull (D := E.more.more) (fun a => (a.1.1,a.2)) (fun _ => rfl)
    ((C.input E).lift.lift.pair (C.last E.more))

theorem headTail (z m r) :
    C (ctx z (m+1) r) (fun a => a.1 0) ∧
    C (ctx z (m+1) r) (fun a => num (Fin.tail a.1)) :=
  C.splitNum (a := Prod.fst) (C.input _)

theorem arithSub {P : Lightface.Relation n t} (hp : Arithmetic z P)
    (u : Numbers m × Reals r → Numbers n) (v : Numbers m × Reals r → Reals t)
    (hu : C (ctx z m r) (fun a => num (u a))) (hv : RC (ctx z m r) (fun a => real (v a))) :
    Arithmetic (m := m) (r := r) z (fun a x => P (u (a,x)) (v (a,x))) := by
  induction hp generalizing m with
  | atom h =>
    obtain ⟨e,p⟩ := h
    have hy := joinRead (Z := fun _ => oracle z) (w := fun a => real a.2) (fun _ => rfl) hv
    have hc := (C.const _ e).simulate hu hy
      (fun a => p (u a) (v a))
    obtain ⟨d,q⟩ := hc.program
    exact Arith.atom ⟨d,fun a x => q (a,x)⟩
  | neg _ ih => exact Arith.neg (ih u v hu hv)
  | conj _ _ ih jh => exact Arith.conj (ih u v hu hv) (jh u v hu hv)
  | @ex n P _ ih =>
    let b := fun a : Numbers (m+1) × Reals r => (Fin.tail a.1,a.2)
    obtain ⟨j,k⟩ := headTail z m r
    have hh := ih (m := m+1) (fun a => Fin.cons (a.1 0) (u (b a))) (fun a => v (b a))
      (j.cons (a := fun a => u (b a)) (hu.pull b (fun _ => rfl) k))
      (hv.pull b (fun _ => rfl) k)
    have res := Arith.ex hh
    simpa [b,Arithmetic] using res

theorem rcCons {w : α → Baire} {x : α → Reals r} (p : RC E w)
    (q : ∀ j, RC E (fun a => x a j)) :
    ∀ j : Fin (r+1), RC E (fun a => (Fin.cons (w a) (x a) : Reals (r+1)) j) := by
  intro j
  cases j using Fin.cases with
  | zero => simpa using p
  | succ j => simpa using q j

theorem rcParts {x : α → Reals r} (h : RC E (fun a => real (x a))) (j : Fin r) :
    RC E (fun a => x a j) := by
  have i := ((C.last E).bin (C.const _ r) Primrec.nat_mul).bin
    (C.const _ j.val) Primrec.nat_add
  apply (C.pull (D := E.more) h (fun a => (a.1,a.2*r+j.val)) (fun _ => rfl)
    ((C.input E).lift.pair i)).eq
  intro a
  simpa only [columns,address,Nat.zero_add] using
    congrFun (congrFun (unpack (m := 0) Fin.elim0 (x a.1)).2 j) a.2

theorem sigmaPre (u : Numbers m → Reals r → Numbers n) (v : Numbers m → Reals r → Reals t)
    (h : RecursiveMap z u v) {P : Lightface.Relation n t} (hp : Sigma11 z P) :
    Sigma11 (m := m) (r := r) z (fun a x => P (u a x) (v a x)) := by
  obtain ⟨⟨e,he⟩,⟨d,hd⟩⟩ := h
  obtain ⟨Q,hq,p⟩ := hp
  let E := ctx z m (r+1)
  let b := fun a : Numbers m × Reals (r+1) => (a.1,Fin.tail a.2)
  have y := combine (x := fun a : Numbers m × Reals (r+1) => Fin.tail a.2)
    (fun j => parts z m (r+1) j.succ)
  have hy := joinRead (Z := fun _ => oracle z) (w := fun a => real a.2) (fun _ => rfl) y
  have hu := (C.const E e).simulate (C.input E) hy (fun a => he a.1 (Fin.tail a.2))
  have hv : RC (ctx z m r) (fun a => real (v a.1 a.2)) :=
    (C.const _ d).run (C.input _) (fun a => hd a.1.1 a.1.2 a.2)
  have hv' := hv.subst (E := E) b (C.input E) hy
  refine ⟨_,arithSub hq (fun a => u a.1 (Fin.tail a.2))
    (fun a => Fin.cons (a.2 0) (v a.1 (Fin.tail a.2))) hu
    (combine (rcCons (x := fun a : Numbers m × Reals (r+1) => v a.1 (Fin.tail a.2)) (parts z m _ 0)
      (rcParts (x := fun a : Numbers m × Reals (r+1) => v a.1 (Fin.tail a.2)) hv'))),?_⟩
  intro a x
  simpa using p (u a x) (v a x)

theorem preimage : Expected.preimage := by
  intro m r n t z u v h P
  exact ⟨sigmaPre u v h,fun hp => sigmaPre u v h (P := fun a x => ¬ P a x) hp⟩

def column (w : Baire) (j : ℕ) : Baire := fun i => w (pairT j i)
def bundle (w : ℕ → Baire) : Baire := fun i => w (fstT i) (sndT i)
@[simp] theorem unbundle (w j) : column (bundle w) j = w j := by
  funext i
  simp [column,bundle]

theorem rcColumn {w : α → Baire} (p : RC E w) (q : C E f) :
    RC E (fun a => column (w a) (f a)) :=
  C.pull (D := E.more) p (fun a => (a.1,pairT (f a.1) a.2)) (fun _ => rfl)
    ((C.input E).lift.pair (q.lift.pair (C.last E)))

theorem projection : Expected.projection := by
  rintro m r z P ⟨Q,hq,p⟩
  have h := parts z m (r+1) 0
  refine ⟨_,arithSub (m := m) (r := r+1) hq Prod.fst
    (fun a => Fin.cons (column (a.2 0) 0) (Fin.cons (column (a.2 0) 1) (Fin.tail a.2)))
    (C.input _) (combine ?_),?_⟩
  · apply rcCons (rcColumn h (C.const _ 0))
    apply rcCons (rcColumn h (C.const _ 1))
    exact fun j => parts z m _ j.succ
  · intro a x
    simp only [p,Fin.cons_zero,Fin.tail_cons]
    constructor
    · rintro ⟨y,w,hw⟩
      exact ⟨bundle (fun j => if j = 0 then w else y),by simpa using hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨_,_,hw⟩

theorem arithCol {Q : Lightface.Relation m (r+1)} (h : Arithmetic z Q) (j : ℕ) :
    Arithmetic (m := m) (r := r+1) z
      (fun a x => Q a (Fin.cons (column (x 0) j) (Fin.tail x))) := by
  apply arithSub h Prod.fst (fun a => Fin.cons (column (a.2 0) j) (Fin.tail a.2)) (C.input _)
  apply combine
  apply rcCons (rcColumn (parts z m _ 0) (C.const _ j))
  exact fun i => parts z m _ i.succ

/-- Includes the two nullary finite operations. -/
theorem constant (z : Base) (m r : ℕ) (P : Prop) :
    Sigma11 (m := m) (r := r) z (fun _ _ => P) := by
  obtain ⟨e,h⟩ := (C.const (ctx z m (r+1)) (characteristic {_i : ℕ | P} 0)).program
  have ht : RecursiveTest (m := m) (r := r+1) z (fun _ _ => P) :=
    ⟨e,fun a x => h (a,x)⟩
  exact ⟨_,Arith.atom ht,fun _ _ => ⟨fun p => ⟨fun _ => 0,p⟩,fun h => h.choose_spec⟩⟩

theorem finite : Expected.finite := by
  rintro m r z P Q ⟨A,ha,p⟩ ⟨B,hb,q⟩
  have u := arithCol ha 0
  have v := arithCol hb 1
  constructor
  · refine ⟨_,Arith.conj u v,fun a x => ?_⟩
    simp only [p,q,Fin.cons_zero,Fin.tail_cons]
    constructor
    · rintro ⟨⟨y,hy⟩,⟨w,hw⟩⟩
      exact ⟨bundle (fun j => if j = 0 then y else w),by simp [hy,hw]⟩
    · rintro ⟨w,h,g⟩
      exact ⟨⟨_,h⟩,⟨_,g⟩⟩
  · refine ⟨_,Arith.neg (Arith.conj (Arith.neg ha) (Arith.neg hb)),fun a x => ?_⟩
    simp only [p,q,not_and_or,not_not,exists_or]

theorem allArith {Q : Lightface.Relation (m+1) r} (h : Arithmetic z Q) :
    Arithmetic (m := m) (r := r) z (fun a x => ∀ j, Q (Fin.cons j a) x) := by
  simpa [Arithmetic] using Arith.neg (Arith.ex (Arith.neg h))

theorem sigmaNum {P : Lightface.Relation (m+1) r} (hp : Sigma11 z P) :
    Sigma11 (m := m) (r := r) z (fun a x => ∃ j, P (Fin.cons j a) x) ∧
    Sigma11 (m := m) (r := r) z (fun a x => ∀ j, P (Fin.cons j a) x) := by
  obtain ⟨Q,hq,p⟩ := hp
  constructor
  · exact ⟨_,Arith.ex hq,fun a x => by simp only [p]; exact exists_comm⟩
  · have h := arithSub (m := m+1) (r := r+1) hq Prod.fst
      (fun a => Fin.cons (column (a.2 0) (a.1 0)) (Fin.tail a.2)) (C.input _)
      (by
        apply combine
        apply rcCons (rcColumn (parts z _ _ 0) (headTail z m _).1)
        exact fun i => parts z _ _ i.succ)
    refine ⟨_,allArith h,fun a x => ?_⟩
    simp only [p,Fin.cons_zero,Fin.tail_cons]
    constructor
    · intro g
      choose w hw using g
      exact ⟨bundle w,by simpa using hw⟩
    · rintro ⟨w,h⟩ j
      exact ⟨_,h j⟩

theorem numbers : Expected.numbers := by
  intro m r z P
  refine ⟨sigmaNum,fun h => ?_⟩
  obtain ⟨p,q⟩ := sigmaNum (P := fun a x => ¬ P a x) (z := z) h
  constructor
  · simpa [Pi11] using q
  · simpa [Pi11] using p

theorem rangeInit {δ : Type} (w : Stream δ) (n) :
    (List.range n).map w = SequenceTrees.initial w n := by
  apply List.ext_getElem <;> simp [SequenceTrees.initial]

theorem cHeader {a : α → Numbers m} (h : C E (fun b => num (a b))) :
    C E (fun b => code (List.ofFn (a b))) := by
  induction m with
  | zero => simpa [code] using C.const E 0
  | succ m ih =>
    obtain ⟨u,v⟩ := C.splitNum (a := a) h
    apply (u.bin (ih (a := fun b => Fin.tail (a b)) v) cons_pr).eq
    intro b
    rw [List.ofFn_succ]; rfl

theorem codeInj : Function.Injective code := Function.LeftInverse.injective decode_code

theorem nodeIff {T : Trees m r} (a : Numbers m) (s : Word (Numbers (r+1))) :
    code (List.ofFn a ++ flatten s) ∈ nodeSet T ↔ s ∈ (T a).val := by
  refine ⟨?_,fun h => ⟨a,s,h,rfl⟩⟩
  rintro ⟨b,u,h,e⟩
  have eq := codeInj e
  have ab := congrArg (List.take m) eq
  simp only [List.take_left' (by simp : (List.ofFn a).length = m),
    List.take_left' (by simp : (List.ofFn b).length = m)] at ab
  obtain rfl := List.ofFn_injective ab
  have hs := congrArg (blocks (r+1)) (List.append_cancel_left eq)
  rw [recoverRows (Nat.zero_lt_succ _) _,recoverRows (Nat.zero_lt_succ _) _] at hs
  rwa [hs]

structure Request (m r : ℕ) where
  z : Base
  T : Trees m r
  e : ℕ
  h : computes e (oracle z) (characteristic (nodeSet T))
  a : Numbers (m+1)
  x : Reals (r+1)

theorem path : Expected.path := by
  intro m r
  let E : Env (Request m r) := ⟨fun b => inputOracle b.z b.x,fun b => pairT b.e (num b.a)⟩
  have inn : C E (fun b => num b.a) := (C.input E).right.eq fun b => by simp [E]
  obtain ⟨p,q⟩ := C.splitNum (a := Request.a) inn
  have data := (C.last E).readReal (Z := fun b => oracle b.1.z)
    (w := fun b => real b.1.x) (fun _ => rfl)
  have tab := (p.bin (C.const _ (r+1)) Primrec.nat_mul).tab
    (w := fun b => real b.x) data
  have inp := (cHeader (a := fun b => Fin.tail b.a) q).bin tab concat_pr
  have ask : C E.more (fun b => characteristic (oracle b.1.z) b.2) := by
    apply ((C.last E).map Primrec.nat_double).query.eq
    intro b
    simp [E,Env.more,inputOracle,characteristic,evenBit]
  have idx : C E (fun b => b.e) := (C.input E).left.eq fun b => by simp [E]
  obtain ⟨_,hp,h⟩ := idx.simulate inp ask (fun b => b.h _)
  obtain ⟨k,hk,hk'⟩ := hp.uniform.parameters
  refine ⟨k,hk,?_⟩
  intro z T e he a x
  have t := h ⟨z,T,e,he,a,x⟩
  simp only [E,rangeInit,concat,decode_code,← flat_rows,real] at t
  rw [hk',t]
  apply Part.eq_some_iff.mp
  congr 1
  unfold characteristic
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [bit,nodeIff]

theorem fromTree (T : Trees m r) (h : RecursiveFamily z T) : Sigma11 z (projects T) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨k,_,p⟩ := path m r
  have ht : RecursiveTest (m := m+1) (r := r+1) z
      (fun a x => SequenceTrees.initial (rows x) (a 0) ∈ (T (Fin.tail a)).val) :=
    ⟨k e,p z T e he⟩
  refine ⟨_,allArith (Arith.atom ht),fun a x => ?_⟩
  simp only [Fin.cons_zero,Fin.tail_cons]
  rfl

def adapt (Z : Set ℕ) (s : Word (Numbers (r+1))) : List InputRow :=
  (List.range s.length).map fun i =>
    (bit Z i,List.ofFn (Fin.tail (s.getD i default)),s.getD i default 0)

theorem adaptInit (Z : Set ℕ) (x : Reals r) (w : Baire) (n) :
    adapt Z (SequenceTrees.initial (rows (Fin.cons w x : Reals (r+1))) n) =
      SequenceTrees.initial (inputs Z x w) n := by
  apply List.ext_getElem
  · simp [adapt,SequenceTrees.initial]
  intro i hi hj
  have l : i < n := by simpa [SequenceTrees.initial] using hj
  simp [adapt,SequenceTrees.initial,List.getD,l,rows,inputs]
  rfl

theorem adaptTree (Z : Set ℕ) (e a : ℕ) :
    IsTree {s : Word (Numbers (r+1)) | adapt Z s ∈ synchronized r e a} := by
  rintro s _ ⟨u,rfl⟩ h
  apply TreeNormalForm.single.2.1 r e a _ h
  have eq : adapt Z s = (adapt Z (s ++ u)).take s.length := by
    apply List.ext_getElem
    · simp [adapt]
    intro i hi _
    have l : i < s.length := by simpa [adapt] using hi
    simp [adapt,List.getD,l,List.getElem?_append_left]
  rw [eq]
  exact List.take_prefix _ _

def family (z : Base) (r : ℕ) (e a : Numbers m → ℕ) : Trees m r :=
  fun b => ⟨_,adaptTree (oracle z) (e b) (a b)⟩

def hdr (m q : ℕ) : Numbers m := fun j => read q j.val
def rest (m r q : ℕ) := blocks (r+1) ((decode q).drop m)
def recode (b : Numbers m) (s : Word (Numbers (r+1))) :=
  code (List.ofFn b ++ flatten s)
theorem hdrOk (b : Numbers m) (s : Word (Numbers (r+1))) : hdr m (recode b s) = b := by
  funext j
  simp [hdr,recode,read_code,List.getD,List.getElem?_append_left]
theorem restOk (b : Numbers m) (s : Word (Numbers (r+1))) : rest m r (recode b s) = s := by
  unfold rest recode
  rw [decode_code,List.drop_left' (by simp : (List.ofFn b).length = m)]
  exact recoverRows (Nat.zero_lt_succ r) _

open Primrec in
theorem restPR (m r) : Primrec (rest m r) := by
  have l : Primrec (fun q => (decode q).drop m) := list_drop.comp (.const m) decode_pr
  have n := nat_div.comp (list_length.comp l) (.const (r+1))
  have row : Primrec (fun p : ℕ × ℕ => fun j : Fin (r+1) =>
      ((decode p.1).drop m).getD (p.2*(r+1)+j.val) 0) :=
    fin_curry.mpr ((list_getD 0).comp (l.comp (fst.comp fst))
      (nat_add.comp (nat_mul.comp (snd.comp fst) (.const (r+1))) (fin_val.comp snd)))
  apply (list_map (list_range.comp n) row.to₂).of_eq
  intro q
  rw [rangeInit]
  rfl

open Primrec in
theorem hdrPR (m) : Primrec (hdr m) :=
  fin_curry.mpr (read_pr.comp fst (fin_val.comp snd))

open Primrec in
theorem ofFnPR (m) : Primrec (@List.ofFn ℕ m) :=
  list_ofFn (f := fun i (a : Numbers m) => a i) (fun i => fin_app.comp .id (.const i))

open Primrec in
theorem recodePR (m r) : Primrec₂ (@recode m r) :=
  code_pr.comp (list_append.comp ((ofFnPR m).comp fst)
    (list_flatten.comp (list_map snd ((ofFnPR _).comp snd).to₂)))

def adaptCode (s : Word (Numbers (r+1))) (v : ℕ) : List InputRow :=
  (List.range s.length).map fun i =>
    (decide (read v i = 1),List.ofFn (Fin.tail (s.getD i default)),s.getD i default 0)

open Primrec in
theorem tailPR (r) : Primrec (fun a : Numbers (r+1) => Fin.tail a) :=
  fin_curry.mpr (fin_app.comp fst (show Primrec (fun p : Numbers (r+1) × Fin r => p.2.succ) from
    fin_curry.mp (Primrec.const (fun j : Fin r => j.succ))))

open Primrec in
theorem adaptPR (r) : Primrec₂ (@adaptCode r) := by
  have a : Primrec (fun p : (Word (Numbers (r+1)) × ℕ) × ℕ => p.1.1.getD p.2 default) :=
    (list_getD default).comp (fst.comp fst) snd
  exact list_map (list_range.comp (list_length.comp fst))
    (((Primrec.eq.comp (read_pr.comp (snd.comp fst) snd) (.const 1)).decide).pair
      (((ofFnPR _).comp ((tailPR _).comp a)).pair (fin_app.comp a (.const 0)))).to₂

theorem adaptEq (Z : Set ℕ) (s : Word (Numbers (r+1))) :
    adaptCode s (code ((List.range s.length).map (characteristic Z))) = adapt Z s := by
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  simp [read_code,List.getD,h,characteristic]

def truth (P : Prop) := characteristic {_i : ℕ | P} 0
theorem truthEq {P Q : Prop} (h : P ↔ Q) : truth P = truth Q := congrArg truth (propext h)

theorem truthPR {δ : Type} [Primcodable δ] {P : δ → Prop} (h : PrimrecPred P) :
    Primrec (fun a => truth (P a)) := by
  classical
  apply (Primrec.ite h (Primrec.const (1 : ℕ)) (.const 0)).of_eq
  intro a
  by_cases ha : P a <;> simp [truth,characteristic,bit,ha]

def nodeTest (r : ℕ) (e a : Numbers m → ℕ) (u : ℕ) :=
  let q := fstT u
  let b := hdr m q
  let s := rest m r q
  q = recode b s ∧ adaptCode s (sndT u) ∈ synchronized r (e b) (a b)

def syncTest (r e a : ℕ) (s : List InputRow) := s ∈ synchronized r e a

theorem syncLift (P : ℕ × ℕ × ℕ × List InputRow → Prop) (h : PrimrecPred P)
    (Q : ℕ → ℕ → ℕ → List InputRow → Prop) (eq : ∀ r e a s, P (r,e,a,s) ↔ Q r e a s)
    {i j k : ℕ → ℕ} {s : ℕ → List InputRow} (hi : Primrec i) (hj : Primrec j)
    (hk : Primrec k) (hs : Primrec s) : PrimrecPred (fun n => Q (i n) (j n) (k n) (s n)) :=
  (h.comp (hi.pair (hj.pair (hk.pair hs)))).of_eq fun _ => eq _ _ _ _

set_option maxHeartbeats 140000 in
theorem syncComp {i j k : ℕ → ℕ} {s : ℕ → List InputRow} (hi : Primrec i) (hj : Primrec j)
    (hk : Primrec k) (hs : Primrec s) : PrimrecPred (fun n => syncTest (i n) (j n) (k n) (s n)) :=
  syncLift _ TreeNormalForm.single.1 syncTest (fun _ _ _ _ => Iff.rfl) hi hj hk hs

open Primrec in
theorem nodePR (r) {e a : Numbers m → ℕ} (he : Primrec e) (ha : Primrec a) :
    PrimrecPred (nodeTest r e a) := by
  have b := (hdrPR m).comp fstT_pr
  have s := (restPR m r).comp fstT_pr
  have h := syncComp (.const r) (he.comp b) (ha.comp b) ((adaptPR r).comp s sndT_pr)
  have p := (Primrec.eq.comp fstT_pr ((recodePR m r).comp b s)).and h
  exact p.of_eq fun _ => Iff.rfl

/-- One index reads the base oracle, the entire numerical header and synchronized
rows. A failed round trip through the decoder rejects a malformed header or row. -/
theorem uniformFamily (r) {e a : Numbers m → ℕ} (he : Primrec e) (ha : Primrec a) :
    ∃ d, ∀ z, computes d (oracle z) (characteristic (nodeSet (family z r e a))) := by
  let E : Env (Base × ℕ) := ⟨fun b => oracle b.1,Prod.snd⟩
  have u := ((C.input E).map (Primrec.list_length.comp (restPR m r))).tab
    (w := fun b : Base × ℕ => characteristic (oracle b.1)) (C.last E).query
  obtain ⟨d,p⟩ := ((C.input E).pair u).map (truthPR (nodePR r he ha)) |>.program
  refine ⟨d,fun z q => ?_⟩
  have t := p (z,q)
  simp only [E,nodeTest,Machine.left,Machine.right,adaptEq] at t
  convert t using 1
  unfold truth characteristic
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b,s,h,rfl⟩
    change recode b s = recode (hdr m (recode b s)) (rest m r (recode b s)) ∧
      adapt (oracle z) (rest m r (recode b s)) ∈ synchronized r (e (hdr m (recode b s))) (a (hdr m (recode b s)))
    rw [hdrOk,restOk]
    exact ⟨rfl,h⟩
  · rintro ⟨eq,h⟩
    exact ⟨_,_,h,eq⟩

theorem recursive (z : Base) (r) {e a : Numbers m → ℕ} (he : Primrec e) (ha : Primrec a) :
    RecursiveFamily z (family z r e a) := by
  obtain ⟨d,h⟩ := uniformFamily r he ha
  exact ⟨d,h z⟩

theorem projectEq (z : Base) (r) (e a : Numbers m → ℕ) (b : Numbers m) (x : Reals r) :
    projects (family z r e a) b x ↔ ∃ w, ∀ s,
      SequenceTrees.initial (inputs (oracle z) x w) s ∈ synchronized r (e b) (a b) := by
  unfold projects body family
  simp only [Set.mem_ofPred_eq,adaptInit]

theorem numPR (m) : Primrec (@num m) :=
  FND04.Pair.primitive.2.2.2.2.2.1.comp (ofFnPR m)

/-- The formula compiler outputs the first header entry of a fixed recursive
family. Specializing that entry also gives a primitive recursive index map. -/
theorem specializeTree (m r : ℕ) : ∃ k : ℕ → ℕ, Primrec k ∧ ∀ e z,
    computes (k e) (oracle z)
      (characteristic (nodeSet (family z r (fun _ => e) (@num m)))) := by
  obtain ⟨d,h⟩ := uniformFamily r (m := m+1) (e := fun b => b 0)
    (Primrec.fin_app.comp .id (.const 0)) ((numPR m).comp (tailPR m))
  have prep := Generated.pr _ (pairT_pr.comp (Primrec.const d) (cons_pr.comp fstT_pr sndT_pr))
  obtain ⟨k,hk,p⟩ := (prep.bind generatedInterpreter).uniform.parameters
  refine ⟨k,hk,fun e z q => ?_⟩
  simp only [p,Part.bind_some,Machine.left,Machine.right]
  have v := h z (cons e q)
  convert v using 1
  unfold characteristic
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq]
  constructor
  · rintro ⟨b,s,u,rfl⟩
    refine ⟨Fin.cons e b,s,?_,by rw [List.ofFn_cons,List.cons_append,code]⟩
    simpa [family] using u
  · rintro ⟨b,s,u,t⟩
    rw [List.ofFn_succ,List.cons_append,code] at t
    have inj : Function.Injective2 StringCodes.cons := by
      intro i j l n he
      have hh := Nat.add_left_cancel he
      exact ⟨by simpa using congrArg fstT hh,by simpa using congrArg sndT hh⟩
    obtain ⟨eq,eq'⟩ := inj t
    subst e
    exact ⟨Fin.tail b,s,u,eq'⟩

theorem trees : Expected.trees := by
  intro m r z P
  constructor
  · intro h
    obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z P h
    refine ⟨_,recursive z r (Primrec.const e) (numPR m),?_⟩
    funext a x
    exact propext ((p a x).trans (projectEq z r (fun _ => e) num a x).symm)
  · rintro ⟨T,h,rfl⟩
    exact fromTree T h

theorem universality : Expected.universality := by
  constructor
  · intro m r z
    constructor
    · have h := recursive z r (m := m+1) (e := fun a => a 0)
        (Primrec.fin_app.comp .id (.const 0)) ((numPR m).comp (tailPR m))
      have eq : universal (m := m) (r := r) z =
          projects (family z r (fun a => a 0) (fun a => num (Fin.tail a))) := by
        funext a x
        exact propext (projectEq z r (fun b => b 0) (fun b => num (Fin.tail b)) a x).symm
      rw [eq]
      exact fromTree _ h
    · intro P h
      obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z P h
      exact ⟨e,by simpa [universal,num] using p⟩
  obtain ⟨k,hk,h⟩ := TreeNormalForm.compiler
  refine ⟨k,hk,fun z Q => ⟨(h z Q).1,?_⟩⟩
  intro e n he a x
  have p := ((h z Q).2 e n he).1
  unfold normal at p
  simp only [universal,Fin.cons_zero,Fin.tail_cons,p,TreeNormalForm.projection e]
  constructor
  · rintro ⟨y,W,C,g⟩
    exact ⟨packWitness y W C,(synced _ _ _ _ _ _ _).mpr g⟩
  · rintro ⟨w,g⟩
    let y := fun i => fstT (w i)
    let W := fun i => fstT (sndT (w i))
    let c := fun i => sndT (sndT (w i))
    refine ⟨y,W,c,(synced _ _ _ _ _ _ _).mp ?_⟩
    have eq : packWitness y W c = w := by
      funext i
      unfold packWitness y W c
      rw [(reconstruction (sndT (w i))).1,(reconstruction (w i)).1]
    rwa [eq]

def Env.loop (E : Env α) (v : α → ℕ → ℕ) : Env (α × ℕ) :=
  ⟨fun a => E.X a.1,fun a => pairT (E.d a.1) (pairT a.2 (v a.1 a.2))⟩

theorem C.iter {v : α → ℕ → ℕ} (h : C E f) (p : C E (fun a => v a 0))
    (q : C (E.loop v) (fun a => v a.1 (a.2+1))) : C E (fun a => v a (f a)) := by
  obtain ⟨_,hp,hp'⟩ := p
  obtain ⟨_,hq,hq'⟩ := q
  obtain ⟨_,hi,hi'⟩ := (C.input E).pair h
  refine ⟨_,hi.bind (generatedIteration _ _ hp hq),fun a => ?_⟩
  simp only [hi',Part.bind_some,Machine.left,Machine.right]
  generalize f a = n
  induction n with
  | zero => exact hp' a
  | succ n ih =>
    rw [iteration,ih,Part.bind_some]
    exact hq' (a,n)

def unpackRun (i : ℕ) := (Encodable.decode i : Option Record).getD default
theorem unpackPR : Primrec unpackRun := Primrec.option_getD_default.comp .decode
@[simp] theorem unpackEnc (q : Record) : unpackRun (Encodable.encode q) = q := by
  simp [unpackRun]

def question (e : ℕ) (q : Record) :=
  read q.1.2.2 (fstT (read (fstT e) q.1.2.1 / 2))
open Primrec in
theorem questionPR : Primrec₂ question :=
  read_pr.comp (snd.comp (snd.comp (fst.comp snd))) (fstT_pr.comp
    (nat_div.comp (read_pr.comp (fstT_pr.comp fst) (fst.comp (snd.comp (fst.comp snd)))) (.const 2)))

theorem advanceEq (e : ℕ) (X : Set ℕ) (q : Record) :
    advance e (fun _ => some (decide (characteristic X (question e q) = 1))) q =
      advance e (full X) q := by
  simp [advance,question,full,characteristic]

def stepRecord (p : ℕ × ℕ × Record) := advance p.1
  (fun _ => some (decide (p.2.1 = 1))) p.2.2

def nextRun (i : ℕ) := Encodable.encode (stepRecord
  (fstT i,sndT (sndT i),unpackRun (fstT (sndT i))))

set_option maxHeartbeats 180000 in
open Primrec in
theorem nextPR : Primrec nextRun := by
  have h : Primrec stepRecord := (Oracle.uniform (fun n : ℕ => fun _ => some (decide (n = 1)))
    (option_some.comp (Primrec.eq.comp fst (.const 1)).decide).to₂).1
  have u := Primrec.encode.comp (h.comp (fstT_pr.pair
    ((sndT_pr.comp sndT_pr).pair (unpackPR.comp (fstT_pr.comp sndT_pr)))))
  exact u

theorem boundedRun {s : α → ℕ} {Z : α → Set ℕ} {w : α → Baire}
    (he : ∀ a, E.X a = Oracle.join (Z a) (Lightface.graph (w a)))
    (p : C E f) (q : C E g) (h : C E s) :
    C E (fun a => Encodable.encode (simulate (f a) (full (Z a)) (g a) (s a))) := by
  let v := fun a n => Encodable.encode (simulate (f a) (full (Z a)) (g a) n)
  apply h.iter (v := v)
  · have u := (Oracle.uniform (fun _ : ℕ => fun _ => some true) (Primrec.const _).to₂).2
    exact (p.pair q).map (Primrec.encode.comp (u.comp (fstT_pr.pair
      ((Primrec.const 0).pair (sndT_pr.pair (.const 0)))))) |>.eq fun a => by
        simp [v,simulate]
  · let D := E.loop v
    have e := p.pull (D := D) Prod.fst (fun _ => rfl)
      ((C.input D).left.eq fun a => by simp [D,Env.loop])
    have y : C D (fun a => v a.1 a.2) :=
      (C.input D).right.right.eq fun a => by simp [D,Env.loop]
    have i := e.bin y (questionPR.comp Primrec.fst (unpackPR.comp .snd)).to₂
    apply (e.pair (y.pair (i.map Primrec.nat_double).query)).map nextPR |>.eq
    intro a
    simp only [nextRun,stepRecord,Machine.left,Machine.right,D,Env.loop,he,characteristic,evenBit,
      v,unpackEnc]
    exact congrArg Encodable.encode (advanceEq _ _ _)

theorem truthOne (P : Prop) : truth P = 1 ↔ P := by simp [truth,characteristic,bit]
theorem C.existsLt {P : α → ℕ → Prop} (h : C E f)
    (p : C E.more (fun a => truth (P a.1 a.2))) :
    C E (fun a => truth (∃ i < f a, P a i)) := by
  have u := h.tab (w := fun a i => truth (P a i)) p
  have pr : PrimrecPred (fun i : ℕ => ∃ j ∈ decode i, j = 1) :=
    ((Primrec.eq.comp Primrec.id (.const 1)).exists_mem_list).comp decode_pr
  apply (u.map (truthPR pr)).eq
  intro a
  apply truthEq
  simp [truthOne]

theorem C.not {P : α → Prop} (h : C E (fun a => truth (P a))) :
    C E (fun a => truth (¬ P a)) := by
  apply (h.map (truthPR (Primrec.eq.comp Primrec.id (.const 0)))).eq
  intro a
  apply truthEq
  simp [truth,characteristic,bit]

theorem C.and {P Q : α → Prop} (h : C E (fun a => truth (P a)))
    (k : C E (fun a => truth (Q a))) : C E (fun a => truth (P a ∧ Q a)) := by
  apply ((h.pair k).map (truthPR ((Primrec.eq.comp fstT_pr (.const 1)).and
    (Primrec.eq.comp sndT_pr (.const 1))))).eq
  intro a
  apply truthEq
  simp [truthOne]

theorem cylinderTest {Z : α → Set ℕ} {w : α → Baire}
    (he : ∀ a, E.X a = Oracle.join (Z a) (Lightface.graph (w a)))
    (h : C E f) : C E (fun a => truth (w a ∈ cylinder (decode (f a)))) := by
  have i := C.last E
  have test : C E.more (fun a => truth (w a.1 a.2 = read (f a.1) a.2)) := by
    apply ((i.pair (h.lift.bin i read_pr)).map Primrec.nat_double_succ).query.eq
    intro a
    simp only [Env.more,he,characteristic,oddBit,bitGraph,Machine.left,Machine.right,truth]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [bit]
  apply ((h.map length_pr).existsLt
    (P := fun a i => w a i ≠ read (f a) i) test.not).not.eq
  intro a
  apply truthEq
  obtain ⟨l,hl⟩ := code_surjective (f a)
  rw [← hl,decode_code,length_code]
  simp only [not_exists,not_and,not_not,cylinder,Set.mem_ofPred_eq,read_code]
  constructor
  · intro g
    apply List.ext_getElem
    · simp [SequenceTrees.initial]
    intro i _ hi
    simpa [SequenceTrees.initial,List.getD,hi] using g i hi
  · intro g i hi
    have e := congrArg (fun l : List ℕ => l.getD i 0) g
    simpa [SequenceTrees.initial,List.getD,hi] using e

def value (q : ℕ) := (output (unpackRun q)).getD 0
theorem valuePR : Primrec value :=
  Primrec.option_getD.comp (output_pr.comp unpackPR) (.const 0)

theorem stageRecursive (z : Base) : RecursiveTest z (stageTest z) := by
  let E := ctx z 2 1
  let Z := fun _ : (Numbers 2 × Reals 1) × ℕ => oracle z
  let w := fun a : (Numbers 2 × Reals 1) × ℕ => real a.1.2
  have he : ∀ a, E.more.X a = Oracle.join (Z a) (Lightface.graph (w a)) := fun _ => rfl
  obtain ⟨s,p⟩ := headTail z 1 1
  have e : C E (fun a => a.1 1) := (C.input E).right.eq fun a => by
    simp [E,ctx,num,List.ofFn_succ,tupleT]
  have u := (boundedRun he e.lift (C.last E) s.lift).map valuePR
  let v := fun a : (Numbers 2 × Reals 1) × ℕ =>
    (phiStage (a.1.1 1) (oracle z) a.2 (a.1.1 0)).getD 0
  have hv : C E.more v := u.eq fun a => by
    simp [value,v,Z,phiStage,(correspondence _ _ _ _).2]
  have pos := hv.map (truthPR (Primrec.nat_lt.comp (.const 0) .id))
  have c := cylinderTest he (hv.bin (C.const _ 1) Primrec.nat_sub)
  have b := (s.map Primrec.succ).existsLt (P := fun a i =>
    0 < v (a,i) ∧ w (a,i) ∈ cylinder (decode (v (a,i)-1))) (C.and pos c)
  have good : C E (fun a => truth (stageTest z a.1 a.2)) := by
    apply b.eq
    rintro ⟨a,x⟩
    apply truthEq
    have wx (i) : w ((a,x),i) = x 0 := by
      funext j
      simp [w,real,interleave,Fin.fin_one_eq_zero]
    simp only [stageTest,hit,Nat.lt_succ_iff,wx,v]
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    cases phiStage (a 1) (oracle z) i (a 0) with
    | none => simp
    | some n =>
      cases n with
      | zero => simp
      | succ n =>
        simp only [Option.getD_some,Nat.succ_pos,true_and,Nat.add_sub_cancel,
          Option.some.injEq,Nat.succ.injEq]
        constructor
        · intro h
          exact ⟨_,(code_decode n).symm,h⟩
        · rintro ⟨u,rfl,h⟩
          simpa using h
  obtain ⟨d,hd⟩ := good.program
  exact ⟨d,fun a x => hd (a,x)⟩

theorem hitIff {W : Set (Word ℕ)} {e} (he : enumerates e (oracle z) (code '' W)) (x) :
    (∃ u ∈ W, x ∈ cylinder u) ↔ ∃ s, hit z e s x := by
  obtain ⟨v,p,h⟩ := he
  constructor
  · rintro ⟨u,hu,hx⟩
    obtain ⟨i,hi⟩ := (h _).mp ⟨u,hu,rfl⟩
    obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp (p i)
    obtain ⟨g,hg⟩ := (bounded_iff ..).mp hs
    refine ⟨max i s,i,le_max_left _ _,u,?_,hx⟩
    apply (bounded_iff ..).mpr
    unfold haltsAt at *
    rw [frozen _ _ _ _ g _ (le_max_right i s)]
    exact ⟨g,hg.trans hi⟩
  · rintro ⟨s,i,_,u,hg,hx⟩
    have eq := Part.mem_unique (p i) ((mem_eval_iff ..).mpr ⟨s,hg⟩)
    obtain ⟨w,hw,eqw⟩ := (h _).mpr ⟨i,eq⟩
    obtain rfl := codeInj eqw
    exact ⟨_,hw,hx⟩

theorem opens : Expected.opens := by
  intro z
  refine ⟨stageRecursive z,fun W e h x => ⟨hitIff h x,by rw [hitIff h x,not_exists]⟩,?_⟩
  rintro U ⟨W,⟨e,he⟩,p⟩
  have hx (x) := (p x).trans (hitIff he x)
  have st := arithSub (m := 1) (r := 1) (Arith.atom (stageRecursive z))
    (fun a => ![a.1 0,e]) Prod.snd (by
      apply ((C.input _).pair (C.const _ e)).eq
      intro a
      simp [ctx,num,List.ofFn_succ,tupleT])
    (combine (parts z 1 1))
  have h : Arithmetic (m := 0) (r := 1) z (fun _ x => x 0 ∈ U) := by
    simpa [Arithmetic,stageTest,hx] using Arith.ex st
  exact ⟨h,Arith.neg h⟩
end
end PC2D1.FND05.C05_01
