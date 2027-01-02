import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_02

namespace PC2D1.FND05.C05_09
open Lightface SequenceTrees Oracle KBOrder StringCodes C05_01 C05_02
open FND04.PairData FND04.Pair OracleBlocks
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 1000000

/-- Entry zero is a strict upper bound when the index does not win a tie. -/
def checkMap (A B : Code) (k n : ℕ) (w : Baire) (i j : ℕ) : Prop :=
  (i ∈ A.dom → w (i+1) ∈ B.dom) ∧
  (A.rel i j → B.rel (w (i+1)) (w (j+1))) ∧
  (n ≤ k → w 0 ∈ B.dom ∧ (i ∈ A.dom → B.rel (w (i+1)) (w 0)))

def beats (A B : Code) (k n : ℕ) := ∃ w, ∀ i j, checkMap A B k n w i j

theorem beats_iff {A B : Code} (ha : linear A) (hb : B ∈ WO) (k n : ℕ) :
    beats A B k n ↔ ∃ h : A ∈ WO, orderType A h < orderType B hb ∨
      (orderType A h = orderType B hb ∧ k < n) := by
  classical
  let _ : IsWellOrder _ (onField B) := hb.2
  constructor
  · rintro ⟨w,p⟩
    have h : A ∈ WO := by
      apply (descent A).2
      refine ⟨ha,?_⟩
      rintro ⟨f,hf⟩
      exact (descent B).1 hb |>.2 ⟨fun i => w (f i+1),fun i => (p _ _).2.1 (hf i)⟩
    let _ : IsWellOrder _ (onField A) := h.2
    let f : A.dom → B.dom := fun i => ⟨w (i.val+1),(p i 0).1 i.property⟩
    have mono : ∀ i j, onField A i j → onField B (f i) (f j) :=
      fun i j => (p i j).2.1
    refine ⟨h,?_⟩
    by_cases u : n ≤ k
    · let b : B.dom := ⟨w 0,((p 0 0).2.2 u).1⟩
      let g : RelEmbedding (onField A) (Subrel (onField B) (onField B · b)) :=
        RelEmbedding.ofMonotone (fun i => ⟨f i,((p i 0).2.2 u).2 i.property⟩) mono
      exact Or.inl (lt_of_le_of_lt g.ordinal_type_le
        (PrincipalSeg.ofElement (onField B) b).ordinal_type_lt)
    · exact ((RelEmbedding.ofMonotone f mono).ordinal_type_le).lt_or_eq.imp_right
        fun e => ⟨e,lt_of_not_ge u⟩
  · rintro ⟨h,d⟩
    let _ : IsWellOrder _ (onField A) := h.2
    suffices ∃ f : RelEmbedding (onField A) (onField B), ∃ t : ℕ,
        n ≤ k → t ∈ B.dom ∧ ∀ i, B.rel (f i) t by
      obtain ⟨f,t,ht⟩ := this
      let w : Baire := fun q => Nat.casesOn q t (fun i => if hi : i ∈ A.dom then (f ⟨i,hi⟩).val else 0)
      have e (i) (hi : i ∈ A.dom) : w (i+1) = (f ⟨i,hi⟩).val := by simp [w,hi]
      refine ⟨w,fun i j => ⟨fun hi => ?_,fun hij => ?_,fun u => ⟨(ht u).1,fun hi => ?_⟩⟩⟩
      · rw [e i hi]
        exact (f ⟨i,hi⟩).property
      · obtain ⟨hi,hj⟩ := h.1 i j hij
        rw [e i hi,e j hj]
        exact (f.map_rel_iff (a := ⟨i,hi⟩) (b := ⟨j,hj⟩)).2 hij
      · rw [e i hi]
        exact (ht u).2 ⟨i,hi⟩
    rcases d with d|⟨d,l⟩
    · obtain ⟨g⟩ := Ordinal.type_lt_iff.mp d
      exact ⟨g.toRelEmbedding,g.top,fun _ => ⟨g.top.property,g.lt_top⟩⟩
    · obtain ⟨g⟩ := Ordinal.type_le_iff'.mp d.le
      exact ⟨g,0,fun u => False.elim (l.not_ge u)⟩

theorem uniqueWinner (L : ℕ → Code) (lin : ∀ i, linear (L i))
    (ne : ∃ n, L n ∈ WO) :
    ∃! n, L n ∈ WO ∧ ¬ ∃ k, beats (L k) (L n) k n := by
  classical
  let S : Set Ordinal := {o | ∃ i, ∃ h : L i ∈ WO, orderType (L i) h = o}
  have hs : S.Nonempty := by
    obtain ⟨i,h⟩ := ne
    exact ⟨_,i,h,rfl⟩
  let a := wellFounded_lt.min S hs
  have low (i) (h : L i ∈ WO) : a ≤ orderType (L i) h :=
    WellFoundedLT.min_le (s := S) ⟨i,h,rfl⟩
  have ex : ∃ i, ∃ h : L i ∈ WO, orderType (L i) h = a :=
    wellFounded_lt.min_mem S hs
  obtain ⟨h,e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨h,?_⟩,?_⟩
  · rintro ⟨k,p⟩
    obtain ⟨g,d⟩ := (beats_iff (lin k) h _ _).1 p
    rw [e] at d
    exact d.elim (low k g).not_gt fun t => (Nat.find_min ex t.2) ⟨g,t.1⟩
  · rintro k ⟨g,p⟩
    have eq : orderType (L k) g = a := by
      refine le_antisymm (le_of_not_gt fun t => p ⟨_,(beats_iff (lin _) g _ _).2
        ⟨h,.inl (e.trans_lt t)⟩⟩) (low k g)
    exact le_antisymm (le_of_not_gt fun t => p ⟨_,(beats_iff (lin _) g _ _).2
      ⟨h,.inr ⟨e.trans eq.symm,t⟩⟩⟩) (Nat.find_min' ex ⟨g,eq⟩)

variable {m r : ℕ}
def nodes (z : Base) (e a : ℕ) (x : Reals r) :=
  sectionTree (oracle z) r e a (fun i => List.ofFn (rows x i))

def L (z : Base) (e : ℕ) (a : Numbers m) (x : Reals r) :=
  kbCode (code '' (nodes z e (num a) x).val)

theorem L_iff (z : Base) (e : ℕ) (a : Numbers m) (x : Reals r) :
    L z e a x ∈ WO ↔ ¬ universal z (Fin.cons e a) x := by
  rw [L,detection]
  unfold WellFoundedTree nodes universal
  rw [branch,Fin.cons_zero,Fin.tail_cons]

theorem rowC {α : Type} {E : Env α} {x : α → Reals r}
    (p : ∀ j, RC E (fun b => x b j)) :
    RC E (fun b i => code (List.ofFn (rows (x b) i))) := by
  induction r with
  | zero => simpa [RC,code] using C.const E.more 0
  | succ r ih =>
    have t := ih (x := fun b => Fin.tail (x b)) (fun j => p j.succ)
    apply (C.bin (p 0) t cons_pr).eq
    intro a
    dsimp only
    rw [List.ofFn_succ]
    rfl

variable {α : Type} {E : Env α} {z : Base} {x : α → Reals r}
  {a : α → Numbers m} {i j : α → ℕ}

theorem fieldTest (e : ℕ) (hz : RC E (fun _ => characteristic (oracle z)))
    (hx : ∀ t, RC E (fun b => x b t)) (ha : C E (fun b => num (a b))) (hi : C E i) :
    C05_02.Test E (fun b => i b ∈ (L z e (a b) (x b)).dom) := by
  have p := sectionC (Z := fun _ => oracle z) (x := fun b u => List.ofFn (rows (x b) u))
    hz (rowC (x := x) hx) (C.const _ r) (C.const _ e) ha hi
  apply p.eq
  intro b
  apply truthEq
  constructor
  · exact fun h => ⟨_,h,code_decode _⟩
  · rintro ⟨s,hs,h⟩
    rw [← h,decode_code]
    exact hs

theorem relTest (e : ℕ) (hz : RC E (fun _ => characteristic (oracle z)))
    (hx : ∀ t, RC E (fun b => x b t)) (ha : C E (fun b => num (a b)))
    (hi : C E i) (hj : C E j) :
    C05_02.Test E (fun b => (L z e (a b) (x b)).rel (i b) (j b)) := by
  have k := (hi.pair hj).map (truthPR (kb_pr.comp (decode_pr.comp fstT_pr) (decode_pr.comp sndT_pr)))
  simp only [Machine.left,Machine.right] at k
  exact C.and (fieldTest (a := a) (x := x) e hz hx ha hi)
    (C.and (fieldTest (a := a) (x := x) e hz hx ha hj) k)

def rival (z : Base) (e : ℕ) (a : Numbers (m+1)) (x : Reals r) (k : ℕ) :=
  beats (L z e (Fin.cons k (Fin.tail a) : Numbers (m+1)) x) (L z e a x) k (a 0)

def matrix (z : Base) (e : ℕ) (a : Numbers (m+2)) (x : Reals (r+1)) (i j : ℕ) :=
  checkMap (L z e (Fin.cons (a 0) (Fin.tail (Fin.tail a)) : Numbers (m+1)) (Fin.tail x))
    (L z e (Fin.tail a) (Fin.tail x)) (a 0) (Fin.tail a 0) (x 0) i j

theorem matrixArith (z : Base) (e : ℕ) :
    Arithmetic (m := m+4) (r := r+1) z (fun a x =>
      matrix z e (Fin.tail (Fin.tail a)) x (Fin.tail a 0) (a 0)) := by
  apply testArith
  let D := ctx z (m+4) (r+1)
  let A := Numbers (m+4) × Reals (r+1)
  let u := fun b : A => Fin.tail (Fin.tail b.1)
  let v := fun b : A => Fin.tail (u b)
  let t := fun b : A => (Fin.cons (u b 0) (Fin.tail (v b)) : Numbers (m+1))
  let y := fun b : A => Fin.tail b.2
  obtain ⟨j,p⟩ := C.splitNum (a := fun b : A => b.1) (E := D) (C.input D)
  obtain ⟨i,q⟩ := C.splitNum (a := fun b : A => Fin.tail b.1) p
  obtain ⟨k,hv⟩ := C.splitNum (a := u) q
  obtain ⟨n,s⟩ := C.splitNum (a := v) hv
  have ht : C D (fun b => num (t b)) := C.cons (a := fun b => Fin.tail (v b)) k s
  have hz : RC D (fun _ => characteristic (oracle z)) := by
    apply ((C.last D).map Primrec.nat_double).query.eq
    intro b
    simp [D,ctx,Env.more,inputOracle,characteristic,evenBit]
  have hy : ∀ l, RC D (fun b => y b l) := fun l => parts _ _ _ l.succ
  have w := parts z (m+4) (r+1) 0
  have wi := w.atIndex (i.map Primrec.succ)
  have wj := w.atIndex (j.map Primrec.succ)
  have wt := w.atIndex (C.const _ 0)
  have fi := fieldTest (z := z) (x := y) (a := t) e hz hy ht i
  have fw := fieldTest (z := z) (x := y) (a := v) e hz hy hv wi
  have ft := fieldTest (z := z) (x := y) (a := v) e hz hy hv wt
  have ij := relTest (z := z) (x := y) (a := t) e hz hy ht i j
  have ww := relTest (z := z) (x := y) (a := v) e hz hy hv wi wj
  have it := relTest (z := z) (x := y) (a := v) e hz hy hv wi wt
  have le := (n.pair k).map (truthPR (Primrec.nat_le.comp fstT_pr sndT_pr))
  simp only [Machine.left,Machine.right] at le
  exact C.and (fi.imp fw) (C.and (ij.imp ww) (C05_02.Test.imp le (C.and ft (fi.imp it))))

theorem rivalsSigma (z : Base) (e : ℕ) :
    Sigma11 (m := m+1) (r := r) z (fun a x => ∃ k, rival z e a x k) := by
  have h : Sigma11 (m := m+2) (r := r) z
      (fun a x => rival z e (Fin.tail a) x (a 0)) := by
    refine ⟨_,allArith (allArith (matrixArith (m := m) (r := r) z e)),fun a x => ?_⟩
    simp only [matrix,rival,beats,Fin.cons_zero,Fin.tail_cons]
  simpa only [Fin.tail_cons,Fin.cons_zero] using (sigmaNum h).1

theorem selection : Expected.selection := by
  intro m r z P hp
  obtain ⟨e,p⟩ := (universality.1 (m+1) r z).2 _ hp
  have eq (a : Numbers (m+1)) (x : Reals r) : L z e a x ∈ WO ↔ P a x := by
    rw [L_iff,← p]
    exact not_not
  let Q : Lightface.Relation (m+1) r := fun a x => P a x ∧ ¬ ∃ k, rival z e a x k
  refine ⟨Q,?_,fun _ _ h => h.1,?_⟩
  · apply sigmaEq (C05_01.finite z _ _ hp (rivalsSigma (m := m) (r := r) z e)).2
    intro a x
    unfold Q
    tauto
  · intro a x h
    let F := fun n => L z e (Fin.cons n a : Numbers (m+1)) x
    have ne : ∃ n, F n ∈ WO := by
      obtain ⟨n,hn⟩ := h
      exact ⟨n,(eq _ _).2 hn⟩
    have w := uniqueWinner F (fun _ => comparison _) ne
    simpa only [F,eq,Q,rival,Fin.cons_zero,Fin.tail_cons] using w

theorem obstruction : Expected.obstruction := by
  classical
  refine ⟨?_,?_,?_⟩
  · have stage : Arithmetic (m := 3) (r := 0) none
        (fun a _ => BoundedRun.H (a 2) (a 2) (a 0) = 1) := by
      let D := ctx none 3 0
      have n : C D (fun b => b.1 2) := (C.input D).right.right.eq fun b => by
        simp [D,ctx,num,List.ofFn_succ,tupleT]
      have s : C D (fun b => b.1 0) := (C.input D).left.eq fun b => by
        simp [D,ctx,num,List.ofFn_succ,tupleT]
      have p := (n.pair s).map (BoundedRun.H_pr.comp
        (fstT_pr.pair (fstT_pr.pair sndT_pr)))
      simp only [Machine.left,Machine.right] at p
      exact testArith (eqTest p (C.const _ 1))
    have halt : Arithmetic (m := 2) (r := 0) none (fun a _ => a 1 ∈ Enumeration.K) := by
      have e : (fun (a : Numbers 2) (_ : Reals 0) => a 1 ∈ Enumeration.K) =
          (fun a _ => ∃ s, BoundedRun.H (a 1) (a 1) s = 1) :=
        funext fun a => funext fun _ => propext (EnumConversions.memW (a 1) (a 1))
      rw [e]
      simpa only [Arithmetic,Fin.cons_zero,show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,Fin.cons_succ] using Arith.ex stage
    have val (v : ℕ) : Arithmetic (m := 2) (r := 0) none (fun a _ => a 0 = v) := by
      have b : C (ctx none 2 0) (fun b => b.1 0) :=
        (C.input _).left.eq fun b => by simp [ctx,num,List.ofFn_succ,tupleT]
      exact testArith (eqTest b (C.const _ v))
    simpa only [Arithmetic,haltBit,not_and_or,not_or,not_not] using
      Arith.neg (Arith.conj (Arith.neg (Arith.conj halt (val 1)))
        (Arith.neg (Arith.conj (Arith.neg halt) (val 0))))
  · intro n
    by_cases h : n ∈ Enumeration.K
    · exact ⟨1,Or.inl ⟨h,rfl⟩,fun b hb => by simpa [haltBit,h] using hb⟩
    · exact ⟨0,Or.inr ⟨h,rfl⟩,fun b hb => by simpa [haltBit,h] using hb⟩
  · rintro ⟨f,hf,p⟩
    apply C02_02.diagonal.2.1
    refine ⟨f,hf,fun n => ?_⟩
    specialize p n
    unfold haltBit at p
    tauto

end
end PC2D1.FND05.C05_09
