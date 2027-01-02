import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.PartialNames
open FND05 Lightface SequenceTrees Oracle JumpHierarchy KBOrder FND04.PairData FND04.Pair
open C05_01 FastCodes
open private bitJoin from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
open private recMap from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_03
noncomputable section
set_option maxHeartbeats 800000
variable {z : Base} {e : ℕ} {x p q h k y w : Baire} {m r : ℕ}

@[simp] theorem readChar (S : Set ℕ) : readSet (characteristic S) = S := by
  ext i
  simp [readSet,characteristic,bit]

theorem sameOrder (a : orderRun z e x p) (b : orderRun z e x q) :
    readSet p = readSet q := by
  have eq := funext fun i => Part.mem_unique (a i) (b i)
  simpa using congrArg readSet eq

theorem sameHierarchy (a : orderRun z e x p) (b : orderRun z e x q)
    (o : ofName (readSet p) ∈ WO) (u : correct z x p h) (v : correct z x q k) :
    readSet h = readSet k := by
  unfold correct at v
  rw [← sameOrder a b] at v
  exact (JumpHierarchy.unique (base z x) _ o).unique u v

theorem validOfRun (a : orderRun z e x p) (o : ofName (readSet p) ∈ WO)
    (u : correct z x p h) (b : outputRun z e x h y) : V z e x := by
  refine ⟨⟨p,a⟩,fun q d => by rwa [← sameOrder a d],?_⟩
  intro q k d v
  refine ⟨y,?_⟩
  unfold outputRun
  rw [← sameHierarchy a d o u v]
  exact b

theorem defined (v : V z e x) : ∃! y, value z e x y := by
  obtain ⟨p,a⟩ := v.1
  obtain ⟨S,u,_⟩ := JumpHierarchy.unique (base z x) _ (v.2.1 p a)
  have t : correct z x p (characteristic S) := by simpa [correct] using u
  obtain ⟨y,b⟩ := v.2.2 _ _ a t
  refine ⟨y,⟨v,p,_,a,t,b⟩,?_⟩
  rintro w ⟨_,q,k,d,g,l⟩
  unfold outputRun at l
  rw [← sameHierarchy a d (v.2.1 p a) t g] at l
  exact funext fun i => Part.mem_unique (l i) (b i)

theorem enumeration : Expected.enumeration := by
  intro z x
  refine ⟨fun e => ⟨defined,fun ⟨_,a,_⟩ => a.1⟩,?_⟩
  intro y
  unfold hyp
  rw [← D03_03.graphBridge, C05_05.reals]
  constructor
  · rintro ⟨c,o,⟨i,a⟩,S,u,j,b⟩
    let p := characteristic (name c)
    let h := characteristic S
    have d : orderRun z (pairT i j) x p := by simpa [orderRun,p] using a
    have v : correct z x p h := by simpa [correct,p,h] using u
    have g : outputRun z (pairT i j) x h y := by simpa [outputRun,h] using b
    exact ⟨_,validOfRun d (by simpa [p] using o) v g,p,h,d,v,g⟩
  · rintro ⟨e,v,p,h,a,u,b⟩
    exact ⟨_,v.2.1 p a,⟨fstT e,by rw [name_ofName]; exact a⟩,readSet h,u,sndT e,b⟩

abbrev Reads (z : Base) (X : Args m r → Set ℕ) :=
  RC (ctx z m r) (fun a => characteristic (X a))

variable {X Y : Args m r → Set ℕ} {f g l : Args m r → ℕ}
theorem liftRead (u : Reads z X) : Reads z (fun a : Args (m+1) r => X (drop a)) :=
  RC.pull u drop (fun _ => rfl) (headTail z m r).2

theorem baseRead (z : Base) (m : ℕ) (j : Fin r) :
    Reads z (fun a : Args m r => oracle (base z (a.2 j))) :=
  joinRead (E := ctx z m r) (y := fun a => a.2 j) (Z := fun _ => oracle z) (w := fun a => real a.2)
    (fun _ => rfl) (parts z m r j)

theorem setRead (z : Base) (m : ℕ) (j : Fin r) :
    Reads z (fun a : Args m r => readSet (a.2 j)) := by
  exact C.map (parts z m r j) (truthPR (Primrec.eq.comp .id (.const 1)))

theorem joinRC (u : Reads z X) (v : Reads z Y) :
    Reads z (fun a => Oracle.join (X a) (Y a)) := by
  let E := ctx z m r
  have i := C.last E
  have d := i.bin (C.const _ 2) Primrec.nat_div
  have get {S : Args m r → Set ℕ} (t : Reads z S) :=
    C.pull (D := E.more) t (fun a => (a.1,a.2/2)) (fun _ => rfl) ((C.input E).lift.pair d)
  apply ((i.bin (C.const _ 2) Primrec.nat_mod).pick (get u) (get v)).eq
  rintro ⟨a,n⟩
  simp only [characteristic,bitJoin]
  rcases show n%2 = 0 ∨ n%2 = 1 by omega with h|h <;> simp [h]

theorem earlierRead (i j k : Fin r) (a : N z f) :
    Reads z (fun t => earlier (base z (t.2 i)) (ofName (readSet (t.2 j)))
      (readSet (t.2 k)) (f t)) := by
  apply joinRC (baseRead z m i)
  let E := ctx z m r
  have addr := ((C.last E).left.map Primrec.succ).pair a.lift
  have b := C.pull (D := E.more) (setRead z m j)
    (fun t => (t.1,pairT (fstT t.2 + 1) (f t.1))) (fun _ => rfl) ((C.input E).lift.pair addr)
  exact C.and (P := fun t : Args m r × ℕ => t.1.2 j (pairT (fstT t.2 + 1) (f t.1)) = 1)
    (Q := fun t => t.1.2 k t.2 = 1) b (setRead z m k)

theorem haltA (u : Reads z X) (a : N z f) (b : N z g) (c : N z l) :
    A z (fun t => l t ∈ phi (f t) (X t) (g t)) := by
  obtain ⟨d,hd⟩ := C03_01.boundedSimulator
  apply A.iff (P := fun t => ∃ s, Option.casesOn (phiStage (f t) (X t) (g t) s)
    0 Nat.succ = l t + 1)
  · apply exA
    apply relA Primrec.eq _ ((up c).map Primrec.succ)
    apply (C.const _ d).simulate (Y := fun t => X (drop t)) ((up a).pair ((up b).pair hdHead)) (liftRead u)
    intro t
    rw [hd]
    exact Part.mem_some _
  intro t
  rw [phi,mem_eval_iff]
  apply exists_congr
  intro s
  unfold phiStage
  cases bounded (f t) (full (X t)) (g t) s <;> simp

theorem compA {w : Args m r → Baire} (u : Reads z X) (a : N z f)
    (b : RC (ctx z m r) w) : A z (fun t => computes (f t) (X t) (w t)) := by
  unfold computes
  apply allA
  exact haltA (liftRead u) (up a) hdHead
    ((b.pull drop (fun _ => rfl) (headTail z m r).2).atIndex hdHead)

theorem totalA (u : Reads z X) (a : N z f) :
    A z (fun t => ∃ y, computes (f t) (X t) y) := by
  apply A.iff (P := fun t => ∀ n, ∃ y, y ∈ phi (f t) (X t) n)
  · apply allA
    apply exA
    exact haltA (liftRead (liftRead u)) (up (up a)) (up hdHead) hdHead
  intro t
  exact ⟨fun h => Classical.axiomOfChoice h,fun ⟨y,h⟩ n => ⟨y n,h n⟩⟩

theorem orderTotalA (i : Fin r) (a : N z f) :
    A z (fun t => ∃ p, orderRun z (f t) (t.2 i) p) := by
  apply A.iff (P := fun t => ∀ n, ∃ b : ℕ, b ≤ 1 ∧
    b ∈ phi (fstT (f t)) (oracle (base z (t.2 i))) n)
  · apply allA
    apply exA
    exact (relA Primrec.nat_le hdHead (C.const _ 1)).and
      (haltA (baseRead z _ i) (up (up a.left)) (up hdHead) hdHead)
  intro t
  constructor
  · intro h
    choose p hp using h
    refine ⟨p,fun n => ?_⟩
    have eq : characteristic (readSet p) n = p n := by
      have := (hp n).1
      rcases show p n = 0 ∨ p n = 1 by omega with e|e <;> simp [characteristic,bit,readSet,e]
    rw [eq]
    exact (hp n).2
  · rintro ⟨p,h⟩ n
    exact ⟨_,C05_02.binary _ _,h n⟩

theorem correctA (z : Base) (m : ℕ) (i j k : Fin r) :
    A z (fun t : Args m r => correct z (t.2 i) (t.2 j) (t.2 k)) := by
  unfold correct Hierarchy
  apply allA
  apply allA
  apply A.both
  · exact relA Primrec.eq ((parts z _ _ k).atIndex ((up hdHead).pair hdHead)) (C.const _ 1)
  apply A.and
  · exact relA Primrec.eq ((parts z _ _ j).atIndex ((C.const _ 0).pair (up hdHead))) (C.const _ 1)
  simp only [jump,Set.mem_ofPred_eq,Part.dom_iff_mem]
  apply exA
  exact haltA (earlierRead i j k (up (up hdHead))) (up hdHead) (up hdHead) hdHead

theorem orderA (i j : Fin r) (a : N z f) :
    A z (fun t => orderRun z (f t) (t.2 i) (t.2 j)) :=
  compA (baseRead z m i) a.left (setRead z m j)

theorem outputA (i k l : Fin r) (a : N z f) :
    A z (fun t => outputRun z (f t) (t.2 i) (t.2 k) (t.2 l)) :=
  compA (joinRC (baseRead z m i) (setRead z m k)) a.right (parts z m r l)

theorem outputTotalA (i k : Fin r) (a : N z f) :
    A z (fun t => ∃ y, outputRun z (f t) (t.2 i) (t.2 k) y) :=
  totalA (joinRC (baseRead z m i) (setRead z m k)) a.right

variable {P Q : Lightface.Relation m r}

theorem piEq (u : Pi11 z P) (h : ∀ a x, P a x ↔ Q a x) : Pi11 z Q :=
  sigmaEq u fun a x => not_congr (h a x)
theorem piAr (u : Arithmetic z P) : Pi11 z P := sigmaArith (Arith.neg u)
theorem piAnd (u : Pi11 z P) (v : Pi11 z Q) :
    Pi11 (m := m) (r := r) z (fun a x => P a x ∧ Q a x) :=
  sigmaEq (finite z _ _ u v).2 (by intros; tauto)
theorem piImp (u : Sigma11 z P) (v : Pi11 z Q) :
    Pi11 (m := m) (r := r) z (fun a x => P a x → Q a x) :=
  sigmaEq (finite z _ _ u v).1 (by intros; tauto)
theorem piAll {R : Numbers m → Reals r → Baire → Prop}
    (h : Pi11 (m := m) (r := r+1) z (fun a x => R a (Fin.tail x) (x 0))) :
    Pi11 (m := m) (r := r) z (fun a x => ∀ y, R a x y) :=
  sigmaEq (projection z _ h) (by intros; simp only [Fin.tail_cons,Fin.cons_zero,not_forall])
theorem sigEx {R : Numbers m → Reals r → Baire → Prop}
    (h : Sigma11 (m := m) (r := r+1) z (fun a x => R a (Fin.tail x) (x 0))) :
    Sigma11 (m := m) (r := r) z (fun a x => ∃ y, R a x y) :=
  sigmaEq (projection z _ h) (by intros; simp only [Fin.tail_cons,Fin.cons_zero])

theorem wo (z : Base) (m : ℕ) (i : Fin r) :
    Pi11 (m := m) (r := r) z (fun _ x => ofName (readSet (x i)) ∈ WO) := by
  have h := recMap (m := m) (r := r) (fun _ => (Fin.elim0 : Numbers 0))
    (fun t => (fun _ => characteristic (readSet (t.2 i)) : Reals 1))
    (C.const _ _) (fun _ => setRead z m i)
  apply piEq ((preimage z _ _ h _).2 (C05_02.woPi z))
  intro a x
  change ((∀ n, characteristic (readSet (x i)) n ≤ 1) ∧
    readSet (characteristic (readSet (x i))) ∈ woNames) ↔ _
  rw [readChar]
  exact and_iff_right (C05_02.binary _)

theorem validity : Expected.validity := by
  intro m r z i
  unfold V
  apply piAnd
  · apply piAr
    exact orderTotalA (z := z) (m := m+1) (f := fun t => t.1 0) i hdHead
  apply piAnd
  · apply piAll
    apply piImp
    · apply sigmaArith
      exact orderA (z := z) (m := m+1) (f := fun t => t.1 0) i.succ 0 hdHead
    exact wo z _ 0
  apply piAll
  apply piAll
  apply piAr
  exact (orderA i.succ.succ (Fin.succ 0) hdHead).imp
    ((correctA z _ i.succ.succ (Fin.succ 0) 0).imp (outputTotalA i.succ.succ 0 hdHead))

theorem runSigma (z : Base) (m : ℕ) (i j : Fin r) :
    Sigma11 (m := m+1) (r := r) z (fun a x => run z (a 0) (x i) (x j)) := by
  unfold run
  apply sigEx
  apply sigEx
  apply sigmaArith
  exact (orderA i.succ.succ (Fin.succ 0) hdHead).and
    ((correctA z _ i.succ.succ (Fin.succ 0) 0).and
      (outputA i.succ.succ 0 j.succ.succ hdHead))

theorem valuePi (i : Fin r) {R : Lightface.Relation (m+1) (r+1)} (h : Pi11 z R) :
    Pi11 (m := m+1) (r := r) z (fun a x => ∃ y, value z (a 0) (x i) y ∧ R a (Fin.cons y x)) := by
  have all : Pi11 (m := m+1) (r := r) z (fun a x =>
      ∀ y, run z (a 0) (x i) y → R a (Fin.cons y x)) := by
    apply piAll
    simp only [Fin.cons_self_tail]
    exact piImp (runSigma z m i.succ 0) h
  apply piEq (piAnd (validity z i) all)
  intro a x
  constructor
  · rintro ⟨v,g⟩
    obtain ⟨y,d,_⟩ := defined v
    exact ⟨y,d,g y d.2⟩
  · rintro ⟨y,d,b⟩
    refine ⟨d.1,fun w hw => ?_⟩
    rw [(defined d.1).unique (show value _ _ _ w from ⟨d.1,hw⟩) d]
    exact b

theorem tests : Expected.tests := by
  intro m r z i P h
  refine ⟨valuePi i (piAr h),?_⟩
  apply sigEx
  simp only [Fin.cons_self_tail]
  exact (finite z _ _ (runSigma z m i.succ 0) (sigmaArith h)).1

theorem comparison : Expected.comparison := by
  intro m r z i j b
  have u : A z (fun t : Args (m+1) (r+1) => t.2 0 = t.2 j.succ) := by
    apply A.iff (P := fun t => ∀ n, t.2 0 n = t.2 j.succ n)
    · apply allA
      exact relA Primrec.eq ((parts z _ _ 0).atIndex hdHead)
        ((parts z _ _ j.succ).atIndex hdHead)
    exact fun _ => funext_iff.symm
  have v : A z (fun t : Args (m+1) (r+1) => (t.2 0 = t.2 j.succ ↔ b)) := by
    by_cases hb : b
    · exact u.iff (by simp [hb])
    · exact u.not.iff (by simp [hb])
  simpa only [Fin.cons_zero,Fin.cons_succ] using
    tests (m := m) z i (fun _ x => (x 0 = x j.succ ↔ b)) v

theorem restricted : Expected.restricted := by
  intro m r z i Q h
  have g := recMap (m := m+1) (r := r+1) (fun t => Fin.tail t.1)
    Prod.snd (headTail z m _).2 (parts z _ _)
  have d := valuePi i ((preimage z _ _ g Q).2 h)
  apply piEq ((C05_01.numbers z _).2 d).1
  intro a x
  simp only [Fin.cons_zero,Fin.tail_cons]
  simp only [(enumeration z (x i)).2]
  exact ⟨fun ⟨e,y,v,q⟩ => ⟨y,⟨e,v⟩,q⟩,fun ⟨y,⟨e,v⟩,q⟩ => ⟨e,y,v,q⟩⟩

theorem presented : Expected.presented := by
  intro Y t m r z D h i Q u
  have a := (FastCodes.arithmetic z D h .canon .canon).1
  have b := arithSub (m := m) (r := r+1) a (fun _ => Fin.elim0)
    (fun p => fun _ => p.2 0) (C.const _ _) (combine (fun _ => parts z _ _ 0))
  apply piEq (restricted z i _ (piAnd (piAr b) u))
  intro n x
  simp only [Fin.cons_zero]
  constructor
  · rintro ⟨p,hp,⟨y,hy⟩,q⟩
    change Presented.canonical D y = p at hy
    subst p
    exact ⟨y,hp,q⟩
  · rintro ⟨y,hy,q⟩
    exact ⟨_,hy,⟨y,rfl⟩,q⟩
end
end PC2D1.FND06.PartialNames
