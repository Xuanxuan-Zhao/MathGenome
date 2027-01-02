import Mathlib.Tactic.Linarith
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTables
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (zero succ add mul)
local notation "D" => Derives RCA0
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem base : Expected.base :=
  ⟨tests, RMRecords.append, RMRecords.pairing, RMTables.collection, RMTables.tables,
    sigma, normal, primitives, composition, recursion, runs, searches, decisions, graphs⟩

theorem externalCodes : Expected.externalCodes := by
  refine ⟨StringCodes.pairing, StringCodes.boundedOperations, StringCodes.stringPR,
    StringCodes.tabulation, StringCodes.inverse, StringCodes.access, StringCodes.edits, ?_⟩
  have ht (n) : PairData.T n + PairData.T n = n*(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [PairData.T]
      nlinarith
  intro x y z
  unfold PairData.pairT
  have := ht (x+y)
  omega

variable (w : World)
local notation "N" => w.Num
local notation "atB" => entry w

theorem ea (r : Env w) (a b) : E w r (add a b) = E w r a + E w r b := w.eAdd ..
theorem em (r : Env w) (a b) : E w r (mul a b) = E w r a * E w r b := w.eMul ..

theorem ind (r : Env w) (i : Nat) {a : Formula} (ha : Pos a) (P : N → Prop)
    (repP : ∀ x, S w (update r i x) a ↔ P x)
    (base : P 0) (step : ∀ x, P x → P (x+1)) (n : N) : P n := by
  obtain ⟨p,h,d⟩ := normal a ha
  exact inductionS w r i p h P (fun x => (normS w _ d).trans (repP x)) base step n

theorem exists_half (n : N) : ∃ t : N, t+t = n*(n+1) := by
  let a := Formula.ex 1 (tri (v 0) zero (v 1))
  refine ind w (fun _ => 0) 0 (a := a) (.ex _ (.basic (.equal ..)))
    (fun i => ∃ t : N, t+t = i*(i+1)) ?_ ⟨0,by simp⟩ ?_ n
  · intro x; simp [a,sEx,tri,sEq,ea,em]
  · rintro x ⟨t,h⟩
    refine ⟨t+x+1,?_⟩
    calc
      _ = t+t+x+x+1+1 := by ring
      _ = _ := by rw [h]; ring

def T (n : N) := (exists_half w n).choose
theorem twice (n : N) : T w n + T w n = n*(n+1) := (exists_half w n).choose_spec
theorem twiceInj {a b : N} : a+a = b+b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with l|l|l
    · exact ((add_lt_add l l).ne h).elim
    · exact l
    · exact ((add_lt_add l l).ne h.symm).elim
  · exact fun e => by rw [e]

@[simp] theorem tZero : T w 0 = 0 := (twiceInj w).mp (by rw [twice]; simp)
theorem tSucc (n : N) : T w (n+1) = T w n+n+1 := by
  apply (twiceInj w).mp
  rw [twice]
  conv_lhs => rw [show (n+1)*(n+1+1) = n*(n+1)+n+n+1+1 by ring, ← twice]
  ring

theorem tBound (n : N) : n ≤ T w n := by
  by_cases h : n = 0
  · simp [h]
  obtain ⟨x,hx⟩ := w.diff (w.oneLe ((w.nn n).lt_of_ne (Ne.symm h)))
  rw [← hx,add_comm (1:N),tSucc]
  exact add_le_add_left (by simpa using add_le_add_left (w.nn (T w x)) x) _

theorem tMono : Monotone (T w) := by
  intro x y h
  have m := mul_le_mul h (add_le_add_left h 1) (w.nn _) (w.nn _)
  rw [← twice,← twice] at m
  exact le_of_not_gt fun k => (add_lt_add k k).not_ge m

def P (x y : N) := T w (x+y)+y

theorem sTri (r : Env w) (a b c) :
    S w r (tri a b c) ↔ E w r c = P w (E w r a) (E w r b) := by
  simp only [tri,sEq,ea,em,es,P,← twice]
  rw [← twiceInj w (a := E w r c)]
  ring_nf

theorem coord (x y : N) : x ≤ P w x y ∧ y ≤ P w x y := by
  have h := (tBound w (x+y)).trans (le_add_of_nonneg_right (w.nn y))
  exact ⟨(le_add_of_nonneg_right (w.nn y)).trans h,(le_add_of_nonneg_left (w.nn x)).trans h⟩

theorem gap {x y a b : N} (h : x+y < a+b) : P w x y < P w a b := by
  have m := tMono w ((w.discrete ..).mpr h)
  rw [tSucc] at m
  exact lt_of_lt_of_le ((w.discrete ..).mp (add_le_add_left
    (add_le_add_right (le_add_of_nonneg_left (w.nn x)) (T w (x+y))) 1))
      (m.trans (le_add_of_nonneg_right (w.nn b)))

theorem inject {x y a b : N} (h : P w x y = P w a b) : x = a ∧ y = b := by
  have e := le_antisymm (le_of_not_gt fun k => (gap w k).ne h.symm)
    (le_of_not_gt fun k => (gap w k).ne h)
  unfold P at h
  rw [e] at h
  have hy := add_left_cancel h
  rw [hy] at e
  exact ⟨add_right_cancel e,hy⟩

theorem ontoP (n : N) : ∃ x y, n = P w x y := by
  let a := Formula.ex 1 (.ex 2 (tri (v 1) (v 2) (v 0)))
  refine ind w (fun _ => 0) 0 (a := a) (.ex _ (.ex _ (.basic (.equal ..))))
    (fun i => ∃ x y, i = P w x y) ?_ ⟨0,0,by simp [P]⟩ ?_ n
  · intro x; simp [a,sEx,sTri]
  · rintro _ ⟨x,y,rfl⟩
    by_cases h : x = 0
    · exact ⟨y+1,0,by simp [P,h,tSucc]⟩
    obtain ⟨z,hz⟩ := w.diff (w.oneLe ((w.nn x).lt_of_ne (Ne.symm h)))
    exact ⟨z,y+1,by rw [← hz]; unfold P; rw [show 1+z+y=z+(y+1) by ring,add_assoc]⟩

theorem binaryGraph {a : Formula} (p : Pos a) (h : 4 ∉ a.fv) (k : 9 ∉ a.fv)
    (g : ∀ (W : World) (r : Env W), Tot W (fun y => S W (update r 3 y) a)) :
    computed true a := by
  refine ⟨p,makeGraph p h k (prove _ ?_)⟩
  intro W r
  simp only [sImp,function,inputs,ite_true,sAll,sTotal _ _ 3 a (by decide) h]
  exact fun _ _ _ => g W _

theorem pairing : Expected.pairing := by
  refine ⟨fun _ _ _ => .equal .., binaryGraph (.basic (.equal ..)) (by decide) (by decide) ?_,
    prove _ ?_,prove _ ?_⟩
  · intro W r; simp [Tot,Un,sTri]
  · intro W r; simp only [sEx,sTri,ev]; simpa using ontoP W (r 0)
  · intro W r
    simp only [sImp,sTri,sAnd,sLe,sEq,ev]
    intro h
    rw [h]
    exact ⟨coord ..,inject W⟩

def Node (t : Bool) (i l x y z : N) : Prop :=
  if t then (i+1 = l ∧ z = x ∧ y = 0) ∨ (i+1 ≠ l ∧ z = P w x y)
  else z = P w x y + 1

theorem sNode (r : Env w) (t i l x y z) :
    S w r (node t i l x y z) ↔ Node w t (E w r i) (E w r l) (E w r x) (E w r y) (E w r z) := by
  cases t
  · simp only [node,Node,Bool.false_eq_true,ite_false,sEq,ea,es,em,eo,P,← twice]
    rw [← twiceInj w (a := E w r z)]
    ring_nf
  · simp only [node,Node,ite_true,sOr,sAnd,sNeg,sEq,sTri,es,ez]

def Seg (t : Bool) (n b d o l s q : N) :=
  ∀ i, i < n → Node w t i l (atB b d (o+i)) (atB s q (i+1)) (atB s q i)
def Pack (t : Bool) (n b d u : N) :=
  ∃ s q, Seg w t n b d 0 n s q ∧ u = atB s q 0 ∧ 0 = atB s q n

theorem segmentP (t) : Pos (segment t) :=
  .loop _ _ (by decide) (.ex _ (.ex _ (.ex _ (.both (.basic (readD ..))
    (.both (.basic (readD ..)) (.both (.basic (readD ..)) (.basic (by
      cases t
      · exact .equal ..
      · exact .imp (.neg (dc (.equal ..) (dc (.equal ..) (.equal ..))))
          (dc (.neg (.equal ..)) (.equal ..))))))))))
theorem packP (t l b d u) : Pos (pack t l b d u) :=
  .ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..))
  (.ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..))
  (.ex _ (.both (.basic (.equal ..)) (.ex _ (.ex _ (.both (segmentP t)
    (.both (.basic (readD ..)) (.basic (readD ..)))))))))))))))

theorem sSeg (r : Env w) (t) :
    S w r (segment t) ↔ Seg w t (r 20) (r 21) (r 22) (r 23) (r 24) (r 25) (r 26) := by
  simp [segment,sLoop _ _ 27 20 _ (by decide),sEx,sAnd,sRead,sNode,ea,Seg]

theorem sPack (r : Env w) (t l b d u) (hl : l < 20) (hb : b < 20) (hd : d < 20) (hu : u < 20) :
    S w r (pack t l b d u) ↔ Pack w t (r l) (r b) (r d) (r u) := by
  simp [pack,sEx,sAnd,sEq,sSeg,sRead,Pack,show l ≠ 20 by omega,show b ≠ 21 by omega,show d ≠ 22 by omega,update_of_ne (show b ≠ 20 by omega),
    show d ≠ 20 by omega,show d ≠ 21 by omega,show u ≠ 20 by omega,
    show u ≠ 21 by omega,show u ≠ 22 by omega,show u ≠ 23 by omega,
    show u ≠ 24 by omega,show u ≠ 25 by omega,show u ≠ 26 by omega]

theorem tabP {a} (p : Pos a) : Pos (tab a) :=
  .loop _ _ (by decide) (.ex _ (.both (.basic (readD ..)) p))

theorem tabulate (r : Env w) {a : Formula} (ha : Pos a) (R : N → N → Prop)
    (e : ∀ n b d i y, S w (update (update (update (update (update r 11 n) 12 b)
      13 d) 14 i) 15 y) a ↔ R i y)
    (f : ∀ i, ∃ y, R i y) (l : N) : ∃ b d, ∀ i, i < l → R i (atB b d i) := by
  refine ind w r 11 (.ex 12 (.ex 13 (tabP ha)))
    (fun n => ∃ b d, ∀ i, i < n → R i (atB b d i)) ?_
    ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ l
  · intro n
    simp [sEx,tab,sLoop _ _ 14 11 _ (by decide),sAnd,sRead,e]
  · rintro n ⟨b,d,h⟩
    obtain ⟨y,k⟩ := f n
    obtain ⟨B,D',g,m⟩ := push w b d n y
    refine ⟨B,D',fun i hi => ?_⟩
    rcases below w hi with z|rfl
    · rw [g i z]; exact h i z
    · rw [m]; exact k

theorem splitN (i : N) : i = 0 ∨ ∃ j, i = j+1 := by
  by_cases h : i = 0
  · exact Or.inl h
  obtain ⟨j,e⟩ := w.diff (w.oneLe ((w.nn i).lt_of_ne (Ne.symm h)))
  exact Or.inr ⟨j,e.symm.trans (add_comm ..)⟩

theorem ltNext {i j : N} : i < j+1 ↔ i ≤ j :=
  (w.discrete ..).symm.trans (add_le_add_iff_right _)

theorem shift (s q x n : N) : ∃ b d, atB b d 0 = x ∧
    ∀ i, i < n → atB b d (i+1) = atB s q i := by
  let r : Env w := update (update (update (fun _ => 0) 0 s) 1 q) 2 x
  let a := Formula.disj (.conj (.equal (v 14) zero) (.equal (v 15) (v 2)))
    (.ex 16 (.conj (.equal (v 14) (succ (v 16))) (read (v 0) (v 1) (v 16) (v 15))))
  let R := fun i y : N => (i = 0 ∧ y = x) ∨ ∃ j, i = j+1 ∧ y = atB s q j
  have p : Pos a := .either (.both (.basic (.equal ..)) (.basic (.equal ..)))
    (.ex _ (.both (.basic (.equal ..)) (.basic (readD ..))))
  have f (i) : ∃ y, R i y := by
    rcases splitN w i with h|⟨j,h⟩
    · exact ⟨x,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨j,h,rfl⟩⟩
  obtain ⟨b,d,g⟩ := tabulate w r p R (by intros; simp [a,r,R,sOr,sAnd,sEq,sEx,sRead]) f (n+1)
  have pos (i : N) : 0 < i+1 := (ltNext w).mpr (w.nn i)
  refine ⟨b,d,?_,fun i hi => ?_⟩
  · rcases g 0 (pos _) with h|⟨j,h,_⟩
    · exact h.2
    · exact ((pos j).ne h).elim
  · rcases g (i+1) ((w.discrete ..).mp (add_le_add_left ((w.discrete ..).mpr hi) 1)) with h|⟨j,h,k⟩
    · exact ((pos i).ne' h.1).elim
    · obtain rfl := add_right_cancel h; exact k

def Built (t : Bool) (n b d l : N) :=
  ∃ o, o+n = l ∧ ∃ s q, Seg w t n b d o n s q ∧ 0 = atB s q n

theorem encode (t : Bool) (l b d : N) : ∃ u, Pack w t l b d u := by
  let r : Env w := update (update (update (fun _ => 0) 21 b) 22 d) 0 l
  let a := Formula.disj (lt (v 0) (v 20)) (.ex 23 (.conj (.equal (add (v 23) (v 20)) (v 0))
    (.ex 24 (.conj (.equal (v 24) (v 20)) (.ex 25 (.ex 26
      (.conj (segment t) (read (v 25) (v 26) (v 20) zero))))))))
  have p : Pos a := .either (.basic (.cmp true ..)) (.ex _ (.both (.basic (.equal ..))
    (.ex _ (.both (.basic (.equal ..)) (.ex _ (.ex _ (.both (segmentP t) (.basic (readD ..)))))))))
  suffices l < l ∨ Built w t l b d l by
    obtain ⟨o,h,s,q,g,e⟩ := this.resolve_left (lt_irrefl _)
    have z : o = 0 := add_right_cancel (h.trans (zero_add l).symm)
    subst o
    exact ⟨_,s,q,g,rfl,e⟩
  refine ind w r 20 p (fun n => l < n ∨ Built w t n b d l) ?_ ?_ ?_ l
  · intro n; simp [a,r,Built,sOr,sEx,sAnd,sEq,sLt,sSeg,sRead,ea]
  · obtain ⟨s,q,_,h⟩ := push w 0 0 0 0
    exact Or.inr ⟨l,add_zero _,s,q,fun i hi => ((w.nn i).not_gt hi).elim,h.symm⟩
  intro n ih
  by_cases h : l < n+1
  · exact Or.inl h
  obtain ⟨o,e,s,q,g,z⟩ := ih.resolve_left (fun k => h ((ltNext w).mpr k.le))
  rcases splitN w o with ho|⟨j,hj⟩
  · rw [ho,zero_add] at e
    exact (h ((ltNext w).mpr e.ge)).elim
  subst o
  let x := atB b d j
  let y := atB s q 0
  let u := if t then (if n = 0 then x else P w x y) else P w x y + 1
  obtain ⟨B,Q,k,m⟩ := shift w s q u (n+1)
  refine Or.inr ⟨j,by rw [← e]; ring,B,Q,?_,by rw [m n ((ltNext w).mpr le_rfl)]; exact z⟩
  intro i hi
  rw [m i hi]
  rcases splitN w i with rfl|⟨a',rfl⟩
  · rw [k,add_zero]
    cases t
    · exact rfl
    · by_cases hn : n = 0
      · subst n
        exact Or.inl ⟨rfl,by simp [u,x],z.symm⟩
      · exact Or.inr ⟨fun he => hn (add_right_cancel he.symm),by simp [u,hn,x,y]⟩
  · have lt := (w.discrete ..).mp ((ltNext w).mp hi)
    rw [m a' ((ltNext w).mpr lt.le),show j+(a'+1)=j+1+a' by ring]
    simpa [Node] using g a' lt

theorem nodeInj {t i l x y z a b}
    (h : Node w t i l x y z) (k : Node w t i l a b z) : x = a ∧ y = b := by
  cases t
  · exact inject w (add_right_cancel (Eq.trans (Eq.symm h) k))
  · by_cases e : i+1 = l
    · simp [Node,e] at h k; exact ⟨h.1.symm.trans k.1,h.2.trans k.2.symm⟩
    · simp [Node,e] at h k; exact inject w (h.symm.trans k)

theorem nodeFun {t i l x y z a}
    (h : Node w t i l x y z) (k : Node w t i l x y a) : z = a := by
  cases t
  · exact Eq.trans h (Eq.symm k)
  · by_cases e : i+1 = l <;> simp [Node,e] at h k
    · exact h.1.trans k.1.symm
    · exact h.trans k.symm

theorem back (s q S' Q l : N) (h : atB s q l = atB S' Q l)
    (g : ∀ i, i < l → atB s q (i+1) = atB S' Q (i+1) → atB s q i = atB S' Q i) :
    atB s q 0 = atB S' Q 0 := by
  let r : Env w := update (update (update (update (fun _ => 0) 0 s) 1 q) 2 S') 3 Q
  let a := Formula.ex 6 (.ex 7 (.conj (read (v 0) (v 1) (v 5) (v 6))
    (.conj (read (v 2) (v 3) (v 5) (v 7)) (Formula.equal (v 6) (v 7)).neg)))
  have p : Pos a := .ex _ (.ex _ (.both (.basic (readD ..))
    (.both (.basic (readD ..)) (.basic (.neg (.equal ..))))))
  by_contra e
  let b := Formula.disj (lt (v 4) (v 5)) a
  have z : l < l ∨ atB s q l ≠ atB S' Q l := by
    refine ind w (update r 4 l) 5 (a := b) (.either (.basic (.cmp true ..)) p)
      (fun i => l < i ∨ atB s q i ≠ atB S' Q i) ?_ (Or.inr e) ?_ l
    · intro i; simp [a,b,r,sOr,sLt,sEx,sAnd,sRead,sNeg,sEq]
    intro i ih
    by_cases j : i < l
    · exact Or.inr fun k => (ih.resolve_left j.not_gt) (g i j k)
    · exact Or.inl ((ltNext w).mpr (le_of_not_gt j))
  exact (z.resolve_left (lt_irrefl _)) h

theorem eqPack {t n b d u B Q v'}
    (h : Pack w t n b d u) (k : Pack w t n B Q v') :
    u = v' ↔ ∀ i, i < n → atB b d i = atB B Q i := by
  obtain ⟨s,q,f,rfl,z⟩ := h
  obtain ⟨s',q',g,rfl,z'⟩ := k
  simp only [Seg,zero_add] at f g
  constructor
  · intro e i hi
    have a := agreeInd w s q s' q' i e (fun j hj l => by
      have c := f j (hj.trans hi)
      rw [l] at c
      exact (nodeInj w c (g j (hj.trans hi))).2)
    have c := f i hi
    rw [a] at c
    exact (nodeInj w c (g i hi)).1
  · intro e
    refine back w s q s' q' n (z.symm.trans z') ?_
    intro i hi a
    have c := f i hi
    rw [a,e i hi] at c
    exact nodeFun w c (g i hi)

theorem prefixLen {n b d u m B Q}
    (h : Pack w false n b d u) (k : Pack w false m B Q u) : n ≤ m := by
  obtain ⟨s,q,f,rfl,z⟩ := h
  obtain ⟨s',q',g,e,z'⟩ := k
  by_contra! l
  have a := agreeInd w s q s' q' m e (fun i hi j => by
    have c := f i (hi.trans l)
    rw [j] at c
    exact (nodeInj w c (show Node w false i n _ _ _ from g i hi)).2)
  have c := f m l
  simp only [Node,Bool.false_eq_true,ite_false,a,← z'] at c
  exact ((ltNext w).mpr (w.nn _)).ne c

def Part (t : Bool) (u l n y : N) :=
  ∃ b d s q, Seg w t n b d 0 l s q ∧ u = atB s q 0 ∧ y = atB s q n

def partialF (t : Bool) :=
  Formula.ex 21 (.ex 22 (.ex 23 (.conj (.equal (v 23) zero) (.ex 25 (.ex 26
    (.conj (segment t) (.conj (read (v 25) (v 26) zero (v 0))
      (read (v 25) (v 26) (v 20) (v 1)))))))))

theorem partialP (t) : Pos (partialF t) :=
  .ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) (.ex _ (.ex _ (.both
    (segmentP t) (.both (.basic (readD ..)) (.basic (readD ..)))))))))

theorem sPart (r : Env w) (t) :
    S w r (partialF t) ↔ Part w t (r 0) (r 24) (r 20) (r 1) := by
  simp [partialF,sEx,sAnd,sEq,sSeg,sRead,Part]

theorem start (t u l) : Part w t u l 0 u := by
  obtain ⟨s,q,_,k⟩ := push w 0 0 0 u
  exact ⟨0,0,s,q,fun i hi => ((w.nn i).not_gt hi).elim,k.symm,k.symm⟩

theorem extend {t u l n z x y} (h : Part w t u l n z) (a : Node w t n l x y z) :
    Part w t u l (n+1) y := by
  obtain ⟨b,d,s,q,g,rfl,rfl⟩ := h
  obtain ⟨B,D',f,e⟩ := push w b d n x
  obtain ⟨S',Q,k,m⟩ := push w s q (n+1) y
  refine ⟨B,D',S',Q,?_,(k 0 ((ltNext w).mpr (w.nn n))).symm,m.symm⟩
  intro i hi
  rw [k i hi,zero_add]
  rcases below w hi with j|rfl
  · rw [f i j,k _ ((ltNext w).mpr ((w.discrete ..).mpr j))]
    simpa using g i j
  · rw [e,m]; exact a

theorem tupleDecode (u l : N) (h : 0 < l ∨ u = 0) : ∃ b d, Pack w true l b d u := by
  let r : Env w := update (update (fun _ => 0) 0 u) 24 l
  let a := Formula.disj (lt (v 24) (v 20)) (.ex 1 (.conj (partialF true)
    (.disj (lt (v 20) (v 24)) (.equal (v 1) zero))))
  have p : Pos a := .either (.basic (.cmp true ..)) (.ex _ (.both (partialP _)
    (.either (.basic (.cmp true ..)) (.basic (.equal ..)))))
  suffices l < l ∨ ∃ y, Part w true u l l y ∧ (l < l ∨ y = 0) by
    obtain ⟨y,k,e⟩ := this.resolve_left (lt_irrefl _)
    obtain rfl := e.resolve_left (lt_irrefl _)
    exact k
  refine ind w r 20 p (fun i => l < i ∨ ∃ y, Part w true u l i y ∧ (i < l ∨ y = 0))
    ?_ (Or.inr ⟨u,start ..,h⟩) ?_ l
  · intro i; simp [a,r,sOr,sEx,sAnd,sPart,sLt,sEq]
  intro i ih
  rcases lt_or_ge l (i+1) with j|j
  · exact Or.inl j
  obtain ⟨y,k,_⟩ := ih.resolve_left ((w.discrete ..).mp j).not_gt
  rcases j.lt_or_eq with m|m
  · obtain ⟨x,z,e⟩ := ontoP w y
    exact Or.inr ⟨z,extend w k (x := x) (Or.inr ⟨m.ne,e⟩),Or.inl m⟩
  · exact Or.inr ⟨0,extend w k (x := y) (Or.inl ⟨m,rfl,rfl⟩),Or.inr rfl⟩

theorem decode (u : N) : ∃ l b d, l ≤ u ∧ Pack w false l b d u := by
  let r : Env w := update (fun _ => 0) 0 u
  let a := Formula.ex 20 (.ex 1 (.conj (partialF false)
    (.conj (le (add (v 20) (v 1)) (v 0))
      (.disj (.equal (v 20) (v 2)) (.equal (v 1) zero)))))
  have p : Pos a := .ex _ (.ex _ (.both (partialP _) (.both (.basic (.cmp false ..))
    (.either (.basic (.equal ..)) (.basic (.equal ..))))))
  let R := fun i => ∃ n y, Part w false u 0 n y ∧ n+y ≤ u ∧ (n = i ∨ y = 0)
  suffices R u by
    obtain ⟨n,y,⟨b,d,s,q,f,e,g⟩,m,k⟩ := this
    have z : y = 0 := by
      rcases k with rfl|k
      · exact le_antisymm (le_of_add_le_add_left (m.trans_eq (add_zero n).symm)) (w.nn _)
      · exact k
    rw [z] at m g
    exact ⟨n,b,d,by simpa using m,s,q,fun i hi => f i hi,e,g⟩
  refine ind w r 2 p R ?_ ⟨0,u,start ..,by simp,Or.inl rfl⟩ ?_ u
  · intro i; simp [R,r,a,sEx,sAnd,sPart,sLe,ea,sOr,sEq]
  rintro i ⟨n,y,k,m,j⟩
  by_cases z : y = 0
  · exact ⟨n,y,k,m,Or.inr z⟩
  obtain rfl := j.resolve_right z
  obtain ⟨v',rfl⟩ := (splitN w y).resolve_left z
  obtain ⟨x,b,rfl⟩ := ontoP w v'
  refine ⟨n+1,b,extend w k (x := x) rfl,?_,Or.inl rfl⟩
  rw [add_right_comm,add_assoc]
  exact le_trans (add_le_add_right (add_le_add_left (coord w x b).2 1) n) m

theorem translations : Expected.translations := by
  intro t
  refine ⟨binaryGraph (packP ..) (by cases t <;> decide) (by cases t <;> decide) ?_,
    prove _ ?_,prove _ ?_⟩
  · intro W r
    simp [Tot,Un,sPack _ _ _ 5 0 7 3 (by decide) (by decide) (by decide) (by decide)]
    exact ⟨encode ..,fun _ h _ k => (eqPack W k h).mpr (fun _ _ => rfl)⟩
  · intro W r
    simp [sImp,sIff,sEq,sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide),
      sPack _ _ _ 5 6 8 7 (by decide) (by decide) (by decide) (by decide),
      same,sLoop _ _ 14 5 _ (by decide),sEx,sAnd,sRead]
    exact fun h k => eqPack W h k
  · intro W r
    cases t
    · simp [sImp,sEq,sEx,sAnd,sLe,
        sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide)]
      obtain ⟨l,b,d,h,k⟩ := decode W (r 0)
      exact ⟨l,h,b,d,k⟩
    · simp [sImp,sOr,sLt,sEq,sEx,
        sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide)]
      exact tupleDecode W _ _

theorem lenEq {n b d u m B Q}
    (h : Pack w false n b d u) (k : Pack w false m B Q u) : n = m :=
  le_antisymm (prefixLen w h k) (prefixLen w k h)

theorem dataEq {n b d u m B Q}
    (h : Pack w false n b d u) (k : Pack w false m B Q u) :
    ∀ i, i < n → atB b d i = atB B Q i := by
  obtain rfl := lenEq w h k
  exact (eqPack w h k).mp rfl

theorem lenGraph : computed false len := by
  have h : 4 ∉ len.fv := by decide
  have p : Pos len := .ex _ (.ex _ (packP ..))
  refine ⟨p,makeGraph p h (by decide) (prove _ ?_)⟩
  intro W r
  simp only [sImp,function,inputs,Bool.false_eq_true,ite_false,sAll,sTotal _ _ 3 len (by decide) h]
  intro _ x
  simp [Tot,Un,len,sEx,sPack _ _ _ 3 1 2 0 (by decide) (by decide) (by decide) (by decide)]
  obtain ⟨l,b,d,_,k⟩ := decode W x
  exact ⟨⟨l,b,d,k⟩,fun _ _ _ a _ _ _ c => lenEq W c a⟩

def Get (u i y : N) := ∃ l b d, Pack w false l b d u ∧
  ((i < l ∧ y = atB b d i) ∨ (l ≤ i ∧ y = 0))

theorem getTot (u i : N) : Tot w (Get w u i) := by
  constructor
  · obtain ⟨l,b,d,_,h⟩ := decode w u
    rcases lt_or_ge i l with e|e
    · exact ⟨_,l,b,d,h,Or.inl ⟨e,rfl⟩⟩
    · exact ⟨_,l,b,d,h,Or.inr ⟨e,rfl⟩⟩
  · rintro y ⟨l,b,d,h,f⟩ z ⟨m,B,Q,k,g⟩
    obtain rfl := lenEq w h k
    rcases f with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases g with ⟨c,rfl⟩|⟨c,rfl⟩
    · exact dataEq w k h i c
    · exact (a.not_ge c).elim
    · exact (c.not_ge a).elim
    · rfl

theorem lookupGraph : computed true lookup := by
  have p : Pos lookup := .ex _ (.ex _ (.ex _ (.both (packP ..)
    (.either (.both (.basic (.cmp true ..)) (.basic (readD ..)))
      (.both (.basic (.cmp false ..)) (.basic (.equal ..)))))))
  refine binaryGraph p (by decide) (by decide) ?_
  intro W r
  simpa [lookup,sEx,sAnd,sOr,sLt,sLe,sEq,sRead,Tot,Un,Get,
    sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide)]
    using getTot W (r 0) (r 7)

theorem editP : Pos edit :=
  .either (.both (.basic (.equal ..)) (.basic (.equal ..)))
    (.both (.basic (.neg (.equal ..))) (.basic (readD ..)))
theorem joinP : Pos joinEntry :=
  .either (.both (.basic (.cmp true ..)) (.basic (readD ..)))
    (.ex _ (.both (.basic (.equal ..)) (.basic (readD ..))))
theorem rebuildP {a} (p : Pos a) : Pos (rebuild a) :=
  .ex _ (.ex _ (.both (tabP p) (packP ..)))
theorem replaceP : Pos replace :=
  .ex _ (.ex _ (.ex _ (.both (packP ..) (rebuildP editP))))
theorem concatP : Pos concat :=
  .ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.both (packP ..)
    (.both (packP ..) (.both (.basic (.equal ..)) (rebuildP joinP))))))))))

def Edit (b d j x i y : N) :=
  (i = j ∧ y = x) ∨ (i ≠ j ∧ y = atB b d i)
def Join (b d l B Q i y : N) :=
  (i < l ∧ y = atB b d i) ∨ (∃ j, l+j = i ∧ y = atB B Q j)
def Build (R : N → N → Prop) (n u : N) :=
  ∃ b d, (∀ i, i < n → R i (atB b d i)) ∧ Pack w false n b d u
def Replace (u j x y : N) :=
  ∃ l b d, Pack w false l b d u ∧ Build w (Edit w b d j x) l y
def Concat (u v' y : N) :=
  ∃ l b d m B Q, Pack w false l b d u ∧ Pack w false m B Q v' ∧
    Build w (Join w b d l B Q) (l+m) y

theorem sEdit (r : Env w) :
    S w r (rebuild edit) ↔ Build w (Edit w (r 1) (r 2) (r 7) (r 10)) (r 11) (r 3) := by
  simp [rebuild,edit,tab,sLoop _ _ 14 11 _ (by decide),sEx,sAnd,sOr,sNeg,sEq,sRead,
    sPack _ _ _ 11 12 13 3 (by decide) (by decide) (by decide) (by decide),Build,Edit]

theorem sJoin (r : Env w) :
    S w r (rebuild joinEntry) ↔
      Build w (Join w (r 1) (r 2) (r 5) (r 6) (r 8)) (r 11) (r 3) := by
  simp [rebuild,joinEntry,tab,sLoop _ _ 14 11 _ (by decide),sEx,sAnd,sOr,sLt,sEq,sRead,ea,
    sPack _ _ _ 11 12 13 3 (by decide) (by decide) (by decide) (by decide),Build,Join]

theorem sReplace (r : Env w) :
    S w r replace ↔ Replace w (r 0) (r 7) (r 10) (r 3) := by
  simp [replace,sEx,sAnd,sEdit,Replace,
    sPack _ _ _ 11 1 2 0 (by decide) (by decide) (by decide) (by decide)]

theorem sConcat (r : Env w) :
    S w r concat ↔ Concat w (r 0) (r 7) (r 3) := by
  simp [concat,sEx,sAnd,sJoin,sEq,ea,Concat,
    sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide),
    sPack _ _ _ 17 6 8 7 (by decide) (by decide) (by decide) (by decide)]

theorem editExists (b d j x l : N) : ∃ y, Build w (Edit w b d j x) l y := by
  let r : Env w := update (update (update (update (fun _ => 0) 1 b) 2 d) 7 j) 10 x
  have h (i) : ∃ y, Edit w b d j x i y := by
    by_cases k : i = j
    · exact ⟨x,Or.inl ⟨k,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨k,rfl⟩⟩
  obtain ⟨B,Q,g⟩ := tabulate w r editP (Edit w b d j x)
    (by intros; simp [r,edit,Edit,sOr,sAnd,sNeg,sEq,sRead]) h l
  obtain ⟨y,m⟩ := encode w false l B Q
  exact ⟨y,B,Q,g,m⟩

theorem joinExists (b d l B Q m : N) : ∃ y, Build w (Join w b d l B Q) (l+m) y := by
  let r : Env w := update (update (update (update (update (fun _ => 0) 1 b) 2 d) 5 l) 6 B) 8 Q
  have h (i) : ∃ y, Join w b d l B Q i y := by
    rcases lt_or_ge i l with k|k
    · exact ⟨_,Or.inl ⟨k,rfl⟩⟩
    obtain ⟨j,g⟩ := w.diff k
    exact ⟨_,Or.inr ⟨j,g,rfl⟩⟩
  obtain ⟨a,c,g⟩ := tabulate w r joinP (Join w b d l B Q)
    (by intros; simp [r,joinEntry,Join,sOr,sAnd,sLt,sEq,sRead,sEx,ea]) h (l+m)
  obtain ⟨y,k⟩ := encode w false (l+m) a c
  exact ⟨y,a,c,g,k⟩

theorem replaceTot (u j x : N) : Tot w (Replace w u j x) := by
  constructor
  · obtain ⟨l,b,d,_,h⟩ := decode w u
    obtain ⟨y,g⟩ := editExists w b d j x l
    exact ⟨y,l,b,d,h,g⟩
  rintro y ⟨l,b,d,h,a,c,f,k⟩ z ⟨m,B,Q,H,A,C,F,K⟩
  obtain rfl := lenEq w h H
  apply (eqPack w K k).mpr
  intro i hi
  have p := f i hi
  have q := F i hi
  by_cases e : i = j
  · simp [Edit,e] at p q
    rw [e]; exact q.trans p.symm
  · simp [Edit,e] at p q
    exact q.trans ((dataEq w H h i hi).trans p.symm)

theorem concatTot (u v' : N) : Tot w (Concat w u v') := by
  constructor
  · obtain ⟨l,b,d,_,h⟩ := decode w u
    obtain ⟨m,B,Q,_,k⟩ := decode w v'
    obtain ⟨y,g⟩ := joinExists w b d l B Q m
    exact ⟨y,l,b,d,m,B,Q,h,k,g⟩
  rintro y ⟨l,b,d,m,B,Q,h,k,a,c,f,p⟩ z ⟨l',b',d',m',B',Q',h',k',a',c',f',p'⟩
  obtain rfl := lenEq w h h'
  obtain rfl := lenEq w k k'
  apply (eqPack w p' p).mpr
  intro i hi
  have g := f i hi
  have g' := f' i hi
  rcases lt_or_ge i l with e|e
  · have no (j : N) : l+j ≠ i := (e.trans_le (le_add_of_nonneg_right (w.nn j))).ne'
    simp [Join,e,no] at g g'
    exact g'.trans ((dataEq w h' h i e).trans g.symm)
  · obtain ⟨j,rfl⟩ := w.diff e
    have hj : j < m := lt_of_add_lt_add_left hi
    simp [Join,e.not_gt] at g g'
    exact g'.trans ((dataEq w k' k j hj).trans g.symm)

theorem unchanged {l b d u i x y} (h : Pack w false l b d u) (hi : l ≤ i)
    (g : Replace w u i x y) : y = u := by
  obtain ⟨m,B,Q,H,a,c,f,p⟩ := g
  obtain rfl := lenEq w h H
  apply (eqPack w p H).mpr
  intro j hj
  simpa [Edit,(hj.trans_le hi).ne] using f j hj

theorem strings : Expected.strings := by
  refine ⟨lenGraph,lookupGraph,binaryGraph replaceP (by decide) (by decide) ?_,
    binaryGraph concatP (by decide) (by decide) ?_,prove _ ?_⟩
  · intro W r
    simpa [Tot,Un,sReplace] using replaceTot W (r 0) (r 7) (r 10)
  · intro W r
    simpa [Tot,Un,sConcat] using concatTot W (r 0) (r 7)
  · intro W r
    simp only [sImp,sLe,sEq,ev,sReplace,
      sPack _ _ _ 5 1 2 0 (by decide) (by decide) (by decide) (by decide)]
    exact unchanged W

end
end PC2D1.FND05.D03
