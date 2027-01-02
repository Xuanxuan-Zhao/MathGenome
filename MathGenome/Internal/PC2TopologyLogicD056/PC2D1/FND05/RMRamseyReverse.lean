import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRamseyReverse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTables
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RamseyReverse
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (zero succ)
open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
local notation "D" => Derives RCA0
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num
def M (u : Nat) (x : N) := w.holds (.mem (rep w x) u)
theorem sm (r : Env w) (t : Tm) (u : Nat) : S w r (.mem t u) ↔ M w u (E w r t) := by
  let s := t.subst (rep w ∘ r)
  exact congSat w (.mem (v 0) u) (fun _ => s) (fun _ => rep w (w.val s)) (by simp)
def G (u : Nat) (x y : N) := M w u (pairN w x y)
theorem sg (r : Env w) (u : Nat) (x y : Tm) :
    S w r (graphAt u x y) ↔ G w u (E w r x) (E w r y) := by
  simp only [graphAt,pairMem,sm,ep,G]

theorem boundFirst (r : Env w) (a : N) :
    ∃ b : N, ∀ y, y < a → (∃ i, G w 0 i y) → ∃ i, i < b ∧ G w 0 i y := by
  have h := sound w (update r 2 a) (RMTables.tables 2 0 [1] (graphAt 0 (v 1) (v 0))
    (by refine ⟨by decide, by simp, ?_⟩; decide) (.mem ..))
  simp only [RMTables.table,sEx,sAnd,sLoop _ _ 0 2 _ (by decide),sImp,
    RMTables.limited,List.foldr_cons,List.foldr_nil,sg,ev,update_self
    ] at h
  obtain ⟨b,l,d,e,_,_,p⟩ := h
  refine ⟨b,?_⟩
  intro y hy h
  have t := (p y (by simpa using hy)).2
  change _ → S w _ (.ex 1 (.conj (lt (v 1) (v 3)) _)) at t
  simp [sEx,sAnd,sLt,sg] at t
  obtain ⟨i,hi⟩ := h; exact t i hi


def test := boundedEx true 6 (v 3) (.conj (le (v 2) (v 6))
  (boundedEx true 7 (v 1) (graphAt 0 (v 6) (v 7))))
def paint := boundedEx false 1 (v 0) (boundedEx false 2 (v 0)
  (boundedEx false 3 (v 0) (boundedEx false 4 (v 0) (boundedEx false 5 (v 0)
    (.conj (.equal (v 0) (pair tuple (v 5)))
      (.conj (.imp test (.equal (v 5) one)) (.imp test.neg (.equal (v 5) zero))))))))
def painted := Formula.all 0 (.iff (.mem (v 0) 1) paint)

theorem paintD : Delta0 paint := by
  have h : Delta0 test := .ex true _ _ (by decide)
    (dc (.cmp false ..) (.ex true _ _ (by decide) (.mem ..)))
  exact .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (.ex false _ _ (by decide) (.ex false _ _ (by decide)
      (.ex false _ _ (by decide) (dc (.equal ..)
        (dc (.imp h (.equal ..)) (.imp (.neg h) (.equal ..))))))))

def Detect (a b c : N) := ∃ i, i < c ∧ b ≤ i ∧ ∃ y, y < a ∧ G w 0 i y
def Shade (a b c j : N) := (Detect w a b c → j = 1) ∧ (¬ Detect w a b c → j = 0)
def codeT (a b c t : N) := pairN w a (pairN w b (pairN w c t))
theorem st (r : Env w) : S w r test ↔ Detect w (r 1) (r 2) (r 3) := by
  change S w r (.ex 6 (.conj (lt (v 6) (v 3)) (.conj (le (v 2) (v 6))
    (.ex 7 (.conj (lt (v 7) (v 1)) (graphAt 0 (v 6) (v 7))))))) ↔ _
  simp [sEx,sAnd,sLt,sLe,sg,Detect]

theorem sp (r : Env w) (h : S w r painted) (a b c t j : N) :
    G w 1 (codeT w a b c t) j ↔ Shade w a b c j := by
  have H := (sIff ..).mp ((sAll ..).mp h (pairN w (codeT w a b c t) j))
  simp [sm,paint,sBound _ _ 1 0 _ (by decide),sBound _ _ 2 0 _ (by decide),
    sBound _ _ 3 0 _ (by decide),sBound _ _ 4 0 _ (by decide),sBound _ _ 5 0 _ (by decide),
    sAnd,sEq,ep,tuple,sImp,sNeg,st] at H
  unfold G
  rw [H]
  constructor
  · rintro ⟨x,_,y,_,z,_,u,_,i,_,e,s⟩
    have e1 := pInj w e
    unfold codeT at e1
    have e2 := pInj w e1.1
    have e3 := pInj w e2.2
    have e4 := pInj w e3.2
    rw [e2.1,e3.1,e4.1,e1.2]
    exact s
  · intro s
    obtain ⟨l,q⟩ := pBound w (codeT w a b c t) j
    obtain ⟨A,B⟩ := pBound w a (pairN w b (pairN w c t))
    obtain ⟨C,D'⟩ := pBound w b (pairN w c t)
    obtain ⟨U,V⟩ := pBound w c t
    exact ⟨a,A.trans l,b,C.trans (B.trans l),c,U.trans (D'.trans (B.trans l)),
      t,V.trans (D'.trans (B.trans l)),j,q,rfl,s⟩


theorem colorOK (n k : Nat) : D (.imp painted (coloring n k)) := by
  apply prove
  intro W r
  rw [sImp]
  intro h
  simp [coloring,onTuples,sAll,sImp,sLt,sEq,sEx,sAnd,sg,tuple,ep,num]
  intro a b c t _ _ _
  have u := sp W r h a b c t
  have pos := add_pos_of_nonneg_of_pos (W.nn (E W (update (update (update (update
    (update r 1 a) 2 b) 3 c) 4 t) 5 1) (num k))) zero_lt_one
  by_cases d : Detect W a b c
  · refine ⟨1,by simpa using add_lt_add_left pos 1,(u 1).mpr ⟨fun _ => rfl,fun f => (f d).elim⟩,
      fun j hj => ((u j).mp hj).1 d⟩
  · refine ⟨0,add_pos_of_nonneg_of_pos (W.nn _) zero_lt_one,
      (u 0).mpr ⟨fun f => (d f).elim,fun _ => rfl⟩,fun j hj => ((u j).mp hj).2 d⟩

def Unbd := ∀ x : N, ∃ y, x < y ∧ M w 2 y
theorem extendTail (h : Unbd w) (n i : Nat) (a : N) :
    ∃ t : N, ∀ r : Env w, r i = a → r (i+1) = t → S w r (tail true n i) := by
  induction n generalizing i a with
  | zero => exact ⟨0,fun r _ ht => by simp [tail,sEq,ht]⟩
  | succ n ih =>
    obtain ⟨b,ab,hb⟩ := h a
    obtain ⟨u,hu⟩ := ih (i+2) b
    refine ⟨pairN w b u,?_⟩
    intro r ha ht
    rw [tail,sEx]
    refine ⟨b,(sEx ..).mpr ⟨u,?_⟩⟩
    simp only [sAnd,sEq,sLt,ep,ev,ite_true,sm]
    refine ⟨?_,?_,?_,hu _ ?_ ?_⟩ <;> simp [ha,ht,ab,hb,update_of_ne (show i ≠ i+2 by omega),
      update_of_ne (show i ≠ i+3 by omega)]

def MonoColor (j : N) := ∀ a b c : N, a < b → b < c →
  M w 2 a → M w 2 b → M w 2 c → Shade w a b c j

theorem mono (r : Env w) (n : Nat) (p : S w r painted) (s : S w r (solution n)) :
    Unbd w ∧ ∃ j, MonoColor w j := by
  simp [solution,onTuples,sAnd,sAll,sEx,sLt,sm,sImp,sg,tuple,ep] at s
  obtain ⟨h,j,hj⟩ := s
  refine ⟨h,j,?_⟩
  intro a b c ab bc ha hb hc
  obtain ⟨t,ht⟩ := extendTail w h n 3 c
  exact (sp w r p a b c t j).mp (hj a b c t ab bc ha hb hc (ht _ (by simp) (by simp)))


theorem onlyZero (r : Env w) (inj : S w r injection) (h : Unbd w)
    (j : N) (hj : MonoColor w j) : j = 0 := by
  have e := ((sAnd ..).mp inj).2
  simp [sAll,sImp,sg,sEq] at e
  obtain ⟨a,_,ha⟩ := h 0
  obtain ⟨u,hu⟩ := boundFirst w r a
  obtain ⟨b,l,hb⟩ := h (max a u)
  obtain ⟨c,bc,hc⟩ := h b
  apply (hj a b c (lt_of_le_of_lt (le_max_left ..) l) bc ha hb hc).2
  rintro ⟨i,_,bi,y,ya,g⟩
  obtain ⟨m,mu,gm⟩ := hu y ya ⟨i,g⟩
  exact (mu.trans_le ((le_max_right a u).trans (l.le.trans bi))).ne (e m i y gm g)

def absent := Formula.ex 2 (.ex 3 (.conj (lt (v 0) (v 2))
  (.conj (lt (v 2) (v 3)) (.conj (.mem (v 2) 2) (.conj (.mem (v 3) 2)
    (boundedAll true 1 (v 3) (graphAt 0 (v 1) (v 0)).neg))))))

theorem decision (n : Nat) : D (.imp (solution n) (.imp painted (.imp injection
    (.all 0 (.iff hit absent.neg))))) := by
  apply prove
  intro W r
  simp only [sImp]
  intro s p inj
  obtain ⟨h,j,hj⟩ := mono W r n p s
  have z := onlyZero W r inj h j hj
  subst j
  simp only [sAll,sIff,sNeg]
  intro x
  simp [hit,absent,sEx,sAnd,sLt,sg,sm,sLoop _ _ 1 3 _ (by decide),sNeg,
    -not_forall,-not_exists]
  constructor
  · rintro ⟨i,g⟩ ⟨a,xa,b,ab,ha,hb,miss⟩
    by_cases l : i < b
    · exact miss i l g
    obtain ⟨c,ic,hc⟩ := h i
    exact zero_ne_one ((hj a b c ab ((le_of_not_gt l).trans_lt ic) ha hb hc).1
      ⟨i,ic,le_of_not_gt l,x,xa,g⟩)
  · intro k
    by_contra bad
    obtain ⟨a,xa,ha⟩ := h x
    obtain ⟨b,ab,hb⟩ := h a
    exact k ⟨a,xa,b,ab,ha,hb,fun i _ g => bad ⟨i,g⟩⟩

theorem comprehendRange : D (.imp (.all 0 (.iff hit absent.neg)) (.exSet 3 rangeBody)) := by
  have hp : Sigma1 hit := sx _ (sd (.mem ..))
  have hq : Sigma1 absent := sx _ (sx _ (sd (dc (.cmp true ..)
    (dc (.cmp true ..) (dc (.mem ..) (dc (.mem ..) (dl (by decide) (.neg (.mem ..)))))))))
  have m : deltaInstance 0 3 hit absent ∈ RCA0 :=
    Or.inr ⟨0,3,hit,absent,hp,hq,by decide,by decide,rfl⟩
  exact RMLogic.specializeClosure ⟨.premise _ m⟩

theorem makePaint : D (.exSet 1 painted) := by
  have m : deltaInstance 0 1 paint paint.neg ∈ RCA0 :=
    Or.inr ⟨0,1,paint,paint.neg,sd paintD,sd (.neg paintD),by decide,by decide,rfl⟩
  refine mp (a := .all 0 (.iff paint paint.neg.neg))
    (RMLogic.specializeClosure ⟨.premise _ m⟩) ?_
  apply prove
  intro W r
  simp [sAll,sIff,sNeg]

theorem removeSet {a b : Formula} (i : Nat) (hi : i ∉ b.fs) (h : D (.imp a b)) :
    D (.imp (.exSet i a) b) := by
  have k : D (.imp b.neg (.allSet i a.neg)) :=
    ⟨.mp (.distSet i b.neg a.neg hi) (.genSet i (contraposeD h).some)⟩
  apply complete
  intro W
  rw [W.imp,Formula.exSet,W.neg]
  exact fun hn => Classical.byContradiction fun nb => hn (W.elim k ((W.neg b).mpr nb))


theorem ltFree (s t : Tm) : (lt s t).fs = ∅ := by
  have aux (a : Arithmetic.Fm []) : (ofArithmetic a).fs = ∅ := by
    induction a with
    | atom r _ => exact Fin.elim0 r.val
    | _ => simp_all [ofArithmetic,Formula.fs]
  exact aux _

theorem freshRamsey (n k : Nat) : 0 ∉ (ramsey n k).fs := by
  have ht (b : Bool) (m i : Nat) : 0 ∉ (tail b m i).fs := by
    induction m generalizing i with
    | zero => simp [tail,Formula.fs]
    | succ m ih => cases b <;> simp [tail,Formula.fs,Formula.ex,Formula.conj,ltFree,ih]
  simp [ramsey,coloring,solution,onTuples,Formula.exSet,Formula.ex,Formula.conj,
    graphAt,pairMem,Formula.fs,ltFree,ht]

theorem reverse : Expected.reverse := by
  intro n k
  let B := Formula.imp injection (.exSet 3 rangeBody)
  have step : D (.imp (.exSet 2 (solution n)) (.imp painted B)) := by
    apply removeSet 2 (by unfold B; decide)
    apply complete
    intro W
    simp only [B,W.imp]
    intro s p i
    exact W.elim comprehendRange ((W.imp ..).mp (W.elim₂ (decision n) s p) i)
  have inst : D (.imp (ramsey n k) (.imp (coloring n k) (.exSet 2 (solution n)))) := by
    refine ⟨.instSet 1 _ 1 _ ?_⟩
    simp [Formula.instSet,updateId,unchanged,Formula.Alpha]
  have main : D (.imp (ramsey n k) B) := by
    have aux : D (.imp (.exSet 1 painted) (.imp (ramsey n k) B)) := by
      apply removeSet 1
      · simp only [Formula.fs,Finset.mem_union,not_or]
        exact ⟨by simp [ramsey,Formula.fs],by unfold B; decide⟩
      apply complete
      intro W
      rw [W.imp,W.imp]
      intro p rt
      exact W.elim₂ step (W.elim₂ inst rt (W.elim (colorOK n k) p)) p
    exact mp aux makePaint
  exact ⟨.mp (.distSet 0 (ramsey n k) B (freshRamsey n k)) (.genSet 0 main.some)⟩

end
end PC2D1.FND05.RamseyReverse
