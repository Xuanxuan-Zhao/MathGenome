import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntaxCore
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01

namespace PC2D1.FND05.RMSyntax
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function
open Arithmetic (zero succ add)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num
local notation "R" => RMGraphs.entry w
local notation "P" => pairN w

open RMModelData (someNum every both either entails reads eq below negCode impCode
  allCode exCode equalityCode variableCode closureP trace)
theorem varE (r : Env w) (i : Nat) : E w r (.var i) = r i := ev ..

def initN := P (1+1+1+1+1+1) (P 0 (P (1+1+1) (P (P 0 0) (P 0 0))))
def andN (a b : N) := P (1+1+1+1) (P (1+1+1+1+1) (P a (P (1+1+1+1) b)))
def Fold (n b d y : N) :=
  Run w (fun z => z = initN w) (fun i x z => z = andN w x (R b d i)) n y

def foldF := foldP (v 0) (v 1) (v 2) (v 3) 5

theorem foldPos : Pos foldF :=
  .ex _ (.ex _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
    (.loop 7 0 (by decide) (.ex _ (.ex _ (.both (.basic (readD ..))
      (.both (.basic (readD ..)) (.basic (readD ..))))))))))

theorem foldRep (n b d y : N) : Fold w n b d y ↔
    ∃ r s, initN w = R r s 0 ∧ y = R r s n ∧
      ∀ i, i < n → andN w (R r s i) (R b d i) = R r s (i+1) := by
  constructor
  · rintro ⟨r,s,⟨a,g⟩,e⟩
    exact ⟨r,s,a.symm,e,fun i h => (g i h).symm⟩
  · rintro ⟨r,s,a,e,g⟩
    exact ⟨r,s,⟨a.symm,fun i h => (g i h).symm⟩,e⟩

theorem sFold (r : Env w) : S w r foldF ↔ Fold w (r 0) (r 1) (r 2) (r 3) := by
  simp [foldF,foldP,someNum,every,both,reads,RMModelData.below,entails,sEx,sAnd,sAll,sImp,
    sRead,sLt,truth,allCode,equalityCode,variableCode,conjunction,negCode,impCode,
    ep,ev,varE,Arithmetic.numeral,foldRep,initN,andN]

theorem foldTot (r : Env w) (n : N) : Tot w (Fold w n (r 1) (r 2)) := by
  constructor
  · refine D03.ind w r 0 (.ex 3 foldPos) (fun i => ∃ y, Fold w i (r 1) (r 2) y)
      ?_ (startRun w _ _ ⟨_,rfl⟩) (nextRun w _ _ (fun _ _ => ⟨_,rfl⟩)) n
    intro i
    simp [sEx,sFold]
  · rintro _ ⟨b,d,h,rfl⟩ _ ⟨u,t,g,rfl⟩
    exact agreeTrace w _ _ (fun _ e _ f => f.trans e.symm)
      (fun _ _ _ e _ f => f.trans e.symm) g h le_rfl

theorem Core.folds : Expected.folds := by
  apply prove
  intro W r
  change S W r (.ex 3 (.conj (foldP (v 0) (v 1) (v 2) (v 3) 4)
    (.all 4 (.imp (foldP (v 0) (v 1) (v 2) (v 4) 5) (.equal (v 4) (v 3))))))
  obtain ⟨⟨y,h⟩,u⟩ := foldTot W r (r 0)
  simp only [sEx,sAnd,sAll,sImp,sEq,ev]
  refine ⟨y,?_,?_⟩
  · simpa [foldP,someNum,every,both,reads,RMModelData.below,entails,sEx,sAnd,sAll,sImp,sEq,
    sRead,sLt,truth,allCode,equalityCode,variableCode,conjunction,negCode,impCode,
    ep,ev,varE,Arithmetic.numeral,and_assoc,foldRep,initN,andN] using h
  · intro z
    simpa [foldP,someNum,every,both,reads,RMModelData.below,entails,sEx,sAnd,sAll,sImp,sRead,sLt,truth,allCode,equalityCode,variableCode,conjunction,negCode,impCode,ep,ev,varE,Arithmetic.numeral,and_assoc,foldRep,initN,andN] using u y h z


def bindN (e : Bool) (i u : N) :=
  let neg := fun x => P (1+1+1+1) x
  let univ := fun x => P (1+1+1+1+1+1) (P i x)
  if e then neg (univ (neg u)) else univ u

def Lines (e : Bool) (k a b d l : N) :=
  ∀ j, j < l+1 → R b d j = P k a ∨
    ∃ i u, (∃ t, t < j ∧ P (i+1) u = R b d t) ∧ R b d j = P i (bindN w e i u)

def Reach (e : Bool) (k a i u : N) :=
  ∃ b d l, P i u = R b d l ∧ Lines w e k a b d l

def bindF (e : Bool) (i u : Tm) := if e then exCode i u else allCode i u
def reachF (e : Bool) :=
  Formula.ex 5 (.ex 6 (.ex 7 (.conj
    (read (v 5) (v 6) (v 7) (pair (v 3) (v 4)))
    (.ex 8 (.conj (.equal (v 8) (succ (v 7)))
      (boundedAll true 9 (v 8) (.ex 10 (.conj (read (v 5) (v 6) (v 9) (v 10))
        (.disj (.equal (v 10) (pair (v 0) (v 1)))
          (.ex 11 (.ex 12 (.conj
            (.ex 13 (.conj (lt (v 13) (v 9))
              (read (v 5) (v 6) (v 13) (pair (succ (v 11)) (v 12)))))
            (.equal (v 10) (pair (v 11) (bindF e (v 11) (v 12))))))))))))))))

theorem reachPos (e) : Pos (reachF e) := by
  exact .ex _ (.ex _ (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (.equal ..))
    (.loop 9 8 (by decide) (.ex _ (.both (.basic (readD ..)) (.either (.basic (.equal ..))
      (.ex _ (.ex _ (.both (.ex _ (.both (.basic (.cmp true ..)) (.basic (readD ..))))
        (.basic (.equal ..))))))))))))))

theorem eBind (r : Env w) (e i u) :
    E w r (bindF e i u) = bindN w e (E w r i) (E w r u) := by
  cases e <;> simp [bindF,bindN,negCode,exCode,allCode,Arithmetic.numeral,ep]

theorem sReach (r : Env w) (e) :
    S w r (reachF e) ↔ Reach w e (r 0) (r 1) (r 3) (r 4) := by
  simp [reachF,sEx,sAnd,sOr,sEq,sRead,sLt,sLoop _ _ 9 8 _ (by decide),ep,eBind,Reach,Lines]

def progressF (e : Bool) :=
  Formula.disj (lt (v 0) (v 2)) (.ex 3 (.ex 4
    (.conj (.equal (add (v 3) (v 2)) (v 0)) (reachF e))))

theorem reachZero (e : Bool) (k a : N) : ∃ u, Reach w e k a 0 u := by
  let r : Env w := update (update (fun _ => 0) 0 k) 1 a
  have hp : Pos (progressF e) := .either (.basic (.cmp true ..))
    (.ex _ (.ex _ (.both (.basic (.equal ..)) (reachPos e))))
  suffices k < k ∨ ∃ i u, i + k = k ∧ Reach w e k a i u by
    obtain ⟨i,u,h,g⟩ := this.resolve_left (lt_irrefl _)
    have hi : i = 0 := add_right_cancel (h.trans (zero_add k).symm)
    exact ⟨u,hi ▸ g⟩
  refine D03.ind w r 2 hp (fun n => k < n ∨ ∃ i u, i+n=k ∧ Reach w e k a i u) ?_ ?_ ?_ k
  · intro n
    simp [progressF,sOr,sLt,sEx,sAnd,sEq,D03.ea,sReach,r]
  · obtain ⟨b,d,_,h⟩ := push w 0 0 0 (P k a)
    refine Or.inr ⟨k,a,add_zero _,b,d,0,h.symm,?_⟩
    intro j hj
    have := le_antisymm ((RMTables.ltNext).mp hj) (w.nn j)
    exact Or.inl (this.symm ▸ h)
  · intro n ih
    by_cases h : k < n+1
    · exact Or.inl h
    have hn := (w.discrete ..).mp (le_of_not_gt h)
    obtain ⟨i,u,g,b,d,l,t,p⟩ := ih.resolve_left hn.not_gt
    have hi : 0 < i := by
      rw [← g,← zero_add n] at hn
      simpa using hn
    obtain ⟨j,hj⟩ := w.diff (w.oneLe hi)
    rw [add_comm] at hj
    subst i
    obtain ⟨B,D,hB,hD⟩ := push w b d (l+1) (P j (bindN w e j u))
    refine Or.inr ⟨j,bindN w e j u,by rw [← g,add_assoc,add_comm (1:N)],B,D,l+1,hD.symm,?_⟩
    intro m hm
    rcases RMGraphs.below w hm with q|rfl
    · rw [hB m q]
      rcases p m q with v'|⟨x,y,⟨z,hz,hx⟩,hy⟩
      · exact Or.inl v'
      exact Or.inr ⟨x,y,⟨z,hz,by rw [hB z (hz.trans q),hx]⟩,hy⟩
    · have hl := (w.discrete l (l+1)).mp le_rfl
      exact Or.inr ⟨j,u,⟨l,hl,t.trans (hB l hl).symm⟩,hD⟩


def Comparison (k b d l B D m n : N) :=
  ∀ i, i < n → ∀ j, j < n → l < i ∨ m < j ∨
    ∃ x y u z, P x u = R b d i ∧ P y z = R B D j ∧
      x ≤ k ∧ y ≤ k ∧ (x = y → u = z)

def compareF :=
  boundedAll true 8 (v 7) (boundedAll true 9 (v 7)
    (.disj (lt (v 3) (v 8)) (.disj (lt (v 6) (v 9))
      (.ex 10 (.ex 11 (.ex 12 (.ex 13
        (.conj (read (v 1) (v 2) (v 8) (pair (v 10) (v 12)))
        (.conj (read (v 4) (v 5) (v 9) (pair (v 11) (v 13)))
        (.conj (le (v 10) (v 0)) (.conj (le (v 11) (v 0))
          (.imp (.equal (v 10) (v 11)) (.equal (v 12) (v 13))))))))))))))

theorem comparePos : Pos compareF :=
  .loop 8 7 (by decide) (.loop 9 7 (by decide)
    (.either (.basic (.cmp true ..)) (.either (.basic (.cmp true ..))
      (.ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (readD ..)) (.both (.basic (readD ..))
      (.both (.basic (.cmp false ..)) (.both (.basic (.cmp false ..))
        (.basic (.imp (.equal ..) (.equal ..))))))))))))))

theorem compareLines {e k a b d l B D m} (p : Lines w e k a b d l)
    (q : Lines w e k a B D m) (n : N) : Comparison w k b d l B D m n := by
  let r : Env w := fun i => match i with
    | 0 => k | 1 => b | 2 => d | 3 => l | 4 => B | 5 => D | _ => m
  refine D03.ind w r 7 comparePos (Comparison w k b d l B D m) ?_
    (fun i hi => ((w.nn i).not_gt hi).elim) ?_ n
  · intro t
    simp [compareF,sLoop _ _ 8 7 _ (by decide),sLoop _ _ 9 7 _ (by decide),
      sOr,sLt,sLe,sAnd,sEx,sImp,sEq,sRead,ep,r,Comparison]
  intro t ih i hi j hj
  by_cases il : l < i
  · exact Or.inl il
  by_cases jm : m < j
  · exact Or.inr (Or.inl jm)
  have il' := le_of_not_gt il
  have jm' := le_of_not_gt jm
  have prev (s h : N) (si : s < i) (hj' : h < j) :=
    (((ih s (si.trans_le (RMTables.ltNext.mp hi)) h (hj'.trans_le (RMTables.ltNext.mp hj))).resolve_left
      (si.trans_le il').not_gt).resolve_left (hj'.trans_le jm').not_gt)
  refine Or.inr (Or.inr ?_)
  rcases p i (RMTables.ltNext.mpr il') with pi|⟨x,u,⟨s,si,su⟩,pi⟩ <;>
    rcases q j (RMTables.ltNext.mpr jm') with qj|⟨y,z,⟨h,hj',hz⟩,qj⟩
  · exact ⟨k,k,a,a,pi.symm,qj.symm,le_rfl,le_rfl,fun _ => rfl⟩
  · have ht := hj'.trans_le (RMTables.ltNext.mp hj)
    obtain ⟨_,y',_,_,_,hy,_,hk,_⟩ :=
      ((ih 0 (lt_of_le_of_lt (w.nn h) ht) h ht).resolve_left (w.nn l).not_gt).resolve_left
        (hj'.trans_le jm').not_gt
    have hyk := (w.discrete y k).mp ((pInj w (hz.trans hy.symm)).1.symm ▸ hk : y+1 ≤ k)
    exact ⟨k,y,a,_,pi.symm,qj.symm,le_rfl,hyk.le,fun f => (hyk.ne' f).elim⟩
  · have st := si.trans_le (RMTables.ltNext.mp hi)
    obtain ⟨x',_,_,_,hx,_,hk,_,_⟩ :=
      ((ih s st 0 (lt_of_le_of_lt (w.nn s) st)).resolve_left (si.trans_le il').not_gt).resolve_left
        (w.nn m).not_gt
    have hxk := (w.discrete x k).mp ((pInj w (su.trans hx.symm)).1.symm ▸ hk : x+1 ≤ k)
    exact ⟨x,k,_,a,pi.symm,qj.symm,hxk.le,le_rfl,fun f => (hxk.ne f).elim⟩
  · obtain ⟨x',y',u',z',hx,hy,hk,gk,hg⟩ := prev s h si hj'
    obtain ⟨rfl,rfl⟩ := pInj w (su.trans hx.symm)
    obtain ⟨rfl,rfl⟩ := pInj w (hz.trans hy.symm)
    refine ⟨x,y,_,_,pi.symm,qj.symm,((w.discrete ..).mp hk).le,((w.discrete ..).mp gk).le,?_⟩
    rintro rfl
    rw [hg rfl]


theorem reachUnique {e k a i u z} (h : Reach w e k a i u) (g : Reach w e k a i z) :
    u = z := by
  obtain ⟨b,d,l,hu,p⟩ := h
  obtain ⟨B,D,m,hz,q⟩ := g
  have t := compareLines w p q (l+m+1) l
    (RMTables.ltNext.mpr (le_add_of_nonneg_right (w.nn m))) m
    (RMTables.ltNext.mpr (le_add_of_nonneg_left (w.nn l)))
  obtain ⟨x,y,u',z',hx,hy,_,_,hg⟩ :=
    (t.resolve_left (lt_irrefl _)).resolve_left (lt_irrefl _)
  obtain ⟨rfl,rfl⟩ := pInj w (hu.trans hx.symm)
  obtain ⟨rfl,rfl⟩ := pInj w (hz.trans hy.symm)
  exact hg rfl

theorem Core.closures : Expected.closures := by
  intro e
  apply prove
  intro W r
  change S W r (.ex 2 (.conj (closureP e (v 0) (v 1) (v 2) 3)
    (.all 3 (.imp (closureP e (v 0) (v 1) (v 3) 4) (.equal (v 3) (v 2))))))
  simp only [sEx,sAnd,sAll,sImp,sEq,ev]
  obtain ⟨y,h⟩ := reachZero W e (r 0) (r 1)
  refine ⟨y,?_,?_⟩
  · cases e <;>
      simpa [closureP,trace,someNum,every,both,either,reads,RMModelData.below,entails,eq,
        sEx,sAnd,sAll,sImp,sOr,sRead,sLt,sEq,ep,varE,Reach,Lines,bindN,
        negCode,allCode,exCode,Arithmetic.numeral] using h
  · intro z hz
    apply reachUnique W _ h
    cases e <;>
      simpa [closureP,trace,someNum,every,both,either,reads,RMModelData.below,entails,eq,
        sEx,sAnd,sAll,sImp,sOr,sRead,sLt,sEq,ep,varE,Reach,Lines,bindN,
        negCode,allCode,exCode,Arithmetic.numeral] using hz


/-- In a Henkin world membership is extensional in the number term. -/
def memberN (T : Nat) (x : N) := w.holds (.mem (rep w x) T)

theorem sMember (r : Env w) (t : Tm) (T : Nat) :
    S w r (.mem t T) ↔ memberN w T (E w r t) := by
  let u := t.subst (rep w ∘ r)
  have h (x : Tm) : w.Sat (update v 0 x) (.mem (v 0) T) ↔ w.holds (.mem x T) := by
    change w.holds (.mem (update v 0 x 0) T) ↔ _
    rw [update_self]
  change w.holds (.mem u T) ↔ w.holds (.mem (rep w (w.val u)) T)
  rw [← h,← h (rep w _)]
  apply congSat
  intro i _
  by_cases e : i = 0 <;> simp [e]

def impN (a b : N) := P (1+1+1+1+1) (P a b)
def forces (T : Nat) (n a b : N) :=
  ∃ c, Reach w false n (impN w a b) 0 c ∧ memberN w T c

/-- Slots 14,15 hold the record, 16 the target, 17,18 the interval.
The only unbounded search in the certificate is for a closure trace
and its output, tested against T. -/
def propagationF (T : Nat) :=
  Formula.disj (lt (v 0) (v 17)) (.disj (lt (v 18) (v 0))
    (.ex 19 (.conj (read (v 14) (v 15) (v 0) (v 19))
      (.ex 1 (.conj (.equal (v 1) (impCode (v 19) (v 16)))
        (.ex 3 (.conj (.equal (v 3) zero)
          (.ex 4 (.conj (reachF false) (.mem (v 4) T))))))))))

theorem propagationPos (T) : Pos (propagationF T) :=
  .either (.basic (.cmp true ..)) (.either (.basic (.cmp true ..))
    (.ex _ (.both (.basic (readD ..))
      (.ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..))
        (.ex _ (.both (reachPos _) (.basic (.mem ..)))))))))))

theorem sPropagation (r : Env w) (T) :
    S w r (propagationF T) ↔ r 0 < r 17 ∨ r 18 < r 0 ∨
      forces w T (r 0) (R (r 14) (r 15) (r 0)) (r 16) := by
  simp [propagationF,sOr,sLt,sAnd,sEx,sEq,sRead,sReach,sMember,forces,
    impCode,ep,Arithmetic.numeral,impN]

theorem propagate (T : Nat) (i n b d a : N) (hin : i ≤ n)
    (base : forces w T i (R b d i) a)
    (step : ∀ j, i ≤ j → j < n → forces w T j (R b d j) a →
        forces w T (j+1) (R b d (j+1)) a) : forces w T n (R b d n) a := by
  let r : Env w := fun j => match j with
    | 14 => b | 15 => d | 16 => a | 17 => i | _ => n
  let goal := fun j => j < i ∨ n < j ∨ forces w T j (R b d j) a
  suffices goal n from (this.resolve_left hin.not_gt).resolve_left (lt_irrefl _)
  refine D03.ind w r 0 (propagationPos T) goal ?_ ?_ ?_ n
  · intro j
    simp [sPropagation,goal,r]
  · rcases (w.nn i).eq_or_lt with h|h
    · exact Or.inr (Or.inr (h.symm ▸ base))
    exact Or.inl h
  intro j ih
  rcases lt_trichotomy (j+1) i with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr (h.symm ▸ base))
  by_cases hn : n < j+1
  · exact Or.inr (Or.inl hn)
  have ij := RMTables.ltNext.mp h
  have jn := (w.discrete ..).mp (le_of_not_gt hn)
  exact Or.inr (Or.inr (step j ij jn ((ih.resolve_left ij.not_gt).resolve_left jn.not_gt)))


open RMModelData (impliesP belongs has)
def certified (T : Nat) (j : Tm) :=
  someNum fun x => both (reads (v 0) (v 1) j x) (impliesP T j x (v 2))

/-- Internal induction for entailment from a moving commitment to a
fixed formula. No validity or isolation test occurs in the invariant. -/
def certificateInduction (T : Nat) :=
  Formula.imp (le (v 3) (v 4)) (.imp (certified T (v 3) 6)
    (.imp (.all 5 (.imp (le (v 3) (v 5)) (.imp (lt (v 5) (v 4))
      (.imp (certified T (v 5) 6) (certified T (succ (v 5)) 6)))))
      (certified T (v 4) 6)))

theorem certificateInductionD (T : Nat) : Derives RCA0 (certificateInduction T) := by
  apply prove
  intro W r
  have cert (s : Env W) (j : Tm) (x : W.Num)
      (hj : ∀ s' : Env W, (∀ i, i < 6 → s' i = s i) → E W s' j = x) :
      S W s (certified T j 6) ↔ forces W T x
        (RMGraphs.entry W (s 0) (s 1) x) (s 2) := by
    have hj' (y) : E W (update s 6 y) j = x :=
      hj _ (fun i hi => update_of_ne hi.ne _ _)
    simp (disch := first | decide | (intro i hi; simp [update_apply]; split_ifs <;> first | rfl | omega))
      [certified,impliesP,belongs,has,closureP,trace,someNum,every,both,either,
       reads,RMModelData.below,entails,eq,sEx,sAnd,sAll,sImp,sOr,sRead,sLt,sEq,
       ep,varE,forces,Reach,Lines,bindN,impN,impCode,allCode,Arithmetic.numeral,sMember,hj',hj]
  simp only [certificateInduction,sImp,sAll,sLe,sLt,ev]
  intro hn h g
  rw [cert r (v 3) (r 3) (fun s hs => (ev W s 3).trans (hs 3 (by decide)))] at h
  rw [cert r (v 4) (r 4) (fun s hs => (ev W s 4).trans (hs 4 (by decide)))]
  refine propagate W _ _ _ _ _ _ hn h ?_
  intro j ij jn
  specialize g j
  rw [cert (update r 5 j) (v 5) j (fun s hs => (ev W s 5).trans ((hs 5 (by decide)).trans (update_self ..))),
      cert (update r 5 j) (succ (v 5)) (j+1) (by
        intro s hs
        rw [es,ev,hs 5 (by decide),update_self])] at g
  simpa using g (by simpa using ij) (by simpa using jn)


/-- Induction through an arbitrary internally finite proof or syntax
record. Slot 0 is the judgment, slots 1 through 5 are scratch. -/
def prefixF (a : Formula) :=
  boundedAll true 1 (v 2) (.disj (le (v 3) (v 1))
    (.ex 0 (.conj (read (v 4) (v 5) (v 1) (v 0)) a)))

theorem prefixPos {a} (ha : Pos a) : Pos (prefixF a) :=
  .loop 1 2 (by decide) (.either (.basic (.cmp false ..))
    (.ex _ (.both (.basic (readD ..)) ha)))

theorem recordInduction (r : Env w) {a} (ha : Pos a) (fresh : omits a [1,2,3,4,5])
    (Q : N → Prop) (repQ : ∀ x, S w (update r 0 x) a ↔ Q x)
    (b d l : N) (step : ∀ i, i < l → (∀ j, j < i → Q (R b d j)) → Q (R b d i)) :
    ∀ j, j < l → Q (R b d j) := by
  let s := update (update (update r 3 l) 4 b) 5 d
  let Good := fun n => ∀ j, j < n → l ≤ j ∨ Q (R b d j)
  have repA (n j x) :
      S w (update (update (update s 2 n) 1 j) 0 x) a ↔ Q x := by
    refine Iff.trans ?_ (repQ x)
    apply congSat
    intro i h
    have k (u) (hu : u ∈ [1,2,3,4,5]) : i ≠ u := fun e => fresh u hu (e ▸ h)
    by_cases hi : i = 0
    · simp [hi]
    simp [s,hi,k 1 (by simp),k 2 (by simp),k 3 (by simp),k 4 (by simp),k 5 (by simp)]
  have H : Good l := by
    refine D03.ind w s 2 (prefixPos ha) Good ?_ ?_ ?_ l
    · intro n
      simp only [prefixF,sLoop _ _ 1 2 _ (by decide),sOr,sLe,sEx,sAnd,sRead,ev,repA]
      simp [s,Good]
    · exact fun j hj => ((w.nn j).not_gt hj).elim
    intro n ih i hi
    rcases RMGraphs.below w hi with e|rfl
    · exact ih i e
    rcases le_or_gt l i with h|h
    · exact Or.inl h
    exact Or.inr (step i h fun j hj => (ih j hj).resolve_left (hj.trans h).not_ge)
  exact fun j hj => (H j hj).resolve_left hj.not_ge


/-- The earlier lines available when justifying line i. -/
def Before (b d i x : N) := ∃ j, j < i ∧ x = R b d j
abbrev Rule := (N → Prop) → N → Prop
def Record (f : Rule w) (b d l : N) :=
  ∀ i, i < l → f (Before w b d i) (R b d i)
def Recorded (f : Rule w) (x : N) :=
  ∃ b d l, x = R b d l ∧ Record w f b d (l+1)
def Persistent (f : Rule w) :=
  ∀ {p q : N → Prop}, (∀ x, p x → q x) → ∀ x, f p x → f q x

section Records
variable {w} {f : Rule w}

theorem Record.get {b d l : N} (a : Record w f b d l) {i} (hi : i < l) :
    Recorded w f (R b d i) :=
  ⟨b,d,i,rfl,fun j hj => a j (hj.trans_le ((w.discrete ..).mpr hi))⟩

theorem Recorded.casesLast {x : N} (mf : Persistent w f) (a : Recorded w f x) :
    f (Recorded w f) x := by
  obtain ⟨b,d,l,rfl,h⟩ := a
  have hl := (w.discrete l (l+1)).mp le_rfl
  refine mf ?_ _ (h l hl)
  rintro _ ⟨j,hj,rfl⟩
  exact h.get (hj.trans hl)

theorem Record.extend {b d l x : N} (mf : Persistent w f) (a : Record w f b d l)
    (step : f (Before w b d l) x) : Recorded w f x := by
  obtain ⟨B,D,keep,last⟩ := push w b d l x
  have sub (i) (hi : i ≤ l) (z) (h : Before w b d i z) : Before w B D i z := by
    obtain ⟨j,hj,rfl⟩ := h
    exact ⟨j,hj,(keep j (hj.trans_le hi)).symm⟩
  refine ⟨B,D,l,last.symm,?_⟩
  intro i hi
  rcases RMGraphs.below w hi with h|rfl
  · rw [keep i h]
    exact mf (sub i h.le) _ (a i h)
  rw [last]
  exact mf (sub _ le_rfl) _ step

/-- Concatenating two proofs preserves both sets of references.
In the right block each index j becomes l+j. -/
theorem Record.concat {b d l : N} (mf : Persistent w f) (a : Record w f b d l)
    {B D m} (c : Record w f B D m) :
    ∃ u t, Record w f u t (l+m) ∧
      (∀ i, i < l → R u t i = R b d i) ∧
      (∀ j, j < m → R u t (l+j) = R B D j) := by
  obtain ⟨_,u,t,h,_⟩ := D03.joinExists w b d l B D m
  have left (i) (hi : i < l) : R u t i = R b d i := by
    rcases h i (hi.trans_le (le_add_of_nonneg_right (w.nn m))) with p|⟨j,e,_⟩
    · exact p.2
    exact ((hi.trans_le (le_add_of_nonneg_right (w.nn j))).ne' e).elim
  have right (j) (hj : j < m) : R u t (l+j) = R B D j := by
    rcases h _ (add_lt_add_right hj l) with p|⟨k,e,g⟩
    · exact ((le_add_of_nonneg_right (w.nn j)).not_gt p.1).elim
    rw [add_left_cancel e] at g
    exact g
  refine ⟨u,t,?_,left,right⟩
  intro i hi
  rcases lt_or_ge i l with il|il
  · rw [left i il]
    refine mf ?_ _ (a i il)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,(left j (hj.trans il)).symm⟩
  obtain ⟨j,rfl⟩ := w.diff il
  have hj := lt_of_add_lt_add_left hi
  rw [right j hj]
  refine mf ?_ _ (c j hj)
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨l+k,add_lt_add_right hk l,(right k (hk.trans hj)).symm⟩

theorem Recorded.zero {x : N} (mf : Persistent w f) (step : ∀ p, f p x) : Recorded w f x :=
  Record.extend (b := 0) (d := 0) (l := 0) mf
    (fun i hi => ((w.nn i).not_gt hi).elim) (step _)

theorem Recorded.one {x y : N} (mf : Persistent w f) (a : Recorded w f x)
    (step : ∀ p : N → Prop, p x → f p y) : Recorded w f y := by
  obtain ⟨b,d,l,rfl,h⟩ := a
  exact h.extend mf (step _ ⟨l,(w.discrete ..).mp le_rfl,rfl⟩)

theorem Recorded.two {x y z : N} (mf : Persistent w f) (a : Recorded w f x) (c : Recorded w f y)
    (step : ∀ p : N → Prop, p x → p y → f p z) : Recorded w f z := by
  obtain ⟨b,d,l,rfl,h⟩ := a
  obtain ⟨B,D,m,rfl,g⟩ := c
  obtain ⟨u,t,H,left,right⟩ := h.concat mf g
  have hl := (w.discrete l (l+1)).mp le_rfl
  have hm := (w.discrete m (m+1)).mp le_rfl
  exact H.extend mf (step _
    ⟨l,hl.trans_le (le_add_of_nonneg_right (w.nn _)),(left l hl).symm⟩
    ⟨l+1+m,add_lt_add_right hm _,(right m hm).symm⟩)

end Records


open RMModelData (Pred no equiv)
namespace Bridge
set_option maxHeartbeats 90000

def Extends (r : Env w) (n : Nat) (s : Env w) (m : Nat) :=
  n ≤ m ∧ ∀ i, i < n → s i = r i
def Value (r : Env w) (n : Nat) (t : Tm) (x : N) :=
  ∀ s : Env w, (∀ i, i < n → s i = r i) → E w s t = x
def View (r : Env w) (n : Nat) (a : Pred) (Q : Prop) :=
  S w r (a n) ↔ Q
def Family (r : Env w) (n : Nat) (p : Tm → Pred) (Q : N → Prop) :=
  ∀ {s m}, Extends w r n s m → ∀ {t x}, Value w s m t x → View w s m (p t) (Q x)
def ModelsStep (r : Env w) (n : Nat) (f : (Tm → Pred) → Tm → Pred) (F : Rule w) :=
  ∀ {s m}, Extends w r n s m → ∀ {p Q}, Family w s m p Q →
    ∀ {t x}, Value w s m t x → View w s m (f p t) (F Q x)

variable {w} {r s u : Env w} {n m k : Nat} {t a b : Tm} {x y : World.Num w}
  {p q : Pred} {A B : Prop}

theorem Extends.refl : Extends w r n r n := ⟨le_rfl,fun _ _ => rfl⟩
theorem Extends.up (x : N) : Extends w r n (update r n x) (n+1) :=
  ⟨Nat.le_succ _,fun _ h => update_of_ne h.ne _ _⟩
theorem Extends.trans (h : Extends w r n s m) (g : Extends w s m u k) :
    Extends w r n u k :=
  ⟨h.1.trans g.1,fun i hi => (g.2 i (hi.trans_le h.1)).trans (h.2 i hi)⟩

theorem Value.atEnv (h : Value w r n t x) : E w r t = x := h r fun _ _ => rfl
theorem Value.lift (h : Value w r n t x) (e : Extends w r n s m) : Value w s m t x :=
  fun u g => h u fun i hi => (g i (hi.trans_le e.1)).trans (e.2 i hi)
theorem Value.up (h : Value w r n t x) (z : N) : Value w (update r n z) (n+1) t x :=
  h.lift (.up _)
theorem Value.var : Value w (update r n x) (n+1) (.var n) x :=
  fun s h => (varE w s n).trans ((h n (Nat.lt_succ_self _)).trans (update_self ..))
theorem Value.zero : Value w r n zero 0 := fun s _ => ez w s
theorem Value.succ (h : Value w r n t x) : Value w r n (Arithmetic.succ t) (x+1) :=
  fun s g => (es w s t).trans (congrArg (·+1) (h s g))
theorem Value.pair (h : Value w r n a x) (g : Value w r n b y) :
    Value w r n (RM.pair a b) (P x y) :=
  fun s e => (ep w s a b).trans (congrArg₂ (pairN w) (h s e) (g s e))

theorem exV {f : Tm → Pred} {Q : N → Prop}
    (h : ∀ z, View w (update r n z) (n+1) (f (.var n)) (Q z)) :
    View w r n (someNum f) (∃ z, Q z) :=
  (sEx w r n (f (.var n) (n+1))).trans (exists_congr h)
theorem allV {f : Tm → Pred} {Q : N → Prop}
    (h : ∀ z, View w (update r n z) (n+1) (f (.var n)) (Q z)) :
    View w r n (every f) (∀ z, Q z) :=
  (sAll w r n (f (.var n) (n+1))).trans (forall_congr' h)
theorem andV (h : View w r n p A) (g : View w r n q B) :
    View w r n (both p q) (A ∧ B) := (sAnd w r (p n) (q n)).trans (and_congr h g)
theorem orV (h : View w r n p A) (g : View w r n q B) :
    View w r n (either p q) (A ∨ B) := (sOr w r (p n) (q n)).trans (or_congr h g)
theorem impV (h : View w r n p A) (g : View w r n q B) :
    View w r n (entails p q) (A → B) := (sImp w r (p n) (q n)).trans (imp_congr h g)
theorem iffV (h : View w r n p A) (g : View w r n q B) :
    View w r n (equiv p q) (A ↔ B) := (sIff w r (p n) (q n)).trans (iff_congr h g)
theorem negV (h : View w r n p A) :
    View w r n (no p) (¬ A) := (sNeg w r (p n)).trans (not_congr h)
theorem eqV (h : Value w r n a x) (g : Value w r n b y) :
    View w r n (eq a b) (x = y) :=
  (sEq w r a b).trans (by rw [h.atEnv,g.atEnv])
theorem ltV (h : Value w r n a x) (g : Value w r n b y) :
    View w r n (RMModelData.below a b) (x < y) :=
  (sLt w r a b).trans (by rw [h.atEnv,g.atEnv])
theorem memV {T} (h : Value w r n a x) :
    View w r n (has T a) (memberN w T x) :=
  (sMember w r a T).trans (by rw [h.atEnv])
theorem readV {i j c v'} (h : Value w r n a x) (g : Value w r n b y)
    (l : Value w r n i j) (d : Value w r n c v') :
    View w r n (reads a b i c) (v' = R x y j) :=
  (sRead w r a b i c).trans (by rw [h.atEnv,g.atEnv,l.atEnv,d.atEnv])

theorem prevV {i j} (h : Value w r n a x) (g : Value w r n b y)
    (l : Value w r n i j) :
    Family w r n (fun c => someNum fun z =>
      both (RMModelData.below z i) (reads a b z c)) (Before w x y j) := by
  intro s m e c v' d
  unfold Before
  apply exV
  intro z
  exact andV (ltV .var ((l.lift e).up z))
    (readV ((h.lift e).up z) ((g.lift e).up z) .var (d.up z))


theorem traceV {f F} (h : ModelsStep w r n f F) (g : Value w r n t x) :
    View w r n (trace f t) (Recorded w F x) := by
  have e : Recorded w F x ↔ ∃ b d l, x = R b d l ∧
      ∀ i, i < l+1 → ∃ y, y = R b d i ∧ F (Before w b d i) y := by
    simp [Recorded,Record]
  refine Iff.trans ?_ e.symm
  change View w r n (trace f t) _
  unfold trace
  apply exV
  intro b
  apply exV
  intro d
  apply exV
  intro l
  apply andV (readV ((Value.var.up d).up l) (Value.var.up l) .var (((g.up b).up d).up l))
  apply allV
  intro i
  apply impV (ltV .var (Value.var.up i).succ)
  apply exV
  intro y
  apply andV (readV ((((Value.var.up d).up l).up i).up y)
    (((Value.var.up l).up i).up y) (Value.var.up y) .var)
  exact h (((((Extends.up b).trans (.up d)).trans (.up l)).trans (.up i)).trans (.up y))
    (prevV ((((Value.var.up d).up l).up i).up y)
      (((Value.var.up l).up i).up y) (Value.var.up y)) .var

variable (w)

def StackStep (target : Bool) (x : N) : Rule w := fun p q =>
  q = 0 ∨ ∃ i j u, q = P (P i j) u ∧ ¬ x = (if target then j else i) ∧ p u

def MatchStep (free : Bool) (x y : N) : Rule w := fun p q =>
  (if free then q = 0 else ¬ (0:N) = 0) ∨
  ∃ i j u, q = P (P i j) u ∧
    ((if free then ¬ (0:N) = 0 else x = i ∧ y = j) ∨ (¬ x = i ∧ ¬ y = j ∧ p u))

variable {w}
theorem stackPersistent (target : Bool) (x : N) : Persistent w (StackStep w target x) := by
  rintro p q h z (g|⟨i,j,u,e,a,b⟩)
  · exact Or.inl g
  exact Or.inr ⟨i,j,u,e,a,h _ b⟩

theorem matchPersistent (free : Bool) (x y : N) : Persistent w (MatchStep w free x y) := by
  rintro p q h z (g|⟨i,j,u,e,a|⟨b,c,d⟩⟩)
  · exact Or.inl g
  · exact Or.inr ⟨i,j,u,e,Or.inl a⟩
  exact Or.inr ⟨i,j,u,e,Or.inr ⟨b,c,h _ d⟩⟩

theorem absentV (target : Bool) (g : Value w r n a x) (v' : Value w r n t y) :
    View w r n (RMModelData.absent target t a) (Recorded w (StackStep w target x) y) := by
  unfold RMModelData.absent
  refine traceV ?_ v'
  intro s m e p Q h z u d
  unfold StackStep
  apply orV (eqV d .zero)
  apply exV
  intro i
  apply exV
  intro j
  apply exV
  intro l
  apply andV (eqV (((d.up i).up j).up l)
    (((Value.var.up j).up l).pair (Value.var.up l) |>.pair .var))
  refine andV (negV (eqV ((((g.lift e).up i).up j).up l) ?_)) ?_
  · cases target
    · exact (Value.var.up j).up l
    · exact Value.var.up l
  exact h (((Extends.up i).trans (.up j)).trans (.up l)) .var

theorem matchV {c z} (free : Bool) (v' : Value w r n c z)
    (g : Value w r n a x) (f : Value w r n b y) :
    View w r n (RMModelData.matchVar free c a b) (Recorded w (MatchStep w free x y) z) := by
  unfold RMModelData.matchVar
  refine traceV ?_ v'
  intro s m e p Q h t u d
  unfold MatchStep
  apply orV
  · cases free
    · exact negV (eqV .zero .zero)
    · exact eqV d .zero
  apply exV
  intro i
  apply exV
  intro j
  apply exV
  intro l
  apply andV (eqV (((d.up i).up j).up l)
    (((Value.var.up j).up l).pair (Value.var.up l) |>.pair .var))
  have gi := eqV ((((g.lift e).up i).up j).up l) ((Value.var.up j).up l)
  have fj := eqV ((((f.lift e).up i).up j).up l) (Value.var.up l)
  apply orV
  · cases free
    · exact andV gi fj
    · exact negV (eqV .zero .zero)
  exact andV (negV gi) (andV (negV fj)
    (h (((Extends.up i).trans (.up j)).trans (.up l)) .var))


variable (w)
def tag : Nat → N
  | 0 => 0
  | j+1 => tag j + 1
def nodeN (i j u z k : N) := P (P i j) (P (P u z) k)
def varN (i : N) := P 0 i
def appN (i j : N) := P 1 (P i j)
def atomN (i j : N) := P (tag w 2) (P i j)
def equalN (i j : N) := P (tag w 3) (P i j)
def negN (i : N) := P (tag w 4) i
def allN (i j : N) := P (tag w 6) (P i j)

variable {w}
theorem Value.one : Value w r n TwoSort.one 1 := fun s _ => eo w s
theorem Value.tag (i) : Value w r n (Arithmetic.numeral i) (Bridge.tag w i) := by
  induction i with
  | zero => exact .zero
  | succ i h => exact h.succ
theorem Value.node {c d e u' v' k'} (g : Value w r n a x) (h : Value w r n b y)
    (l : Value w r n c u') (m : Value w r n d v') (o : Value w r n e k') :
    Value w r n (RMModelData.node a b c d e) (nodeN w x y u' v' k') :=
  (g.pair h).pair ((l.pair m).pair o)
theorem Value.app (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (RMModelData.appCode a b) (appN w x y) :=
  Value.one.pair (g.pair h)
theorem Value.atom (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (RMModelData.atomCode a b) (atomN w x y) :=
  (Value.tag 2).pair (g.pair h)
theorem Value.equal (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (equalityCode a b) (equalN w x y) :=
  (Value.tag 3).pair (g.pair h)
theorem Value.neg (g : Value w r n a x) : Value w r n (negCode a) (negN w x) :=
  (Value.tag 4).pair g

theorem tagOne : tag w 1 = 1 := zero_add _
theorem Value.imp (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (impCode a b) (impN w x y) := by
  have H := (Value.tag 5).pair (g.pair h)
  simpa only [Bridge.tag,zero_add,impN,impCode,Arithmetic.numeral] using H
theorem Value.all (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (allCode a b) (allN w x y) :=
  (Value.tag 6).pair (g.pair h)
theorem Value.variableCode (g : Value w r n a x) :
    Value w r n (variableCode a) (varN w x) := Value.zero.pair g

theorem Family.lift {p' Q} (h : Family w r n p' Q) (e : Extends w r n s m) :
    Family w s m p' Q := fun g => h (e.trans g)

def SubData (r : Env w) (n : Nat) (sub : Option (Tm × Tm)) (σ : Option (N × N)) :=
  match sub, σ with
  | none, none => True
  | some (c,d), some (i,j) => Value w r n c i ∧ Value w r n d j
  | _, _ => False

theorem SubData.lift {sub σ} (h : SubData (w := w) r n sub σ) (e : Extends w r n s m) :
    SubData s m sub σ := by
  cases sub <;> cases σ <;> simp [SubData] at *
  exact ⟨h.1.lift e,h.2.lift e⟩



variable (w)
local infixr:65 " ⊛ " => pairN w
def letterN (L : Nat) (i j k : N) := memberN w L (i ⊛ j ⊛ k)
def subN (σ : Option (N × N)) (prev : N → Prop) (s x a b : N) :=
  match σ with
  | none => a = b ∧ Recorded w (MatchStep w true x x) s
  | some (z,t) =>
    (x = z ∧ Recorded w (StackStep w false x) s ∧ b = t ∧ prev (nodeN w (tag w 3) s t t 0)) ∨
    (¬ (x = z) ∧ a = b ∧ Recorded w (MatchStep w true x x) s)

def SyntaxN (L : Nat) (allowed : N → Prop) (σ : Option (N × N)) : Rule w :=
  fun prev q =>
  ∃ m, ∃ s, ∃ a, ∃ b, ∃ k,
  q = nodeN w m s a b k ∧
  ((m = 0 ∧ (
    (∃ r, ∃ n, ∃ u, ∃ w',
      letterN w L 1 r n ∧ a = atomN w r u ∧ b = atomN w r w' ∧ prev (nodeN w (tag w 2) s u w' n)) ∨
    (∃ u, ∃ w', ∃ c, ∃ d,
      a = equalN w u w' ∧ b = equalN w c d ∧
      prev (nodeN w 1 s u c 0) ∧ prev (nodeN w 1 s w' d 0)) ∨
    (∃ u, ∃ w',
      a = negN w u ∧ b = negN w w' ∧ prev (nodeN w 0 s u w' 0)) ∨
    (∃ u, ∃ w', ∃ c, ∃ d,
      a = impN w u w' ∧ b = impN w c d ∧ prev (nodeN w 0 s u c 0) ∧ prev (nodeN w 0 s w' d 0)) ∨
    (∃ x, ∃ y, ∃ u, ∃ w',
      a = allN w x u ∧ b = allN w y w' ∧ prev (nodeN w 0 ((x ⊛ y) ⊛ s) u w' 0)))) ∨
   ((m = 1 ∨ m = tag w 3) ∧ (
    (∃ x, a = varN w x ∧
      ((m = tag w 3 ∧ a = b ∧ Recorded w (StackStep w true x) s) ∨
       (m = 1 ∧ (
         (∃ y, b = varN w y ∧ Recorded w (MatchStep w false x y) s) ∨
         (allowed x ∧ subN w σ prev s x a b))))) ∨
    (∃ f, ∃ n, ∃ u, ∃ w',
      letterN w L 0 f n ∧ a = appN w f u ∧ b = appN w f w' ∧
      prev (nodeN w ((m+1)) s u w' n)))) ∨
   ((m = tag w 2 ∨ m = tag w 4) ∧
     ((k = 0 ∧ a = 0 ∧ b = 0) ∨
      ∃ n, ∃ i, ∃ j,
      ∃ u, ∃ w', ∃ h,
        m = (h+1) ∧ k = (n+1) ∧ a = i ⊛ u ∧ b = j ⊛ w' ∧
        prev (nodeN w h s i j 0) ∧ prev (nodeN w m s u w' n))))
variable {w}
theorem letterV {L c z} (f : Value w r n a x) (g : Value w r n b y)
    (h : Value w r n c z) :
    View w r n (RMModelData.letter L a b c) (letterN w L x y z) :=
  memV (f.pair (g.pair h))

theorem subV {sub σ prev Q c u j i} (sd : SubData (w := w) r n sub σ)
    (pr : Family w r n prev Q) (hs : Value w r n c u) (hi : Value w r n j i)
    (ha : Value w r n a x) (hb : Value w r n b y) :
    View w r n (match (generalizing := false) sub with
      | none => both (eq a b) (RMModelData.matchVar true c j j)
      | some (z,t) => either
        (both (eq j z) (both (RMModelData.absent false c j) (both (eq b t)
          (prev (RMModelData.node (Arithmetic.numeral 3) c t t zero)))))
        (both (no (eq j z)) (both (eq a b) (RMModelData.matchVar true c j j))))
      (subN w σ Q u i x y) := by
  cases sub <;> cases σ <;> simp only [SubData] at sd
  · exact andV (eqV ha hb) (matchV true hs hi hi)
  · exact orV (andV (eqV hi sd.1) (andV (absentV false hi hs) (andV (eqV hb sd.2)
      (pr .refl (Value.node (Value.tag 3) hs sd.2 sd.2 .zero)))))
      (andV (negV (eqV hi sd.1)) (andV (eqV ha hb) (matchV true hs hi hi)))

set_option maxHeartbeats 1400000 in
theorem syntaxV {L allowed O sub σ} (allowedV : Family w r n allowed O)
    (subD : SubData (w := w) r n sub σ) :
    ModelsStep w r n (RMModelData.syntaxStep L allowed sub) (SyntaxN w L O σ) := by
  intro env idx e prev Q pr code val hd
  have ok : Family w env idx allowed O := allowedV.lift e
  have sd := subD.lift e
  unfold RMModelData.syntaxStep SyntaxN
  exact (exV fun m => (exV fun s => (exV fun a => (exV fun b => (exV fun k => (andV (eqV (((((hd.up m).up s).up a).up b).up k) (Value.node ((((Value.var.up s).up a).up b).up k) (((Value.var.up a).up b).up k) ((Value.var.up b).up k) (Value.var.up k) Value.var))
    (orV (andV (eqV ((((Value.var.up s).up a).up b).up k) Value.zero)
      (orV (exV fun r => (exV fun n => (exV fun u => (exV fun w' => (andV (letterV Value.one (((Value.var.up n).up u).up w') ((Value.var.up u).up w'))
        (andV (eqV ((((((Value.var.up b).up k).up r).up n).up u).up w') (Value.atom (((Value.var.up n).up u).up w') (Value.var.up w')))
        (andV (eqV (((((Value.var.up k).up r).up n).up u).up w') (Value.atom (((Value.var.up n).up u).up w') Value.var))
        (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up r)).trans (.up n)).trans (.up u)).trans (.up w')) (Value.node (Value.tag 2) (((((((Value.var.up a).up b).up k).up r).up n).up u).up w') (Value.var.up w') Value.var ((Value.var.up u).up w'))))))))))
      (orV (exV fun u => (exV fun w' => (exV fun c => (exV fun d => (andV (eqV ((((((Value.var.up b).up k).up u).up w').up c).up d) (Value.equal (((Value.var.up w').up c).up d) ((Value.var.up c).up d)))
        (andV (eqV (((((Value.var.up k).up u).up w').up c).up d) (Value.equal (Value.var.up d) Value.var))
        (andV (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up u)).trans (.up w')).trans (.up c)).trans (.up d)) (Value.node Value.one (((((((Value.var.up a).up b).up k).up u).up w').up c).up d) (((Value.var.up w').up c).up d) (Value.var.up d) Value.zero))
        (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up u)).trans (.up w')).trans (.up c)).trans (.up d)) (Value.node Value.one (((((((Value.var.up a).up b).up k).up u).up w').up c).up d) ((Value.var.up c).up d) Value.var Value.zero)))))))))
      (orV (exV fun u => (exV fun w' => (andV (eqV ((((Value.var.up b).up k).up u).up w') (Value.neg (Value.var.up w')))
        (andV (eqV (((Value.var.up k).up u).up w') (Value.neg Value.var))
        (pr (((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up u)).trans (.up w')) (Value.node Value.zero (((((Value.var.up a).up b).up k).up u).up w') (Value.var.up w') Value.var Value.zero))))))
      (orV (exV fun u => (exV fun w' => (exV fun c => (exV fun d => (andV (eqV ((((((Value.var.up b).up k).up u).up w').up c).up d) (Value.imp (((Value.var.up w').up c).up d) ((Value.var.up c).up d)))
        (andV (eqV (((((Value.var.up k).up u).up w').up c).up d) (Value.imp (Value.var.up d) Value.var))
        (andV (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up u)).trans (.up w')).trans (.up c)).trans (.up d)) (Value.node Value.zero (((((((Value.var.up a).up b).up k).up u).up w').up c).up d) (((Value.var.up w').up c).up d) (Value.var.up d) Value.zero))
        (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up u)).trans (.up w')).trans (.up c)).trans (.up d)) (Value.node Value.zero (((((((Value.var.up a).up b).up k).up u).up w').up c).up d) ((Value.var.up c).up d) Value.var Value.zero)))))))))
      (exV fun x => (exV fun y => (exV fun u => (exV fun w' => (andV (eqV ((((((Value.var.up b).up k).up x).up y).up u).up w') (Value.all (((Value.var.up y).up u).up w') (Value.var.up w')))
      (andV (eqV (((((Value.var.up k).up x).up y).up u).up w') (Value.all ((Value.var.up u).up w') Value.var))
      (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up x)).trans (.up y)).trans (.up u)).trans (.up w')) (Value.node Value.zero (Value.pair (Value.pair (((Value.var.up y).up u).up w') ((Value.var.up u).up w')) (((((((Value.var.up a).up b).up k).up x).up y).up u).up w')) (Value.var.up w') Value.var Value.zero)))))))))))))
    (orV (andV (orV (eqV ((((Value.var.up s).up a).up b).up k) Value.one)
        (eqV ((((Value.var.up s).up a).up b).up k) (Value.tag 3)))
      (orV (exV fun x => (andV (eqV (((Value.var.up b).up k).up x) (Value.variableCode Value.var))
        (orV (andV (eqV (((((Value.var.up s).up a).up b).up k).up x) (Value.tag 3))
          (andV (eqV (((Value.var.up b).up k).up x) ((Value.var.up k).up x))
          (absentV true Value.var ((((Value.var.up a).up b).up k).up x))))
        (andV (eqV (((((Value.var.up s).up a).up b).up k).up x) Value.one)
        (orV (exV fun y => (andV (eqV (((Value.var.up k).up x).up y) (Value.variableCode Value.var))
          (matchV false (((((Value.var.up a).up b).up k).up x).up y) (Value.var.up y) Value.var)))
        (andV (ok ((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up x)) Value.var)
        (subV (sd.lift ((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up x))) (pr.lift ((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up x))) ((((Value.var.up a).up b).up k).up x) Value.var (((Value.var.up b).up k).up x) ((Value.var.up k).up x))))))))
      (exV fun f => (exV fun n => (exV fun u => (exV fun w' => (andV (letterV Value.zero (((Value.var.up n).up u).up w') ((Value.var.up u).up w'))
      (andV (eqV ((((((Value.var.up b).up k).up f).up n).up u).up w') (Value.app (((Value.var.up n).up u).up w') (Value.var.up w')))
      (andV (eqV (((((Value.var.up k).up f).up n).up u).up w') (Value.app (((Value.var.up n).up u).up w') Value.var))
      (pr (((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up f)).trans (.up n)).trans (.up u)).trans (.up w')) (Value.node (Value.succ ((((((((Value.var.up s).up a).up b).up k).up f).up n).up u).up w')) (((((((Value.var.up a).up b).up k).up f).up n).up u).up w') (Value.var.up w') Value.var ((Value.var.up u).up w'))))))))))))
    (andV (orV (eqV ((((Value.var.up s).up a).up b).up k) (Value.tag 2))
      (eqV ((((Value.var.up s).up a).up b).up k) (Value.tag 4)))
    (orV (andV (eqV Value.var Value.zero)
      (andV (eqV ((Value.var.up b).up k) Value.zero)
      (eqV (Value.var.up k) Value.zero)))
    (exV fun n => (exV fun i => (exV fun j => (exV fun u => (exV fun w' => (exV fun h => (andV (eqV ((((((((((Value.var.up s).up a).up b).up k).up n).up i).up j).up u).up w').up h) (Value.succ Value.var))
    (andV (eqV ((((((Value.var.up n).up i).up j).up u).up w').up h) (Value.succ (((((Value.var.up i).up j).up u).up w').up h)))
    (andV (eqV ((((((((Value.var.up b).up k).up n).up i).up j).up u).up w').up h) (Value.pair ((((Value.var.up j).up u).up w').up h) ((Value.var.up w').up h)))
    (andV (eqV (((((((Value.var.up k).up n).up i).up j).up u).up w').up h) (Value.pair (((Value.var.up u).up w').up h) (Value.var.up h)))
    (andV (pr (((((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up n)).trans (.up i)).trans (.up j)).trans (.up u)).trans (.up w')).trans (.up h)) (Value.node Value.var (((((((((Value.var.up a).up b).up k).up n).up i).up j).up u).up w').up h) ((((Value.var.up j).up u).up w').up h) (((Value.var.up u).up w').up h) Value.zero))
    (pr (((((((((((Extends.refl.trans (.up m)).trans (.up s)).trans (.up a)).trans (.up b)).trans (.up k)).trans (.up n)).trans (.up i)).trans (.up j)).trans (.up u)).trans (.up w')).trans (.up h)) (Value.node ((((((((((Value.var.up s).up a).up b).up k).up n).up i).up j).up u).up w').up h) (((((((((Value.var.up a).up b).up k).up n).up i).up j).up u).up w').up h) ((Value.var.up w').up h) (Value.var.up h) (((((Value.var.up i).up j).up u).up w').up h))))))))))))))))))))))))

variable (w)
def CheckN (L : Nat) (allowed : N → Prop) (m a : N) :=
  Recorded w (SyntaxN w L allowed none) (nodeN w m 0 a a 0)

def FormN (L : Nat) (k a : N) := CheckN w L (fun i => i < k) 0 a
def InstN (L : Nat) (x t a b : N) :=
  Recorded w (SyntaxN w L (fun _ => (0:N) = 0) (some (x,t))) (nodeN w 0 0 a b 0)
variable {w}

theorem anyV : Family w r n RMModelData.anyName (fun _ => (0:N) = 0) := by
  intro s m e c i h
  exact eqV .zero .zero

theorem checkedV {L allowed O} (ha : Family w r n allowed O)
    (h : Value w r n a x) (g : Value w r n b y) :
    View w r n (RMModelData.checked L allowed a b) (CheckN w L O x y) :=
  traceV (syntaxV ha (sub := none) (σ := none) trivial) (Value.node h .zero g g .zero)

theorem formV {L} (h : Value w r n a x) (g : Value w r n b y) :
    View w r n (RMModelData.form L a b) (FormN w L x y) := by
  refine checkedV ?_ Value.zero g
  intro s m e c i d
  exact ltV d (h.lift e)

theorem instV {L c d i j} (h : Value w r n a x) (g : Value w r n b y)
    (l : Value w r n c i) (o : Value w r n d j) :
    View w r n (RMModelData.inst L a b c d) (InstN w L x y i j) :=
  traceV (syntaxV anyV (sub := some (a,b)) (σ := some (x,y)) ⟨h,g⟩)
    (Value.node .zero .zero l o .zero)


variable (w)
def BooleanStep (l b d : N) : Rule w := fun prev q =>
  ∃ u, ∃ v,
    q = u ⊛ v ∧ (v = 0 ∨ v = 1) ∧ (
      ((∃ i, ∃ j,
        u = atomN w i j ∨ u = equalN w i j ∨ u = allN w i j) ∧
        (v = 1 ↔ ∃ i, i < l ∧ u = R b d i)) ∨
      (∃ c, u = negN w c ∧
        ((v = 1 ∧ prev (c ⊛ 0)) ∨ (v = 0 ∧ prev (c ⊛ 1)))) ∨
      (∃ c, ∃ e, u = impN w c e ∧
        ((v = 1 ∧ (prev (c ⊛ 0) ∨ prev (e ⊛ 1))) ∨
         (v = 0 ∧ prev (c ⊛ 1) ∧ prev (e ⊛ 0)))))
def TautN (a : N) := ∀ l b d, Recorded w (BooleanStep w l b d) (a ⊛ 1)
variable {w}
set_option maxHeartbeats 500000 in
theorem tautV (g : Value w r n a x) :
    View w r n (RMModelData.taut a) (TautN w x) := by
  unfold RMModelData.taut TautN
  apply allV
  intro l
  apply allV
  intro b
  apply allV
  intro d
  refine traceV ?_ ((((g.up l).up b).up d).pair .one)
  intro env idx ext prev Q pr code val hq
  have hl : Value w env idx (.var n) l := ((Value.var.up b).up d).lift ext
  have hb : Value w env idx (.var (n+1)) b := (Value.var.up d).lift ext
  have hd : Value w env idx (.var (n+1+1)) d := Value.var.lift ext
  unfold BooleanStep
  exact (exV fun u => (exV fun v => (andV (eqV ((hq.up u).up v) (Value.pair (Value.var.up v) Value.var))
    (andV (orV (eqV Value.var Value.zero)
      (eqV Value.var Value.one))
    (orV (andV (exV fun i => (exV fun j => (orV (eqV (((Value.var.up v).up i).up j) (Value.atom (Value.var.up j) Value.var))
        (orV (eqV (((Value.var.up v).up i).up j) (Value.equal (Value.var.up j) Value.var))
        (eqV (((Value.var.up v).up i).up j) (Value.all (Value.var.up j) Value.var))))))
      (iffV (eqV Value.var Value.one)
      (exV fun i => (andV (ltV Value.var (((hl.up u).up v).up i))
      (readV (((hb.up u).up v).up i) (((hd.up u).up v).up i) Value.var ((Value.var.up v).up i))))))
    (orV (exV fun c => (andV (eqV ((Value.var.up v).up c) (Value.neg Value.var))
      (orV (andV (eqV (Value.var.up c) Value.one)
        (pr (((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)) (Value.pair Value.var Value.zero)))
      (andV (eqV (Value.var.up c) Value.zero)
      (pr (((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)) (Value.pair Value.var Value.one))))))
    (exV fun c => (exV fun e => (andV (eqV (((Value.var.up v).up c).up e) (Value.imp (Value.var.up e) Value.var))
    (orV (andV (eqV ((Value.var.up c).up e) Value.one)
      (orV (pr ((((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)).trans (.up e)) (Value.pair (Value.var.up e) Value.zero))
      (pr ((((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)).trans (.up e)) (Value.pair Value.var Value.one))))
    (andV (eqV ((Value.var.up c).up e) Value.zero)
    (andV (pr ((((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)).trans (.up e)) (Value.pair (Value.var.up e) Value.one))
    (pr ((((Extends.refl.trans (.up u)).trans (.up v)).trans (.up c)).trans (.up e)) (Value.pair Value.var Value.zero))))))))))))))

def unrestricted (_ : N) := (0:N) = 0
variable (w)
def HilbertStep (L T : Nat) : Rule w := fun prev q =>
  CheckN w L unrestricted 0 q ∧ (
    (memberN w T q ∧ FormN w L 0 q) ∨ TautN w q ∨
    (∃ x, ∃ u, ∃ t, ∃ w',
      CheckN w L unrestricted 1 t ∧ InstN w L x t u w' ∧ q = impN w (allN w x u) w') ∨
    (∃ x, ∃ u, ∃ w',
      CheckN w L (fun i => ¬ i = x) 0 u ∧
      q = impN w (allN w x (impN w u w')) (impN w u (allN w x w'))) ∨
    (∃ t, q = equalN w t t) ∨
    (∃ x, ∃ u, ∃ s, ∃ t,
      ∃ c, ∃ e,
      InstN w L x s u c ∧ InstN w L x t u e ∧ q = impN w (equalN w s t) (impN w c e)) ∨
    (∃ u, prev u ∧ prev (impN w u q)) ∨
    (∃ x, ∃ u, prev u ∧ q = allN w x u))
def Provable (L T : Nat) := Recorded w (HilbertStep w L T)
variable {w}

theorem noFreeV {L} (h : Value w r n a x) (g : Value w r n b y) :
    View w r n (RMModelData.checked L (fun i => no (eq i a)) zero b)
      (CheckN w L (fun i => ¬ i = x) 0 y) := by
  refine checkedV ?_ Value.zero g
  intro s m e c i d
  exact negV (eqV d (h.lift e))

set_option maxHeartbeats 600000 in
theorem derivesV {L T} (g : Value w r n a x) :
    View w r n (RMModelData.derivesP L T a) (Provable w L T x) := by
  unfold RMModelData.derivesP Provable
  refine traceV ?_ g
  intro env idx ext prev Q pr code val hq
  unfold HilbertStep
  exact (andV (checkedV anyV Value.zero hq)
    (orV (andV (memV hq)
      (formV Value.zero hq))
    (orV (tautV hq)
    (orV (exV fun x => (exV fun u => (exV fun t => (exV fun w' => (andV (checkedV anyV Value.one (Value.var.up w'))
      (andV (instV (((Value.var.up u).up t).up w') (Value.var.up w') ((Value.var.up t).up w') Value.var)
      (eqV ((((hq.up x).up u).up t).up w') (Value.imp (Value.all (((Value.var.up u).up t).up w') ((Value.var.up t).up w')) Value.var))))))))
    (orV (exV fun x => (exV fun u => (exV fun w' => (andV (noFreeV ((Value.var.up u).up w') (Value.var.up w'))
      (eqV (((hq.up x).up u).up w') (Value.imp (Value.all ((Value.var.up u).up w') (Value.imp (Value.var.up w') Value.var)) (Value.imp (Value.var.up w') (Value.all ((Value.var.up u).up w') Value.var))))))))
    (orV (exV fun t => (eqV (hq.up t) (Value.equal Value.var Value.var)))
    (orV (exV fun x => (exV fun u => (exV fun s => (exV fun t => (exV fun c => (exV fun e => (andV (instV (((((Value.var.up u).up s).up t).up c).up e) (((Value.var.up t).up c).up e) ((((Value.var.up s).up t).up c).up e) (Value.var.up e))
      (andV (instV (((((Value.var.up u).up s).up t).up c).up e) ((Value.var.up c).up e) ((((Value.var.up s).up t).up c).up e) Value.var)
      (eqV ((((((hq.up x).up u).up s).up t).up c).up e) (Value.imp (Value.equal (((Value.var.up t).up c).up e) ((Value.var.up c).up e)) (Value.imp (Value.var.up e) Value.var)))))))))))
    (orV (exV fun u => (andV (pr (Extends.refl.trans (.up u)) Value.var)
      (pr (Extends.refl.trans (.up u)) (Value.imp Value.var (hq.up u)))))
    (exV fun x => (exV fun u => (andV (pr ((Extends.refl.trans (.up x)).trans (.up u)) Value.var)
    (eqV ((hq.up x).up u) (Value.all (Value.var.up u) Value.var)))))))))))))

set_option maxHeartbeats 450000

theorem subMono {σ p q i j c d} (h : ∀ x : N, p x → q x) :
    subN w σ p i j c d → subN w σ q i j c d := by
  rcases σ with _|⟨z,t⟩
  · exact id
  rintro (⟨f,g,a,b⟩|e)
  · exact Or.inl ⟨f,g,a,h _ b⟩
  exact Or.inr e

theorem syntaxPersistent {L O σ} : Persistent w (SyntaxN w L O σ) := by
  rintro p q h z ⟨m,s,a,b,k,e,H⟩
  refine ⟨m,s,a,b,k,e,?_⟩
  rcases H with ⟨hm,H⟩|⟨hm,H⟩|⟨hm,H⟩
  · refine Or.inl ⟨hm,?_⟩
    rcases H with ⟨r,n,u,v,g,i,j,t⟩|⟨u,v,c,d,i,j,t,l⟩|⟨u,v,i,j,t⟩|
      ⟨u,v,c,d,i,j,t,l⟩|⟨x,y,u,v,i,j,t⟩
    · exact Or.inl ⟨r,n,u,v,g,i,j,h _ t⟩
    · exact Or.inr (.inl ⟨u,v,c,d,i,j,h _ t,h _ l⟩)
    · exact Or.inr (.inr (.inl ⟨u,v,i,j,h _ t⟩))
    · exact Or.inr (.inr (.inr (.inl ⟨u,v,c,d,i,j,h _ t,h _ l⟩)))
    exact Or.inr (.inr (.inr (.inr ⟨x,y,u,v,i,j,h _ t⟩)))
  · refine Or.inr (.inl ⟨hm,?_⟩)
    rcases H with ⟨x,f,g⟩|⟨r,n,u,v,g,i,j,t⟩
    · refine Or.inl ⟨x,f,?_⟩
      rcases g with r|⟨i,j|⟨k',l⟩⟩
      · exact Or.inl r
      · exact Or.inr ⟨i,Or.inl j⟩
      exact Or.inr ⟨i,Or.inr ⟨k',subMono h l⟩⟩
    exact Or.inr ⟨r,n,u,v,g,i,j,h _ t⟩
  · refine Or.inr (.inr ⟨hm,?_⟩)
    rcases H with g|⟨n,i,j,u,v,r,f,g,c,d,t,l⟩
    · exact Or.inl g
    exact Or.inr ⟨n,i,j,u,v,r,f,g,c,d,h _ t,h _ l⟩

theorem booleanPersistent {l b d} : Persistent w (BooleanStep w l b d) := by
  rintro p q h a ⟨u,v,f,g,H⟩
  refine ⟨u,v,f,g,?_⟩
  rcases H with i|⟨c,e,H⟩|⟨c,z,e,H⟩
  · exact Or.inl i
  · refine Or.inr (.inl ⟨c,e,?_⟩)
    rcases H with ⟨i,j⟩|⟨i,j⟩
    · exact Or.inl ⟨i,h _ j⟩
    exact Or.inr ⟨i,h _ j⟩
  · refine Or.inr (.inr ⟨c,z,e,?_⟩)
    rcases H with ⟨i,j|j⟩|⟨i,j,k⟩
    · exact Or.inl ⟨i,.inl (h _ j)⟩
    · exact Or.inl ⟨i,.inr (h _ j)⟩
    exact Or.inr ⟨i,h _ j,h _ k⟩

theorem hilbertPersistent {L T} : Persistent w (HilbertStep w L T) := by
  rintro p q h a ⟨f,H⟩
  refine ⟨f,?_⟩
  iterate 6
    rcases H with e|H
    · exact Or.inl e
    apply Or.inr
  rcases H with ⟨b,i,j⟩|⟨x,u,i,j⟩
  · exact Or.inl ⟨b,h _ i,h _ j⟩
  exact Or.inr ⟨x,u,h _ i,j⟩

section
variable {L T : Nat} {O : World.Num w → Prop} {i j c d : World.Num w}

theorem CheckN.imp (h : CheckN w L O 0 i) (g : CheckN w L O 0 j) :
    CheckN w L O 0 (impN w i j) :=
  Recorded.two syntaxPersistent h g fun _ hi hj =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨i,j,i,j,rfl,rfl,hi,hj⟩)))⟩⟩

theorem CheckN.neg (h : CheckN w L O 0 i) : CheckN w L O 0 (negN w i) :=
  Recorded.one syntaxPersistent h fun _ hi =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨i,i,rfl,rfl,hi⟩))⟩⟩

abbrev OpenFormula (w : World) (L : Nat) := CheckN w L unrestricted 0

theorem Provable.checked (h : Provable w L T i) : OpenFormula w L i :=
  (Recorded.casesLast hilbertPersistent h).1

theorem Provable.premise (h : OpenFormula w L i) (g : FormN w L 0 i)
    (t : memberN w T i) : Provable w L T i :=
  Recorded.zero hilbertPersistent fun _ => ⟨h,.inl ⟨t,g⟩⟩

theorem Provable.taut (h : OpenFormula w L i) (g : TautN w i) : Provable w L T i :=
  Recorded.zero hilbertPersistent fun _ => ⟨h,.inr (.inl g)⟩

theorem Provable.mp (h : Provable w L T (impN w i j)) (g : Provable w L T i)
    (hj : OpenFormula w L j) : Provable w L T j :=
  Recorded.two hilbertPersistent g h fun _ gi hi =>
    ⟨hj,.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,gi,hi⟩))))))⟩

theorem Provable.gen (h : Provable w L T i) (g : OpenFormula w L (allN w j i)) :
    Provable w L T (allN w j i) :=
  Recorded.one hilbertPersistent h fun _ hi =>
    ⟨g,.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j,i,hi,rfl⟩))))))⟩

theorem Provable.specialize {z : N} (h : Provable w L T (allN w i j))
    (t : CheckN w L unrestricted 1 z) (g : InstN w L i z j c)
    (k : OpenFormula w L c) : Provable w L T c :=
  Provable.mp (Recorded.zero hilbertPersistent fun _ =>
    ⟨h.checked.imp k,.inr (.inr (.inl ⟨i,j,z,c,t,g,rfl⟩))⟩) h k

theorem Provable.refl (h : OpenFormula w L (equalN w i i)) :
    Provable w L T (equalN w i i) :=
  Recorded.zero hilbertPersistent fun _ =>
    ⟨h,.inr (.inr (.inr (.inr (.inl ⟨i,rfl⟩))))⟩

theorem Provable.replace {z u : N} (h : Provable w L T (equalN w i j))
    (g : Provable w L T c) (f : OpenFormula w L d)
    (a : InstN w L z i u c) (b : InstN w L z j u d) : Provable w L T d := by
  have k := g.checked.imp f
  have r : Provable w L T (impN w (equalN w i j) (impN w c d)) :=
    Recorded.zero hilbertPersistent fun _ =>
      ⟨h.checked.imp k,.inr (.inr (.inr (.inr (.inr (.inl ⟨z,u,i,j,c,d,a,b,rfl⟩)))))⟩
  exact (r.mp h k).mp g f
end


/-- A positive test for the truth bit of an atomic Boolean letter.
The negative lookup is bounded by the valuation length. -/
def bitF : Formula :=
  .disj (.conj (.equal (v 22) one) (.ex 23
    (.conj (lt (v 23) (v 6)) (read (v 7) (v 8) (v 23) (v 21)))))
    (.conj (Formula.equal (v 22) one).neg
      (boundedAll true 23 (v 6) (read (v 7) (v 8) (v 23) (v 21)).neg))

theorem bitPos : Pos bitF :=
  .either (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.cmp true ..)) (.basic (readD ..)))))
    (.both (.basic (.neg (.equal ..))) (.loop 23 6 (by decide) (.basic (.neg (readD ..)))))

theorem bitSat (r : Env w) : S w r bitF ↔
    (r 22 = 1 ↔ ∃ i, i < r 6 ∧ r 21 = R (r 7) (r 8) i) := by
  simp only [bitF,sOr,sAnd,sEq,ev,eo,sEx,sLt,sRead,sNeg,sLoop _ _ 23 6 _ (by decide)]
  simp [iff_iff_implies_and_implies]
  grind

def priorF (t bit : Tm) : Formula :=
  .ex 25 (.conj (lt (v 25) (v 19)) (read (v 15) (v 16) (v 25) (pair t bit)))
def boolLineF : Formula :=
  .ex 21 (.ex 22 (.conj (.equal (v 20) (pair (v 21) (v 22)))
    (.conj (.disj (.equal (v 22) zero) (.equal (v 22) one))
      (.disj (.conj (.ex 23 (.ex 24
        (.disj (.equal (v 21) (RMModelData.atomCode (v 23) (v 24)))
          (.disj (.equal (v 21) (equalityCode (v 23) (v 24)))
            (.equal (v 21) (allCode (v 23) (v 24))))))) bitF)
        (.disj (.ex 23 (.conj (.equal (v 21) (negCode (v 23)))
          (.disj (.conj (.equal (v 22) one) (priorF (v 23) zero))
            (.conj (.equal (v 22) zero) (priorF (v 23) one)))))
          (.ex 23 (.ex 24 (.conj (.equal (v 21) (impCode (v 23) (v 24)))
            (.disj (.conj (.equal (v 22) one)
              (.disj (priorF (v 23) zero) (priorF (v 24) one)))
              (.conj (.equal (v 22) zero) (.conj (priorF (v 23) one) (priorF (v 24) zero))))))))))))

theorem priorPos (t b) : Pos (priorF t b) :=
  .ex _ (.both (.basic (.cmp true ..)) (.basic (readD ..)))

theorem boolLinePos : Pos boolLineF := by
  unfold boolLineF
  repeat' first
    | exact bitPos
    | exact priorPos ..
    | apply Pos.ex
    | apply Pos.both
    | apply Pos.either
    | exact Pos.basic (.equal ..)

theorem boolLineSat (r : Env w) : S w r boolLineF ↔
    BooleanStep w (r 6) (r 7) (r 8) (Before w (r 15) (r 16) (r 19)) (r 20) := by
  simp [boolLineF,priorF,sEx,sAnd,sOr,sEq,sLt,bitSat,sRead,ep,RMModelData.atomCode,
    equalityCode,allCode,negCode,impCode,Arithmetic.numeral,Before,BooleanStep,
    atomN,equalN,negN,impN,allN,tag]

def evalLineF : Formula :=
  .ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13
    (.conj (.equal (v 0) (RMModelData.node (v 9) (v 10) (v 11) (v 12) (v 13)))
      (.disj (Formula.equal (v 9) zero).neg
        (.ex 14 (.ex 15 (.ex 16 (.ex 17 (.ex 18
          (.conj (.equal (v 18) (succ (v 17)))
          (.conj (read (v 15) (v 16) (v 17) (pair (v 11) (v 14)))
            (boundedAll true 19 (v 18) (.ex 20
              (.conj (read (v 15) (v 16) (v 19) (v 20)) boolLineF))))))))))))))))

theorem evalLinePos : Pos evalLineF :=
  .ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..))
    (.either (.basic (.neg (.equal ..)))
      (.ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..))
        (.both (.basic (readD ..)) (.loop 19 18 (by decide)
          (.ex _ (.both (.basic (readD ..)) boolLinePos))))))))))))))))

variable (w)
def EvalLine (l b d q : N) :=
  ∃ m s a c k, q = nodeN w m s a c k ∧
    (m ≠ 0 ∨ ∃ v', Recorded w (BooleanStep w l b d) (a ⊛ v'))
variable {w}

theorem evalLineSat (r : Env w) : S w r evalLineF ↔ EvalLine w (r 6) (r 7) (r 8) (r 0) := by
  simp [evalLineF,sEx,sAnd,sEq,sOr,sNeg,sRead,ep,RMModelData.node,boolLineSat,
    sLoop _ _ 19 18 _ (by decide),EvalLine,nodeN,Recorded,Record]


section Valuations
variable {l b d i j : World.Num w}
abbrev Bit (w : World) (l b d a y : w.Num) :=
  Recorded w (BooleanStep w l b d) (pairN w a y)

theorem Bit.atom (h : ∃ x y, i = atomN w x y ∨ i = equalN w x y ∨ i = allN w x y) :
    Bit w l b d i 0 ∨ Bit w l b d i 1 := by
  by_cases p : ∃ t, t < l ∧ i = R b d t
  · exact Or.inr (Recorded.zero booleanPersistent fun _ =>
      ⟨i,1,rfl,.inr rfl,.inl ⟨h,iff_of_true rfl p⟩⟩)
  exact Or.inl (Recorded.zero booleanPersistent fun _ =>
    ⟨i,0,rfl,.inl rfl,.inl ⟨h,iff_of_false zero_ne_one p⟩⟩)

theorem Bit.negTrue (h : Bit w l b d i 0) : Bit w l b d (negN w i) 1 :=
  Recorded.one booleanPersistent h fun _ p =>
    ⟨_,1,rfl,.inr rfl,.inr (.inl ⟨i,rfl,.inl ⟨rfl,p⟩⟩)⟩
theorem Bit.negFalse (h : Bit w l b d i 1) : Bit w l b d (negN w i) 0 :=
  Recorded.one booleanPersistent h fun _ p =>
    ⟨_,0,rfl,.inl rfl,.inr (.inl ⟨i,rfl,.inr ⟨rfl,p⟩⟩)⟩
theorem Bit.left (h : Bit w l b d i 0) : Bit w l b d (impN w i j) 1 :=
  Recorded.one booleanPersistent h fun _ p =>
    ⟨_,1,rfl,.inr rfl,.inr (.inr ⟨i,j,rfl,.inl ⟨rfl,.inl p⟩⟩)⟩
theorem Bit.right (h : Bit w l b d j 1) : Bit w l b d (impN w i j) 1 :=
  Recorded.one booleanPersistent h fun _ p =>
    ⟨_,1,rfl,.inr rfl,.inr (.inr ⟨i,j,rfl,.inl ⟨rfl,.inr p⟩⟩)⟩
theorem Bit.failed (h : Bit w l b d i 1) (g : Bit w l b d j 0) :
    Bit w l b d (impN w i j) 0 :=
  Recorded.two booleanPersistent h g fun _ p q =>
    ⟨_,0,rfl,.inl rfl,.inr (.inr ⟨i,j,rfl,.inr ⟨rfl,p,q⟩⟩)⟩

theorem EvalLine.bit {s c k} (h : EvalLine w l b d (nodeN w 0 s i c k)) :
    Bit w l b d i 0 ∨ Bit w l b d i 1 := by
  obtain ⟨m,t,a,z,n,e,g⟩ := h
  obtain ⟨rfl,_⟩ := pInj w (pInj w e).1
  obtain ⟨rfl,_⟩ := pInj w (pInj w (pInj w e).2).1
  obtain ⟨v',p⟩ := g.resolve_left (not_not.mpr rfl)
  obtain ⟨_,_,f,hv,_⟩ := p.casesLast booleanPersistent
  rw [← (pInj w f).2] at hv
  rcases hv with rfl|rfl
  · exact Or.inl p
  exact Or.inr p

theorem tag_ne (n : Nat) : tag w (n+1) ≠ 0 :=
  ((w.nn _).trans_lt ((w.discrete (tag w n) (tag w n+1)).mp le_rfl)).ne'

theorem evalStep {L O σ p z}
    (g : SyntaxN w L O σ p z)
    (ih : ∀ q, p q → EvalLine w l b d q) : EvalLine w l b d z := by
  obtain ⟨m,s,a,c,k,rfl,H⟩ := g
  refine ⟨m,s,a,c,k,rfl,?_⟩
  by_cases e : m = 0
  case neg => exact Or.inl e
  subst m
  have decideBit (u : N) (h : Bit w l b d u 0 ∨ Bit w l b d u 1) :
      ∃ v', Bit w l b d u v' :=
    h.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  apply Or.inr
  rcases H with ⟨_,H⟩|⟨h|h,_⟩|⟨h|h,_⟩
  · rcases H with ⟨r,n,u,v,_,rfl,_⟩|⟨u,v,_,_,rfl,_⟩|⟨u,v,rfl,_,h⟩|
      ⟨u,v,f,t,rfl,_,h,j⟩|⟨x,y,u,v,rfl,_⟩
    · exact decideBit _ (Bit.atom ⟨r,u,.inl rfl⟩)
    · exact decideBit _ (Bit.atom ⟨u,v,.inr (.inl rfl)⟩)
    · rcases (ih _ h).bit with e|e
      · exact ⟨_,e.negTrue⟩
      exact ⟨_,e.negFalse⟩
    · rcases (ih _ h).bit with e|e
      · exact ⟨_,e.left⟩
      rcases (ih _ j).bit with f|f
      · exact ⟨_,e.failed f⟩
      exact ⟨_,f.right⟩
    exact decideBit _ (Bit.atom ⟨x,u,.inr (.inr rfl)⟩)
  · exact (zero_ne_one h).elim
  · exact (tag_ne (w := w) 2 h.symm).elim
  · exact (tag_ne (w := w) 1 h.symm).elim
  exact (tag_ne (w := w) 3 h.symm).elim
end Valuations


section Propositional
variable {L T : Nat} {i j k : World.Num w}

/-- Internal induction only on the positive assertion of the existence
of Boolean evaluation records for the prefix processed so far. -/
theorem CheckN.bits {O} (h : CheckN w L O 0 i) (l b d : N) :
    Bit w l b d i 0 ∨ Bit w l b d i 1 := by
  obtain ⟨B,D,m,e,lines⟩ := h
  let r : Env w := fun t => match t with
    | 3 => m+1 | 4 => B | 5 => D | 6 => l | 7 => b | _ => d
  let good := fun n => ∀ j, j < n → m+1 ≤ j ∨ EvalLine w l b d (R B D j)
  have H : good (m+1) := by
    refine D03.ind w r 2 (prefixPos evalLinePos) good ?_ ?_ ?_ _
    · intro n
      simp [prefixF,sLoop _ _ 1 2 _ (by decide),sOr,sLe,sEx,sAnd,sRead,evalLineSat,r,good]
    · exact fun j hj => ((w.nn j).not_gt hj).elim
    intro n ih j hj
    rcases RMGraphs.below w hj with hj|rfl
    · exact ih j hj
    rcases le_or_gt (m+1) j with f|f
    · exact Or.inl f
    refine Or.inr (evalStep (lines j f) ?_)
    rintro _ ⟨u,hu,rfl⟩
    exact (ih u hu).resolve_left (hu.trans f).not_ge
  have hm := (w.discrete m (m+1)).mp le_rfl
  have g := (H m hm).resolve_left hm.not_ge
  rw [← e] at g
  exact g.bit

theorem CheckN.mono {O U : N → Prop} (h : CheckN w L O 0 i)
    (e : ∀ x, O x → U x) : CheckN w L U 0 i := by
  obtain ⟨b,d,l,t,a⟩ := h
  refine ⟨b,d,l,t,?_⟩
  intro j hj
  obtain ⟨m,s,x,y,n,k,H⟩ := a j hj
  refine ⟨m,s,x,y,n,k,?_⟩
  rcases H with g|⟨f,g⟩|g
  · exact Or.inl g
  · refine Or.inr (.inl ⟨f,?_⟩)
    rcases g with ⟨u,t',g⟩|g
    · refine Or.inl ⟨u,t',?_⟩
      rcases g with g|⟨f,g|⟨z,r⟩⟩
      · exact Or.inl g
      · exact Or.inr ⟨f,.inl g⟩
      exact Or.inr ⟨f,.inr ⟨e _ z,r⟩⟩
    exact Or.inr g
  exact Or.inr (.inr g)

theorem FormN.openFormula (h : FormN w L k i) : OpenFormula w L i :=
  CheckN.mono h (fun _ _ => rfl)

theorem FormN.weaken {n : N} (h : FormN w L k i) (e : k ≤ n) : FormN w L n i :=
  CheckN.mono h (fun _ hi => hi.trans_le e)

theorem Provable.identity (a : OpenFormula w L i) : Provable w L T (impN w i i) := by
  apply Provable.taut (a.imp a)
  intro l b d
  rcases a.bits l b d with h|h
  · exact h.left
  exact h.right

theorem Provable.trans (a : OpenFormula w L i) (b : OpenFormula w L j) (c : OpenFormula w L k)
    (ab : Provable w L T (impN w i j)) (bc : Provable w L T (impN w j k)) :
    Provable w L T (impN w i k) := by
  refine Provable.mp (Provable.mp (Provable.taut (ab.checked.imp (bc.checked.imp (a.imp c))) ?_)
    ab (bc.checked.imp (a.imp c))) bc (a.imp c)
  intro n u v'
  rcases a.bits n u v' with ha|ha
  · exact ha.left.right.right
  rcases c.bits n u v' with hc|hc
  · rcases b.bits n u v' with hb|hb
    · exact (ha.failed hb).left
    exact (hb.failed hc).left.right
  exact hc.right.right.right

theorem Provable.under (a : OpenFormula w L i) (g : Provable w L T j) :
    Provable w L T (impN w i j) := by
  refine Provable.mp (Provable.taut (g.checked.imp (a.imp g.checked)) ?_) g (a.imp g.checked)
  intro n u v'
  rcases g.checked.bits n u v' with h|h
  · exact h.left
  exact h.right.right

theorem Provable.mpUnder (a : OpenFormula w L i) (b : OpenFormula w L j) (c : OpenFormula w L k)
    (f : Provable w L T (impN w i j))
    (g : Provable w L T (impN w i (impN w j k))) : Provable w L T (impN w i k) := by
  refine Provable.mp (Provable.mp (Provable.taut (f.checked.imp (g.checked.imp (a.imp c))) ?_)
    f (g.checked.imp (a.imp c))) g (a.imp c)
  intro n u v'
  rcases a.bits n u v' with ha|ha
  · exact ha.left.right.right
  rcases c.bits n u v' with hc|hc
  · rcases b.bits n u v' with hb|hb
    · exact (ha.failed hb).left
    exact (ha.failed (hb.failed hc)).left.right
  exact hc.right.right.right

theorem Provable.explode (a : OpenFormula w L i) (b : OpenFormula w L j) (c : OpenFormula w L k)
    (g : Provable w L T (impN w i (negN w j))) : Provable w L T (impN w i (impN w j k)) := by
  refine Provable.trans a b.neg (b.imp c) g (Provable.taut (b.neg.imp (b.imp c)) ?_)
  intro n u v'
  rcases b.bits n u v' with h|h
  · exact h.left.right
  exact h.negFalse.left

theorem Provable.replaceUnder {a c z u : N} (ha : OpenFormula w L a)
    (he : OpenFormula w L (equalN w i j)) (hc : OpenFormula w L c) (hk : OpenFormula w L k)
    (f : InstN w L z i u c) (g : InstN w L z j u k)
    (p : Provable w L T (impN w a (equalN w i j))) (q : Provable w L T (impN w a c)) :
    Provable w L T (impN w a k) := by
  have ax : Provable w L T (impN w (equalN w i j) (impN w c k)) :=
    Recorded.zero hilbertPersistent fun _ =>
      ⟨he.imp (hc.imp hk),.inr (.inr (.inr (.inr (.inr (.inl ⟨z,u,i,j,c,k,f,g,rfl⟩)))))⟩
  exact Provable.mpUnder ha hc hk q (Provable.trans ha he (hc.imp hk) p ax)
end Propositional


variable (w)
def TheoryN (L T : Nat) :=
  ∀ a, (memberN w T a → FormN w L 0 a) ∧
    (FormN w L 0 a → ((Provable w L T a → memberN w T a) ∧
      (memberN w T a ↔ ¬ memberN w T (negN w a))))

def BelongsN (T : Nat) (e : Bool) (n a : N) :=
  ∃ c, Reach w e n a 0 c ∧ memberN w T c

def ClosureStep (e : Bool) (k a : N) : Rule w := fun p q =>
  q = P k a ∨ ∃ i u, p (P (i+1) u) ∧ q = P i (bindN w e i u)

variable {w}
theorem theoryV {L T} :
    View w r n (RMModelData.theoryP L T)
      (S w r (RMModelData.languageP L n) ∧ TheoryN w L T) := by
  unfold RMModelData.theoryP TheoryN
  refine andV Iff.rfl ?_
  apply allV
  intro z
  exact andV (impV (memV .var) (formV .zero .var))
    (impV (formV .zero .var)
      (andV (impV (derivesV .var) (memV .var))
        (iffV (memV .var) (negV (memV Value.var.neg)))))

theorem Value.bind (e : Bool) (g : Value w r n a x) (h : Value w r n b y) :
    Value w r n (if e then exCode a b else allCode a b) (bindN w e x y) := by
  intro s hs
  exact (eBind w s e a b).trans (congrArg₂ (bindN w e) (g s hs) (h s hs))

theorem closureV {e c z} (g : Value w r n a x) (h : Value w r n b y)
    (o : Value w r n c z) :
    View w r n (closureP e a b c) (Reach w e x y 0 z) := by
  change View w r n _ (Recorded w (ClosureStep w e x y) (P 0 z))
  unfold closureP
  refine traceV ?_ (Value.zero.pair o)
  intro s m ext prev Q pr t u d
  unfold ClosureStep
  apply orV (eqV d ((g.lift ext).pair (h.lift ext)))
  apply exV
  intro i
  apply exV
  intro v'
  exact andV (pr ((Extends.up i).trans (.up v')) ((Value.var.up v').succ.pair .var))
    (eqV ((d.up i).up v') ((Value.var.up v').pair (Value.bind e (Value.var.up v') .var)))

theorem belongsV {T e} (g : Value w r n a x) (h : Value w r n b y) :
    View w r n (belongs T e a b) (BelongsN w T e x y) := by
  unfold belongs BelongsN
  apply exV
  intro i
  exact andV (closureV (g.up i) (h.up i) .var) (memV .var)

theorem impliesV {T c z} (g : Value w r n a x) (h : Value w r n b y)
    (o : Value w r n c z) :
    View w r n (impliesP T a b c) (forces w T x y z) :=
  belongsV g (h.imp o)

theorem TheoryN.sentences {L T i} (t : TheoryN w L T) (g : FormN w L 0 i) :
    memberN w T i ↔ Provable w L T i :=
  ⟨Provable.premise g.openFormula g,((t i).2 g).1⟩

theorem TheoryN.zeroArity {L T i} (t : TheoryN w L T) (g : FormN w L 0 i) (e : Bool) :
    BelongsN w T e 0 i ↔ Provable w L T i := by
  have start : Reach w e 0 i 0 i := by
    obtain ⟨b,d,_,h⟩ := push w 0 0 0 (P 0 i)
    refine ⟨b,d,0,h.symm,?_⟩
    intro j hj
    have eq := le_antisymm (RMTables.ltNext.mp hj) (w.nn j)
    exact Or.inl (eq.symm ▸ h)
  rw [← t.sentences g]
  constructor
  · rintro ⟨c,k,m⟩
    exact reachUnique w k start ▸ m
  exact fun h => ⟨i,start,h⟩


/-- The closure equivalence required in Expected.logic. The proof for
arity zero above uses only the premise rule and deductive closure. -/
def Generalization (w : World) (L T : Nat) :=
  ∀ k a, FormN w L k a → (BelongsN w T false k a ↔ Provable w L T a)

theorem Generalization.imp {L T i j k} (g : Generalization w L T)
    (a : FormN w L k i) (b : FormN w L k j) :
    forces w T k i j ↔ Provable w L T (impN w i j) :=
  g _ _ (CheckN.imp a b)

variable (w)
def RefinesN (L T : Nat) (b d i n : N) :=
  ∀ j, (¬ j < i) ∧ (¬ n < j) →
    ∃ u, u = R b d j ∧ FormN w L j u ∧
      (j < n → ∃ z, z = R b d (j+1) ∧ forces w T (j+1) z u)

def ChainLaw (L T : Nat) :=
  ∀ b d i n, (¬ n < i) ∧ RefinesN w L T b d i n →
    ∀ a c, a = R b d i ∧ c = R b d n → forces w T n c a

variable {w}
theorem refinementV {L T c e i j} (h : Value w r n a x) (g : Value w r n b y)
    (l : Value w r n c i) (o : Value w r n e j) :
    View w r n (refinement L T a b c e) (RefinesN w L T x y i j) := by
  unfold refinement RefinesN
  apply allV
  intro t
  apply impV (andV (negV (ltV .var (l.up t))) (negV (ltV (o.up t) .var)))
  apply exV
  intro z
  apply andV (readV ((h.up t).up z) ((g.up t).up z) (Value.var.up z) .var)
  apply andV (formV (Value.var.up z) .var)
  apply impV (ltV (Value.var.up z) ((o.up t).up z))
  apply exV
  intro u
  exact andV (readV (((h.up t).up z).up u) (((g.up t).up z).up u)
      ((Value.var.up z).up u).succ .var)
    (impliesV ((Value.var.up z).up u).succ .var (Value.var.up u))

theorem Generalization.chainLaw {L T} (g : Generalization w L T) : ChainLaw w L T := by
  rintro b d i n ⟨h,ref⟩ _ _ ⟨rfl,rfl⟩
  have hin := le_of_not_gt h
  have test (j) (ij : i ≤ j) (jn : j ≤ n) :
      FormN w L j (R b d j) ∧ (j < n → forces w T (j+1) (R b d (j+1)) (R b d j)) := by
    obtain ⟨_,rfl,p,q⟩ := ref j ⟨ij.not_gt,jn.not_gt⟩
    refine ⟨p,fun l => ?_⟩
    obtain ⟨_,rfl,v'⟩ := q l
    exact v'
  have start := (test i le_rfl hin).1
  refine propagate w T i n b d _ hin
    ((g.imp start start).mpr (Provable.identity start.openFormula)) ?_
  intro j ij jn prev
  obtain ⟨p,q⟩ := test j ij jn.le
  have js := (w.discrete j (j+1)).mp le_rfl
  have z := (test (j+1) (ij.trans js.le) ((w.discrete ..).mpr jn)).1
  have a := start.weaken ij
  exact (g.imp z (a.weaken js.le)).mpr (Provable.trans z.openFormula p.openFormula
    a.openFormula ((g.imp z (p.weaken js.le)).mp (q jn)) ((g.imp p a).mp prev))

theorem discharge {Q : Prop} (h : View w r n p Q) (g : Q) : S w r (p n) := h.mpr g

def ReplacementLaw (w : World) (L T : Nat) :=
  ∀ k a x u s t c e,
    FormN w L k a ∧ FormN w L k (equalN w s t) ∧ FormN w L k c ∧ FormN w L k e ∧
    InstN w L x s u c ∧ InstN w L x t u e ∧ forces w T k a (equalN w s t) ∧
    forces w T k a c → forces w T k a e

theorem Generalization.replacementLaw {L T} (g : Generalization w L T) :
    ReplacementLaw w L T := by
  rintro k a x u s t c e ⟨ha,he,hc,hk,f,i,p,q⟩
  exact (g.imp ha hk).mpr (Provable.replaceUnder ha.openFormula he.openFormula
    hc.openFormula hk.openFormula f i ((g.imp ha he).mp p) ((g.imp ha hc).mp q))

section Existential
variable {L T : Nat} {i j k z : World.Num w}

theorem tag_lt {m n : Nat} (h : m < n) : tag w m < tag w n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tag]
    apply (w.discrete ..).mp
    apply add_le_add_left
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e ▸ le_rfl
    exact (ih e).le

theorem tagInj {m n : Nat} (h : tag w m = tag w n) : m = n :=
  le_antisymm (le_of_not_gt fun g => (tag_lt (w := w) g).ne h.symm)
    (le_of_not_gt fun g => (tag_lt (w := w) g).ne h)

theorem CheckN.negInv {O} (g : CheckN w L O 0 (negN w i)) : CheckN w L O 0 i := by
  obtain ⟨m,s,a,b,k,e,H⟩ := Recorded.casesLast syntaxPersistent g
  obtain ⟨ms,abc⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w ms
  obtain ⟨ab,rfl⟩ := pInj w abc
  obtain ⟨rfl,rfl⟩ := pInj w ab
  rcases H with ⟨_,H⟩|⟨h|h,_⟩|⟨h|h,_⟩
  · rcases H with ⟨r,n,u,v,_,f,_⟩|⟨u,v,c,d,f,_⟩|⟨u,v,f,h,p⟩|
      ⟨u,v,c,d,f,_⟩|⟨x,y,u,v,f,_⟩
    · exact (by decide : (4:Nat) ≠ 2) (tagInj (w := w) (pInj w f).1) |>.elim
    · exact (by decide : (4:Nat) ≠ 3) (tagInj (w := w) (pInj w f).1) |>.elim
    · rw [← (pInj w f).2,← (pInj w h).2] at p
      exact p
    · have e : tag w 4 = tag w 5 := by
        simpa [tag,impN,negN] using (pInj w f).1
      exact ((by decide : (4:Nat) ≠ 5) (tagInj e)).elim
    exact ((by decide : (4:Nat) ≠ 6) (tagInj (w := w) (pInj w f).1)).elim
  · exact (zero_ne_one h).elim
  · exact (tag_ne (w := w) 2 h.symm).elim
  · exact (tag_ne (w := w) 1 h.symm).elim
  exact (tag_ne (w := w) 3 h.symm).elim

theorem InstN.neg (g : InstN w L i j k z) :
    InstN w L i j (negN w k) (negN w z) :=
  Recorded.one syntaxPersistent g fun _ hi =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨k,z,rfl,rfl,hi⟩))⟩⟩

theorem Provable.contra (a : OpenFormula w L i) (b : OpenFormula w L j)
    (g : Provable w L T (impN w i (negN w j))) :
    Provable w L T (impN w j (negN w i)) := by
  refine Provable.mp (Provable.taut (g.checked.imp (b.imp a.neg)) ?_) g (b.imp a.neg)
  intro n u v'
  rcases a.bits n u v' with ha|ha
  · exact ha.negTrue.right.right
  rcases b.bits n u v' with hb|hb
  · exact hb.left.right
  exact (ha.failed hb.negFalse).left

/-- Instantiate the universally quantified negation and use the
Boolean rule for contraposition. -/
theorem Provable.existsIntro (t : CheckN w L unrestricted 1 j) (g : InstN w L i j k z)
    (hz : OpenFormula w L z) (he : OpenFormula w L (negN w (allN w i (negN w k)))) :
    Provable w L T (impN w z (negN w (allN w i (negN w k)))) := by
  have a := CheckN.negInv he
  exact Provable.contra a hz (Recorded.zero hilbertPersistent fun _ =>
    ⟨a.imp hz.neg,.inr (.inr (.inl ⟨i,negN w k,j,negN w z,t,g.neg,rfl⟩))⟩)

theorem Generalization.witness {a n : N} (gen : Generalization w L T)
    (ha : FormN w L n a) (t : CheckN w L unrestricted 1 j) (g : InstN w L i j k z)
    (hz : FormN w L n z) (he : FormN w L n (negN w (allN w i (negN w k))))
    (p : forces w T n a z) : forces w T n a (negN w (allN w i (negN w k))) :=
  (gen.imp ha he).mpr (Provable.trans ha.openFormula hz.openFormula he.openFormula
    ((gen.imp ha hz).mp p) (Provable.existsIntro t g hz.openFormula he.openFormula))
end Existential


open RMModelData (form derivesP inst checked anyName)
local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails

/-- In the open Hilbert calculus the replacement derivation does not
require completeness, consistency or a deductively closed oracle. -/
def openReplacement (L T : Nat) :=
  ((form L (v 0) (v 1) ⋏ form L (v 0) (equalityCode (v 4) (v 5)) ⋏
    form L (v 0) (v 6) ⋏ form L (v 0) (v 7) ⋏
    inst L (v 2) (v 4) (v 3) (v 6) ⋏ inst L (v 2) (v 5) (v 3) (v 7) ⋏
    derivesP L T (impCode (v 1) (equalityCode (v 4) (v 5))) ⋏
    derivesP L T (impCode (v 1) (v 6)) ⟹ derivesP L T (impCode (v 1) (v 7))) 8)

theorem slot (r : Env w) {j : Nat} (h : j < n) : Value w r n (v j) (r j) :=
  fun s e => (ev w s j).trans (e j h)

theorem openReplacementD (L T : Nat) : Derives RCA0 (openReplacement L T) := by
  apply prove
  intro W env
  have val (j) (h : j < 8) := slot env h
  have k := val 0 (by decide)
  have a := val 1 (by decide)
  have x := val 2 (by decide)
  have u := val 3 (by decide)
  have s := val 4 (by decide)
  have t := val 5 (by decide)
  have c := val 6 (by decide)
  have e := val 7 (by decide)
  unfold openReplacement
  refine discharge (impV
    (andV (formV k a) (andV (formV k (s.equal t)) (andV (formV k c) (andV (formV k e)
    (andV (instV x s u c) (andV (instV x t u e)
    (andV (derivesV (a.imp (s.equal t))) (derivesV (a.imp c)))))))))
    (derivesV (a.imp e))) ?_
  rintro ⟨ha,hs,hc,he,g,f,p,q⟩
  exact Provable.replaceUnder ha.openFormula hs.openFormula hc.openFormula he.openFormula g f p q

def openWitness (L T : Nat) :=
  ((form L (v 0) (v 1) ⋏ form L (v 0) (exCode (v 2) (v 3)) ⋏
    checked L anyName one (v 4) ⋏ inst L (v 2) (v 4) (v 3) (v 5) ⋏
    form L (v 0) (v 5) ⋏ derivesP L T (impCode (v 1) (v 5)) ⟹
    derivesP L T (impCode (v 1) (exCode (v 2) (v 3)))) 6)

theorem openWitnessD (L T : Nat) : Derives RCA0 (openWitness L T) := by
  apply prove
  intro W env
  have val (j) (h : j < 6) := slot env h
  have k := val 0 (by decide)
  have a := val 1 (by decide)
  have x := val 2 (by decide)
  have u := val 3 (by decide)
  have t := val 4 (by decide)
  have c := val 5 (by decide)
  have e := (x.all u.neg).neg
  unfold openWitness exCode
  refine discharge (impV (andV (formV k a) (andV (formV k e)
    (andV (checkedV anyV .one t) (andV (instV x t u c)
      (andV (formV k c) (derivesV (a.imp c))))))) (derivesV (a.imp e))) ?_
  rintro ⟨ha,he,ht,hx,hc,g⟩
  exact Provable.trans ha.openFormula hc.openFormula he.openFormula g
    (Provable.existsIntro ht hx hc.openFormula he.openFormula)



def openTransitivity (L T : Nat) :=
  ((form L (v 0) (v 1) ⋏ form L (v 0) (v 2) ⋏ form L (v 0) (v 3) ⋏
    derivesP L T (impCode (v 1) (v 2)) ⋏ derivesP L T (impCode (v 2) (v 3)) ⟹
    derivesP L T (impCode (v 1) (v 3))) 4)

theorem openTransitivityD (L T : Nat) : Derives RCA0 (openTransitivity L T) := by
  apply prove
  intro W env
  have val (j) (h : j < 4) := slot env h
  have k := val 0 (by decide)
  have a := val 1 (by decide)
  have b := val 2 (by decide)
  have c := val 3 (by decide)
  unfold openTransitivity
  refine discharge (impV (andV (formV k a) (andV (formV k b) (andV (formV k c)
    (andV (derivesV (a.imp b)) (derivesV (b.imp c)))))) (derivesV (a.imp c))) ?_
  rintro ⟨ha,hb,hc,p,q⟩
  exact Provable.trans ha.openFormula hb.openFormula hc.openFormula p q

section Truth
variable {L T : Nat} {O : World.Num w → Prop} {i j k : World.Num w}

theorem CheckN.boundVar (i : N) :
    Recorded w (SyntaxN w L O none)
      (nodeN w 1 (P (P i i) 0) (varN w i) (varN w i) 0) := by
  have m : Recorded w (MatchStep w false i i) (P (P i i) 0) :=
    Recorded.zero (matchPersistent _ _ _) fun _ =>
      .inr ⟨i,i,0,rfl,.inl ⟨rfl,rfl⟩⟩
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨1,_,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inl ⟨i,rfl,m⟩⟩⟩⟩)⟩

theorem CheckN.truth : CheckN w L O 0 (initN w) := by
  have h := CheckN.boundVar (w := w) (L := L) (O := O) 0
  have g : Recorded w (SyntaxN w L O none)
      (nodeN w 0 (P (P 0 0) 0) (equalN w (varN w 0) (varN w 0))
        (equalN w (varN w 0) (varN w 0)) 0) :=
    Recorded.one syntaxPersistent h fun _ f =>
      ⟨0,_,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,f,f⟩)⟩⟩
  have e : initN w = allN w 0 (equalN w (varN w 0) (varN w 0)) := by
    simp [initN,allN,equalN,varN,tag]
  rw [e]
  exact Recorded.one syntaxPersistent g fun _ f =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,rfl,f⟩)))⟩⟩

theorem Provable.truth : Provable w L T (initN w) := by
  have m : Recorded w (MatchStep w true 0 0) 0 :=
    Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  have h : CheckN w L unrestricted 1 (varN w 0) :=
    Recorded.zero syntaxPersistent fun _ =>
      ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl
        ⟨0,rfl,.inr ⟨rfl,.inr ⟨rfl,rfl,m⟩⟩⟩⟩)⟩
  have g : OpenFormula w L (equalN w (varN w 0) (varN w 0)) :=
    Recorded.one syntaxPersistent h fun _ f =>
      ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inl ⟨_,_,_,_,rfl,rfl,f,f⟩)⟩⟩
  have e : initN w = allN w 0 (equalN w (varN w 0) (varN w 0)) := by
    simp [initN,allN,equalN,varN,tag]
  rw [e]
  exact (Provable.refl g).gen (e ▸ CheckN.truth)

theorem Provable.refute (a : OpenFormula w L i) (b : OpenFormula w L j)
    (p : Provable w L T (impN w i j)) (q : Provable w L T (impN w i (negN w j))) :
    Provable w L T (negN w i) := by
  refine Provable.mp (Provable.mp (Provable.taut (p.checked.imp (q.checked.imp a.neg)) ?_)
    p (q.checked.imp a.neg)) q a.neg
  intro n u v'
  rcases a.bits n u v' with ha|ha
  · exact ha.negTrue.right.right
  rcases b.bits n u v' with hb|hb
  · exact (ha.failed hb).left
  exact (ha.failed hb.negFalse).left.right

theorem Generalization.truth (g : Generalization w L T) (a : FormN w L k i) :
    forces w T k i (initN w) :=
  (g.imp a CheckN.truth).mpr (Provable.under a.openFormula Provable.truth)


theorem andCode (a b : N) : andN w a b = negN w (impN w a (negN w b)) := by
  simp [andN,negN,impN,tag]

theorem CheckN.conj (a : CheckN w L O 0 i) (b : CheckN w L O 0 j) :
    CheckN w L O 0 (andN w i j) := by
  rw [andCode]
  exact (a.imp b.neg).neg

theorem Provable.conjIff (a : OpenFormula w L i) (b : OpenFormula w L j)
    (c : OpenFormula w L k) :
    Provable w L T (impN w i (andN w j k)) ↔
      Provable w L T (impN w i j) ∧ Provable w L T (impN w i k) := by
  have bc := b.conj c
  rw [andCode] at bc ⊢
  constructor
  · intro p
    constructor
    · refine Provable.trans a bc b p (Provable.taut (bc.imp b) ?_)
      intro n u v'
      rcases b.bits n u v' with hb|hb
      · exact hb.left.negFalse.left
      exact hb.right
    · refine Provable.trans a bc c p (Provable.taut (bc.imp c) ?_)
      intro n u v'
      rcases c.bits n u v' with hc|hc
      · exact hc.negTrue.right.negFalse.left
      exact hc.right
  rintro ⟨p,q⟩
  refine Provable.mp (Provable.mp (Provable.taut (p.checked.imp (q.checked.imp (a.imp bc))) ?_)
    p (q.checked.imp (a.imp bc))) q (a.imp bc)
  intro n u v'
  rcases a.bits n u v' with ha|ha
  · exact ha.left.right.right
  rcases b.bits n u v' with hb|hb
  · exact (ha.failed hb).left
  rcases c.bits n u v' with hc|hc
  · exact (ha.failed hc).left.right
  exact (hb.failed hc.negFalse).negTrue.right.right.right

theorem Generalization.conjIff {n : N} (g : Generalization w L T)
    (a : FormN w L n i) (b : FormN w L n j) (c : FormN w L n k) :
    forces w T n i (andN w j k) ↔ forces w T n i j ∧ forces w T n i k := by
  rw [g.imp a (CheckN.conj b c),g.imp a b,g.imp a c]
  exact Provable.conjIff a.openFormula b.openFormula c.openFormula

end Truth

/- Positive definability in a number context. Every new variable gets
one slot. A bounded loop names its bound in a separate slot. -/
namespace Positive

structure Context (w : World) (ι : Type) where
  next : Nat
  env : ι → Env w
variable {ι : Type} {Γ : Context w ι}
def Context.push (Γ : Context w ι) : Context w (ι × N) :=
  ⟨Γ.next+1, fun i => update (Γ.env i.1) Γ.next i.2⟩

def Term (Γ : Context w ι) (f : ι → N) :=
  ∃ t, ∀ i, Value w (Γ.env i) Γ.next t (f i)

def Def (Γ : Context w ι) (p : ι → Prop) :=
  ∃ a, Pos a ∧ ∀ i r, (∀ j, j < Γ.next → r j = Γ.env i j) → (S w r a ↔ p i)

variable {f g h q : ι → World.Num w} {p u : ι → Prop}

theorem Term.up (e : Term Γ f) : Term Γ.push (fun i => f i.1) := by
  obtain ⟨t,H⟩ := e
  refine ⟨t,fun i => (H i.1).lift ?_⟩
  exact ⟨Nat.le_add_right _ _,fun j hj => update_of_ne hj.ne _ _⟩

theorem Term.last : Term Γ.push (fun i => i.2) :=
  ⟨v Γ.next,fun i s h => (ev ..).trans ((h Γ.next (by simp [Context.push])).trans (update_self ..))⟩

theorem Term.slot (j) (hj : j < Γ.next) : Term Γ (fun i => Γ.env i j) :=
  ⟨v j,fun _ => Bridge.slot _ hj⟩

theorem Term.zero : Term Γ (fun _ => 0) := ⟨Arithmetic.zero,fun _ => .zero⟩
theorem Term.one : Term Γ (fun _ => 1) := ⟨TwoSort.one,fun _ => .one⟩
theorem Term.tag (i) : Term Γ (fun _ => Bridge.tag w i) :=
  ⟨Arithmetic.numeral i,fun _ => Value.tag _⟩
theorem Term.succ (e : Term Γ f) : Term Γ (fun i => f i + 1) := by
  obtain ⟨t,H⟩ := e
  exact ⟨Arithmetic.succ t,fun i => (H i).succ⟩
theorem Term.pair (e : Term Γ f) (a : Term Γ g) : Term Γ (fun i => P (f i) (g i)) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨RM.pair t s,fun i => (H i).pair (G i)⟩

theorem Def.eq (e : Term Γ f) (a : Term Γ g) : Def Γ (fun i => f i = g i) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨.equal t s,.basic (.equal ..),fun i r h => (sEq ..).trans (by rw [H i r h,G i r h])⟩
theorem Def.ne (e : Term Γ f) (a : Term Γ g) : Def Γ (fun i => ¬f i = g i) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨(Formula.equal t s).neg,.basic (.neg (.equal ..)),fun i r h =>
    (sNeg ..).trans (not_congr ((sEq ..).trans (by rw [H i r h,G i r h])))⟩
theorem Def.lt (e : Term Γ f) (a : Term Γ g) : Def Γ (fun i => f i < g i) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨TwoSort.lt t s,.basic (.cmp true ..),fun i r h => (sLt ..).trans (by rw [H i r h,G i r h])⟩
theorem Def.le (e : Term Γ f) (a : Term Γ g) : Def Γ (fun i => f i ≤ g i) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨TwoSort.le t s,.basic (.cmp false ..),fun i r h => (sLe ..).trans (by rw [H i r h,G i r h])⟩
theorem Def.mem {U} (e : Term Γ f) : Def Γ (fun i => memberN w U (f i)) := by
  obtain ⟨t,H⟩ := e
  exact ⟨.mem t U,.basic (.mem ..),fun i r h => (sMember ..).trans (by rw [H i r h])⟩

theorem Def.read (e : Term Γ f) (a : Term Γ g) (l : Term Γ h) (k : Term Γ q) :
    Def Γ (fun i => q i = R (f i) (g i) (h i)) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  obtain ⟨x,X⟩ := l
  obtain ⟨y,Y⟩ := k
  exact ⟨RMRecords.read t s x y,.basic (readD ..),fun i r h' =>
    (sRead ..).trans (by rw [H i r h',G i r h',X i r h',Y i r h'])⟩

theorem Def.and (e : Def Γ p) (a : Def Γ u) : Def Γ (fun i => p i ∧ u i) := by
  obtain ⟨t,H,F⟩ := e
  obtain ⟨s,G,K⟩ := a
  exact ⟨t.conj s,.both H G,fun i r h => (sAnd ..).trans (and_congr (F i r h) (K i r h))⟩
theorem Def.or (e : Def Γ p) (a : Def Γ u) : Def Γ (fun i => p i ∨ u i) := by
  obtain ⟨t,H,F⟩ := e
  obtain ⟨s,G,K⟩ := a
  exact ⟨t.disj s,.either H G,fun i r h => (sOr ..).trans (or_congr (F i r h) (K i r h))⟩

theorem Def.ex {F : ι → N → Prop} (e : Def Γ.push (fun i => F i.1 i.2)) :
    Def Γ (fun i => ∃ x, F i x) := by
  obtain ⟨a,h,g⟩ := e
  refine ⟨.ex Γ.next a,.ex _ h,fun i r hr => (sEx ..).trans (exists_congr fun x =>
    g (i,x) _ ?_)⟩
  intro j hj
  simp only [Context.push] at *
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with e|e
  · simp [e]
  simp [e.ne,hr j e]

theorem Def.loop {F : ι → N → Prop} (a : Term Γ f)
    (e : Def Γ.push (fun i => F i.1 i.2)) :
    Def Γ (fun i => ∀ j, j < f i → F i j) := by
  obtain ⟨t,H⟩ := a
  obtain ⟨u,h,g⟩ := e
  let n := Γ.next
  have hn : n ≠ n+1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  refine ⟨.ex (n+1) (.conj (.equal (v (n+1)) t) (boundedAll true n (v (n+1)) u)),
    .ex _ (.both (.basic (.equal ..)) (.loop _ _ hn h)),fun i r hr => ?_⟩
  have ht (x) : E w (update r (n+1) x) t = f i :=
    H i _ fun j hj => (update_of_ne (show j ≠ n+1 by unfold n; omega) _ _).trans (hr j hj)
  have hu (x y) : S w (update (update r (n+1) x) n y) u ↔ F i y := by
    refine g (i,y) _ ?_
    intro j hj
    change j < n+1 at hj
    change _ = update (Γ.env i) n y j
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|e
    · simp
    rw [update_of_ne e.ne,update_of_ne hj.ne,update_of_ne e.ne,hr j e]
  simp [sEx,sAnd,sEq,sLoop _ _ _ _ _ hn,ht,hu]

theorem Def.congr (e : Def Γ p) (a : ∀ i, p i ↔ u i) : Def Γ u := by
  rw [← show p = u from funext fun i => propext (a i)]
  exact e

theorem Def.readAt {F : ι → N → Prop} (a : Term Γ f) (b : Term Γ g)
    (c : Term Γ h) (d : Def Γ.push (fun i => F i.1 i.2)) :
    Def Γ (fun i => F i (R (f i) (g i) (h i))) := by
  have H : Def Γ (fun i => ∃ y, y = R (f i) (g i) (h i) ∧ F i y) :=
    Def.ex ((Def.read a.up b.up c.up .last).and d)
  exact H.congr (by simp)

theorem Def.before (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) (d : Term Γ q) :
    Def Γ (fun i => Before w (f i) (g i) (h i) (q i)) := by
  unfold Before
  apply Def.ex
  exact (Def.lt .last c.up).and (.read a.up b.up .last d.up)

theorem Def.recorded {F : ι → Rule w} (a : Term Γ f)
    (d : Def Γ.push.push.push.push.push (fun i =>
      F i.1.1.1.1.1 (Before w i.1.1.1.1.2 i.1.1.1.2 i.1.2) i.2)) :
    Def Γ (fun i => Recorded w (F i) (f i)) := by
  unfold Recorded Record
  apply Def.ex
  apply Def.ex
  apply Def.ex
  refine Def.and (Def.read Term.last.up.up Term.last.up .last a.up.up.up) ?_
  apply Def.loop Term.last.succ
  exact Def.readAt (F := fun i => F i.1.1.1.1 (Before w i.1.1.1.2 i.1.1.2 i.2))
    Term.last.up.up.up Term.last.up.up .last d

theorem Def.stack {e} (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun i => Recorded w (StackStep w e (f i)) (g i)) := by
  apply Def.recorded b
  unfold StackStep
  apply Def.or (Def.eq .last .zero)
  apply Def.ex
  apply Def.ex
  apply Def.ex
  refine Def.and (.eq Term.last.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
    (.and (.ne a.up.up.up.up.up.up.up.up ?_) ?_)
  · cases e
    · exact Term.last.up.up
    exact Term.last.up
  exact Def.before Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
    Term.last.up.up.up.up .last

theorem Def.matchStack {e} (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) :
    Def Γ (fun i => Recorded w (MatchStep w e (f i) (g i)) (h i)) := by
  apply Def.recorded c
  unfold MatchStep
  apply Def.or
  · cases e
    · exact Def.ne .zero .zero
    exact Def.eq .last .zero
  apply Def.ex
  apply Def.ex
  apply Def.ex
  refine Def.and (.eq Term.last.up.up.up (.pair (.pair Term.last.up.up Term.last.up) .last))
    (.or ?_ (.and (.ne a.up.up.up.up.up.up.up.up Term.last.up.up)
      (.and (.ne b.up.up.up.up.up.up.up.up Term.last.up) ?_)))
  · cases e
    · exact Def.and (.eq a.up.up.up.up.up.up.up.up Term.last.up.up)
        (.eq b.up.up.up.up.up.up.up.up Term.last.up)
    exact Def.ne .zero .zero
  exact Def.before Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up
    Term.last.up.up.up.up .last


theorem Term.imp (e : Term Γ f) (a : Term Γ g) :
    Term Γ (fun i => impN w (f i) (g i)) := by
  obtain ⟨t,H⟩ := e
  obtain ⟨s,G⟩ := a
  exact ⟨impCode t s,fun i => (H i).imp (G i)⟩

theorem Def.allowed {any : Bool} (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun i => if any then (0:N) = 0 else g i < f i) := by
  cases any
  · exact Def.lt b a
  exact Def.eq .zero .zero

theorem Def.sub {enabled : Bool} {u v i j k : ι → N} (hs : Term Γ f) (ht : Term Γ g)
    (hb : Term Γ h) (hd : Term Γ q) (hi : Term Γ i) (a : Term Γ u) (b : Term Γ v)
    (c : Term Γ j) (d : Term Γ k) :
    Def Γ (fun z => subN w (if enabled then some (f z,g z) else none)
      (Before w (h z) (q z) (i z)) (u z) (v z) (j z) (k z)) := by
  cases enabled
  · exact Def.and (.eq c d) (.matchStack b b a)
  exact Def.or (.and (.eq b hs) (.and (.stack b a) (.and (.eq d ht)
    (.before hb hd hi (.pair (.pair (.tag 3) a) (.pair (.pair ht ht) .zero))))))
    (.and (.ne b hs) (.and (.eq c d) (.matchStack b b a)))

set_option maxHeartbeats 1600000 in
theorem Def.syntaxTrace {L} (any enabled : Bool) (hk : Term Γ f) (hs : Term Γ g)
    (ht : Term Γ h) (hgoal : Term Γ q) :
    Def Γ (fun i => Recorded w (SyntaxN w L
      (fun x => if any then (0:N) = 0 else x < f i)
      (if enabled then some (g i,h i) else none)) (q i)) := by
  apply Def.recorded hgoal
  unfold SyntaxN
  exact (Def.ex (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.pair Term.last.up.up.up.up Term.last.up.up.up) (Term.pair (Term.pair Term.last.up.up Term.last.up) Term.last)))
    (Def.or (Def.and (Def.eq Term.last.up.up.up.up Term.zero)
      (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.mem (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last.up.up)))
        (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 2) (Term.pair Term.last.up.up.up Term.last.up)))
        (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 2) (Term.pair Term.last.up.up.up Term.last)))
        (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair (Term.tag 2) Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up Term.last) Term.last.up.up))))))))))
      (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 3) (Term.pair Term.last.up.up.up Term.last.up.up)))
        (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 3) (Term.pair Term.last.up Term.last)))
        (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.one Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up.up Term.last.up) Term.zero)))
        (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.one Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up Term.last) Term.zero))))))))))
      (Def.or (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up (Term.pair (Term.tag 4) Term.last.up))
        (Def.and (Def.eq Term.last.up.up.up (Term.pair (Term.tag 4) Term.last))
        (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.zero Term.last.up.up.up.up.up) (Term.pair (Term.pair Term.last.up Term.last) Term.zero)))))))
      (Def.or (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.imp Term.last.up.up.up Term.last.up.up))
        (Def.and (Def.eq Term.last.up.up.up.up.up (Term.imp Term.last.up Term.last))
        (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.zero Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up.up Term.last.up) Term.zero)))
        (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.zero Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up Term.last) Term.zero))))))))))
      (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair (Term.tag 6) (Term.pair Term.last.up.up.up Term.last.up)))
      (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair (Term.tag 6) (Term.pair Term.last.up.up Term.last)))
      (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.zero (Term.pair (Term.pair Term.last.up.up.up Term.last.up.up) Term.last.up.up.up.up.up.up.up)) (Term.pair (Term.pair Term.last.up Term.last) Term.zero))))))))))))))
    (Def.or (Def.and (Def.or (Def.eq Term.last.up.up.up.up Term.one)
        (Def.eq Term.last.up.up.up.up (Term.tag 3)))
      (Def.or (Def.ex (Def.and (Def.eq Term.last.up.up.up (Term.pair Term.zero Term.last))
        (Def.or (Def.and (Def.eq Term.last.up.up.up.up.up (Term.tag 3))
          (Def.and (Def.eq Term.last.up.up.up Term.last.up.up)
          (Def.stack Term.last Term.last.up.up.up.up)))
        (Def.and (Def.eq Term.last.up.up.up.up.up Term.one)
        (Def.or (Def.ex (Def.and (Def.eq Term.last.up.up.up (Term.pair Term.zero Term.last))
          (Def.matchStack Term.last.up Term.last Term.last.up.up.up.up.up)))
        (Def.and (Def.allowed (any := any) hk.up.up.up.up.up.up.up.up.up.up.up Term.last)
        (Def.sub (enabled := enabled) hs.up.up.up.up.up.up.up.up.up.up.up ht.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up Term.last.up.up.up.up Term.last Term.last.up.up.up Term.last.up.up)))))))
      (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.mem (Term.pair Term.zero (Term.pair Term.last.up.up.up Term.last.up.up)))
      (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last.up)))
      (Def.and (Def.eq Term.last.up.up.up.up.up (Term.pair Term.one (Term.pair Term.last.up.up.up Term.last)))
      (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair (Term.succ Term.last.up.up.up.up.up.up.up.up) Term.last.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up Term.last) Term.last.up.up))))))))))))
    (Def.and (Def.or (Def.eq Term.last.up.up.up.up (Term.tag 2))
      (Def.eq Term.last.up.up.up.up (Term.tag 4)))
    (Def.or (Def.and (Def.eq Term.last Term.zero)
      (Def.and (Def.eq Term.last.up.up Term.zero)
      (Def.eq Term.last.up Term.zero)))
    (Def.ex (Def.ex (Def.ex (Def.ex (Def.ex (Def.ex (Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up.up.up (Term.succ Term.last))
    (Def.and (Def.eq Term.last.up.up.up.up.up.up (Term.succ Term.last.up.up.up.up.up))
    (Def.and (Def.eq Term.last.up.up.up.up.up.up.up.up (Term.pair Term.last.up.up.up.up Term.last.up.up))
    (Def.and (Def.eq Term.last.up.up.up.up.up.up.up (Term.pair Term.last.up.up.up Term.last.up))
    (Def.and (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.last Term.last.up.up.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up.up.up Term.last.up.up.up) Term.zero)))
    (Def.before Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up.up.up.up (Term.pair (Term.pair Term.last.up.up.up.up.up.up.up.up.up.up Term.last.up.up.up.up.up.up.up.up.up) (Term.pair (Term.pair Term.last.up.up Term.last.up) Term.last.up.up.up.up.up))))))))))))))))))))))))


theorem Term.node {k : ι → N} (a : Term Γ f) (b : Term Γ g) (c : Term Γ h)
    (d : Term Γ q) (e : Term Γ k) :
    Term Γ (fun i => nodeN w (f i) (g i) (h i) (q i) (k i)) :=
  (a.pair b).pair ((c.pair d).pair e)
theorem Term.all (a : Term Γ f) (b : Term Γ g) :
    Term Γ (fun i => allN w (f i) (g i)) :=
  (Term.tag 6).pair (a.pair b)
theorem Term.neg (a : Term Γ f) : Term Γ (fun i => negN w (f i)) :=
  (Term.tag 4).pair a
theorem Term.add (a : Term Γ f) (b : Term Γ g) :
    Term Γ (fun i => f i + g i) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  exact ⟨Arithmetic.add x y,fun i r e => (D03.ea ..).trans (congrArg₂ (·+·) (hx i r e) (hy i r e))⟩

theorem Def.form {L} (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun i => FormN w L (f i) (g i)) :=
  Def.syntaxTrace false false a .zero .zero (Term.zero.node .zero b b .zero)
theorem Def.checked {L} (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun i => CheckN w L unrestricted (f i) (g i)) :=
  Def.syntaxTrace true false .zero .zero .zero (a.node .zero b b .zero)
theorem Def.inst {L} (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) (d : Term Γ q) :
    Def Γ (fun i => InstN w L (f i) (g i) (h i) (q i)) :=
  Def.syntaxTrace true true .zero a b (Term.zero.node .zero c d .zero)

def fixed (r : Env w) (n : Nat) : Context w Unit := ⟨n,fun _ => r⟩
def Unary (w : World) (Q : w.Num → Prop) :=
  ∃ r n, Def (fixed (w := w) r n).push (fun i => Q i.2)

theorem param (r : Env w) {n j : Nat} (h : j < n) :
    Term (fixed r n).push (fun _ => r j) :=
  (Term.slot (Γ := fixed r n) j h).up

theorem induction {Q : N → Prop} (e : Unary w Q) (base : Q 0)
    (step : ∀ i, Q i → Q (i+1)) (n : N) : Q n := by
  obtain ⟨r,m,a,ha,s⟩ := e
  exact D03.ind w r m ha Q (fun x => s ((),x) _ (fun _ _ => rfl)) base step n

theorem throughRecord {Q : N → Prop} (e : Unary w Q) (b d l : N)
    (step : ∀ i, i < l → (∀ j, j < i → Q (R b d j)) → Q (R b d i)) :
    ∀ i, i < l → Q (R b d i) := by
  obtain ⟨r,n,a,ha,s⟩ := e
  let t := update (update (update r (n+1) l) (n+2) b) (n+3) d
  let u := boundedAll true (n+5) (v (n+4)) (.disj (le (v (n+1)) (v (n+5)))
    (.ex n (.conj (read (v (n+2)) (v (n+3)) (v (n+5)) (v n)) a)))
  have hu : Pos u := .loop (n+5) (n+4) (by omega) (.either (.basic (.cmp false ..))
    (.ex _ (.both (.basic (readD ..)) ha)))
  let ok := fun m => ∀ j, j < m → l ≤ j ∨ Q (R b d j)
  have H : ok l := by
    refine D03.ind w t (n+4) hu ok ?_ (fun j hj => ((w.nn j).not_gt hj).elim) ?_ l
    · intro m
      have g (j x) : S w (update (update (update t (n+4) m) (n+5) j) n x) a ↔ Q x := by
        refine s ((),x) _ ?_
        intro i hi
        change i < n+1 at hi
        change _ = update r n x i
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
        · simp
        simp (disch := omega) [t,update_of_ne]
      simp only [u,sLoop _ _ _ _ _ (by omega : n+5 ≠ n+4),sOr,sLe,ev,sEx,sAnd,sRead,g]
      simp (disch := omega) [ok,t,update_of_ne]
    intro m ih i hi
    rcases RMGraphs.below w hi with h|rfl
    · exact ih i h
    rcases le_or_gt l i with h|h
    · exact Or.inl h
    exact Or.inr (step i h fun j hj => (ih j hj).resolve_left (hj.trans h).not_ge)
  exact fun i h => (H i h).resolve_left h.not_ge

theorem onTrace {Q : N → Prop} (e : Unary w Q) {F : Rule w} {z}
    (h : Recorded w F z) (step : ∀ p q, F p q → (∀ x, p x → Q x) → Q q) : Q z := by
  obtain ⟨b,d,l,rfl,g⟩ := h
  refine throughRecord e b d (l+1) ?_ l ((w.discrete ..).mp le_rfl)
  intro i hi ih
  refine step _ _ (g i hi) ?_
  rintro x ⟨j,hj,rfl⟩
  exact ih j hj


end Positive
open PC2D1.FND05.RMSyntax.Bridge.Positive

theorem tailSmall (i j : N) : j < P i j := by
  unfold pairN
  have h : j ≤ (i+j)*(i+j) := by
    rcases (w.nn (i+j)).eq_or_lt with h|h
    · rw [← h,zero_mul]
      exact (le_add_of_nonneg_left (w.nn i)).trans_eq h.symm
    exact (le_add_of_nonneg_left (w.nn i)).trans (w.leProd _ h)
  exact RMTables.ltNext.mpr (h.trans (le_add_of_nonneg_right (w.nn _)))

/-- A table for adding a fixed suffix to binder stacks. We do not
require that irrelevant lines of the old trace have well-formed stacks. -/
def SuffixTable (w : World) (t b d n : w.Num) :=
  ∀ i, i < n → ∃ z, z = RMGraphs.entry w b d i ∧ (¬ i = 0 ∨ z = t) ∧
    ∀ a, a < i+1 → ∀ c, c < i+1 → ¬ i = pairN w a c ∨ ∃ u, u = RMGraphs.entry w b d c ∧ z = pairN w a u

theorem suffixPositive (t : N) :
    Positive.Unary w (fun n => ∃ b d, SuffixTable w t b d n) := by
  let r : Env w := fun _ => t
  have T := param r (by decide : 0 < 1)
  refine ⟨r,1,?_⟩
  unfold SuffixTable
  apply Def.ex
  apply Def.ex
  apply Def.loop Term.last.up.up
  apply Def.ex
  apply Def.and (Def.read Term.last.up.up.up Term.last.up.up Term.last.up .last)
  apply Def.and (Def.or (Def.ne Term.last.up .zero) (Def.eq .last T.up.up.up.up))
  apply Def.loop Term.last.up.succ
  apply Def.loop Term.last.up.up.succ
  apply Def.or (Def.ne Term.last.up.up.up (.pair Term.last.up .last))
  apply Def.ex
  exact Def.and (.read Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up .last)
    (.eq Term.last.up.up.up (.pair Term.last.up.up .last))

theorem suffixTable (t n : N) : ∃ b d, SuffixTable w t b d n := by
  refine Positive.induction (suffixPositive t)
    ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ n
  rintro i ⟨b,d,h⟩
  have choice : ∃ z, (i = 0 → z = t) ∧ ∀ a c, i = P a c → z = P a (R b d c) := by
    by_cases g : ∃ a c, i = P a c
    · obtain ⟨a,c,rfl⟩ := g
      refine ⟨P a (R b d c),fun e => ((lt_of_le_of_lt (w.nn _) (tailSmall a c)).ne' e).elim,?_⟩
      intro x y e
      obtain ⟨rfl,rfl⟩ := pInj w e
      rfl
    exact ⟨t,fun _ => rfl,fun a c e => (g ⟨a,c,e⟩).elim⟩
  obtain ⟨z,hz,f⟩ := choice
  obtain ⟨B,D,e,g⟩ := push w b d i z
  refine ⟨B,D,?_⟩
  intro j hj
  rcases RMGraphs.below w hj with ji|rfl
  · obtain ⟨u,v,k,H⟩ := h j ji
    refine ⟨u,v.trans (e j ji).symm,k,?_⟩
    intro a ha c hc
    rw [e c (lt_of_le_of_lt (RMTables.ltNext.mp hc) ji)]
    exact H a ha c hc
  refine ⟨z,g.symm,or_iff_not_imp_left.mpr (fun y => hz (not_not.mp y)),?_⟩
  intro a _ c _
  by_cases p : j = P a c
  · have cj := tailSmall (w := w) a c
    rw [← p] at cj
    exact Or.inr ⟨_,(e c cj).symm,f a c p⟩
  exact Or.inl p

section
variable {t b d n : World.Num w}
theorem SuffixTable.nil (h : SuffixTable w t b d n) (hn : 0 < n) : R b d 0 = t := by
  obtain ⟨_,rfl,p,_⟩ := h 0 hn
  exact p.resolve_left (not_not.mpr rfl)

theorem SuffixTable.cons (h : SuffixTable w t b d n) {a c : N}
    (hn : P a c < n) : R b d (P a c) = P a (R b d c) := by
  obtain ⟨_,rfl,_,q⟩ := h _ hn
  obtain ⟨f,g⟩ := pBound w a c
  obtain ⟨_,rfl,e⟩ := (q a (RMTables.ltNext.mpr f) c (RMTables.ltNext.mpr g)).resolve_left
    (not_not.mpr rfl)
  exact e
end


section Stack
variable {T B D M X Y Z : World.Num w}

theorem suffixMatch {e f : Bool} (tab : SuffixTable w T B D M)
    (h : Recorded w (MatchStep w e X Y) Z) (hz : Z < M)
    (free : e = true → Recorded w (MatchStep w f X Y) T)
    (bound : e = false → f = false) :
    Recorded w (MatchStep w f X Y) (R B D Z) := by
  let Q := fun i => M ≤ i ∨ ∃ z, z = R B D i ∧ Recorded w (MatchStep w f X Y) z
  have pos : Positive.Unary w Q := by
    let r : Env w := fun i => match i with
      | 0 => M | 1 => B | 2 => D | 3 => X | _ => Y
    have v' (j) (hj : j < 5) := param r hj
    refine ⟨r,5,?_⟩
    unfold Q
    apply Def.or (Def.le (v' 0 (by decide)) .last)
    apply Def.ex
    exact Def.and (.read (v' 1 (by decide)).up (v' 2 (by decide)).up Term.last.up .last)
      (.matchStack (v' 3 (by decide)).up (v' 4 (by decide)).up .last)
  suffices Q Z by
    obtain ⟨_,rfl,g⟩ := this.resolve_left hz.not_ge
    exact g
  refine Positive.onTrace pos h ?_
  intro p q step ih
  rcases le_or_gt M q with g|g
  · exact Or.inl g
  refine Or.inr ⟨_,rfl,?_⟩
  rcases step with l|⟨i,j,u,rfl,t⟩
  · cases e
    · exact (l rfl).elim
    change q = 0 at l
    subst q
    rw [tab.nil g]
    exact free rfl
  rw [tab.cons g]
  rcases t with t|⟨l,k,a⟩
  · cases e
    · rw [bound rfl]
      exact Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨i,j,_,rfl,.inl t⟩
    exact (t rfl).elim
  have hu := (tailSmall _ _).trans g
  obtain ⟨_,rfl,b⟩ := (ih _ a).resolve_left hu.not_ge
  exact Recorded.one (matchPersistent _ _ _) b fun _ c => .inr ⟨i,j,_,rfl,.inr ⟨l,k,c⟩⟩

theorem freeAbsent (target : Bool) (h : Recorded w (MatchStep w true X X) Z) :
    Recorded w (StackStep w target X) Z := by
  have pos : Positive.Unary w (Recorded w (StackStep w target X)) :=
    ⟨fun _ => X,1,Def.stack (param (fun _ => X) (by decide : 0 < 1)) .last⟩
  refine Positive.onTrace pos h ?_
  rintro p q (h|⟨i,j,u,rfl,h|⟨l,k,g⟩⟩) ih
  · exact Recorded.zero (stackPersistent _ _) fun _ => .inl h
  · exact (h rfl).elim
  refine Recorded.one (stackPersistent _ _) (ih _ g) fun _ a => .inr ⟨i,j,u,rfl,?_,a⟩
  cases target
  · exact l
  exact k
end Stack


variable (w)
def Shifted (L : Nat) (O : N → Prop) (σ : Option (N × N)) (F : N → N) (q : N) :=
  ∃ m s a b k, q = nodeN w m s a b k ∧
    (m = tag w 3 ∨ m = tag w 4 ∨
     Recorded w (SyntaxN w L O σ) (nodeN w m (F s) a b k))
variable {w}

section Movement
variable {L : Nat} {O U : World.Num w → Prop} {σ : Option (World.Num w × World.Num w)}
  {F : World.Num w → World.Num w} {m' s' a' b' k' : World.Num w}

theorem Shifted.get (h : Shifted w L O σ F (nodeN w m' s' a' b' k'))
    {j : Nat} (hj : j ≤ 2) (e : m' = tag w j) :
    Recorded w (SyntaxN w L O σ) (nodeN w m' (F s') a' b' k') := by
  obtain ⟨m,s,a,b,k,t,u⟩ := h
  obtain ⟨ms,r⟩ := pInj w t
  obtain ⟨rfl,rfl⟩ := pInj w ms
  obtain ⟨ab,rfl⟩ := pInj w r
  obtain ⟨rfl,rfl⟩ := pInj w ab
  rcases u with h|h|h
  · have := tagInj (e.symm.trans h)
    omega
  · have := tagInj (e.symm.trans h)
    omega
  exact h

theorem tagTwo : tag w 2 = 1+1 := by simp [tag]
theorem nodeBound : s' ≤ nodeN w m' s' a' b' k' :=
  (pBound w m' s').2.trans (pBound w _ _).1

/-- Rebuild the ordinary modes of a syntax record. The auxiliary
capture tests in modes 3 and 4 are not reachable from a check
without substitution. -/
theorem moveStep {p : N → Prop} {q M}
    (h : SyntaxN w L O none p q) (bound : q < M)
    (small : ∀ x, p x → x < M)
    (cons : ∀ i j s, P (P i j) s < M → F (P (P i j) s) = P (P i j) (F s))
    (var : ∀ x b s k, s < M →
      ((∃ y, b = varN w y ∧ Recorded w (MatchStep w false x y) s) ∨
        (O x ∧ subN w none p s x (varN w x) b)) →
      Recorded w (SyntaxN w L U σ) (nodeN w 1 (F s) (varN w x) b k))
    (ih : ∀ x, p x → Shifted w L U σ F x) :
    Shifted w L U σ F q := by
  obtain ⟨m,s,a,b,k,rfl,H⟩ := h
  refine ⟨m,s,a,b,k,rfl,?_⟩
  rcases H with ⟨rfl,H⟩|⟨hm,H⟩|⟨hm,H⟩
  · right; right
    rcases H with ⟨r,n,u,v,g,rfl,rfl,t⟩|⟨u,v,c,d,rfl,rfl,t,l⟩|⟨u,v,rfl,rfl,t⟩|
      ⟨u,v,c,d,rfl,rfl,t,l⟩|⟨x,y,u,v,rfl,rfl,t⟩
    · exact Recorded.one syntaxPersistent ((ih _ t).get (j := 2) le_rfl rfl)
        fun _ i => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inl ⟨r,n,u,v,g,rfl,rfl,i⟩⟩⟩
    · exact Recorded.two syntaxPersistent
        ((ih _ t).get (j := 1) (by decide) tagOne.symm)
        ((ih _ l).get (j := 1) (by decide) tagOne.symm)
        fun _ i j => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inl ⟨u,v,c,d,rfl,rfl,i,j⟩)⟩⟩
    · exact Recorded.one syntaxPersistent ((ih _ t).get (j := 0) (by decide) rfl)
        fun _ i => ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inl ⟨u,v,rfl,rfl,i⟩))⟩⟩
    · exact Recorded.two syntaxPersistent ((ih _ t).get (j := 0) (by decide) rfl)
        ((ih _ l).get (j := 0) (by decide) rfl) fun _ i j =>
          ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inl ⟨u,v,c,d,rfl,rfl,i,j⟩)))⟩⟩
    have f := (ih _ t).get (j := 0) (by decide) rfl
    rw [cons x y s (nodeBound.trans_lt (small _ t))] at f
    exact Recorded.one syntaxPersistent f fun _ i =>
      ⟨0,_,_,_,k,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨x,y,u,v,rfl,rfl,i⟩)))⟩⟩
  · rcases hm with rfl|hm
    case inr => exact Or.inl hm
    right; right
    rcases H with ⟨x,rfl,g⟩|⟨r,n,u,v,g,rfl,rfl,t⟩
    · rcases g with ⟨e,_⟩|⟨_,g⟩
      · exact ((by decide : (1:Nat) ≠ 3) (tagInj (tagOne.trans e))).elim
      exact var x b s k (nodeBound.trans_lt bound) g
    exact Recorded.one syntaxPersistent ((ih _ t).get (j := 2) le_rfl tagTwo.symm)
      fun _ i => ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inr ⟨r,n,u,v,g,rfl,rfl,i⟩⟩)⟩
  · rcases hm with rfl|hm
    case inr => exact Or.inr (.inl hm)
    right; right
    rcases H with ⟨rfl,rfl,rfl⟩|⟨n,i,j,u,v,r,f,g,c,d,t,l⟩
    · exact Recorded.zero syntaxPersistent fun _ =>
        ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inl ⟨rfl,rfl,rfl⟩⟩)⟩
    have er : r = tag w 1 := add_right_cancel f.symm
    subst a b k
    exact Recorded.two syntaxPersistent ((ih _ t).get (j := 1) (by decide) er)
      ((ih _ l).get (j := 2) le_rfl rfl)
      fun _ A B => ⟨_,_,_,_,_,rfl,.inr (.inr ⟨.inl rfl,.inr ⟨n,i,j,u,v,r,f,rfl,rfl,rfl,A,B⟩⟩)⟩
end Movement


section Movement
variable {L : Nat} {O U : World.Num w → Prop} {σ : Option (World.Num w × World.Num w)}
  {F : World.Num w → World.Num w} {a' k' : World.Num w}

theorem shiftTablePos (L : Nat) (k b d : N) :
    Positive.Unary w (Shifted w L (fun x => x < k) none (R b d)) := by
  let r : Env w := fun i => match i with | 0 => k | 1 => b | _ => d
  have v' (j) (hj : j < 3) := param r hj
  refine ⟨r,3,?_⟩
  unfold Shifted
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  simp_rw [show ∀ m s a c n, Recorded w (SyntaxN w L (fun x => x < k) none)
      (nodeN w m (R b d s) a c n) ↔ ∃ z, z = R b d s ∧
        Recorded w (SyntaxN w L (fun x => x < k) none) (nodeN w m z a c n) from
      fun _ _ _ _ _ => by simp]
  apply Def.ex
  exact Def.and (.read (v' 1 (by decide)).up.up.up.up.up.up (v' 2 (by decide)).up.up.up.up.up.up
    Term.last.up.up.up.up .last)
    (.syntaxTrace false false (v' 0 (by decide)).up.up.up.up.up.up .zero .zero
      (Term.node Term.last.up.up.up.up.up .last Term.last.up.up.up Term.last.up.up Term.last.up))

theorem shiftIdPos (L : Nat) (i : N) :
    Positive.Unary w (Shifted w L unrestricted (some (i,varN w i)) id) := by
  let r : Env w := fun _ => i
  have v' := param r (by decide : 0 < 1)
  refine ⟨r,1,?_⟩
  unfold Shifted
  iterate 5 apply Def.ex
  apply Def.and (Def.eq Term.last.up.up.up.up.up
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 3))
  apply Def.or (Def.eq Term.last.up.up.up.up (.tag 4))
  exact Def.syntaxTrace true true .zero v'.up.up.up.up.up (.pair .zero v'.up.up.up.up.up)
    (Term.node Term.last.up.up.up.up Term.last.up.up.up Term.last.up.up Term.last.up .last)

theorem moveRoot {B D l : N}
    (src : Record w (SyntaxN w L O none) B D (l+1))
    (last : nodeN w 0 0 a' a' 0 = R B D l)
    (pos : Positive.Unary w (Shifted w L U σ F))
    (cons : ∀ i j s, P (P i j) s < B+1 → F (P (P i j) s) = P (P i j) (F s))
    (var : ∀ x b s k, s < B+1 →
      ((∃ y, b = varN w y ∧ Recorded w (MatchStep w false x y) s) ∨
        (O x ∧ varN w x = b ∧ Recorded w (MatchStep w true x x) s)) →
      Recorded w (SyntaxN w L U σ) (nodeN w 1 (F s) (varN w x) b k)) :
    Recorded w (SyntaxN w L U σ) (nodeN w 0 (F 0) a' a' 0) := by
  have bound (j) : R B D j < B+1 := RMTables.ltNext.mpr (remEntry w B D j).le
  have H := Positive.throughRecord pos B D (l+1) (step := by
    intro j hj ih
    refine moveStep (src j hj) (bound j) ?_ cons var ?_
    · rintro _ ⟨i,_,rfl⟩
      exact bound i
    rintro _ ⟨i,hi,rfl⟩
    exact ih i hi) l ((w.discrete ..).mp le_rfl)
  rw [← last] at H
  exact H.get (j := 0) (by decide) rfl

theorem FormN.bind (h : FormN w L (k'+1) a') : FormN w L k' (allN w k' a') := by
  obtain ⟨B,D,l,last,src⟩ := h
  obtain ⟨b,d,tab⟩ := suffixTable (P (P k' k') 0) (B+1)
  have H : Recorded w (SyntaxN w L (fun i => i < k') none)
      (nodeN w 0 (R b d 0) a' a' 0) := by
    refine moveRoot src last (shiftTablePos L k' b d) (fun _ _ _ e => tab.cons e) ?_
    rintro x v' s k hs (⟨y,e,m⟩|⟨lt,rfl,m⟩)
    · have M := suffixMatch (f := false) tab m hs (by simp) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨y,e,M⟩⟩⟩⟩)⟩
    rcases RMGraphs.below w lt with g|rfl
    · have tail : Recorded w (MatchStep w true x x) (P (P k' k') 0) :=
        Recorded.one (matchPersistent _ _ _) (Recorded.zero (matchPersistent true x x)
          (x := 0) fun _ => .inl rfl) fun _ p =>
          .inr ⟨k',k',0,rfl,.inr ⟨g.ne,g.ne,p⟩⟩
      have M := suffixMatch (f := true) tab m hs (fun _ => tail) (by simp)
      exact Recorded.zero syntaxPersistent fun _ =>
        ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inr ⟨g,rfl,M⟩⟩⟩⟩)⟩
    have tail : Recorded w (MatchStep w false x x) (P (P x x) 0) :=
      Recorded.zero (matchPersistent _ _ _) fun _ => .inr ⟨x,x,0,rfl,.inl ⟨rfl,rfl⟩⟩
    have M := suffixMatch (f := false) tab m hs (fun _ => tail) (by simp)
    exact Recorded.zero syntaxPersistent fun _ =>
      ⟨1,_,_,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨x,rfl,M⟩⟩⟩⟩)⟩
  rw [tab.nil (RMTables.ltNext.mpr (w.nn _))] at H
  exact Recorded.one syntaxPersistent H fun _ p =>
    ⟨0,0,_,_,0,rfl,.inl ⟨rfl,.inr (.inr (.inr (.inr ⟨k',k',a',a',rfl,rfl,p⟩)))⟩⟩

set_option maxHeartbeats 1800000 in
theorem CheckN.idInst (h : CheckN w L O 0 a') (i : N) :
    InstN w L i (varN w i) a' a' := by
  obtain ⟨B,D,l,last,src⟩ := h
  refine moveRoot (F := id) (U := unrestricted) (σ := some (i,varN w i)) src last (shiftIdPos L i) (fun _ _ _ _ => rfl) ?_
  rintro x v' s k _ (⟨y,e,m⟩|⟨_,rfl,m⟩)
  · exact Recorded.zero syntaxPersistent fun _ =>
      ⟨1,s,varN w x,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,.inl ⟨y,e,m⟩⟩⟩⟩)⟩
  by_cases e : x = i
  · subst i
    have f : Recorded w (SyntaxN w L unrestricted (some (x,varN w x)))
        (nodeN w (tag w 3) s (varN w x) (varN w x) 0) :=
      Recorded.zero syntaxPersistent fun _ =>
        ⟨tag w 3,s,varN w x,varN w x,0,rfl,.inr (.inl ⟨.inr rfl,.inl ⟨x,rfl,.inl ⟨rfl,rfl,freeAbsent true m⟩⟩⟩)⟩
    exact Recorded.one syntaxPersistent f fun _ p =>
      ⟨1,s,varN w x,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
        .inr ⟨rfl,.inl ⟨rfl,freeAbsent false m,rfl,p⟩⟩⟩⟩⟩)⟩
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨1,s,varN w x,_,k,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨x,rfl,.inr ⟨rfl,
      .inr ⟨rfl,.inr ⟨e,rfl,m⟩⟩⟩⟩⟩)⟩
end Movement


/- Auxiliary proof records use a single previously proved formula
as an additional available line. Only positive tests occur here. -/
variable (w)
def Available (a : N) (p : N → Prop) (x : N) := x = a ∨ p x
def QuantStep (L : Nat) (a : N) : Rule w := fun p q =>
  OpenFormula w L q ∧
    ((∃ i u, Available w a p u ∧ q = allN w i u) ∨
     ((∃ i u, CheckN w L unrestricted 1 (varN w i) ∧
       InstN w L i (varN w i) u u ∧ q = impN w (allN w i u) u) ∨
      (∃ u, OpenFormula w L u ∧ (q = impN w u (negN w (negN w u)) ∨
        q = impN w (negN w (negN w u)) u))) ∨
     (∃ u, Available w a p u ∧ Available w a p (impN w u q)))
def FromLine (L : Nat) (a q : N) :=
  Available w a (Recorded w (QuantStep w L a)) q
variable {w}

section Quant
variable {L T : Nat} {A X Y I : World.Num w}

theorem quantifyPersistent : Persistent w (QuantStep w L A) := by
  intro p q e z h
  have m (u) : Available w A p u → Available w A q u := Or.imp id (e _)
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨i,u,b,c⟩|g|⟨u,b,c⟩
  · exact Or.inl ⟨i,u,m _ b,c⟩
  · exact Or.inr (.inl g)
  exact Or.inr (.inr ⟨u,m _ b,m _ c⟩)

theorem quantSound {p q : N → Prop} (e : ∀ x, Available w A p x → q x)
    (h : QuantStep w L A p X) : HilbertStep w L T q X := by
  refine ⟨h.1,?_⟩
  rcases h.2 with ⟨i,u,b,c⟩|(⟨i,u,f,g,h⟩|⟨u,g,eq⟩)|⟨u,b,c⟩
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,u,e u b,c⟩))))))
  · exact .inr (.inr (.inl ⟨i,u,varN w i,u,f,g,h⟩))
  · refine Or.inr (Or.inl ?_)
    intro l B D
    rcases eq with rfl|rfl <;> rcases g.bits l B D with a|a
    · exact a.left
    · exact a.negFalse.negTrue.right
    · exact a.negTrue.negFalse.left
    exact a.right
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨u,e _ b,e _ c⟩))))))

theorem FromLine.apply (f : FromLine w L A X) (g : Provable w L T A) :
    Provable w L T X := by
  rcases f with rfl|⟨b,d,m,rfl,h⟩
  · exact g
  obtain ⟨B,D,l,rfl,k⟩ := g
  obtain ⟨_,u,t,H,_⟩ := D03.joinExists w B D (l+1) b d (m+1)
  have left (i) (hi : i < l+1) : R u t i = R B D i := by
    rcases H i (hi.trans_le (le_add_of_nonneg_right (w.nn _))) with p|⟨j,e,_⟩
    · exact p.2
    exact ((hi.trans_le (le_add_of_nonneg_right (w.nn j))).ne' e).elim
  have right (j) (hj : j < m+1) : R u t (l+1+j) = R b d j := by
    rcases H _ (add_lt_add_right hj (l+1)) with p|⟨a,e,g⟩
    · exact ((le_add_of_nonneg_right (w.nn j)).not_gt p.1).elim
    rwa [add_left_cancel e] at g
  refine ⟨u,t,l+1+m,(right m ((w.discrete ..).mp le_rfl)).symm,?_⟩
  intro i hi
  rcases lt_or_ge i (l+1) with il|il
  · rw [left i il]
    refine hilbertPersistent ?_ _ (k i il)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,(left j (hj.trans il)).symm⟩
  obtain ⟨j,rfl⟩ := w.diff il
  rw [add_assoc (l+1) m] at hi
  have hj := lt_of_add_lt_add_left hi
  rw [right j hj]
  refine quantSound ?_ (h j hj)
  rintro _ (rfl|⟨i,ij,rfl⟩)
  · have hl := (w.discrete l (l+1)).mp le_rfl
    exact ⟨l,hl.trans_le il,(left l hl).symm⟩
  exact ⟨l+1+i,add_lt_add_right ij _,(right i (ij.trans hj)).symm⟩


theorem FromLine.gen (h : FromLine w L A X) (g : OpenFormula w L (allN w I X)) :
    FromLine w L A (allN w I X) := by
  right
  rcases h with h|h
  · exact Recorded.zero quantifyPersistent fun _ => ⟨g,.inl ⟨I,X,.inl h,rfl⟩⟩
  exact Recorded.one quantifyPersistent h fun _ f => ⟨g,.inl ⟨I,X,.inr f,rfl⟩⟩

theorem variableTerm (L : Nat) (i : N) : CheckN w L unrestricted 1 (varN w i) := by
  have m : Recorded w (MatchStep w true i i) 0 :=
    Recorded.zero (matchPersistent _ _ _) fun _ => .inl rfl
  exact Recorded.zero syntaxPersistent fun _ =>
    ⟨1,0,_,_,0,rfl,.inr (.inl ⟨.inl rfl,.inl ⟨i,rfl,.inr ⟨rfl,.inr ⟨rfl,rfl,m⟩⟩⟩⟩)⟩

theorem FromLine.spec (h : FromLine w L A (allN w I X)) (g : OpenFormula w L (allN w I X))
    (k : OpenFormula w L X) : FromLine w L A X := by
  have f : Recorded w (QuantStep w L A) (impN w (allN w I X) X) :=
    Recorded.zero quantifyPersistent fun _ =>
      ⟨g.imp k,.inr (.inl (.inl ⟨I,X,variableTerm L I,CheckN.idInst k I,rfl⟩))⟩
  right
  rcases h with h|h
  · exact Recorded.one quantifyPersistent f fun _ p =>
      ⟨k,.inr (.inr ⟨_,.inl h,.inr p⟩)⟩
  exact Recorded.two quantifyPersistent h f fun _ p q =>
    ⟨k,.inr (.inr ⟨_,.inr p,.inr q⟩)⟩

end Quant

namespace Positive
variable {ι : Type} {Γ : Context w ι} {f g h q : ι → World.Num w}

theorem Def.fromLine {L} (a : Term Γ f) (x : Term Γ g) :
    Def Γ (fun i => FromLine w L (f i) (g i)) := by
  unfold FromLine Available
  apply Def.or (Def.eq x a)
  apply Def.recorded x
  unfold QuantStep Available
  apply Def.and (Def.checked .zero .last)
  apply Def.or
  · apply Def.ex
    apply Def.ex
    exact Def.and (.or (.eq .last a.up.up.up.up.up.up.up)
      (.before Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up Term.last.up.up.up .last))
      (.eq Term.last.up.up (.all Term.last.up .last))
  apply Def.or
  · apply Def.or
    · apply Def.ex
      apply Def.ex
      exact Def.and (.checked .one (.pair .zero Term.last.up))
        (.and (.inst Term.last.up (.pair .zero Term.last.up) .last .last)
          (.eq Term.last.up.up (.imp (.all Term.last.up .last) .last)))
    apply Def.ex
    exact Def.and (.checked .zero .last)
      (.or (.eq Term.last.up (.imp .last Term.last.neg.neg))
        (.eq Term.last.up (.imp Term.last.neg.neg .last)))
  apply Def.ex
  exact Def.and (.or (.eq .last a.up.up.up.up.up.up)
      (.before Term.last.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up .last))
    (.or (.eq (.imp .last Term.last.up) a.up.up.up.up.up.up)
      (.before Term.last.up.up.up.up.up Term.last.up.up.up.up Term.last.up.up (.imp .last Term.last.up)))

theorem Def.reach (a : Term Γ f) (b : Term Γ g) (c : Term Γ h) (d : Term Γ q) :
    Def Γ (fun i => Reach w false (f i) (g i) (h i) (q i)) := by
  have e : ∀ i u, bindN w false i u = allN w i u := by
    intros; simp [bindN,allN,tag]
  change Def Γ (fun i => Recorded w (ClosureStep w false (f i) (g i)) (P (h i) (q i)))
  apply Def.recorded (c.pair d)
  unfold ClosureStep
  simp only [e]
  apply Def.or (Def.eq .last (.pair a.up.up.up.up.up b.up.up.up.up.up))
  apply Def.ex
  apply Def.ex
  exact Def.and (.before Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up
    Term.last.up.up.up (.pair Term.last.up.succ .last))
    (.eq Term.last.up.up (.pair Term.last.up (.all Term.last.up .last)))
end Positive


section Closing
variable {L T : Nat} {K A C I X : World.Num w}

theorem closureUp (a : FormN w L K A) (h : Reach w false K A I X) :
    FormN w L I X ∧ FromLine w L A X := by
  let Q := fun z => ∃ i x, z = P i x ∧ FormN w L i x ∧ FromLine w L A x
  have pos : Positive.Unary w Q := by
    let r : Env w := fun _ => A
    have k := param r (by decide : 0 < 1)
    refine ⟨r,1,?_⟩
    unfold Q
    apply Def.ex
    apply Def.ex
    exact Def.and (.eq Term.last.up.up (.pair Term.last.up .last))
      (.and (.form Term.last.up .last) (.fromLine k.up.up .last))
  suffices Q (P I X) by
    obtain ⟨i,x,e,f⟩ := this
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact f
  change Recorded w (ClosureStep w false K A) (P I X) at h
  refine Positive.onTrace pos h ?_
  rintro p z (rfl|⟨i,u,g,rfl⟩) ih
  · exact ⟨K,A,rfl,a,.inl rfl⟩
  obtain ⟨j,y,e,k,f⟩ := ih _ g
  obtain ⟨rfl,rfl⟩ := pInj w e
  rw [show bindN w false i u = allN w i u by simp [bindN,allN,tag]]
  exact ⟨i,_,rfl,k.bind,f.gen k.bind.openFormula⟩

theorem closurePersistent (k a : N) : Persistent w (ClosureStep w false k a) := by
  rintro p q e x (g|⟨i,u,h,r⟩)
  · exact Or.inl g
  exact Or.inr ⟨i,u,e _ h,r⟩

theorem reachBase (k a : N) : Reach w false k a k a :=
  Recorded.zero (closurePersistent k a) fun _ => Or.inl rfl

theorem closureDown (a : FormN w L K A) (h : Reach w false K A 0 C) :
    FromLine w L C A := by
  let Q := fun i => K < i ∨ ∃ u, Reach w false K A i u ∧ FromLine w L C u
  have pos : Positive.Unary w Q := by
    let r : Env w := fun j => match j with | 0 => K | 1 => A | _ => C
    have v' (j) (hj : j < 3) := param r hj
    refine ⟨r,3,?_⟩
    unfold Q
    apply Def.or (Def.lt (v' 0 (by decide)) .last)
    apply Def.ex
    exact Def.and (.reach (v' 0 (by decide)).up (v' 1 (by decide)).up Term.last.up .last)
      (.fromLine (v' 2 (by decide)).up .last)
  suffices Q K by
    obtain ⟨u,g,f⟩ := this.resolve_left (lt_irrefl _)
    exact reachUnique w g (reachBase K A) ▸ f
  refine Positive.induction pos (Or.inr ⟨C,h,.inl rfl⟩) ?_ K
  intro i ih
  rcases lt_or_ge K (i+1) with l|l
  · exact Or.inl l
  have ik := (w.discrete ..).mp l
  obtain ⟨u,g,f⟩ := ih.resolve_left ik.not_gt
  have gu := (closureUp a g).1.openFormula
  change Recorded w (ClosureStep w false K A) (P i u) at g
  rcases g.casesLast (closurePersistent K A) with e|⟨j,y,r,e⟩
  · exact (ik.ne (pInj w e).1).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  have bnd : bindN w false i y = allN w i y := by simp [bindN,allN,tag]
  rw [bnd] at f gu
  exact Or.inr ⟨y,r,f.spec gu (closureUp a (I := i+1) (X := y) r).1.openFormula⟩

theorem TheoryN.generalization (t : TheoryN w L T) : Generalization w L T := by
  intro k a g
  constructor
  · rintro ⟨c,h,m⟩
    exact (closureDown g h).apply ((t.sentences (closureUp g h).1).mp m)
  intro p
  obtain ⟨c,h⟩ := reachZero w false k a
  obtain ⟨u,f⟩ := closureUp g h
  exact ⟨c,h,(t.sentences u).mpr (f.apply p)⟩
end Closing


theorem chainsD : Expected.chains := by
  intro L T
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro h
  refine discharge (Q := ChainLaw W L T) ?_ (((theoryV (w := W) (r := env) (n := 0) (L := L) (T := T)).mp h).2.generalization.chainLaw)
  unfold ChainLaw
  apply allV
  intro b
  apply allV
  intro d
  apply allV
  intro i
  apply allV
  intro n
  apply impV (andV (negV (ltV .var (Value.var.up n)))
    (refinementV (((Value.var.up d).up i).up n) ((Value.var.up i).up n) (Value.var.up n) .var))
  apply allV
  intro a
  apply allV
  intro c

  exact impV (andV (readV (((((Value.var.up d).up i).up n).up a).up c)
    ((((Value.var.up i).up n).up a).up c) (((Value.var.up n).up a).up c) (Value.var.up c))
    (readV (((((Value.var.up d).up i).up n).up a).up c)
      ((((Value.var.up i).up n).up a).up c) ((Value.var.up a).up c) .var))
    (impliesV ((Value.var.up a).up c) .var (Value.var.up c))


theorem replacementD : Expected.replacement := by
  intro L T
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro h
  refine discharge (Q := ReplacementLaw W L T) ?_
    (((theoryV (w := W) (r := env) (n := 0) (L := L) (T := T)).mp h).2.generalization.replacementLaw)
  unfold ReplacementLaw
  apply allV
  intro k
  have vk : Value W (update env 0 k) 1 (v 0) k := .var
  apply allV
  intro a
  have va : Value W (update (update env 0 k) 1 a) 2 (v 1) a := .var
  apply allV
  intro x
  apply allV
  intro u
  apply allV
  intro s
  apply allV
  intro t
  apply allV
  intro c
  apply allV
  intro e
  have K := ((((((vk.up a).up x).up u).up s).up t).up c).up e
  have A' := (((((va.up x).up u).up s).up t).up c).up e
  apply impV
  · apply andV (formV K A')
    apply andV (formV K ((((Value.var.up t).up c).up e).equal ((Value.var.up c).up e)))
    apply andV (formV K (Value.var.up e))
    apply andV (formV K .var)
    apply andV (instV (((((Value.var.up u).up s).up t).up c).up e)
      (((Value.var.up t).up c).up e) ((((Value.var.up s).up t).up c).up e) (Value.var.up e))
    apply andV (instV (((((Value.var.up u).up s).up t).up c).up e)
      ((Value.var.up c).up e) ((((Value.var.up s).up t).up c).up e) .var)
    exact andV (impliesV K A' ((((Value.var.up t).up c).up e).equal ((Value.var.up c).up e)))
      (impliesV K A' (Value.var.up e))
  exact impliesV K A' .var




end Bridge

theorem Core.chains : Expected.chains := Bridge.chainsD
theorem Core.replacement : Expected.replacement := Bridge.replacementD

namespace Bridge
variable {w}

open PC2D1.FND05.RMSyntax.Bridge.Positive
section ExistsBlock
variable {L T : Nat} {K A C I X Y : World.Num w}

theorem FromLine.mp (h : FromLine w L A X) (g : Recorded w (QuantStep w L A) (impN w X Y))
    (e : OpenFormula w L Y) : FromLine w L A Y := by
  right
  rcases h with h|h
  · exact Recorded.one quantifyPersistent g fun _ p =>
      ⟨e,.inr (.inr ⟨X,.inl h,.inr p⟩)⟩
  exact Recorded.two quantifyPersistent h g fun _ p q =>
    ⟨e,.inr (.inr ⟨X,.inr p,.inr q⟩)⟩

theorem FromLine.dn (h : FromLine w L A X) (e : OpenFormula w L X) :
    FromLine w L A (negN w (negN w X)) :=
  h.mp (Recorded.zero quantifyPersistent fun _ =>
    ⟨e.imp e.neg.neg,.inr (.inl (.inr ⟨X,e,.inl rfl⟩))⟩) e.neg.neg

theorem FromLine.undn (h : FromLine w L A (negN w (negN w X))) (e : OpenFormula w L X) :
    FromLine w L A X :=
  h.mp (Recorded.zero quantifyPersistent fun _ =>
    ⟨e.neg.neg.imp e,.inr (.inl (.inr ⟨X,e,.inr rfl⟩))⟩) e

theorem bindEx (x y : N) : bindN w true x y = negN w (allN w x (negN w y)) := by
  simp [bindN,negN,allN,tag]

theorem exUp (a : FormN w L K A) (h : Reach w true K A I X) :
    FormN w L I X ∧ FromLine w L (negN w A) (negN w X) := by
  let Q := fun z => ∃ i x, z = P i x ∧ FormN w L i x ∧ FromLine w L (negN w A) (negN w x)
  have pos : Positive.Unary w Q := by
    let r : Env w := fun _ => negN w A
    have k := param r (by decide : 0 < 1)
    refine ⟨r,1,?_⟩
    unfold Q
    apply Def.ex
    apply Def.ex
    exact Def.and (.eq Term.last.up.up (.pair Term.last.up .last))
      (.and (.form Term.last.up .last) (.fromLine k.up.up Term.last.neg))
  suffices Q (P I X) by
    obtain ⟨i,x,e,f⟩ := this
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact f
  change Recorded w (ClosureStep w true K A) (P I X) at h
  refine Positive.onTrace pos h ?_
  rintro p z (rfl|⟨i,u,g,rfl⟩) ih
  · exact ⟨K,A,rfl,a,.inl rfl⟩
  obtain ⟨j,y,e,k,f⟩ := ih _ g
  obtain ⟨rfl,rfl⟩ := pInj w e
  rw [bindEx]
  have neg : FormN w L (i+1) (negN w u) := CheckN.neg k
  have gen := neg.bind
  exact ⟨i,_,rfl,CheckN.neg gen,(f.gen gen.openFormula).dn gen.openFormula⟩

theorem exDown (a : FormN w L K A) (h : Reach w true K A 0 C) :
    FromLine w L (negN w C) (negN w A) := by
  let Q := fun i => K < i ∨ ∃ u, Reach w true K A i u ∧ FromLine w L (negN w C) (negN w u)
  have pos : Positive.Unary w Q := by
    let r : Env w := fun j => match j with | 0 => K | 1 => A | _ => negN w C
    have v' (j) (hj : j < 3) := param r hj
    refine ⟨r,3,?_⟩
    unfold Q
    apply Def.or (Def.lt (v' 0 (by decide)) .last)
    apply Def.ex
    apply Def.and
    · change Def (fixed r 3).push.push (fun i => Recorded w (ClosureStep w true K A) (P i.1.2 i.2))
      apply Def.recorded (Term.last.up.pair .last)
      unfold ClosureStep
      simp only [bindEx]
      apply Def.or (Def.eq .last (.pair (v' 0 (by decide)).up.up.up.up.up.up
        (v' 1 (by decide)).up.up.up.up.up.up))
      apply Def.ex
      apply Def.ex
      exact Def.and (.before Term.last.up.up.up.up.up.up Term.last.up.up.up.up.up
        Term.last.up.up.up (.pair Term.last.up.succ .last))
        (.eq Term.last.up.up (.pair Term.last.up (Term.last.up.all Term.last.neg).neg))
    exact Def.fromLine (v' 2 (by decide)).up Term.last.neg
  have persist : Persistent w (ClosureStep w true K A) := by
    rintro p q e x (g|⟨i,u,b,r⟩)
    · exact Or.inl g
    exact Or.inr ⟨i,u,e _ b,r⟩
  have base : Reach w true K A K A :=
    Recorded.zero persist fun _ => Or.inl rfl
  suffices Q K by
    obtain ⟨u,g,f⟩ := this.resolve_left (lt_irrefl _)
    exact reachUnique w g base ▸ f
  refine Positive.induction pos (Or.inr ⟨C,h,.inl rfl⟩) ?_ K
  intro i ih
  rcases lt_or_ge K (i+1) with l|l
  · exact Or.inl l
  have ik := (w.discrete ..).mp l
  obtain ⟨u,g,f⟩ := ih.resolve_left ik.not_gt
  change Recorded w (ClosureStep w true K A) (P i u) at g
  rcases g.casesLast persist with e|⟨j,y,r,e⟩
  · exact (ik.ne (pInj w e).1).elim
  obtain ⟨rfl,rfl⟩ := pInj w e
  rw [bindEx] at f
  have neg : FormN w L (i+1) (negN w y) :=
    CheckN.neg (exUp a (I := i+1) (X := y) r).1
  have gen := neg.bind.openFormula
  exact Or.inr ⟨y,r,(f.undn gen).spec gen neg.openFormula⟩

theorem TheoryN.consistency (t : TheoryN w L T) (a : FormN w L K A) :
    BelongsN w T true K A ↔ ¬ Provable w L T (negN w A) := by
  constructor
  · rintro ⟨c,h,m⟩ g
    obtain ⟨f,p⟩ := exUp a h
    exact (((t c).2 f).2.mp m) ((t.sentences (CheckN.neg f)).mpr (p.apply g))
  intro e
  obtain ⟨c,h⟩ := reachZero w true K A
  have f := (exUp a h).1
  exact ⟨c,h,((t c).2 f).2.mpr fun n =>
    e ((exDown a h).apply ((t.sentences (CheckN.neg f)).mp n))⟩
end ExistsBlock


namespace Positive
variable {ι : Type} {Γ : Context w ι} {f g h : ι → World.Num w}

theorem Def.force {T} (k : Term Γ f) (a : Term Γ g) (b : Term Γ h) :
    Def Γ (fun i => forces w T (f i) (g i) (h i)) := by
  unfold forces
  apply Def.ex
  exact Def.and (.reach k.up (a.up.imp b.up) .zero .last) (.mem .last)

theorem interval {Q : N → Prop} {n : N} (e : Unary w (fun i => n < i ∨ Q i))
    (base : Q 0) (step : ∀ i, i < n → Q i → Q (i+1)) (m : N) (hm : m ≤ n) : Q m := by
  suffices n < m ∨ Q m from this.resolve_left hm.not_gt
  refine Positive.induction e (Or.inr base) ?_ m
  intro i ih
  rcases lt_or_ge n (i+1) with f|f
  · exact Or.inl f
  have g := (w.discrete ..).mp f
  exact Or.inr (step i g (ih.resolve_left g.not_gt))

theorem backwards {Q : N → Prop} {n : N}
    (e : Unary w (fun i => n < i ∨ ∃ j, i+j=n ∧ Q j))
    (last : Q n) (step : ∀ i, i < n → Q (i+1) → Q i) (m : N) (hm : m ≤ n) : Q m := by
  obtain ⟨d,hd⟩ := w.diff hm
  have dn : d ≤ n := (le_add_of_nonneg_left (w.nn m)).trans_eq hd
  have : ∃ j, d+j=n ∧ Q j := by
    refine interval e ⟨n,zero_add n,last⟩ ?_ _ dn
    rintro i hi ⟨j,h,g⟩
    have hj : 0 < j := by
      rw [← h] at hi
      exact lt_of_add_lt_add_left ((add_zero i).trans_lt hi)
    obtain ⟨a,p⟩ := w.diff (w.oneLe hj)
    rw [add_comm] at p
    subst j
    have l := (w.discrete ..).mp ((le_add_of_nonneg_left (w.nn i)).trans_eq h)
    exact ⟨a,by rw [add_assoc,add_comm (1:N),h],step a l g⟩
  obtain ⟨j,hj,g⟩ := this
  rw [add_comm] at hd
  exact add_left_cancel (hj.trans hd.symm) ▸ g
end Positive

section FoldLogic
variable {L T : Nat} {K A C M B D : World.Num w}

theorem Generalization.fold (g : Generalization w L T) (a : FormN w L K A)
    (inputs : ∀ i, i < M → FormN w L K (R B D i)) (fold : Fold w M B D C) :
    FormN w L K C ∧ (forces w T K A C ↔ ∀ i, i < M → forces w T K A (R B D i)) := by
  obtain ⟨r,s,⟨start,next⟩,rfl⟩ := fold
  change R r s 0 = initN w at start
  change ∀ i, i < M → R r s (i+1) = andN w (R r s i) (R B D i) at next
  let env : Env w := fun j => match j with
    | 0 => M | 1 => r | 2 => s | 3 => K | _ => A
  have v' (j) (hj : j < 5) := param env hj
  have forms (m) (hm : m ≤ M) : FormN w L K (R r s m) := by
    refine interval (Q := fun i => FormN w L K (R r s i)) ?_ ?_ ?_ _ hm
    · refine ⟨env,5,?_⟩
      apply Def.or (Def.lt (v' 0 (by decide)) .last)
      exact Def.readAt (F := fun _ z => FormN w L K z)
        (v' 1 (by decide)) (v' 2 (by decide)) .last (.form (v' 3 (by decide)).up .last)
    · rw [start]
      exact CheckN.truth
    · intro i hi ih
      rw [next i hi]
      exact CheckN.conj ih (inputs i hi)
  let Q := fun i => forces w T K A (R r s i)
  have law (i) (hi : i < M) : Q (i+1) ↔ Q i ∧ forces w T K A (R B D i) := by
    unfold Q
    rw [next i hi]
    exact g.conjIff a (forms i hi.le) (inputs i hi)
  refine ⟨forms M le_rfl,?_⟩
  constructor
  · intro last i hi
    have all (m) (hm : m ≤ M) : Q m := by
      refine backwards (Q := Q) ?_ last (fun j hj h => ((law j hj).mp h).1) _ hm
      refine ⟨env,5,?_⟩
      apply Def.or (Def.lt (v' 0 (by decide)) .last)
      apply Def.ex
      apply Def.and (Def.eq (Term.last.up.add .last) (v' 0 (by decide)).up)
      exact Def.readAt (F := fun _ z => forces w T K A z)
        (v' 1 (by decide)).up (v' 2 (by decide)).up .last
        (.force (v' 3 (by decide)).up.up (v' 4 (by decide)).up.up .last)
    exact ((law i hi).mp (all _ ((w.discrete ..).mpr hi))).2
  intro h
  refine interval (n := M) (Q := Q) ?_ ?_ (fun i hi ih => (law i hi).mpr ⟨ih,h i hi⟩) M le_rfl
  · refine ⟨env,5,?_⟩
    apply Def.or (Def.lt (v' 0 (by decide)) .last)
    exact Def.readAt (F := fun _ z => forces w T K A z)
      (v' 1 (by decide)) (v' 2 (by decide)) .last
      (.force (v' 3 (by decide)).up (v' 4 (by decide)).up .last)
  unfold Q
  rw [start]
  exact g.truth a
end FoldLogic


section LogicTransfer
variable {ρ : Env w} {m : Nat} {i a b c : Tm} {I A B C : World.Num w}

theorem truthV : Value w ρ m truth (initN w) := by
  intro s _
  simp [truth,allCode,equalityCode,variableCode,ep,Arithmetic.numeral,initN]

theorem conjV (h : Value w ρ m a A) (g : Value w ρ m b B) :
    Value w ρ m (conjunction a b) (andN w A B) := by
  rw [andCode]
  exact (h.imp g.neg).neg

theorem eachV {f Q} (n : Value w ρ m i I) (r : Value w ρ m a A)
    (s : Value w ρ m b B) (d : Family w ρ m f Q) :
    View w ρ m (each i a b f) (∀ j, j < I → Q (R A B j)) := by
  have H : (∀ j, j < I → Q (R A B j)) ↔
      (∀ j, j < I → ∃ x, x = R A B j ∧ Q x) := by simp
  refine Iff.trans ?_ H.symm
  change View w ρ m (each i a b f) _
  unfold each
  apply allV
  intro j
  apply impV (ltV .var (n.up j))
  apply exV
  intro x
  exact andV (readV ((r.up j).up x) ((s.up j).up x) (Value.var.up x) .var)
    (d ((Extends.up j).trans (.up x)) .var)

theorem foldV (n : Value w ρ m i I) (r : Value w ρ m a A) (s : Value w ρ m b B)
    (t : Value w ρ m c C) : View w ρ m (foldP i a b c) (Fold w I A B C) := by
  have H : Fold w I A B C ↔ ∃ d e, initN w = R d e 0 ∧ C = R d e I ∧
      ∀ j, j < I → ∃ x y, x = R d e j ∧ y = R A B j ∧ andN w x y = R d e (j+1) := by
    simp [foldRep]
  refine Iff.trans ?_ H.symm
  change View w ρ m (foldP i a b c) _
  unfold foldP
  apply exV
  intro d
  apply exV
  intro e
  apply andV (readV (Value.var.up e) .var .zero truthV)
  apply andV (readV (Value.var.up e) .var ((n.up d).up e) ((t.up d).up e))
  apply allV
  intro j
  apply impV (ltV .var (((n.up d).up e).up j))
  apply exV
  intro x
  apply exV
  intro y
  exact andV (readV ((((Value.var.up e).up j).up x).up y)
    (((Value.var.up j).up x).up y) ((Value.var.up x).up y) (Value.var.up y))
    (andV (readV (((((r.up d).up e).up j).up x).up y) (((((s.up d).up e).up j).up x).up y)
      ((Value.var.up x).up y) .var)
      (readV ((((Value.var.up e).up j).up x).up y) (((Value.var.up j).up x).up y)
        ((Value.var.up x).up y).succ (conjV (Value.var.up y) .var)))
end LogicTransfer

variable (w)
def LogicN (L T : Nat) :=
  ∀ k a, FormN w L k a →
    forces w T k a (initN w) ∧
    (∀ b, FormN w L k b →
      (FormN w L k a ∧ BelongsN w T true k a →
        ¬ (forces w T k a b ∧ forces w T k a (negN w b))) ∧
      (∀ l, ¬ l < k → forces w T k a b → forces w T l a b) ∧
      (∀ c, FormN w L k c →
        (forces w T k a b ∧ forces w T k b c → forces w T k a c) ∧
        (forces w T k a b ∧ forces w T k a (impN w b c) → forces w T k a c) ∧
        (forces w T k a (negN w b) → forces w T k a (impN w b c)) ∧
        (forces w T k a c → forces w T k a (impN w b c)))) ∧
    (BelongsN w T false k a ↔ Provable w L T a) ∧
    (∀ n b d c, (∀ i, i < n → FormN w L k (R b d i)) ∧ Fold w n b d c →
      FormN w L k c ∧ (forces w T k a c ↔ ∀ i, i < n → forces w T k a (R b d i)))

variable {w}
theorem TheoryN.logic {L T} (t : TheoryN w L T) : LogicN w L T := by
  have g := t.generalization
  intro k a ha
  refine ⟨g.truth ha,?_,g k a ha,fun _ _ _ _ h => g.fold ha h.1 h.2⟩
  intro b hb
  have A := ha.openFormula
  have B := hb.openFormula
  have ab := g.imp ha hb
  have an := g.imp ha (CheckN.neg hb)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,f⟩ ⟨p,q⟩
    exact (t.consistency ha).mp f (Provable.refute A B (ab.mp p) (an.mp q))
  · intro l e p
    have kl := le_of_not_gt e
    exact (g.imp (ha.weaken kl) (hb.weaken kl)).mpr (ab.mp p)
  intro c hc
  have C := hc.openFormula
  have ac := g.imp ha hc
  have abc := g.imp ha (CheckN.imp hb hc)
  refine ⟨fun h => ac.mpr (Provable.trans A B C (ab.mp h.1) ((g.imp hb hc).mp h.2)),
    fun h => ac.mpr (Provable.mpUnder A B C (ab.mp h.1) (abc.mp h.2)),
    fun h => abc.mpr (Provable.explode A B C (an.mp h)),?_⟩
  intro h
  have bc : Provable w L T (impN w c (impN w b c)) := by
    apply Provable.taut (C.imp (B.imp C))
    intro n u v'
    rcases C.bits n u v' with f|f
    · exact f.left
    exact f.right.right
  exact abc.mpr (Provable.trans A C (B.imp C) (ac.mp h) bc)


theorem logicD : Expected.logic := by
  intro L T
  apply prove
  intro W env
  apply (sImp W env _ _).mpr
  intro h
  have t := ((theoryV (w := W) (r := env) (n := 0) (L := L) (T := T)).mp h).2
  refine discharge (Q := LogicN W L T) ?_ t.logic
  unfold LogicN
  apply allV
  intro k
  apply allV
  intro a
  apply impV (formV (Value.var.up a) .var)
  apply andV (impliesV (Value.var.up a) .var truthV)
  refine andV ?_ (andV (iffV (belongsV (Value.var.up a) .var) (derivesV .var)) ?_)
  · apply allV
    intro b
    apply impV (formV ((Value.var.up a).up b) .var)
    refine andV ?_ (andV ?_ ?_)
    · exact impV (andV (formV ((Value.var.up a).up b) (Value.var.up b))
        (belongsV ((Value.var.up a).up b) (Value.var.up b)))
        (negV (andV (impliesV ((Value.var.up a).up b) (Value.var.up b) .var)
          (impliesV ((Value.var.up a).up b) (Value.var.up b) Value.var.neg)))
    · apply allV
      intro l
      exact impV (negV (ltV .var (((Value.var.up a).up b).up l)))
        (impV (impliesV (((Value.var.up a).up b).up l) ((Value.var.up b).up l) (Value.var.up l))
          (impliesV .var ((Value.var.up b).up l) (Value.var.up l)))
    apply allV
    intro c
    apply impV (formV (((Value.var.up a).up b).up c) .var)
    exact andV (impV (andV
      (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) (Value.var.up c))
      (impliesV (((Value.var.up a).up b).up c) (Value.var.up c) .var))
      (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) .var))
      (andV (impV (andV
        (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) (Value.var.up c))
        (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) ((Value.var.up c).imp .var)))
        (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) .var))
        (andV (impV
          (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) (Value.var.up c).neg)
          (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) ((Value.var.up c).imp .var)))
          (impV (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) .var)
            (impliesV (((Value.var.up a).up b).up c) ((Value.var.up b).up c) ((Value.var.up c).imp .var)))))
  apply allV
  intro n
  apply allV
  intro b
  apply allV
  intro d
  apply allV
  intro c
  refine impV (andV (eachV (((Value.var.up b).up d).up c) ((Value.var.up d).up c)
    (Value.var.up c) ?_) (foldV (((Value.var.up b).up d).up c) ((Value.var.up d).up c)
    (Value.var.up c) .var)) (andV (formV (((((Value.var.up a).up n).up b).up d).up c) .var)
    (iffV (impliesV (((((Value.var.up a).up n).up b).up d).up c)
      ((((Value.var.up n).up b).up d).up c) .var)
      (eachV (((Value.var.up b).up d).up c) ((Value.var.up d).up c) (Value.var.up c) ?_)))
  · intro s m e u x g
    exact formV ((((((Value.var.up a).up n).up b).up d).up c).lift e) g
  intro s m e u x g
  exact impliesV ((((((Value.var.up a).up n).up b).up d).up c).lift e)
    (((((Value.var.up n).up b).up d).up c).lift e) g

end Bridge

theorem Core.logic : Expected.logic := Bridge.logicD

end
end PC2D1.FND05.RMSyntax
