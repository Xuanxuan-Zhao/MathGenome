import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMIncreasing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05

namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMProjection RMArithmetic RMReals RMIncreasing
open Arithmetic (zero succ add mul)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace Binary
variable (w : World)
local notation "N" => w.Num

def Seen (s n : N) := ∃ i, i < s ∧ edge w 0 i n
def seenF (s n : Nat) := boundedEx true 11 (v s) (graphAt 0 (v 11) (v n))
theorem seenD (s n : Nat) (hs : 11 ≠ s) : Delta0 (seenF s n) :=
  .ex true _ _ (by simp [v,FirstOrder.Language.Term.varFinset,hs]) (.mem ..)
theorem sSeen (r : Env w) (s n : Nat) (hs : s ≠ 11) (hn : n ≠ 11) :
    S w r (seenF s n) ↔ Seen w (r s) (r n) := by
  change S w r (.ex 11 (.conj (lt (v 11) (v s)) (graphAt 0 (v 11) (v n)))) ↔ _
  simp [sEx,sAnd,sLt,graphAt,pairMem,sMem,ep,hs,hn,Seen,edge]

open Classical in
def bit (s i : N) : N := if Seen w s i then 1 else 0
def digits (s : N) := Run w (fun y => y = 0) (fun i x y => y = x+x+bit w s i)
def startF := Formula.equal (v 3) zero
def stepF := Formula.conj
  (.imp (seenF 0 1) (.equal (v 3) (succ (add (v 2) (v 2)))))
  (.imp (seenF 0 1).neg (.equal (v 3) (add (v 2) (v 2))))
theorem stepD : Delta0 stepF :=
  dc (.imp (seenD _ _ (by decide)) (.equal ..)) (.imp (.neg (seenD _ _ (by decide))) (.equal ..))
theorem compatB : compatible startF stepF := by
  constructor
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
theorem initEq (r : Env w) : Init w r startF = (fun y => y = 0) := by
  funext y; simp [Init,startF,sEq]
theorem stepEq (r : Env w) :
    Step w r stepF = (fun i x y => y = x+x+bit w (r 0) i) := by
  funext i x y
  by_cases h : Seen w (r 0) i <;>
    simp [Step,stepF,sAnd,sImp,sNeg,sEq,D03.ea,sSeen w _ 0 1 (by decide) (by decide),bit,h]
theorem sDigits (r : Env w) :
    S w r (history startF stepF) ↔ digits w (r 0) (r 7) (r 3) := by
  simpa [digits,initEq,stepEq] using sHistory w r compatB (r 7) (r 3)
theorem digitsTot (s n : N) : Tot w (digits w s n) := by
  let r : Env w := fun _ => s
  simpa [digits,initEq,stepEq,r] using
    runTot w r (a := startF) (.basic (.equal ..)) (.basic stepD) compatB
      (by simp [initEq,Tot,Un]) (by simp [stepEq,Tot,Un]) n

/-- Induction on a linear inequality between three coded records. -/
theorem linear (b d u v' l m a c e f j n : N) (lejn : j ≤ n)
    (base : entry w b d j*a + entry w u v' j*c + e ≤ entry w l m j*f)
    (step : ∀ i, j ≤ i → i < n →
      entry w b d i*a + entry w u v' i*c + e ≤ entry w l m i*f →
      entry w b d (i+1)*a + entry w u v' (i+1)*c + e ≤ entry w l m (i+1)*f) :
    entry w b d n*a + entry w u v' n*c + e ≤ entry w l m n*f := by
  let r : Env w := update (update (update (update (update (update (update (update
    (update (update (update (fun _ => n) 0 b) 1 d) 2 u) 3 v') 4 l) 5 m) 6 a) 7 c) 8 e) 9 f) 10 j
  let p := Formula.ex 13 (.ex 14 (.ex 15 (.conj (RMRecords.read (v 0) (v 1) (v 12) (v 13))
    (.conj (RMRecords.read (v 2) (v 3) (v 12) (v 14))
    (.conj (RMRecords.read (v 4) (v 5) (v 12) (v 15))
    (.imp (le (v 10) (v 12)) (.imp (le (v 12) (v 11))
      (le (add (add (mul (v 13) (v 6)) (mul (v 14) (v 7))) (v 8)) (mul (v 15) (v 9))))))))))
  have hp : Sigma1 p := sx _ (sx _ (sx _ (sd (dc (readD ..) (dc (readD ..) (dc (readD ..)
    (.imp (.cmp false ..) (.imp (.cmp false ..) (.cmp false ..)))))))))
  refine inductionS w r 12 p hp (fun i => j ≤ i → i ≤ n →
    entry w b d i*a + entry w u v' i*c + e ≤ entry w l m i*f)
    ?_ ?_ ?_ n lejn le_rfl
  · intro i; simp [p,sEx,sAnd,sRead,sImp,sLe,D03.ea,D03.em,r]
  · intro h _; rwa [le_antisymm (w.nn j) h]
  intro i ih h k
  rcases h.eq_or_lt with eq|lt
  · rwa [← eq]
  have hi := (w.discrete ..).mp k
  have hj := (ltNext w).mp lt
  exact step i hj hi (ih hj hi.le)

theorem bitMono {s t : N} (h : s ≤ t) (i : N) : bit w s i ≤ bit w t i := by
  by_cases a : Seen w s i
  · obtain ⟨j,l,g⟩ := a
    simp [bit,show Seen w s i from ⟨j,l,g⟩,show Seen w t i from ⟨j,l.trans_le h,g⟩]
  simp [bit,a]; exact w.nn _

theorem upperBound {s a p : N} (ha : digits w s s a) (hp : Pow w 0 s p) : a < p := by
  obtain ⟨b,d,⟨z,h⟩,rfl⟩ := ha
  obtain ⟨l,m,⟨o,k⟩,rfl⟩ := hp
  apply (w.discrete ..).mp
  suffices e : entry w b d s*1 + entry w b d s*0 + 1 ≤ entry w l m s*1 by simpa using e
  apply linear w _ _ _ _ _ _ _ _ _ _ 0 s (w.nn _) (by simp [z,o])
  intro i _ hi ih
  simp only [mul_one,mul_zero,add_zero] at *
  have e : bit w s i ≤ 1 := by unfold bit; split <;> simp
  rw [h i hi,k i hi]
  simp only [zero_add,mul_add,mul_one]
  calc
    _ ≤ entry w b d i + entry w b d i + 1 + 1 := by gcongr
    _ = (entry w b d i + 1) + (entry w b d i + 1) := by ring
    _ ≤ _ := add_le_add ih ih

theorem comparePrefix {s t b d l m : N} (hst : s ≤ t)
    (h : Trace w (fun y => y = 0) (fun i x y => y = x+x+bit w s i) s b d)
    (k : Trace w (fun y => y = 0) (fun i x y => y = x+x+bit w t i) t l m)
    {n : N} (hn : n ≤ s) : entry w b d n ≤ entry w l m n := by
  suffices e : entry w b d n*1 + entry w b d n*0 + 0 ≤ entry w l m n*1 by simpa using e
  apply linear w _ _ _ _ _ _ _ _ _ _ 0 n (w.nn _) (by simp [h.1,k.1])
  intro i _ hi ih
  simp only [mul_one,mul_zero,add_zero] at *
  rw [h.2 i (hi.trans_le hn),k.2 i (hi.trans_le (hn.trans hst))]
  exact add_le_add (add_le_add ih ih) (bitMono w hst i)

theorem grow {s t b d l m : N} (hst : s ≤ t)
    (h : Trace w (fun y => y = 1) (fun _ x y => y = x*(0+1+1)) t b d)
    (k : Trace w (fun y => y = 0) (fun i x y => y = x+x+bit w t i) t l m)
    {a f : N} (base : entry w b d s*a ≤ entry w l m s*f) :
    entry w b d t*a ≤ entry w l m t*f := by
  suffices e : entry w b d t*a + entry w b d t*0 + 0 ≤ entry w l m t*f by simpa using e
  apply linear w _ _ _ _ _ _ _ _ _ _ s t hst (by simpa)
  intro i _ hi ih
  simp only [mul_zero,add_zero] at *
  rw [h.2 i hi,k.2 i hi]
  simp only [zero_add,mul_add,mul_one,add_mul]
  exact (add_le_add ih ih).trans (le_add_of_nonneg_right (w.nn _))

theorem prefixPow {t b d s p : N} (hst : s ≤ t)
    (h : Trace w (fun y => y = 1) (fun _ x y => y = x*(0+1+1)) t b d)
    (hp : Pow w 0 s p) : entry w b d s = p :=
  (powTot w 0 s).2 _ hp _ ⟨b,d,⟨h.1,fun i hi => h.2 i (hi.trans_le hst)⟩,rfl⟩

theorem rising {s t a p z q : N} (hst : s ≤ t)
    (ha : digits w s s a) (hp : Pow w 0 s p)
    (hz : digits w t t z) (hq : Pow w 0 t q) : a*q ≤ z*p := by
  obtain ⟨b,d,h,rfl⟩ := ha
  obtain ⟨l,m,k,rfl⟩ := hz
  obtain ⟨u,v',g,rfl⟩ := hq
  rw [mul_comm]
  apply grow w hst g k
  rw [prefixPow w hst g hp,mul_comm]
  exact mul_le_mul_of_nonneg_right (comparePrefix w hst h k le_rfl) (w.nn _)

theorem jump {s t a p z q n r : N} (hn : n < s) (hst : s ≤ t)
    (no : ¬ Seen w s n) (yes : Seen w t n) (hr : Pow w 0 (n+1) r)
    (ha : digits w s s a) (hp : Pow w 0 s p)
    (hz : digits w t t z) (hq : Pow w 0 t q) : (a*r+p)*q ≤ z*(p*r) := by
  obtain ⟨b,d,h,rfl⟩ := ha
  obtain ⟨l,m,k,rfl⟩ := hz
  obtain ⟨u,v',g,rfl⟩ := hq
  rw [mul_comm]
  apply grow w hst g k
  have a1 := (w.discrete ..).mpr hn
  have e : entry w b d s*r + entry w u v' s*1 + 0 ≤ entry w l m s*r := by
    apply linear w _ _ _ _ _ _ _ _ _ _ (n+1) s a1
    · rw [h.2 n hn,k.2 n (hn.trans_le hst),prefixPow w (a1.trans hst) g hr]
      simp [bit,no,yes,add_mul]
      have f := mul_le_mul_of_nonneg_right (comparePrefix w hst h k hn.le) (w.nn r)
      exact add_le_add f f
    intro i _ hi ih
    rw [h.2 i hi,k.2 i (hi.trans_le hst),g.2 i (hi.trans_le hst)]
    simp only [mul_one,add_zero] at ih
    simp only [zero_add,mul_add,mul_one,add_zero,add_mul]
    have f := mul_le_mul_of_nonneg_right (bitMono w hst i) (w.nn r)
    exact le_trans (le_of_eq (by ring)) (add_le_add (add_le_add ih ih) f)
  rw [prefixPow w hst g hp,mul_one,add_zero] at e
  rw [prefixPow w hst g hp,mul_comm,mul_left_comm]
  rw [mul_comm p]
  exact mul_le_mul_of_nonneg_right e (w.nn _)

def stageF := Formula.ex 7 (.ex 8 (.ex 10 (.ex 12
  (.conj (.equal (v 7) (v 0))
    (.conj (.ex 3 (.conj (.equal (v 3) (v 8)) (history startF stepF)))
    (.conj (.ex 0 (.ex 3 (.conj (.equal (v 0) zero)
      (.conj (.equal (v 3) (succ (v 10))) power))))
    (.conj (tri (v 8) zero (v 12)) (tri (v 12) (v 10) (v 3)))))))))
def Stage (s j : N) := ∃ a d, digits w s s a ∧ Pow w 0 s (d+1) ∧ j = P w (P w a 0) d
theorem sStage (r : Env w) : S w r stageF ↔ Stage w (r 0) (r 3) := by
  simp [stageF,sEx,sAnd,sEq,sDigits,sPower,sTri,Stage]
theorem stagePos : Pos stageF :=
  .ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.ex _ (.both (.basic (.equal ..)) (historyP (.basic (.equal ..)) (.basic stepD))))
    (.both (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) powP))))
      (.basic (dc (.equal ..) (.equal ..)))))))))
theorem stageTot (s : N) : Tot w (Stage w s) := by
  constructor
  · obtain ⟨a,ha⟩ := (digitsTot w s s).1
    obtain ⟨p,hp⟩ := (powTot w 0 s).1
    obtain ⟨d,e⟩ := w.diff (w.oneLe ((w.nn s).trans_lt (powBound w hp)))
    rw [add_comm] at e
    subst p
    exact ⟨_,a,d,ha,hp,rfl⟩
  rintro _ ⟨a,d,ha,hp,rfl⟩ _ ⟨z,f,hz,hq,rfl⟩
  rw [(digitsTot w s s).2 _ ha _ hz,add_right_cancel ((powTot w 0 s).2 _ hp _ hq)]

abbrev TheoryM := RCA0 ∪ ({principle} : Theory)
variable (W : RMProjection.Full TheoryM)
local notation "V" => W.toWorld

def Table (x : Nat) := ∀ i j, edge w x i j ↔ Stage w i j
theorem tableExists (r : Env V) : ∃ x, Table V x := by
  have om : omits stageF [4,9] := by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> decide
  obtain ⟨p,q,u,_,_,hu,_,_,d,_,e⟩ := (graphs false _ stagePos om).2.2
  have h : S V r (function false stageF) := by
    simp [function,inputs,sAll,sTotal _ _ 3 stageF (by decide) (om 4 (by simp)),sStage]
    exact stageTot V
  obtain ⟨x,hx⟩ := (sCollect W r 9 u p hu).mp ((sImp ..).mp (sound V r e) h)
  refine ⟨x,fun i j => ?_⟩
  simp only [edge,hx,normS _ _ d]
  simp [code,sEx,sAnd,sEq,ep,sStage]
  constructor
  · rintro ⟨a,b,k,t⟩
    obtain ⟨rfl,rfl⟩ := pInj V k
    exact t
  exact fun t => ⟨_,_,rfl,t⟩

theorem value (a d : N) : valF w true (P w (P w a 0) d) = RMReals.Q w a 0 d := by
  have h (x y : N) := inject w (splitP w (P w x y))
  simp [valF,← (h _ _).1,← (h _ _).2,digit,RMReals.Q]

theorem tableFull {x} (g : Table w x) : RMReals.Full w x := by
  intro i
  unfold Table at g
  simp only [Tot,Un,gEdge,g]
  exact stageTot w i

theorem tableRising {x} (g : Table w x) : Rising w x := by
  intro s j t k h e f
  obtain ⟨a,d,ha,hp,rfl⟩ := (g ..).mp e
  obtain ⟨z,b,hz,hq,rfl⟩ := (g ..).mp f
  simp only [value,Less,C,RMReals.Q,zero_mul,add_zero]
  exact not_lt_of_ge (rising w h ha hp hz hq)

theorem tableBound {x} (g : Table w x) : ¬ Below w x (RMReals.Q w 1 0 0) := by
  rintro ⟨s,j,e,h⟩
  obtain ⟨a,d,ha,hp,rfl⟩ := (g ..).mp e
  simp [value,Less,C,RMReals.Q] at h
  exact (upperBound w ha hp).asymm h

open private allSub arithmeticSub subNeg subImp subEq subMem from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMIncreasing

def resultF (x y : Nat) := Formula.conj (fast y) (converges x y)
theorem subResult (x y : Nat) (τ : Nat → Nat) :
    (resultF x y).subst v τ = resultF (τ x) (τ y) := by
  simp only [resultF,fast,converges,agree,separated,RMReals.gap,eventuallySide,sample,entryAt,dyadic,
    function,inputs,total,unique,graphAt,pairMem,unpack,tri,ltF,lt,le,comparison,
    power,history,initial,advance,RMRecords.read,RMRecords.residue,RMRecords.division,boundedAll,boundedEx,
    Formula.ex,Formula.conj,Bool.false_eq_true,ite_false,ite_true,allSub,arithmeticSub,
    subNeg,subImp,subEq,subMem]
theorem subHyp (x : Nat) (τ : Nat → Nat) :
    (increasing x).subst v τ = increasing (τ x) ∧
    (bounded x).subst v τ = bounded (τ x) := by
  simp only [increasing,bounded,compareF,function,inputs,total,unique,graphAt,pairMem,unpack,
    tri,ltF,lt,le,comparison,boundedEx,Formula.ex,Formula.conj,allSub,arithmeticSub,
    subNeg,subImp,subEq,subMem,Bool.false_eq_true,ite_false,ite_true,and_self]

def Limit (x y : Nat) := ∀ z : F N, 0 < z.d →
  (Before w y z → Tail w x (fun q => Less w q z)) ∧
  (After w y z → Tail w x (Less w z))

theorem getLimit (r : Env V) {x} (g : Table V x) : ∃ y, RMReals.Full V y ∧ Limit V x y := by
  let a := resultF 0 1
  let τ := fun _ : Nat => x
  let b := Formula.binder 1 ((a.neg.fs.erase 1).image τ)
  have ne : x ≠ b := by
    have z : 0 ∈ a.neg.fs.erase 1 := by
      simp [a,resultF,converges,eventuallySide,graphAt,pairMem,Formula.fs,Formula.conj,Formula.ex]
    have h : x ∈ (a.neg.fs.erase 1).image τ := Finset.mem_image.mpr ⟨0,z,rfl⟩
    unfold b Formula.binder
    split
    · exact ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
    · intro e; subst x; contradiction
  have d : Derives TheoryM (.imp (increasing 0) (.imp (bounded 0) (.exSet 1 a))) :=
    RMLogic.specializeClosure ⟨.premise principle (Or.inr rfl)⟩
  have u := RMLogic.parameters v τ d
  rw [subImp,subImp,(subHyp ..).1,(subHyp ..).2] at u
  have sub : (Formula.exSet 1 a).subst v τ = .exSet b (resultF x b) := by
    rw [Formula.exSet,subNeg,Formula.subst,subNeg]
    unfold a
    rw [subResult]
    simp [Formula.exSet,b,a,τ]
  rw [sub] at u
  let r' := update (update (update r 30 1) 31 0) 32 0
  have h : S V r' (.imp (increasing x) (.imp (bounded x) (.exSet b (resultF x b)))) :=
    W.valid (RMLogic.parameters _ _ u)
  rw [sImp,sIncreasing,sImp,sBounded,sExistsSet W] at h
  obtain ⟨y,hy⟩ := h ⟨tableFull V g,tableRising V g⟩
    (by simpa [evalRaw,digit,r',RMReals.Q] using tableBound V g)
  change S V r' ((resultF x b).subst v (update id b y)) at hy
  rw [subResult,update_self,update_of_ne ne,id_eq,resultF,sAnd,sFast] at hy
  refine ⟨y,hy.1.1,?_⟩
  have t := hy.2
  simp only [converges,sAll,sAnd,sImp,sGapL,sGapR,sLeft,sRight] at t
  rintro ⟨a',b',c⟩ hc
  obtain ⟨j,e⟩ := W.toWorld.diff (W.toWorld.oneLe hc)
  change 1+j = c at e
  rw [add_comm] at e
  subst c
  simpa [evalRaw,digit] using t a' b' j

def Stops (y : Nat) (n : N) := ∃ s a d r, n < s ∧ ¬ Seen w s n ∧ digits w s s a ∧
  Pow w 0 s (d+1) ∧ Pow w 0 (n+1) r ∧ Before w y (U' w (RMReals.Q w a 0 d) r)

theorem stopsSound {x y} (g : Table w x) (lim : Limit w x y) {n} (h : Stops w y n) :
    ¬ ∃ i, edge w 0 i n := by
  obtain ⟨s,a,d,r,hn,no,ha,hp,hr,b⟩ := h
  rintro ⟨i,hi⟩
  have pr := (w.nn _).trans_lt (powBound w hr)
  obtain ⟨j,hj⟩ := (lim _ (mul_pos (pos w d) pr)).1 b
  let t := max (max s j) (i+1)
  have st : s ≤ t := le_max_of_le_left (le_max_left ..)
  have jt : j ≤ t := le_max_of_le_left (le_max_right ..)
  have it : i < t := (w.discrete ..).mp (le_max_right ..)
  obtain ⟨k,hk⟩ := (stageTot w t).1
  have l := hj t k jt ((g ..).mpr hk)
  obtain ⟨z,c,hz,hq,rfl⟩ := hk
  simp [value,Less,C,RMReals.Q,U',A] at l
  exact (jump w hn st no ⟨i,it,hi⟩ hr ha hp hz hq).not_gt l

theorem fine {q : F N} {p r : N} (hq : 0 < q.d) (hp : 0 < p)
    (h : (1+1+1)*r < p) :
    let z := A w q ⟨0,1+1,p⟩
    Less w z (B w q p) ∧ Less w (U' w q p) (U' w z r) := by
  intro z
  have a := mul_pos (mul_pos hq hq) hp
  constructor
  · calc
      C w z (B w q p) < C w z (B w q p) + q.d*q.d*p := lt_add_of_pos_right _ a
      _ = _ := by simp only [z,C,B,A]; ring
  calc
    C w (U' w q p) (U' w z r) =
        (q.p+q.n)*p*p*q.d*r + (1+1+1)*r*(q.d*q.d*p) := by simp only [z,C,U',A]; ring
    _ < (q.p+q.n)*p*p*q.d*r + p*(q.d*q.d*p) :=
      add_lt_add_right (mul_lt_mul_of_pos_right h a) _
    _ = _ := by simp only [z,C,U',A]; ring

theorem stopsComplete {x y} (g : Table w x) (full : RMReals.Full w y)
    (lim : Limit w x y) {n} (no : ¬ ∃ i, edge w 0 i n) : Stops w y n := by
  obtain ⟨r,hr⟩ := (powTot w 0 (n+1)).1
  have pr := (w.nn _).trans_lt (powBound w hr)
  let i := (1+1+1)*r
  obtain ⟨j,hj⟩ := (full i).1
  obtain ⟨c,d,e⟩ := ontoP w j
  obtain ⟨a,b,f⟩ := ontoP w c
  rw [e,f] at hj
  obtain ⟨p,hp⟩ := (powTot w 0 i).1
  let q := RMReals.Q w a b d
  have hit : Hit w y q p := ⟨i,a,b,d,hj,hp,rfl⟩
  let z := A w q ⟨0,1+1,p⟩
  have hz : 0 < z.d := down w hit
  obtain ⟨lo,hi⟩ := fine w (valid w hit).1 (valid w hit).2 (r := r) (powBound w hp)
  obtain ⟨m,hm⟩ := (lim z hz).2 ⟨_,_,hit,lo⟩
  let s := max m (n+1)
  obtain ⟨k,hk⟩ := (stageTot w s).1
  have l := hm s k (le_max_left ..) ((g ..).mpr hk)
  obtain ⟨u,v',hu,hv,rfl⟩ := hk
  rw [value] at l
  refine ⟨s,u,v',r,(w.discrete ..).mp (le_max_right ..),?_,hu,hv,hr,q,p,hit,?_⟩
  · rintro ⟨t,_,ht⟩; exact no ⟨t,ht⟩
  exact transLess w _ _ _ (up w hit) (mul_pos hz pr) (mul_pos (pos w v') pr)
    hi ((addRules w _ _ ⟨1,0,r⟩ pr).1.mpr l)

def testF (y : Nat) := sample y 10 (ltF (upper 10)
  (plus ⟨v 41,zero,succ (v 42)⟩ ⟨one,zero,v 43⟩))
theorem sTest (r : Env w) (y) : S w r (testF y) ↔
    Before w y (U' w (RMReals.Q w (r 41) 0 (r 42)) (r 43)) := by
  apply sSample w r y 10 (by decide) _ (fun q p => Less w (U' w q p) _)
  intros
  simp only [sLtF,upper,evA]
  simp [RMReals.fill,U',RMReals.Q,evalF,raw]

def stopF (y : Nat) := Formula.ex 40 (.ex 41 (.ex 42 (.ex 43
  (.conj (lt (v 1) (v 40)) (.conj (seenF 40 1).neg
    (.conj (.ex 0 (.ex 7 (.ex 3 (.conj (.equal (v 0) (v 40))
      (.conj (.equal (v 7) (v 40)) (.conj (.equal (v 3) (v 41)) (history startF stepF)))))))
    (.conj (.ex 0 (.ex 7 (.ex 3 (.conj (.equal (v 0) zero)
      (.conj (.equal (v 7) (v 40)) (.conj (.equal (v 3) (succ (v 42))) power))))))
    (.conj (.ex 0 (.ex 7 (.ex 3 (.conj (.equal (v 0) zero)
      (.conj (.equal (v 7) (succ (v 1))) (.conj (.equal (v 3) (v 43)) power))))))
    (testF y)))))))))
theorem sStop (r : Env w) (y) : S w r (stopF y) ↔ Stops w y (r 1) := by
  simp [stopF,sEx,sAnd,sLt,sNeg,sSeen w _ 40 1 (by decide) (by decide),
    sEq,sDigits,sPower,sTest,Stops]

theorem stopPos (y) : Pos (stopF y) := by
  have ex (a b c : Tm) {f} (h : Pos f) :
      Pos (.ex 0 (.ex 7 (.ex 3 (.conj (.equal (v 0) a)
        (.conj (.equal (v 7) b) (.conj (.equal (v 3) c) f)))))) :=
    .ex _ (.ex _ (.ex _ (.both (.basic (.equal ..))
      (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) h)))))
  exact .ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.cmp true ..))
    (.both (.basic (.neg (seenD _ _ (by decide))))
    (.both (ex _ _ _ (historyP (.basic (.equal ..)) (.basic stepD)))
    (.both (ex _ _ _ powP) (.both (ex _ _ _ powP)
      (samplePos _ _ (.basic (.cmp true ..)))))))))))

theorem rangeSet (r : Env V) : Has V (fun n => ∃ i, edge V 0 i n) := by
  obtain ⟨x,g⟩ := tableExists W r
  obtain ⟨y,full,lim⟩ := getLimit W r g
  obtain ⟨q,hq,d⟩ := normal _ (stopPos y)
  let p := Formula.ex 0 (graphAt 0 (v 0) (v 1))
  obtain ⟨u,hu⟩ := RMProjection.outside (p.fs ∪ q.fs)
  simp only [Finset.mem_union,not_or] at hu
  have ax : deltaInstance 1 u p q ∈ RCA0 :=
    Or.inr ⟨1,u,p,q,sx _ (sd (.mem ..)),hq,hu.1,hu.2,rfl⟩
  have imp : Derives RCA0 (.imp (.all 1 (.iff p q.neg)) (collectSet 1 u p)) :=
    RMLogic.specializeClosure ⟨.premise _ ax⟩
  have yes (n) : S V (update r 1 n) p ↔ ∃ i, edge V 0 i n := by
    simp [p,sEx,graphAt,pairMem,sMem,ep,edge]
  have ok : S V r (.all 1 (.iff p q.neg)) := by
    rw [sAll]
    intro n
    rw [sIff,yes,sNeg,normS _ _ d,sStop,update_self]
    exact ⟨fun h t => stopsSound V g lim t h,fun t => by
      by_contra h
      exact t (stopsComplete V g full lim h)⟩
  exact moveHas V ((sCollect W r 1 u p hu.1).mp ((sImp ..).mp (sound V r imp) ok)) yes

theorem rangesFromLimits : provesScheme TheoryM ranges := by
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull Set.subset_union_left
  intro U r
  rw [sImp]
  intro _
  apply (sCollect U r 1 1 (.ex 0 (graphAt 0 (v 0) (v 1)))
    (by simp [Formula.ex,graphAt,pairMem,Formula.fs])).mpr
  apply moveHas U.toWorld (rangeSet U r)
  intro n
  simp [sEx,graphAt,pairMem,sMem,ep,edge]
end Binary

theorem monotoneSequences : Expected.monotoneSequences := by
  constructor
  · intro s hs
    have e : s = principle := hs
    rw [e]
    exact monotoneLimit
  exact RMLogic.transfer Set.subset_union_left Binary.rangesFromLimits rangesAndJumps.1.2
end
end PC2D1.FND05.D03
