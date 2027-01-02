import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMDyadicCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMReals
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTrees

namespace PC2D1.FND05.RMDyadicCover
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReals Function
open D03 hiding unchanged node
open Arithmetic (zero succ add)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num

def pt (j p : N) : F N := ⟨j,0,p⟩
def UnitPoint (x : Nat) := Full w x ∧ Agree w x x ∧
  ¬ Before w x (pt w 0 1) ∧ ¬ After w x (pt w 1 1)

theorem sUnit (r : Env w) (x) : S w r (unitName x) ↔ UnitPoint w x := by
  have a : S w r (sample x 10 (ltF (upper 10) Z)) ↔ Before w x (pt w 0 1) := by
    apply sSample w r x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
    intros
    simp only [sLtF,upper,evA]
    simp [RMReals.fill,U',RMReals.Q,evalF,raw,Z,natF,pt]
  have b : S w r (sample x 10 (ltF U (lower 10))) ↔ After w x (pt w 1 1) := by
    apply sSample w r x 10 (by decide) _ (fun q p => Less w _ (B w q p))
    intros
    simp only [sLtF,lower,evA]
    simp [RMReals.fill,B,RMReals.Q,evalF,raw,U,natF,pt]
  simp only [unitName,sAnd,sFast,sNeg,a,b,UnitPoint,and_assoc]

def InInterval (l r x : Nat) (i : N) :=
  (∃ a, G w l i a ∧ After w x (valF w true a)) ∧
  (∃ b, G w r i b ∧ Before w x (valF w true b))

theorem sInside (ρ : Env w) (l r x) :
    S w ρ (inside l r x) ↔ InInterval w l r x (ρ 0) := by
  simp only [inside,side,sAnd,sEx,sG,sUnpack w _ 3 30 _ (by decide),sGapR,sGapL,evalRaw]
  simp [InInterval,valF]

def InCell (x : Nat) (j p : N) :=
  ¬ Before w x (pt w j p) ∧ ¬ After w x (pt w (j+1) p)

theorem incompatible {x z} (h : Agree w x x) (hz : 0 < (z : F N).d)
    (a : Before w x z) : ¬ After w x z := by
  obtain ⟨u,p,f,b⟩ := a
  rintro ⟨v,q,g,c⟩
  exact h.1 ⟨u,p,f,v,q,g,transLess w _ _ _ (up w f) hz (down w g) b c⟩

def scan (x : Nat) := Formula.ex 51 (.conj (.equal (add (v 50) (v 51)) (v 52))
  (.disj (.equal (v 51) (v 52))
    (sample x 10 (ltF (upper 10) ⟨v 51,zero,v 52⟩))))

theorem sScan (ρ : Env w) (x) : S w ρ (scan x) ↔
    ∃ j, ρ 50 + j = ρ 52 ∧ (j = ρ 52 ∨ Before w x (pt w j (ρ 52))) := by
  have a (r : Env w) :
      S w r (sample x 10 (ltF (upper 10) ⟨v 51,zero,v 52⟩)) ↔
      Before w x (pt w (r 51) (r 52)) := by
    apply sSample w r x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
    intros
    simp only [sLtF,upper,evA]
    simp [RMReals.fill,U',RMReals.Q,evalF,raw,pt]
  simp [scan,sEx,sAnd,sEq,ea,sOr,a]

/-- Scan backwards from the last grid endpoint. Under failure the strict
test propagates one slot to the left, so only positive induction is needed. -/
theorem grid {x p} (h : UnitPoint w x) (hp : 0 < p) :
    ∃ j, j < p ∧ InCell w x j p := by
  have left : ¬ Before w x (pt w 0 p) := by
    rintro ⟨q,d,t,k⟩
    apply h.2.2.1
    refine ⟨q,d,t,?_⟩
    simp [Less,C,pt] at k ⊢
    exact (mul_lt_mul_iff_left₀ hp).mp k
  have right : ¬ After w x (pt w p p) := by
    rintro ⟨q,d,t,k⟩
    apply h.2.2.2
    refine ⟨q,d,t,?_⟩
    simp [Less,C,pt] at k ⊢
    apply (mul_lt_mul_iff_left₀ hp).mp
    simpa [add_mul,mul_add,mul_comm] using k
  by_contra bad
  have posF : Pos (scan x) := .ex _ (.both (.basic (.equal ..))
    (.either (.basic (.equal ..)) (samplePos x 10 (.basic (.cmp true _ _)))))
  obtain ⟨a,ha,e⟩ := normal _ posF
  let P' := fun i : N => ∃ j, i+j=p ∧ (j=p ∨ Before w x (pt w j p))
  have run : P' p := by
    refine inductionS w (fun _ => p) 50 a ha P' ?_ ⟨p,zero_add _,Or.inl rfl⟩ ?_ p
    · intro i
      rw [normS w _ e,sScan]
      simp [P']
    rintro i ⟨j,eq,t⟩
    have hj : 0 < j := (w.nn j).lt_of_ne (by
      rintro rfl
      exact t.elim (ne_of_lt hp) left)
    obtain ⟨k,hk⟩ := w.diff (w.oneLe hj)
    rw [add_comm] at hk
    subst j
    have le : k+1 ≤ p := eq ▸ le_add_of_nonneg_left (w.nn i)
    refine ⟨k,by rw [add_right_comm,add_assoc]; exact eq,Or.inr ?_⟩
    by_contra miss
    refine bad ⟨k,(w.discrete ..).mp le,miss,?_⟩
    exact t.elim (fun he => he.symm ▸ right) (incompatible w h.2.1 hp)
  obtain ⟨j,eq,t⟩ := run
  have hj : j = 0 := add_left_cancel (eq.trans (add_zero p).symm)
  subst j
  exact t.elim (ne_of_lt hp) left

def Weak (x y : F N) := C w x y ≤ C w y x

theorem mixed (x y z : F N) (hx : 0 < x.d) (hy : 0 < y.d) (hz : 0 < z.d)
    (h : Less w x y ∧ Weak w y z ∨ Weak w x y ∧ Less w y z) : Less w x z := by
  apply (mul_lt_mul_iff_left₀ hy).mp
  apply (add_lt_add_iff_right ((y.p+y.n)*x.d*z.d)).mp
  calc
    _ = C w x y*z.d + C w y z*x.d := by unfold C; ring
    _ < C w y x*z.d + C w z y*x.d := by
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right a hz)
          (mul_le_mul_of_nonneg_right b hx.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right a hz.le)
          (mul_lt_mul_of_pos_right b hx)
    _ = _ := by unfold C; ring

structure Cell where
  j : N
  p : N
  bound : j < p

def lo (c : Cell w) := pt w c.j c.p
def hi (c : Cell w) := pt w (c.j+1) c.p
theorem positive (c : Cell w) : 0 < c.p := (w.nn _).trans_lt c.bound
theorem width (c : Cell w) : Less w (lo w c) (hi w c) := by
  simp [Less,C,lo,hi,pt,add_mul,positive w c]

def Within (a b : Cell w) := Weak w (lo w b) (lo w a) ∧ Weak w (hi w a) (hi w b)
def Contains (l r : Nat) (i : N) (c : Cell w) :=
  (∃ a, G w l i a ∧ Less w (valF w true a) (lo w c)) ∧
  (∃ b, G w r i b ∧ Less w (hi w c) (valF w true b))
def Kept (l r : Nat) (k : N) (c : Cell w) := ∀ i, i < k → ¬ Contains w l r i c

theorem hereditary {a b l r k n} (sub : Within w a b) (e : n ≤ k)
    (h : Kept w l r k a) : Kept w l r n b := by
  rintro i hi' ⟨⟨u,f,t⟩,⟨v,g,s⟩⟩
  exact h i (hi'.trans_le e) ⟨⟨u,f,mixed w _ _ _ (den ..) (positive w b) (positive w a)
    (.inl ⟨t,sub.1⟩)⟩,⟨v,g,mixed w _ _ _ (positive w a) (positive w b) (den ..)
    (.inr ⟨sub.2,s⟩)⟩⟩

theorem level {l r x k p} (hx : UnitPoint w x) (hp : 0 < p)
    (miss : ∀ i, i < k → ¬ InInterval w l r x i) :
    ∃ c : Cell w, c.p = p ∧ Kept w l r k c := by
  obtain ⟨j,hj,left,right⟩ := grid w hx hp
  refine ⟨⟨j,p,hj⟩,rfl,?_⟩
  rintro i ik ⟨⟨u,f,t⟩,⟨v,g,s⟩⟩
  exact miss i ik ⟨⟨u,f,(bridge w hx.1 t).resolve_right left⟩,
    ⟨v,g,(bridge w hx.1 s).resolve_left right⟩⟩

theorem estimate (c : Cell w) :
    Less w (B w (lo w c) c.p) (lo w c) ∧ Eqv w (U' w (lo w c) c.p) (hi w c) := by
  constructor
  · simp [Less,C,B,A,lo,pt,mul_assoc,mul_pos (positive w c) (positive w c)]
  · simp only [Eqv,C,U',A,lo,hi,pt]; ring

def Nested (f : N → Cell w) := ∀ i j, i ≤ j → Within w (f j) (f i)
def Samples (x : Nat) (f : N → Cell w) :=
  ∀ q p, Hit w x q p → ∃ i, q = lo w (f i) ∧ p = (f i).p

theorem pathPoint {x f} (full : Full w x) (samples : Samples w x f)
    (nested : Nested w f) : UnitPoint w x := by
  have ns : ¬ Sep w x x := by
    rintro ⟨q,p,a,t,d,b,h⟩
    obtain ⟨i,rfl,rfl⟩ := samples _ _ a
    obtain ⟨j,rfl,rfl⟩ := samples _ _ b
    let c := f (max i j)
    have u := (transfer w (up w a) (positive w (f i)) (estimate w (f i)).2).2.mp h
    have v := transLess w _ _ _ (positive w (f i)) (down w b) (positive w (f j))
      u (estimate w (f j)).1
    have t := mixed w _ _ _ (positive w c) (positive w (f i)) (positive w (f j))
      (.inr ⟨(nested i _ (le_max_left i j)).2,v⟩)
    have s := mixed w _ _ _ (positive w c) (positive w (f j)) (positive w c)
      (.inl ⟨t,(nested j _ (le_max_right i j)).1⟩)
    exact (not_lt_of_ge (le_of_lt (width w c))) s
  refine ⟨full,⟨ns,ns⟩,?_,?_⟩
  · rintro ⟨q,p,a,h⟩
    obtain ⟨i,rfl,rfl⟩ := samples _ _ a
    have u := (transfer w (up w a) (positive w (f i)) (estimate w (f i)).2).2.mp h
    simp [Less,C,hi,pt,not_lt_of_ge (w.nn _)] at u
  · rintro ⟨q,p,a,h⟩
    obtain ⟨i,rfl,rfl⟩ := samples _ _ a
    have u := transLess w _ _ _ one_pos (down w a) (positive w (f i)) h (estimate w (f i)).1
    simp [Less,C,lo,pt] at u
    exact (not_lt_of_ge (f i).bound.le) u

theorem pathContradiction {l r x f} (samples : Samples w x f) (nested : Nested w f)
    (kept : ∀ k, Kept w l r k (f k)) (i : N) : ¬ InInterval w l r x i := by
  rintro ⟨⟨u,g,q,p,a,h⟩,⟨v,t,s,d,b,e⟩⟩
  obtain ⟨m,rfl,rfl⟩ := samples _ _ a
  obtain ⟨n,rfl,rfl⟩ := samples _ _ b
  let k := max (i+1) (max m n)
  have mk : m ≤ k := (le_max_left ..).trans (le_max_right ..)
  have nk : n ≤ k := (le_max_right ..).trans (le_max_right ..)
  have left := transLess w _ _ _ (den ..) (down w a) (positive w (f m)) h (estimate w (f m)).1
  have right := (transfer w (up w b) (positive w (f n)) (estimate w (f n)).2).2.mp e
  exact kept k i ((w.discrete ..).mp (le_max_left ..))
    ⟨⟨u,g,mixed w _ _ _ (den ..) (positive w (f m)) (positive w (f k))
       (.inl ⟨left,(nested m k mk).1⟩)⟩,
     ⟨v,t,mixed w _ _ _ (positive w (f k)) (positive w (f n)) (den ..)
       (.inr ⟨(nested n k nk).2,right⟩)⟩⟩

/-- Read a record from most to least significant digit. -/
def firstDigit := Formula.equal (v 3) zero
def nextDigit := Formula.ex 12 (.conj (read (v 10) (v 11) (v 1) (v 12))
  (.equal (v 3) (add (add (v 2) (v 2)) (v 12))))
def numeral := history firstDigit nextDigit
def bits := boundedAll true 1 (v 7)
  (.disj (read (v 10) (v 11) (v 1) zero) (read (v 10) (v 11) (v 1) one))
theorem digitCompat : compatible firstDigit nextDigit := by
  unfold compatible omits
  constructor
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
theorem nextP : Pos nextDigit := .ex _ (.both (.basic (readD ..)) (.basic (.equal ..)))
theorem numeralP : Pos numeral := historyP (.basic (.equal ..)) nextP
theorem bitsP : Pos bits := .loop 1 7 (by decide)
  (.either (.basic (readD ..)) (.basic (readD ..)))

def Binary (b d n : N) := ∀ i, i < n → 0 = entry w b d i ∨ 1 = entry w b d i
def Value (b d n j : N) := Run w (fun y => y = 0)
  (fun i x y => y = x+x+entry w b d i) n j

theorem sBits (r : Env w) : S w r bits ↔ Binary w (r 10) (r 11) (r 7) := by
  simp [bits,sLoop _ _ 1 7 _ (by decide),sOr,sRead,Binary]

theorem sNumeral (r : Env w) :
    S w r numeral ↔ Value w (r 10) (r 11) (r 7) (r 3) := by
  have e := sHistory w r digitCompat (r 7) (r 3)
  simpa [Value,Run,Trace,Init,Step,firstDigit,nextDigit,sEx,sAnd,sRead,sEq,ea,numeral] using e

theorem valueTotal (b d n : N) : Tot w (Value w b d n) := by
  let r : Env w := update (fun _ => b) 11 d
  have h : Tot w (Init w r firstDigit) := by simp [Tot,Un,Init,firstDigit,sEq]
  have k (i x) : Tot w (Step w r nextDigit i x) := by
    simp [Tot,Un,Step,nextDigit,sEx,sAnd,sRead,sEq,ea]
  have e := runTot w r (.basic (.equal ..)) nextP digitCompat h k n
  simpa [Tot,Un,Value,Run,Trace,Init,Step,firstDigit,nextDigit,sEx,sAnd,sRead,sEq,ea,r] using e

theorem extendValue {b d n j : N} (h : Value w b d n j) (bit : N) :
    Value w b d (n+1) (j+j+bit) ↔ bit = entry w b d n := by
  obtain ⟨_,a,c,⟨f,g⟩,rfl⟩ := (valueTotal w b d (n+1)).1
  have e : Value w b d n (entry w a c n) :=
    ⟨a,c,⟨f,fun i hi => g i (hi.trans (lt_add_of_pos_right n one_pos))⟩,rfl⟩
  have t := (valueTotal w b d n).2 j h _ e
  have u := g n (lt_add_of_pos_right n one_pos)
  rw [t] at u
  have v : Value w b d (n+1) (j+j+entry w b d n) := ⟨a,c,⟨f,g⟩,u.symm⟩
  exact ⟨fun z => add_left_cancel ((valueTotal w b d (n+1)).2 _ v _ z),fun z => z.symm ▸ v⟩

theorem reRecord {b d u t n j : N} (v : Value w b d n j)
    (h : ∀ i, i < n → entry w u t i = entry w b d i) : Value w u t n j := by
  obtain ⟨a,c,⟨f,g⟩,rfl⟩ := v
  refine ⟨a,c,⟨f,fun i hi => ?_⟩,rfl⟩
  dsimp only
  rw [h i hi]
  exact g i hi

def completeLevel := Formula.ex 8 (.conj
  (.ex 3 (.conj power (.equal (v 3) (v 8))))
  (boundedAll true 3 (v 8) (.ex 10 (.ex 11 (.conj bits numeral)))))

theorem completeP : Pos completeLevel :=
  .ex _ (.both (.ex _ (.both powP (.basic (.equal ..))))
    (.loop 3 8 (by decide) (.ex _ (.ex _ (.both bitsP numeralP)))))

theorem everyCell (n : N) :
    ∃ p, Pow w 0 n p ∧ ∀ j, j < p → ∃ b d, Binary w b d n ∧ Value w b d n j := by
  refine ind w (fun _ => 0) 7 completeP (fun i =>
    ∃ p, Pow w 0 i p ∧ ∀ j, j < p → ∃ b d, Binary w b d i ∧ Value w b d i j) ?_ ?_ ?_ n
  · intro i
    simp [completeLevel,sEx,sAnd,sPower,sEq,sLoop _ _ 3 8 _ (by decide),sBits,sNumeral]
  · obtain ⟨p,hp⟩ := (powTot w 0 0).1
    have e : p = 1 := by obtain ⟨a,c,⟨f,_⟩,rfl⟩ := hp; exact f
    subst p
    refine ⟨1,hp,fun j hj => ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim,?_⟩⟩
    obtain ⟨y,hy⟩ := (valueTotal w 0 0 0).1
    have f : y = 0 := by obtain ⟨a,c,⟨f,_⟩,rfl⟩ := hy; exact f
    have g := le_antisymm (by simpa using (w.discrete ..).mpr hj : j ≤ 0) (w.nn j)
    simpa [g,f] using hy
  · rintro i ⟨p,hp,ih⟩
    refine ⟨_,powNext w hp,?_⟩
    simp only [zero_add]
    intro j hj
    obtain ⟨r,q,rfl,hr⟩ := w.divRem j (1+1) (pos w 1)
    have hq := (mul_lt_mul_iff_left₀ (pos w 1)).mp
      ((le_add_of_nonneg_right (w.nn r)).trans_lt hj)
    obtain ⟨b,d,hb,hv⟩ := ih q hq
    obtain ⟨u,t,eq,last⟩ := push w b d i r
    refine ⟨u,t,?_,?_⟩
    · intro k hk
      rcases below w hk with l|rfl
      · rw [eq k l]; exact hb k l
      rw [last]
      rcases below w hr with l|e
      · exact Or.inl (le_antisymm (w.nn _) (by simpa using (w.discrete ..).mpr l))
      exact Or.inr e.symm
    · rw [mul_add,mul_one]
      exact (extendValue w (reRecord w hv eq) r).mpr last.symm

open Arithmetic (mul)
def inclusionTest := Formula.ex 7 (.conj (.equal (v 7) (add (v 13) (v 17)))
  (.disj (lt (v 14) (v 7))
    (.ex 8 (.conj (.ex 3 (.conj power (.equal (v 3) (v 8))))
      (.ex 3 (.conj numeral
        (.conj (le (mul (v 15) (v 8)) (mul (v 3) (v 16)))
          (le (mul (succ (v 3)) (v 16)) (mul (succ (v 15)) (v 8))))))))))

theorem inclusionP : Pos inclusionTest :=
  .ex _ (.both (.basic (.equal ..)) (.either (.basic (.cmp true ..))
    (.ex _ (.both (.ex _ (.both powP (.basic (.equal ..))))
      (.ex _ (.both numeralP (.both (.basic (.cmp false ..)) (.basic (.cmp false ..)))))))))

theorem bounds {b d m n y s j p : N} (hb : Binary w b d n) (mn : m ≤ n)
    (hy : Value w b d m y) (hs : Pow w 0 m s)
    (hj : Value w b d n j) (hp : Pow w 0 n p) :
    y*p ≤ j*s ∧ (j+1)*s ≤ (y+1)*p := by
  let r : Env w := update (update (update (update (update (update (fun _ => 0)
    10 b) 11 d) 13 m) 14 n) 15 y) 16 s
  let Inv := fun k => n < k ∨ ∃ t, Pow w 0 k t ∧ ∃ z, Value w b d k z ∧
    y*t ≤ z*s ∧ (z+1)*s ≤ (y+1)*t
  have h (i : N) : Inv (m+i) := by
    refine ind w r 17 inclusionP (fun a => Inv (m+a)) ?_ ?_ ?_ i
    · intro a
      simp [inclusionTest,sEx,sAnd,sOr,sEq,sLe,sLt,ea,D03.em,sPower,sNumeral,r,Inv]
    · rw [add_zero]
      exact .inr ⟨s,hs,y,hy,le_rfl,le_rfl⟩
    intro a h
    rw [← add_assoc]
    by_cases f : n < m+a+1
    · exact .inl f
    have e := (w.discrete ..).mp (le_of_not_gt f)
    obtain ⟨t,ht,z,hz,l,u⟩ := h.resolve_left (not_lt_of_ge e.le)
    let bit := entry w b d (m+a)
    have bitLe : bit ≤ 1 := (hb _ e).elim (fun g => g.symm.le.trans zero_le_one) (fun g => g.symm.le)
    refine .inr ⟨_,powNext w ht,_,(extendValue w hz bit).mpr rfl,?_,?_⟩
    · calc
        _ = y*t+y*t := by ring
        _ ≤ z*s+z*s := add_le_add l l
        _ ≤ z*s+z*s+bit*s := le_add_of_nonneg_right (w.nn _)
        _ = _ := by ring
    · calc
        _ ≤ (z+z+1+1)*s :=
          mul_le_mul_of_nonneg_right (add_le_add_left (add_le_add_right bitLe _) _) (w.nn _)
        _ = (z+1)*s+(z+1)*s := by ring
        _ ≤ (y+1)*t+(y+1)*t := add_le_add u u
        _ = _ := by ring
  obtain ⟨i,e⟩ := w.diff mn
  have a := h i
  rw [e] at a
  obtain ⟨t,ht,z,hz,g⟩ := a.resolve_left (lt_irrefl _)
  rwa [(powTot w 0 n).2 _ hp _ ht,(valueTotal w b d n).2 _ hj _ hz] at g

theorem validIndex {b d n j p : N} (hb : Binary w b d n)
    (hj : Value w b d n j) (hp : Pow w 0 n p) : j < p := by
  obtain ⟨y,hy⟩ := (valueTotal w b d 0).1
  obtain ⟨s,hs⟩ := (powTot w 0 0).1
  have u := (bounds w hb (w.nn _) hy hs hj hp).2
  obtain ⟨_,_,⟨e,_⟩,rfl⟩ := hy
  obtain ⟨_,_,⟨a,_⟩,rfl⟩ := hs
  apply (w.discrete ..).mp
  simpa [e,a] using u

def GoodNode (l r : Nat) (n b d : N) := Binary w b d n ∧
  ∃ c : Cell w, Value w b d n c.j ∧ Pow w 0 n c.p ∧ Kept w l r n c

theorem prefixNode {l r n b d m u t} (h : GoodNode w l r n b d) (e : m ≤ n)
    (a : ∀ i, i < m → entry w u t i = entry w b d i) : GoodNode w l r m u t := by
  obtain ⟨hb,c,v,p,k⟩ := h
  obtain ⟨j,hj⟩ := (valueTotal w b d m).1
  obtain ⟨s,hs⟩ := (powTot w 0 m).1
  have bin : Binary w b d m := fun i hi => hb i (hi.trans_le e)
  let z : Cell w := ⟨j,s,validIndex w bin hj hs⟩
  refine ⟨fun i hi => by rw [a i hi]; exact bin i hi,z,reRecord w hj a,hs,
    hereditary w ?_ e k⟩
  simpa [Within,Weak,lo,hi,pt,C,z] using bounds w hb e hj hs v p

theorem infiniteLevels {l r} (miss : ∀ k : N, ∃ x, UnitPoint w x ∧
    ∀ i, i < k → ¬ InInterval w l r x i) (k : N) : ∃ b d, GoodNode w l r k b d := by
  obtain ⟨p,pow,allCells⟩ := everyCell w k
  obtain ⟨x,hx,m⟩ := miss k
  obtain ⟨c,rfl,h⟩ := level w hx ((w.nn k).trans_lt (powBound w pow)) m
  obtain ⟨b,d,hb,v⟩ := allCells c.j c.bound
  exact ⟨b,d,hb,c,v,pow,h⟩

namespace Sets
open RMLogic.Derivation FOL.SubProof
open FOL.Formula (leafCode)
open private liftSub tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
open private code liftSet unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private Cond Witness refineOne extend refute from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords
local notation "D" => Derives RCA0
local infixr:40 " ⇒₀ " => Formula.imp

theorem renameSet (a : Formula) (i j : Nat) (hj : j ∉ a.fs) :
    (Formula.allSet j (a.instSet i j)).Alpha (.allSet i a) := by
  have f (z : Nat) (_ : z ∈ a.fv) :
      (v z).relabel (leafCode []) = liftSub v (leafCode [] z) := by
    simp [v,FirstOrder.Language.Term.relabel,leafCode,liftSub]
  have g (z : Nat) : leafCode [i] (id z) = liftSet id (leafCode [i] z) := by
    by_cases h : z = i <;> simp [leafCode,h,liftSet]
  have r := code a v v id id [] [] [i] [i] f (fun z _ => g z)
  rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl, unchanged] at r
  unfold Formula.Alpha
  simp only [Formula.alphaCode,Formula.instSet]
  congr 1
  refine (code a v v (update id i j) id [] [] [i] [j] f ?_).trans r.symm
  intro z hz
  rw [← g]
  have h : z ≠ j := fun e => hj (e ▸ hz)
  by_cases e : z = i <;> simp [e,h,leafCode]

def Rich (u : World) := ∀ i a, u.holds (.allSet i a) ↔ ∀ j, u.holds (a.instSet i j)

private theorem decideBoth (p : Cond) (a : Formula) :
    ∃ q : Cond, D (q.val ⇒₀ p.val) ∧ (D (q.val ⇒₀ a) ∨ D (q.val ⇒₀ a.neg)) ∧
      Witness a q.val ∧ ∀ i b, a = Formula.allSet i b →
        D (q.val ⇒₀ a) ∨ ∃ j, D (q.val ⇒₀ (b.instSet i j).neg) := by
  by_cases u : ∃ i b, a = Formula.allSet i b
  · obtain ⟨i,b,rfl⟩ := u
    by_cases k : D (p.val ⇒₀ .allSet i b)
    · exact ⟨p,assumeD _,.inl k,fun _ _ _ => .inl k,fun _ _ _ => .inl k⟩
    let j := fresh (p.val.fs ∪ b.fs)
    have hj : j ∉ p.val.fs ∪ b.fs := fun h => lt_irrefl j (freshGt _ _ h)
    simp only [Finset.mem_union,not_or] at hj
    have step : ¬ D (p.val ⇒₀ b.instSet i j) := by
      intro e
      apply k
      exact composeD (alphaImp (renameSet b i j hj.2))
        ⟨.mp (.distSet j _ _ hj.1) (.genSet j e.some)⟩
    have inst : D (Formula.allSet i b ⇒₀ b.instSet i j) := ⟨.instSet i b j _ rfl⟩
    refine ⟨⟨_,extend step⟩,leftD ..,.inr (composeD (contraposeD inst) (rightD ..)),
      fun _ _ h => (by cases h),?_⟩
    rintro _ _ e
    cases e
    exact .inr ⟨j,rightD ..⟩
  obtain ⟨q,g,e,s⟩ := refineOne p a
  exact ⟨q,g,e,s,fun i b h => (u ⟨i,b,h⟩).elim⟩

private theorem build (p : Cond) : ∃ u : World, Rich u ∧ u.holds p.val := by
  have : Nonempty Formula := ⟨p.val⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Formula
  let seq : Nat → Cond := Nat.rec p fun n q => (decideBoth q (f n)).choose
  have next (n : Nat) : D ((seq (n+1)).val ⇒₀ (seq n).val) ∧
      (D ((seq (n+1)).val ⇒₀ f n) ∨ D ((seq (n+1)).val ⇒₀ (f n).neg)) ∧
      Witness (f n) (seq (n+1)).val ∧ ∀ i b, f n = Formula.allSet i b →
        D ((seq (n+1)).val ⇒₀ f n) ∨ ∃ j, D ((seq (n+1)).val ⇒₀ (b.instSet i j).neg) :=
    (decideBoth (seq n) (f n)).choose_spec
  let H := fun a => ∃ n, D ((seq n).val ⇒₀ a)
  have up {n m : Nat} (l : n ≤ m) : D ((seq m).val ⇒₀ (seq n).val) := by
    induction l with
    | refl => exact assumeD _
    | step _ ih => exact composeD ih (next _).1
  have neg (a : Formula) : H a.neg ↔ ¬ H a := by
    constructor
    · rintro ⟨i,e⟩ ⟨j,g⟩
      exact (seq (max i j)).property (refute (composeD g (up (le_max_right ..)))
        (composeD e (up (le_max_left ..))))
    · intro h
      obtain ⟨i,rfl⟩ := hf a
      exact ⟨i+1,(next i).2.1.resolve_left fun g => h ⟨i+1,g⟩⟩
  have soundH : ∀ {a}, D a → H a := fun {_} h => ⟨0,liftD _ h⟩
  have imp (a b : Formula) : H (a ⇒₀ b) ↔ (H a → H b) := by
    constructor
    · rintro ⟨i,e⟩ ⟨j,g⟩
      exact ⟨max i j,applyD (composeD e (up (le_max_left ..))) (composeD g (up (le_max_right ..)))⟩
    intro h
    by_cases k : H a
    · obtain ⟨i,e⟩ := h k
      exact ⟨i,flipD (liftD _ e)⟩
    obtain ⟨i,e⟩ := (neg a).mpr k
    refine ⟨i,composeD ?_ e⟩
    exact ⟨.taut (n := 2) (.imp (.neg (.letter 0)) (.imp (.letter 0) (.letter 1)))
      ![a,b] (by intro t; simp only [HilbertSyntax.Pattern.eval]; cases t 0 <;> simp)⟩
  have quant {α : Type} (a : Formula) (b : α → Formula)
      (inst : ∀ x, D (a ⇒₀ b x))
      (wit : ∀ n, f n = a → D ((seq (n+1)).val ⇒₀ f n) ∨ ∃ x, D ((seq (n+1)).val ⇒₀ (b x).neg)) :
      H a ↔ ∀ x, H (b x) := by
    refine ⟨fun h x => (imp ..).mp (soundH (inst x)) h,fun h => ?_⟩
    obtain ⟨n,e⟩ := hf a
    rcases wit n e with g|⟨x,g⟩
    · exact ⟨n+1,e ▸ g⟩
    exact ((neg _).mp ⟨n+1,g⟩ (h x)).elim
  refine ⟨⟨H,soundH,neg,imp,fun i a => quant _ (a.inst i) (fun t => ⟨.inst i a t _ rfl⟩)
    (fun n => (next n).2.2.1 i a)⟩,fun i a => quant _ (a.instSet i)
      (fun j => ⟨.instSet i a j _ rfl⟩) (fun n => (next n).2.2.2 i a),0,assumeD _⟩

theorem entail (a b : Formula) (h : ∀ u : World, Rich u → u.holds a → u.holds b) :
    D (a ⇒₀ b) := by
  by_contra bad
  obtain ⟨u,rich,g⟩ := build ⟨_,extend bad⟩
  have e := (u.conj ..).mp g
  exact (u.neg _).mp e.2 (h u rich e.1)

theorem allSets (rich : Rich w) (r : Env w) (i : Nat) (a : Formula) :
    S w r (.allSet i a) ↔ ∀ j, S w r (a.instSet i j) := by
  unfold S World.Sat
  rw [Formula.subst,show Formula.binder i ((a.fs.erase i).image id) = i by
    simp [Formula.binder],show update id i i = id from update_eq_self (f := id) (a := i),rich]
  apply forall_congr'
  intro j
  unfold Formula.instSet
  refine (w.alpha (substComp a _ _ _ _)).trans (Iff.trans ?_ (w.alpha (substComp a _ _ _ _)).symm)
  simp [tid,FirstOrder.Language.Term.subst]

theorem exSets (rich : Rich w) (r : Env w) (i : Nat) (a : Formula) :
    S w r (.exSet i a) ↔ ∃ j, S w r (a.instSet i j) := by
  simp [Formula.exSet,sNeg,allSets w rich,Formula.instSet,Formula.subst]

theorem instAll (i j n : Nat) (a : Formula) :
    (Formula.all n a).instSet i j = .all n (a.instSet i j) := by
  simp [Formula.instSet,Formula.subst,Formula.binder]

theorem instIdle {r : Env w} (i j : Nat) (a : Formula) (h : i ∉ a.fs) :
    S w r (a.instSet i j) ↔ S w r a := by
  apply w.alpha
  apply substCongr _ _ _ _ _ _ _ (by intros; rfl) (by intros; rfl)
  conv_rhs => rw [← unchanged a]
  exact substCongr _ _ _ _ _ _ rfl (by intros; rfl)
    (fun z hz => update_of_ne (fun (e : z = i) => h (e ▸ hz)) _ _)

def Member (u : Nat) (x : N) := w.holds (.mem (rep w x) u)

theorem sMem (r : Env w) (u : Nat) (t : Tm) : S w r (.mem t u) ↔ Member w u (E w r t) := by
  have h (s t : Tm) (e : w.val s = w.val t) :
      w.holds (.mem s u) → w.holds (.mem t u) :=
    w.elim₂ (a := .mem s u) ⟨.replace 0 (.mem (v 0) u) s t _ _ rfl rfl⟩ ((w.eq ..).mpr e)
  exact ⟨h _ _ (vr ..).symm,h _ _ (vr ..)⟩

theorem graphMem (x : Nat) (i j : N) : G w x i j ↔ Member w x (pairN w i j) := by
  simp [G,graphAt,pairMem,sMem,ep]

theorem formSet (rich : Rich w) (r : Env w) (n : Nat) {a b : Formula}
    (ha : Pos a) (hb : Pos b) (P : N → Prop)
    (yes : ∀ i, S w (update r n i) a ↔ P i)
    (no : ∀ i, S w (update r n i) b ↔ ¬ P i) :
    ∃ u, ∀ i, Member w u i ↔ P i := by
  obtain ⟨p,hp,e⟩ := normal _ ha
  obtain ⟨q,hq,g⟩ := normal _ hb
  let u := fresh (p.fs ∪ q.fs)
  have hu : u ∉ p.fs ∪ q.fs := fun h => lt_irrefl u (freshGt _ _ h)
  simp only [Finset.mem_union,not_or] at hu
  have mem : deltaInstance n u p q ∈ RCA0 := .inr ⟨n,u,p,q,hp,hq,hu.1,hu.2,rfl⟩
  have d := sound w r (RMLogic.specializeClosure (a :=
    .imp (.all n (.iff p q.neg)) (.exSet u (.all n (.iff (.mem (.var n) u) p))))
      ⟨.premise _ mem⟩)
  rw [sImp,exSets w rich] at d
  obtain ⟨z,h⟩ := d (by simp [sAll,sIff,sNeg,normS _ _ e,normS _ _ g,yes,no])
  rw [instAll,sAll] at h
  refine ⟨z,fun i => ?_⟩
  have t := h i
  have t1 : (Formula.mem (v n) u).instSet u z = .mem (v n) z := by simp [Formula.instSet,Formula.subst,v,FirstOrder.Language.Term.subst]
  change S w _ (.iff ((Formula.mem (v n) u).instSet u z) (p.instSet u z)) at t
  rw [t1] at t
  rw [sIff,sMem,ev,update_self,instIdle w u z p hu.1,normS _ _ e,yes] at t
  exact t
end Sets
open Sets RMTrees

theorem sFull (r : Env w) (x) :
    S w r (function false (graphAt x (v 0) (v 3))) ↔ Full w x := by
  simp [function,inputs,sAll,sTotal _ _ 3 _ (by decide)
    (show 4 ∉ (graphAt x (v 0) (v 3)).fv by change 4 ∉ (graphAt 0 (v 0) (v 3)).fv; decide),sG,Full]

theorem subAll (τ : Nat → Nat) (n : Nat) (a : Formula) :
    (Formula.all n a).subst v τ = .all n (a.subst v τ) := by
  simp [Formula.subst,Formula.binder,v]
  exact congrArg (fun f => a.subst f τ) (update_eq_self (f := v) (a := n))

open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
theorem subMem (τ : Nat → Nat) (t : Tm) (u : Nat) :
    (Formula.mem t u).subst v τ = .mem t (τ u) := by
  simp [Formula.subst,show ∀ t : Tm, t.subst v = t from fun t => tid t]

theorem subEq (τ : Nat → Nat) (t s : Tm) :
    (Formula.equal t s).subst v τ = .equal t s := by
  simp [Formula.subst,show ∀ t : Tm, t.subst v = t from fun t => tid t]

theorem subNeg (τ : Nat → Nat) (a : Formula) :
    a.neg.subst v τ = (a.subst v τ).neg := rfl
theorem subImp (τ : Nat → Nat) (a b : Formula) :
    (a.imp b).subst v τ = .imp (a.subst v τ) (b.subst v τ) := rfl

theorem subAr (τ : Nat → Nat) (a : Arithmetic.Fm []) :
    (ofArithmetic a).subst v τ = ofArithmetic a := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp only [ofArithmetic,subNeg,subImp,subEq,subAll, *]

theorem subRead (τ : Nat → Nat) (a b c d : Tm) :
    (read a b c d).subst v τ = read a b c d := by
  simp only [RMRecords.read,RMRecords.residue,boundedEx,division,Formula.ex,Formula.conj,lt,le,comparison,
    subAll,subNeg,subImp,subEq,subAr]

theorem subDyadic (τ : Nat → Nat) (i) : (dyadic i).subst v τ = dyadic i := by
  simp only [dyadic,power,RMGraphs.history,initial,advance,boundedAll,comparison,Formula.ex,
    Formula.conj,subAll,subNeg,subImp,subEq,subAr,subRead]

theorem subSample (τ : Nat → Nat) (x i a) :
    (sample x i a).subst v τ = sample (τ x) i (a.subst v τ) := by
  simp only [sample,entryAt,graphAt,pairMem,Formula.ex,Formula.conj,tri,
    subAll,subNeg,subImp,subEq,subMem,subDyadic]

theorem subUnit (τ : Nat → Nat) (x) : (unitName x).subst v τ = unitName (τ x) := by
  simp only [unitName,fast,agree,separated,graphAt,pairMem,ltF,lt,subSample,subAr,
    function,inputs,total,unique,Formula.ex,Formula.conj,ite_false,Bool.false_eq_true,
    subAll,subMem,subEq,subNeg,subImp]

theorem subInside (τ : Nat → Nat) (l r x) :
    (inside l r x).subst v τ = inside (τ l) (τ r) (τ x) := by
  simp only [inside,side,unpack,boundedEx,comparison,tri,RMReals.gap,graphAt,pairMem,ltF,lt,
    subSample,subAr,Formula.ex,Formula.conj,ite_false,ite_true,Bool.false_eq_true,
    subAll,subMem,subEq,subNeg,subImp]

theorem sCovers (rich : Rich w) (r : Env w) (b : Bool) :
    S w r (covers b) ↔ ∀ x, UnitPoint w x →
      ∃ i, (b = true → i < r 5) ∧ InInterval w 0 1 x i := by
  rw [covers,allSets w rich]
  apply forall_congr'
  intro j
  unfold Formula.instSet
  change S w r (Formula.subst _ v (update id 2 j)) ↔ _
  cases b <;> simp [boundedEx,Formula.ex,Formula.conj,subImp,subAll,subNeg,subUnit,subInside,
    comparison,subAr,sImp,sUnit,sNeg,sAll,sInside,Arithmetic.comparison,
    not_forall,not_imp]
  change (UnitPoint w j → ∃ x, S w (update r 0 x) (lt (v 0) (v 5)) ∧ InInterval w 0 1 j x) ↔ _
  simp [sLt]

def Same (n b d u t : N) := ∀ i, i < n → entry w u t i = entry w b d i
def recN (n b d : N) := pairN w n (pairN w b d)
def Least (n b d : N) := ∀ u t, Same w n b d u t → recN w n b d ≤ recN w n u t

theorem sBA (r : Env w) (i : Nat) (t : Tm) (a : Formula) :
    S w r (boundedAll false i t a) ↔ ∀ u, u ≤ E w (update r i u) t → S w (update r i u) a := by
  change S w r (.all i (.imp (le (v i) t) a)) ↔ _
  simp [sAll,sImp,sLe]

theorem sBE (r : Env w) (i : Nat) (t : Tm) (a : Formula) :
    S w r (boundedEx false i t a) ↔ ∃ u, u ≤ E w (update r i u) t ∧ S w (update r i u) a := by
  change S w r (.ex i (.conj (le (v i) t) a)) ↔ _
  simp [sEx,sAnd,sLe]

theorem sSame (r : Env w) (l b d u t : Nat) :
    S w r (agrees (v l) (v b) (v d) (v u) (v t)) ↔ Same w (r l) (r b) (r d) (r u) (r t) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset ∪
    (v u).varFinset ∪ (v t).varFinset
  let i := fresh s
  have h : l < i ∧ b < i ∧ d < i ∧ u < i ∧ t < i := by
    refine ⟨?_,?_,?_,?_,?_⟩ <;> apply freshGt s <;> simp [s,v,FirstOrder.Language.Term.varFinset]
  change S w r (boundedAll true i (v l) (boundedAll false (i+1) (v b)
    (.imp (read (v b) (v d) (v i) (v (i+1))) (read (v u) (v t) (v i) (v (i+1)))))) ↔ _
  have nb : b ≠ i := by omega
  have nd : d ≠ i := by omega
  have nu : u ≠ i := by omega
  have nt : t ≠ i := by omega
  simp only [sLoop _ _ i l _ (by omega),sBA,sImp,sRead,ev,update_self,
    update_of_ne (show b ≠ i+1 by omega),update_of_ne (show d ≠ i+1 by omega),
    update_of_ne (show u ≠ i+1 by omega),update_of_ne (show t ≠ i+1 by omega),
    update_of_ne (show i ≠ i+1 by omega),update_of_ne nb,update_of_ne nd,
    update_of_ne nu,update_of_ne nt]
  exact ⟨fun g j hj => (g j hj _ (remEntry ..).le rfl).symm,
    fun g j hj _ _ e => e.trans (g j hj).symm⟩

theorem recBound (n b d : N) :
    n ≤ recN w n b d ∧ b ≤ recN w n b d ∧ d ≤ recN w n b d :=
  ⟨(pBound ..).1,(pBound ..).1.trans (pBound ..).2,(pBound ..).2.trans (pBound ..).2⟩

theorem sLeast (r : Env w) (l b d : Nat) :
    S w r (canonical (v l) (v b) (v d)) ↔ Least w (r l) (r b) (r d) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset
  let i := fresh s
  have h : l < i ∧ b < i ∧ d < i := by
    refine ⟨?_,?_,?_⟩ <;> apply freshGt s <;> simp [s,v,FirstOrder.Language.Term.varFinset]
  let c := recordCode (v l) (v b) (v d)
  change S w r (boundedAll false i c (boundedAll false (i+1) c
    (.imp (agrees (v l) (v b) (v d) (v i) (v (i+1)))
      (le c (recordCode (v l) (v i) (v (i+1))))))) ↔ _
  simp only [sBA,sImp,sSame,sLe,c,recordCode,ep,ev,update_self,
    update_of_ne (show i ≠ i+1 by omega),update_of_ne (show l ≠ i+1 by omega),
    update_of_ne (show b ≠ i+1 by omega),update_of_ne (show d ≠ i+1 by omega),
    update_of_ne (show l ≠ i by omega),update_of_ne (show b ≠ i by omega),
    update_of_ne (show d ≠ i by omega)]
  refine ⟨fun g u t e => ?_,fun g u _ t _ => g u t⟩
  by_contra! bad
  exact bad.not_ge (g u ((recBound w _ u t).2.1.trans bad.le)
    t ((recBound w _ u t).2.2.trans bad.le) e)

def lowerRecord := boundedAll true 3 (v 7)
  (boundedAll false 4 (v 3) (boundedAll false 5 (v 3)
    (.imp (agrees (v 0) (v 1) (v 2) (v 4) (v 5))
      (Formula.equal (v 3) (recordCode (v 0) (v 4) (v 5))).neg)))

theorem canonicalExists (n b d : N) : ∃ u t, Same w n b d u t ∧ Least w n u t := by
  by_contra bad
  let r := update (update (fun _ => n) 1 b) 2 d
  have hd : Delta0 lowerRecord := .all true 3 (v 7) (by decide)
    (.all false 4 (v 3) (by decide) (.all false 5 (v 3) (by decide)
      (.imp (agreesD ..) (.neg (.equal ..)))))
  let P' := fun k => ∀ u t, Same w n b d u t → ¬ recN w n u t < k
  have h (k : N) : P' k := by
    refine inductionS w r 7 lowerRecord (sd hd) P' ?_ (fun u t _ => (w.nn _).not_gt) ?_ k
    · intro i
      simp [lowerRecord,sLoop _ _ 3 7 _ (by decide),sBA,sImp,sSame,sNeg,sEq,
        recordCode,ep,r]
      constructor
      · intro g u t e l
        exact g _ l u (recBound ..).2.1 t (recBound ..).2.2 e rfl
      · rintro g _ l u _ t _ e rfl
        exact g u t e l
    intro i ih u t e l
    have a := (below w l).resolve_left (ih u t e)
    refine bad ⟨u,t,e,fun x y f => le_of_not_gt ?_⟩
    rw [a]
    exact ih x y (fun j hj => (f j hj).trans (e j hj))
  exact h _ b d (fun _ _ => rfl) (lt_add_of_pos_right _ one_pos)

def testBody := Formula.conj
  (unpack 3 30 (ltF (raw true 30) ⟨v 17,zero,v 18⟩))
  (unpack 4 30 (ltF ⟨succ (v 17),zero,v 18⟩ (raw true 30)))
def test (l r : Nat) (yes : Bool) := Formula.ex 3 (.ex 4
  (.conj (graphAt l (v 0) (v 3)) (.conj (graphAt r (v 0) (v 4))
    (if yes then testBody else testBody.neg))))
def keepF (l r : Nat) (yes : Bool) := if yes then
  boundedAll true 0 (v 7) (test l r false)
  else Formula.ex 0 (.conj (lt (v 0) (v 7)) (test l r true))

theorem testP (l r y) : Pos (test l r y) := by
  have d : Delta0 testBody := dc (unpackD (by decide) (.cmp true ..))
    (unpackD (by decide) (.cmp true ..))
  refine .ex _ (.ex _ (.both (.basic (.mem ..)) (.both (.basic (.mem ..)) (.basic ?_))))
  cases y
  · exact .neg d
  · exact d

theorem keepP (l r y) : Pos (keepF l r y) := by
  cases y
  · exact .ex _ (.both (.basic (.cmp true ..)) (testP ..))
  · exact .loop 0 7 (by decide) (testP ..)

theorem sGraph (ρ : Env w) (x i j : Nat) :
    S w ρ (graphAt x (v i) (v j)) ↔ G w x (ρ i) (ρ j) := by
  rw [graphMem,graphAt,pairMem,sMem,ep,ev,ev]

theorem sTestBody (ρ : Env w) : S w ρ testBody ↔
    Less w (valF w true (ρ 3)) (pt w (ρ 17) (ρ 18)) ∧
    Less w (pt w (ρ 17+1) (ρ 18)) (valF w true (ρ 4)) := by
  simp only [testBody,sAnd,sUnpack w _ 3 30 _ (by decide),sUnpack w _ 4 30 _ (by decide),sLtF]
  simp [evalF,raw,valF,pt,digit]

def polarity (y : Bool) (a : Prop) := if y then a else ¬ a
theorem sTest (ρ : Env w) {l r} (hl : Full w l) (hr : Full w r)
    (y : Bool) (h : ρ 17 < ρ 18) :
    S w ρ (test l r y) ↔ polarity y (Contains w l r (ρ 0) ⟨_,_,h⟩) := by
  cases y <;> simp [-exists_and_left,-not_and, test,sEx,sAnd,sGraph,sNeg,sTestBody,polarity,Contains,lo,hi]
  · obtain ⟨u,f⟩ := (hl (ρ 0)).1
    obtain ⟨v,g⟩ := (hr (ρ 0)).1
    constructor
    · rintro ⟨a,b,fa,gb,k⟩ ⟨⟨c,fc,e⟩,⟨d,gd,s⟩⟩
      rw [(hl _).2 _ fa _ fc] at e
      rw [(hr _).2 _ gb _ gd] at s
      exact k ⟨e,s⟩
    · exact fun m => ⟨u,v,f,g,fun a => m ⟨⟨u,f,a.1⟩,⟨v,g,a.2⟩⟩⟩
  · constructor
    · rintro ⟨a,b,f,g,e,s⟩; exact ⟨⟨a,f,e⟩,⟨b,g,s⟩⟩
    · rintro ⟨⟨a,f,e⟩,⟨b,g,s⟩⟩; exact ⟨a,b,f,g,e,s⟩

theorem sKeep (ρ : Env w) {l r} (hl : Full w l) (hr : Full w r)
    (y : Bool) (h : ρ 17 < ρ 18) :
    S w ρ (keepF l r y) ↔ polarity y (Kept w l r (ρ 7) ⟨_,_,h⟩) := by
  have g (i : N) (b) := sTest w (update ρ 0 i) hl hr b (by simpa using h)
  cases y <;> simp [keepF,sLoop _ _ 0 7 _ (by decide),sEx,sAnd,sLt,g,polarity,Kept,
    not_forall,not_imp]

def evaluated (l r : Nat) (y : Bool) := Formula.ex 17 (.ex 18
  (.conj (.ex 3 (.conj numeral (.equal (v 3) (v 17))))
    (.conj (.ex 0 (.ex 3 (.conj (.equal (v 0) zero)
      (.conj power (.equal (v 3) (v 18)))))) (keepF l r y))))

theorem evaluatedP (l r y) : Pos (evaluated l r y) :=
  .ex _ (.ex _ (.both (.ex _ (.both numeralP (.basic (.equal ..))))
    (.both (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both powP (.basic (.equal ..))))))
      (keepP ..))))

theorem sEval (ρ : Env w) {l r} (hl : Full w l) (hr : Full w r) (y : Bool)
    (hb : Binary w (ρ 10) (ρ 11) (ρ 7)) :
    S w ρ (evaluated l r y) ↔ polarity y (GoodNode w l r (ρ 7) (ρ 10) (ρ 11)) := by
  obtain ⟨j,hj⟩ := (valueTotal w (ρ 10) (ρ 11) (ρ 7)).1
  obtain ⟨p,hp⟩ := (powTot w 0 (ρ 7)).1
  let c := Cell.mk j p (validIndex w hb hj hp)
  have g : GoodNode w l r (ρ 7) (ρ 10) (ρ 11) ↔ Kept w l r (ρ 7) c := by
    refine ⟨?_,fun k => ⟨hb,c,hj,hp,k⟩⟩
    rintro ⟨_,⟨a,b,h⟩,ha,hb',k⟩
    have e : a = j := (valueTotal w _ _ _).2 _ hj _ ha
    have f : b = p := (powTot w _ _).2 _ hp _ hb'
    subst a b
    exact k
  rw [g]
  simp [-exists_and_left,evaluated,sEx,sAnd,sEq,sNumeral,sPower]
  have t := sKeep w (update (update ρ 17 j) 18 p) hl hr y (by simpa using c.bound)
  simp only [update_self,update_of_ne (show (17:Nat) ≠ 18 by decide),
    update_of_ne (show (7:Nat) ≠ 18 by decide),update_of_ne (show (7:Nat) ≠ 17 by decide)] at t
  constructor
  · rintro ⟨a,b,ha,hb',k⟩
    rw [(valueTotal w _ _ _).2 _ hj _ ha,(powTot w _ _).2 _ hp _ hb'] at k
    exact t.mp k
  · exact fun k => ⟨j,p,hj,hp,t.mpr k⟩

def basicRecord := Formula.conj (.equal (v 19) (recordCode (v 7) (v 10) (v 11)))
  (.conj (canonical (v 7) (v 10) (v 11)) bits)
def someRecord := boundedEx false 7 (v 19) (boundedEx false 10 (v 19)
  (boundedEx false 11 (v 19) basicRecord))
def recordTest (l r : Nat) (y : Bool) := Formula.ex 7 (.ex 10 (.ex 11
  (.conj basicRecord (evaluated l r y))))

theorem basicD : Delta0 basicRecord := by
  have a : Delta0 bits := .all true 1 (v 7) (by decide)
    (.imp (.neg (readD ..)) (readD ..))
  apply dc (.equal ..)
  apply dc _ a
  let c := recordCode (v 7) (v 10) (v 11)
  exact .all false 12 c (by decide) (.all false 13 c (by decide)
    (.imp (agreesD ..) (.cmp false ..)))

theorem someD : Delta0 someRecord := .ex false 7 (v 19) (by decide)
  (.ex false 10 (v 19) (by decide) (.ex false 11 (v 19) (by decide) basicD))

theorem recordP (l r y) : Pos (recordTest l r y) :=
  .ex _ (.ex _ (.ex _ (.both (.basic basicD) (evaluatedP ..))))

def Shape (z n b d : N) := z = recN w n b d ∧ Least w n b d ∧ Binary w b d n
theorem sBasic (ρ : Env w) :
    S w ρ basicRecord ↔ Shape w (ρ 19) (ρ 7) (ρ 10) (ρ 11) := by
  simp only [basicRecord,sAnd,sLeast,sBits,sEq,recordCode,ep,ev,Shape,recN]

theorem sSome (ρ : Env w) :
    S w ρ someRecord ↔ ∃ n b d, Shape w (ρ 19) n b d := by
  simp [someRecord,sBound _ _ 7 19 _ (by decide),sBound _ _ 10 19 _ (by decide),
    sBound _ _ 11 19 _ (by decide),sBasic]
  constructor
  · rintro ⟨n,_,b,_,d,_,e⟩; exact ⟨n,b,d,e⟩
  · rintro ⟨n,b,d,e⟩
    have h := recBound w n b d
    rw [← e.1] at h
    exact ⟨n,h.1,b,h.2.1,d,h.2.2,e⟩

theorem sRecord (ρ : Env w) {l r} (hl : Full w l) (hr : Full w r) (y : Bool) :
    S w ρ (recordTest l r y) ↔ ∃ n b d, Shape w (ρ 19) n b d ∧
      polarity y (GoodNode w l r n b d) := by
  simp only [recordTest,sEx,sAnd,sBasic]
  apply exists_congr
  intro n
  apply exists_congr
  intro b
  apply exists_congr
  intro d
  simp only [update_self,update_of_ne (show (19:Nat) ≠ 11 by decide),
    update_of_ne (show (19:Nat) ≠ 10 by decide),update_of_ne (show (19:Nat) ≠ 7 by decide),
    update_of_ne (show (7:Nat) ≠ 11 by decide),update_of_ne (show (7:Nat) ≠ 10 by decide),
    update_of_ne (show (10:Nat) ≠ 11 by decide)]
  apply and_congr_right
  intro h
  simpa using sEval w (update (update (update ρ 7 n) 10 b) 11 d) hl hr y (by simpa using h.2.2)

theorem recInj {n b d m u t} (e : recN w n b d = recN w m u t) :
    n = m ∧ b = u ∧ d = t := ⟨(pInj w e).1,pInj w (pInj w e).2⟩

def TreeSet (l r T : Nat) := ∀ z, Member w T z ↔
  ∃ n b d, Shape w z n b d ∧ GoodNode w l r n b d

theorem makeTree (rich : Rich w) {l r} (hl : Full w l) (hr : Full w r) :
    ∃ T, TreeSet w l r T := by
  apply formSet w rich (fun _ => 0) 19 (recordP l r true)
    (.either (.basic (.neg someD)) (recordP l r false))
  · intro z; simpa [polarity] using sRecord w (update (fun _ => 0) 19 z) hl hr true
  intro z
  rw [sOr,sNeg,sSome,sRecord w _ hl hr,update_self]
  constructor
  · rintro (bad|⟨n,b,d,e,g⟩) ⟨m,u,t,h,k⟩
    · exact bad ⟨m,u,t,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := recInj w (e.1.symm.trans h.1)
    exact g k
  · intro no
    by_cases h : ∃ n b d, Shape w z n b d
    · obtain ⟨n,b,d,e⟩ := h
      exact .inr ⟨n,b,d,e,show ¬ GoodNode w l r n b d from fun k => no ⟨n,b,d,e,k⟩⟩
    exact .inl h

theorem sNode (ρ : Env w) {l r T} (h : TreeSet w l r T) (i b d : Nat) :
    S w ρ (node T (v i) (v b) (v d)) ↔ Least w (ρ i) (ρ b) (ρ d) ∧
      GoodNode w l r (ρ i) (ρ b) (ρ d) := by
  rw [node,sAnd,sLeast,sMem,h]
  simp only [recordCode,ep,ev]
  apply and_congr_right
  intro g
  constructor
  · rintro ⟨n,u,t,e,k⟩
    obtain ⟨a,c,f⟩ := recInj w e.1
    subst n u t
    exact k
  exact fun k => ⟨_,_,_,⟨rfl,g,k.1⟩,k⟩

theorem treeHyp (ρ : Env w) {l r T} (h : TreeSet w l r T)
    (inf : ∀ n, ∃ b d, GoodNode w l r n b d) :
    S w ρ (.conj (infiniteTree T) (binaryTree T)) := by
  have treeH : S w ρ (tree T) := by
    simp [tree,sAll,sImp,sMem,sEx,sAnd,sEq,sLeast,sBA,sNode w _ h,sSame,recordCode,ep,
      -exists_and_left]
    intro z hz
    obtain ⟨n,b,d,⟨e,c,_⟩,g⟩ := (h _).mp hz
    refine ⟨n,b,d,e,c,fun m hm => ?_⟩
    obtain ⟨u,t,a,k⟩ := canonicalExists w m b d
    exact ⟨u,t,⟨k,prefixNode w g hm a⟩,a⟩
  simp only [infiniteTree,binaryTree,allNodes,sAnd,treeH,true_and]
  constructor
  · simp [sAll,sEx,sNode w _ h]
    intro n
    obtain ⟨b,d,g⟩ := inf n
    obtain ⟨u,t,a,k⟩ := canonicalExists w n b d
    exact ⟨u,t,k,prefixNode w g le_rfl a⟩
  · simp [sAll,sImp,sNode w _ h,sLoop _ _ 3 0 _ (by decide),sOr,sRead]
    exact fun _ _ _ _ g => g.1

theorem subAgrees (τ : Nat → Nat) (a b c d e) :
    (agrees a b c d e).subst v τ = agrees a b c d e := by
  simp only [agrees,boundedAll,subAll,subImp,subRead,comparison,subAr]
theorem subCanon (τ : Nat → Nat) (a b c) :
    (canonical a b c).subst v τ = canonical a b c := by
  simp only [canonical,boundedAll,subAll,subImp,subAgrees,comparison,le,subAr]
theorem subNode (τ : Nat → Nat) (T a b c) :
    (node T a b c).subst v τ = node (τ T) a b c := by
  simp only [node,Formula.conj,subNeg,subImp,subCanon,subMem]
theorem subTree (τ : Nat → Nat) (T) : (tree T).subst v τ = tree (τ T) := by
  simp only [tree,boundedAll,comparison,Formula.ex,Formula.conj,subNeg,subImp,subAll,
    subNode,subAgrees,subEq,subMem,subAr,subCanon]
theorem subHyp (τ : Nat → Nat) (T) : (Formula.conj (infiniteTree T) (binaryTree T)).subst v τ =
    .conj (infiniteTree (τ T)) (binaryTree (τ T)) := by
  simp only [infiniteTree,binaryTree,allNodes,boundedAll,comparison,Formula.ex,Formula.conj,
    Formula.disj,subNeg,subImp,subAll,subNode,subTree,subAr,subRead]
theorem subPath (τ : Nat → Nat) (T x) : (path T x).subst v τ = path (τ T) (τ x) := by
  simp only [path,totalGraph,functionOn,graphAt,pairMem,boundedAll,comparison,Formula.ex,
    Formula.conj,subNeg,subImp,subAll,subNode,subAr,subRead,subMem,subEq]

open RMLogic.Derivation
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem setQuant (rich : Rich w) (a : Formula) (τ : Nat → Nat) (i : Nat) :
    w.holds ((Formula.allSet i a).subst v τ) ↔
      ∀ j, w.holds (a.subst v (update τ i j)) := by
  let s := (a.fs.erase i).image τ
  let k := Formula.binder i s
  have hk : k ∉ s := by
    unfold k Formula.binder
    split
    · exact fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
    · assumption
  change w.holds (.allSet k (a.subst v (update τ i k))) ↔ _
  rw [rich]
  apply forall_congr'
  intro j
  refine w.alpha ((substComp a v (update τ i k) v (update id k j)).trans ?_)
  apply substCongr _ _ _ _ _ _ rfl (fun _ _ => rfl)
  intro x hx
  by_cases e : x = i
  · simp [e]
  have ne : τ x ≠ k := fun eq => hk (Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨e,hx⟩,eq⟩)
  simp [e,ne]

theorem specialize (rich : Rich w) (a : Formula) (τ : Nat → Nat)
    (h : w.holds (close a).val) : w.holds (a.subst v τ) := by
  have sp (b : Formula) (l : List Nat) (σ : Nat → Nat)
      (f : w.holds ((l.foldr Formula.allSet b).subst v σ))
      (eq : ∀ i ∈ b.fs, i ∉ l → σ i = τ i) : w.holds (b.subst v τ) := by
    induction l generalizing σ with
    | nil => exact (w.alpha (substCongr b b v v σ τ rfl (fun _ _ => rfl)
        (fun i hi => eq i hi (by simp)))).mp f
    | cons i l ih =>
      refine ih (update σ i (τ i)) ((setQuant w rich _ _ _).mp f (τ i)) ?_
      intro j hj hne
      by_cases e : j = i
      · simp [e]
      rw [update_of_ne e]
      exact eq j hj (by simp [hne,e])
  have nums (l : List Nat) (g : w.holds ((l.foldr Formula.all a).subst v τ)) :
      w.holds (a.subst v τ) := by
    induction l with
    | nil => exact g
    | cons i l ih =>
      rw [List.foldr_cons,subAll,w.all] at g
      apply ih
      simpa [Formula.inst,FOL.single,v,unchanged] using g (v i)
  let l := a.fv.sort (· ≤ ·)
  have fs : (l.foldr Formula.all a).fs = a.fs := by
    induction l <;> simp [Formula.fs, *]
  refine nums l (sp _ (a.fs.sort (· ≤ ·)) id ?_ ?_)
  · rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl,unchanged]
    exact h
  · simp [fs]; tauto

theorem wklPath (rich : Rich w) (wk : w.holds weakKonig.val) (T : Nat)
    (h : w.holds (.conj (infiniteTree T) (binaryTree T))) : ∃ x, w.holds (path T x) := by
  have a := specialize w rich (.imp (.conj (infiniteTree 0) (binaryTree 0))
    (.exSet 1 (path 0 1))) (fun _ => T) wk
  rw [subImp,subHyp,w.imp] at a
  have b := a h
  simp [Formula.exSet,subNeg,w.neg,setQuant w rich,subPath] at b
  exact b

def Matches (x : Nat) (n b d : N) := ∀ i, i < n → G w x i (entry w b d i)

theorem sMatches (ρ : Env w) (x n b d : Nat) (hn : n > 4) (hb : b > 4) (hd : d > 4) :
    S w ρ (boundedAll true 3 (v n) (boundedAll false 4 (v b)
      (.imp (read (v b) (v d) (v 3) (v 4)) (graphAt x (v 3) (v 4))))) ↔
    Matches w x (ρ n) (ρ b) (ρ d) := by
  simp only [sLoop _ _ 3 n _ (by omega),sBA,sImp,sRead,sGraph,ev,update_self,
    update_of_ne (show b ≠ 4 by omega),update_of_ne (show b ≠ 3 by omega),
    update_of_ne (show d ≠ 4 by omega),update_of_ne (show d ≠ 3 by omega),
    update_of_ne (show (3:Nat) ≠ 4 by decide)]
  exact ⟨fun g i hi => g i hi _ (remEntry ..).le rfl,fun g i hi _ _ e => e.symm ▸ g i hi⟩

theorem readPath (ρ : Env w) {l r T x} (h : TreeSet w l r T)
    (a : S w ρ (path T x)) :
    Full w x ∧ ∀ n, ∃ b d, GoodNode w l r n b d ∧ Matches w x n b d := by
  rw [path,sAnd] at a
  constructor
  · have g := a.1
    have gg (σ : Env w) (i j : Nat) : S w σ (graphAt x (.var i) (.var j)) ↔ G w x (σ i) (σ j) := sGraph ..
    have vv (σ : Env w) (i : Nat) : E w σ (.var i) = σ i := ev ..
    simp [totalGraph,functionOn,sAll,sEx,sAnd,sImp,sEq,gg,vv] at g
    exact fun i => ⟨⟨_,(g i).choose_spec.1⟩,fun j hj k hk =>
      ((g i).choose_spec.2 k hk).trans ((g i).choose_spec.2 j hj).symm⟩
  have g := a.2
  simp [sAll,sEx,sAnd,sNode w _ h,sLoop _ _ 3 0 _ (by decide),sBA,sImp,sRead,sGraph] at g
  intro n
  obtain ⟨b,d,⟨_,k⟩,e⟩ := g n
  exact ⟨b,d,k,fun i hi => e i hi _ (remEntry ..).le rfl⟩

theorem sId (a : Formula) : S w (w.val ∘ v) a ↔ w.holds a :=
  (congSat w a _ v (by simp)).trans (w.satId a)

def Realizes (x : Nat) (n : N) (c : Cell w) :=
  ∃ b d, Matches w x n b d ∧ Value w b d n c.j ∧ Pow w 0 n c.p

theorem pathCells {l r x} (full : Full w x)
    (h : ∀ n, ∃ b d, GoodNode w l r n b d ∧ Matches w x n b d) :
    ∃ f : N → Cell w, Nested w f ∧ (∀ n, Kept w l r n (f n)) ∧ ∀ n, Realizes w x n (f n) := by
  choose b d hd using h
  choose f hf using fun i => (hd i).1.2
  refine ⟨f,?_,fun i => (hf i).2.2,fun i => ⟨b i,d i,(hd i).2,(hf i).1,(hf i).2.1⟩⟩
  intro i j e
  have v := reRecord w (hf i).1 (u := b j) (t := d j)
    (fun a ha => (full a).2 _ ((hd i).2 a ha) _ ((hd j).2 a (ha.trans_le e)))
  simpa [Within,Weak,C,lo,hi,pt] using
    bounds w (hd j).1.1 e v (hf i).2.1 (hf j).1 (hf j).2.1

def pathMatch (x : Nat) := boundedAll true 3 (v 7) (boundedAll false 4 (v 10)
  (.imp (read (v 10) (v 11) (v 3) (v 4)) (graphAt x (v 3) (v 4))))
def outputF (x : Nat) := Formula.ex 10 (.ex 11 (.ex 17 (.ex 18
  (.conj (pathMatch x)
    (.conj (.ex 3 (.conj numeral (.equal (v 3) (v 17))))
      (.conj (.ex 0 (.ex 3 (.conj (.equal (v 0) zero) (.conj power (.equal (v 3) (succ (v 18)))))))
        (.ex 19 (.conj (tri (v 17) zero (v 19)) (tri (v 19) (v 18) (v 20))))))))))

theorem outputP (x : Nat) : Pos (outputF x) := by
  have h : Delta0 (pathMatch x) := .all true 3 (v 7) (by decide)
    (.all false 4 (v 10) (by decide) (.imp (readD ..) (.mem ..)))
  exact .ex _ (.ex _ (.ex _ (.ex _ (.both (.basic h)
    (.both (.ex _ (.both numeralP (.basic (.equal ..))))
      (.both (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both powP (.basic (.equal ..))))))
        (.ex _ (.both (.basic (.equal ..)) (.basic (.equal ..))))))))))

def Output (x : Nat) (n y : N) := ∃ b d j a, Matches w x n b d ∧
  Value w b d n j ∧ Pow w 0 n (a+1) ∧ y = P w (P w j 0) a

theorem sOutput (ρ : Env w) (x : Nat) : S w ρ (outputF x) ↔ Output w x (ρ 7) (ρ 20) := by
  simp [-exists_and_left,outputF,pathMatch,sEx,sAnd,
    sMatches _ _ _ 7 10 11 (by decide) (by decide) (by decide),sNumeral,sPower,sTri,sEq,Output]

theorem outputIff {x n c} (full : Full w x) (f : Realizes w x n c) (y : N) :
    Output w x n y ↔ ∃ a, c.p = a+1 ∧ y = P w (P w c.j 0) a := by
  obtain ⟨b,d,hb,hv,hp⟩ := f
  constructor
  · rintro ⟨u,t,j,a,hu,hj,ha,rfl⟩
    have k := reRecord w hj (u := b) (t := d) (fun i hi => (full i).2 _ (hu i hi) _ (hb i hi))
    rw [(valueTotal w _ _ _).2 _ hv _ k]
    exact ⟨a,(powTot w _ _).2 _ ha _ hp,rfl⟩
  · rintro ⟨a,e,rfl⟩
    exact ⟨b,d,c.j,a,hb,hv,e ▸ hp,rfl⟩

theorem outputTotal {x n c} (full : Full w x) (f : Realizes w x n c) :
    Tot w (Output w x n) := by
  obtain ⟨a,e⟩ := w.diff (w.oneLe (positive w c))
  rw [add_comm] at e
  refine ⟨⟨_,(outputIff w full f _).mpr ⟨a,e.symm,rfl⟩⟩,?_⟩
  intro i hi j hj
  obtain ⟨u,hu,rfl⟩ := (outputIff w full f _).mp hi
  obtain ⟨t,ht,rfl⟩ := (outputIff w full f _).mp hj
  rw [add_right_cancel (hu.symm.trans ht)]

def outputTest (x : Nat) (yes : Bool) :=
  let e := Formula.equal (v 20) (v 21)
  Formula.ex 7 (.ex 21 (.ex 20 (.conj (.equal (v 9) (pair (v 7) (v 21)))
    (.conj (outputF x) (if yes then e else e.neg)))))

theorem outputTestP (x y) : Pos (outputTest x y) := by
  refine .ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both (outputP x) (.basic ?_)))))
  cases y
  · exact .neg (.equal ..)
  · exact .equal ..

theorem sOutYes (ρ : Env w) (x) : S w ρ (outputTest x true) ↔
    ∃ i j, ρ 9 = pairN w i j ∧ Output w x i j := by
  simp [outputTest,sEx,sAnd,sEq,ep,sOutput]
theorem sOutNo (ρ : Env w) (x) : S w ρ (outputTest x false) ↔
    ∃ i j, ρ 9 = pairN w i j ∧ ∃ k, Output w x i k ∧ k ≠ j := by
  simp [outputTest,sEx,sAnd,sEq,ep,sOutput,sNeg]

theorem makeName (rich : Rich w) {x} (tot : ∀ n, Tot w (Output w x n)) :
    ∃ z, ∀ i j, G w z i j ↔ Output w x i j := by
  have no (a : N) :
      S w (update (fun _ => 0) 9 a) (.disj (rangeTest false).neg (outputTest x false)) ↔
      ¬ ∃ i j, a = pairN w i j ∧ Output w x i j := by
    rw [sOr,sNeg,range1,sOutNo,update_self]
    constructor
    · rintro (k|⟨i,j,e,t,u,h⟩) ⟨m,n,g,f⟩
      · exact k ⟨m,n,g⟩
      obtain ⟨rfl,rfl⟩ := pInj w (e.symm.trans g)
      exact h ((tot _).2 _ f _ u)
    · intro h
      by_cases k : ∃ i j, a = pairN w i j
      · obtain ⟨i,j,e⟩ := k
        obtain ⟨t,u⟩ := (tot i).1
        exact .inr ⟨i,j,e,t,u,fun f => h ⟨i,j,e,f ▸ u⟩⟩
      exact .inl k
  obtain ⟨z,h⟩ := formSet w rich (fun _ => 0) 9 (outputTestP x true)
    (.either (.basic (.neg (rangeD false))) (outputTestP x false))
    (fun a => ∃ i j, a = pairN w i j ∧ Output w x i j)
    (fun a => by rw [sOutYes,update_self]) no
  refine ⟨z,fun i j => ?_⟩
  rw [graphMem,h]
  refine ⟨?_,fun k => ⟨i,j,rfl,k⟩⟩
  rintro ⟨m,n,e,g⟩
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact g

theorem nameExists (rich : Rich w) {x f} (full : Full w x)
    (hf : ∀ n, Realizes w x n (f n)) :
    ∃ z, Full w z ∧ Samples w z f := by
  have tot := fun i => outputTotal w full (hf i)
  obtain ⟨z,hz⟩ := makeName w rich tot
  refine ⟨z,fun i => ?_,?_⟩
  · simpa only [Tot,Un,hz] using tot i
  rintro q p ⟨i,a,b,d,g,k,rfl⟩
  obtain ⟨c,e,h⟩ := (outputIff w full (hf i) _).mp ((hz ..).mp g)
  obtain ⟨u,rfl⟩ := inject w h
  obtain ⟨rfl,rfl⟩ := inject w u
  obtain ⟨_,_,_,_,hp⟩ := hf i
  exact ⟨i,by simp [RMReals.Q,lo,pt,e],(powTot w _ _).2 _ hp _ k⟩

theorem compact (rich : Rich w) (wk : w.holds weakKonig.val)
    {l r} (hl : Full w l) (hr : Full w r)
    (cover : ∀ x, UnitPoint w x → ∃ i, InInterval w l r x i) :
    ∃ k, ∀ x, UnitPoint w x → ∃ i, i < k ∧ InInterval w l r x i := by
  by_contra! miss
  obtain ⟨T,h⟩ := makeTree w rich hl hr
  have hyp := treeHyp w (w.val ∘ v) h (infiniteLevels w miss)
  obtain ⟨x,e⟩ := wklPath w rich wk T ((sId ..).mp hyp)
  obtain ⟨full,p⟩ := readPath w (w.val ∘ v) h ((sId ..).mpr e)
  obtain ⟨f,nest,kept,values⟩ := pathCells w full p
  obtain ⟨z,fz,samples⟩ := nameExists w rich full values
  obtain ⟨i,g⟩ := cover z (pathPoint w fz samples nest)
  exact pathContradiction w samples nest kept i g

theorem closeD {a : Formula} (h : Derives WKL0 a) : Proves WKL0 (close a) := by
  have num (l : List Nat) : Derives WKL0 (l.foldr Formula.all a) := by
    induction l with
    | nil => exact h
    | cons i l ih => exact ⟨.gen i ih.some⟩
  have sets (l m : List Nat) :
      Derives WKL0 (l.foldr Formula.allSet (m.foldr Formula.all a)) := by
    induction l with
    | nil => exact num m
    | cons i l ih => exact ⟨.genSet i ih.some⟩
  exact sets _ _

theorem forward : Expected.forward := by
  unfold Expected.forward openCover
  apply closeD
  have rule (a : Formula) (h : ∀ u : World, Rich u → u.holds weakKonig.val → u.holds a) :
      Derives WKL0 a := by
    have d := RMLogic.weaken (show RCA0 ⊆ WKL0 from fun _ e => .inl e)
      (entail weakKonig.val a h)
    exact ⟨.mp d.some (.premise weakKonig (.inr rfl))⟩
  apply rule
  intro u rich wk
  rw [← sId]
  simp only [sImp,sFull,sCovers u rich,sEx,update_self]
  simp only [Bool.false_eq_true,false_implies,true_and,forall_const]
  exact compact u rich wk (l := 0) (r := 1)

end
end PC2D1.FND05.RMDyadicCover
