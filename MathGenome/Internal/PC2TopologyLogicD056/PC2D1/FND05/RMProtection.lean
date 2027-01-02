import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMProtection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMReduction

namespace PC2D1.FND05.RMProtection
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReduction Function
open D03 hiding Replace sReplace
open RMVector (witness sameCode)
open Arithmetic (zero succ add)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable (w : World)
local notation "N" => w.Num
local notation "B" => RMGraphs.entry w

def ListAt (i x : N) := S w (update (update (fun _ => 0) 0 i) 1 x) (listed 0 1)

theorem sList (r : Env w) (i x) : S w r (listed i x) ↔ ListAt w (r i) (r x) := by
  let a := Formula.mem (v 2) 1
  have e (u : Env w) (j k : Nat) :
      S w u (listed j k) ↔ S w (update u 2 (pairN w (u j) (u k))) a := by
    let σ := rep w ∘ u
    let t := (pair (v j) (v k)).subst σ
    change w.Sat (update σ 2 t) a ↔ _
    apply congSat
    intro m hm
    have : m = 2 := by simpa [a,Formula.fv,v,FirstOrder.Language.Term.varFinset] using hm
    subst m
    simp only [update_self,comp_apply,vr]
    change E w u (pair (v j) (v k)) = _
    simpa using ep w u (v j) (v k)
  rw [e,ListAt,e]
  simp only [update_self,update_of_ne (show 0 ≠ 1 by decide)]
  apply congSat
  intro m hm
  have : m = 2 := by simpa [a,Formula.fv,v,FirstOrder.Language.Term.varFinset] using hm
  subst m
  simp

structure Enum : Prop where
  total : ∀ i, ∃ x, ListAt w i x ∧ Row w x ∧ ∀ y, ListAt w i y → y = x
  onto : ∀ x, Row w x → ∃ i, ListAt w i x

theorem sEnum (r : Env w) : S w r enumeration ↔ Enum w := by
  simp (disch := decide) [enumeration,sAnd,sAll,witness,sEx,sList,sVec,sImp,sameCode,sEq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.total,h.onto⟩⟩

def V (e : Enum w) (i : N) := (e.total i).choose
theorem vList (e : Enum w) (i x) : ListAt w i x ↔ x = V w e i :=
  ⟨(e.total i).choose_spec.2.2 x,fun h => h.symm ▸ (e.total i).choose_spec.1⟩
theorem vRow (e : Enum w) (i) : Row w (V w e i) := (e.total i).choose_spec.2.1

def loc (x y k : N) := pairN w (pairN w k (size w x)) (size w y) + 1 + 1
def idx (e : Enum w) (k : N) := loc w (V w e (L w k)) (V w e (L w (H w k))) k
theorem sLoc (r : Env w) (x y k h : Nat)
    (a : 142 < x) (b : 142 < y) (c : 142 < k) (d : 142 < h) :
    S w r (location x y k h) ↔ r h = loc w (r x) (r y) (r k) := by
  simp (disch := omega) [location,witness,sEx,sAnd,RMReduction.len,sBind,sLen,sEq,ep,
    update_of_ne,loc]
theorem sSplit (r : Env w) (i j k : Nat) (a : Formula) (h : i ≠ j) (l : i ≠ k) (m : j ≠ k) :
    S w r (splitAt i j k a) ↔ S w (update (update r j (L w (r i))) k (H w (r i))) a :=
  sPair w r i j k a h l m
theorem sAssign (r : Env w) (e : Enum w) (k h : Nat) (a : 165 < k) (b : 165 < h) :
    S w r (assignment k h) ↔ r h = idx w e (r k) := by
  simp (disch := omega) [assignment,sSplit,witness,sEx,sAnd,sList,vList w e,sLoc,
    update_of_ne,idx]
theorem high (x y k : N) : 1 < loc w x y k ∧ size w x ≤ loc w x y k ∧ size w y ≤ loc w x y k := by
  have f (a : N) : a < a+1 := (w.discrete ..).mp le_rfl
  let z := pairN w (pairN w k (size w x)) (size w y)
  have m : z ≤ loc w x y k := ((f z).trans (f _)).le
  have l : 1 ≤ z+1 := by simpa using add_le_add_left (w.nn z) 1
  exact ⟨l.trans_lt (f _), (pBound w k (size w x)).2.trans ((pBound w _ _).1.trans m),
    (pBound w _ _).2.trans m⟩
theorem idxInj (e : Enum w) : Injective (idx w e) := by
  intro i j h
  exact (pInj w (pInj w (add_right_cancel (add_right_cancel h))).1).1

theorem locations : Expected.locations := by
  refine ⟨prove _ ?_,prove _ ?_,prove _ ?_⟩
  · intro W r
    rw [sImp,sEnum]
    intro e
    simp (disch := decide) [sEx,sAssign W _ e]
  · intro W r
    rw [sImp,sEnum]
    intro e
    simp (disch := decide) [sImp,sAnd,sLt,sameCode,sEq,sAssign W _ e]
    intro h
    rw [h]
    exact ⟨(high W _ _ _).1,fun a => a.symm,fun a => idxInj W e a⟩
  · intro W r
    simp (disch := decide) [sImp,sAnd,sLoc,sVec,sLow]
    intro h x y
    rw [h]
    exact ⟨⟨x,(high W _ _ _).2.1⟩,y,(high W _ _ _).2.2⟩

def state (x : N) : Book w :=
  ⟨L w x, B (L w (L w (H w x))) (H w (L w (H w x))),
   B (L w (L w (H w (H w x)))) (H w (L w (H w (H w x)))),
   B (L w (H w (H w (H w x)))) (H w (H w (H w (H w x))))⟩

def putBook (r : Env w) (x : N) :=
  let a := H w x
  let b := L w a
  let c := H w a
  let d := L w c
  let e := H w c
  let s := update (update (update (update (update (update r 110 (L w x)) 107 a) 108 b)
    109 c) 111 (L w b)) 112 (H w b)
  update (update (update (update (update (update s 105 d) 106 e) 113 (L w d)) 114 (H w d))
    115 (L w e)) 116 (H w e)

theorem sBook (r : Env w) (x : Nat) (a : Formula) (hx : 116 < x) :
    S w r (unpackBook x a) ↔ S w (putBook w r (r x)) a := by
  simp (disch := omega) [unpackBook,sSplit,putBook]
@[simp] theorem putHigh (r : Env w) (x : N) (i : Nat) (h : 116 < i) :
    putBook w r x i = r i := by simp (disch := omega) [putBook,update_of_ne]
@[simp] theorem putLow (r : Env w) (x : N) (i : Nat) (h : i < 105) :
    putBook w r x i = r i := by simp (disch := omega) [putBook,update_of_ne]
@[simp] theorem bookPut (r : Env w) (x : N) : book w (putBook w r x) 110 = state w x := by
  simp [book,putBook,state]
theorem coded (x : N) : Coded w (state w x) :=
  ⟨putBook w (fun _ => 0) x,110,by decide,(bookPut ..).symm⟩

def Append (R : Book w) (h l t y : N) :=
  let U' := state w y
  U'.count = R.count+1 ∧
  (∀ i, i < R.count → U'.left i = R.left i) ∧
  (∀ i, i < R.count → U'.factor i = R.factor i) ∧
  (∀ i, i < R.count → U'.rhs i = R.rhs i) ∧
  h = U'.left R.count ∧ l = U'.factor R.count ∧ t = U'.rhs R.count
def First (A : N → Prop) (i : N) := A i ∧ ∀ j, j < i → ¬ A j
theorem firstUnique {A : N → Prop} {i j} (a : First w A i) (b : First w A j) : i = j :=
  le_antisymm (le_of_not_gt fun h => a.2 _ h b.1) (le_of_not_gt fun h => b.2 _ h a.1)

theorem firstExists (r : Env w) {a : Formula} (p : Pos a) (A : N → Prop)
    (e : ∀ i n, S w (update (update r 199 n) 198 i) a ↔ ¬ A i)
    {m} (hm : A m) : ∃ i, First w A i := by
  by_contra bad
  refine ind w r 199 (.loop 198 199 (by decide) p) (fun n => ∀ i, i < n → ¬ A i)
    ?_ (fun i l => ((w.nn i).not_gt l).elim) ?_ (m+1) m ((ltNext w).mpr le_rfl) hm
  · intro n
    simp only [sLoop _ _ 198 199 _ (by decide),update_self,e]
  · intro n ih i l
    rcases below w l with h|rfl
    · exact ih i h
    exact fun f => bad ⟨_,f,ih⟩

theorem sCopy (r : Env w) (b : Nat) (hb : b < 120) (k : 110 < b) :
    S w r (copied b) ↔ ∀ i, i < r 110 →
      B (r (b+20)) (r (b+20+1)) i = B (r b) (r (b+1)) i := by
  have f : S w r (copied b) ↔ ∀ i, i < r 110 → ∀ x, x ≤ r b →
      x = B (r b) (r (b+1)) i → x = B (r (b+20)) (r (b+20+1)) i := by
    simp (disch := omega) [copied,sLoop,show ∀ a, boundedAll false 122 (v b) a = Formula.all 122 (.imp (le (v 122) (v b)) a) from fun _ => rfl,sAll,sImp,sLe,cell,sRead,update_of_ne]
  rw [f]
  exact ⟨fun g i h => (g i h _ (remEntry ..).le rfl).symm,
    fun g i h _ _ j => j.trans (g i h).symm⟩
theorem sAppend (r : Env w) (x : Nat) (hx : 130 < x) :
    S w r (appended x) ↔ Append w (book w r 110) (r 150) (r 151) (r 152) (r x) := by
  simp (disch := omega) [appended,sSplit,sAnd,sEq,sCopy,dataAt,cell,sRead,Append,state,book]

theorem splitD {i j k : Nat} (a : i ≠ j) (b : i ≠ k) {f : Formula} (h : Delta0 f) :
    Delta0 (splitAt i j k f) :=
  .ex false _ _ (by simp [v,FirstOrder.Language.Term.varFinset,a.symm])
    (.ex false _ _ (by simp [v,FirstOrder.Language.Term.varFinset,b.symm])
      (dc (.equal ..) h))
theorem copyD (b : Nat) (hb : b < 120) : Delta0 (copied b) :=
  dl (by decide) (.all false _ _ (by simp [v,FirstOrder.Language.Term.varFinset]; omega)
    (.imp (readD ..) (readD ..)))
theorem appendD (x : Nat) (hx : 130 < x) : Delta0 (appended x) := by
  unfold appended
  iterate 6 apply splitD (by omega) (by omega)
  exact dc (.equal ..) (dc (copyD _ (by decide)) (dc (copyD _ (by decide))
    (dc (copyD _ (by decide)) (dc (readD ..) (dc (readD ..) (readD ..))))))
theorem firstD : Delta0 firstAppend :=
  dc (appendD _ (by decide)) (dl (by decide) (.neg (appendD _ (by decide))))
theorem sFirst (r : Env w) :
    S w r firstAppend ↔ First w (Append w (book w r 110) (r 150) (r 151) (r 152)) (r 181) := by
  simp (disch := decide) [firstAppend,sAnd,sAppend,sLoop,sNeg,bookHigh,First]

theorem appendExists (x h l t : N) :
    ∃ y, First w (Append w (state w x) h l t) y := by
  let r := putBook w (update (update (update (fun _ => 0) 150 h) 151 l) 152 t) x
  have a : ∃ y, Append w (state w x) h l t y := by
    obtain ⟨b,d,u,i⟩ := push w (r 111) (r 112) (r 110) h
    obtain ⟨c,e,v',j⟩ := push w (r 113) (r 114) (r 110) l
    obtain ⟨f,g,z,k⟩ := push w (r 115) (r 116) (r 110) t
    have m : book w r 110 = state w x := bookPut ..
    rw [← m]
    refine ⟨P w (r 110+1) (P w (P w b d) (P w (P w c e) (P w f g))),?_⟩
    simp [Append,state,book,i,j,k]
    exact ⟨u,v',z⟩
  obtain ⟨y,hy⟩ := a
  refine firstExists w r (.basic (.neg (appendD 198 (by decide)))) _ ?_ hy
  intro i n
  simp (disch := decide) [sNeg,sAppend,bookHigh,r]

theorem extended {R : Book w} {h l t y} (g : Good w R) (f : Free w R h)
    (a : ValidRule w h l t) (p : First w (Append w R h l t) y) :
    Extends w R (state w y) h l t := by
  obtain ⟨e,u,v',z,i,j,k⟩ := p.1
  exact appendValid w g f a e u v' z i.symm j.symm k.symm

def factor (i : N) := (nameOf w ⟨i+1,0,1⟩ zero_lt_one).val
theorem facName (i : N) : Name w true (factor w i) ⟨i+1,0,1⟩ :=
  ⟨(nameOf ..).property,represented ..⟩
theorem facInj : Injective (factor w) := by
  intro i j h
  have a := (facName w i).2
  rw [h] at a
  have b := eqTrans w (x := ⟨i+1,0,1⟩) zero_lt_one (den ..) (eqSymm w a) (facName w j).2
  simpa [Eqv,C] using b
theorem facNZ (i : N) : factor w i ≠ 0 := by
  intro h
  have a := (facName w i).2
  rw [h,rawZero] at a
  exact (pos w i).ne (by simpa [Eqv,C] using a)

theorem sFac (r : Env w) :
    S w r (bind 3 151 factorTest) ↔ r 151 = factor w (r 155) := by
  rw [sBind _ _ _ _ _ (by decide),factorTest,sNames]
  simp [evalF,natF,put]
  exact named w (x := nameOf w ⟨r 155+1,0,1⟩ zero_lt_one) ⟨zero_lt_one,represented ..⟩ _

def red (d : Bool) : Reduction := if d then pNF 110 else nf 110
def repAt (d : Bool) : Replacement :=
  if d then fun x h l t y => witness 75 (atQ x h 75) (pChange x h l t 75 y)
  else replaceAt
theorem sRed (r : Env w) (d : Bool) (x y : Nat) (hx : 99 < x) (hy : 99 < y) :
    S w r (red d x y) ↔ NF w (book w r 110) (r x) (r y) := by
  cases d
  · exact sNF w r 110 x y (by decide) hx hy
  · exact sPNF w r 110 x y (by decide) hx hy

theorem sRep (r : Env w) (d : Bool) :
    S w r (repAt d 158 150 151 154 159) ↔ Replace w (r 158) (r 150) (r 151) (r 154) (r 159) := by
  cases d <;> simp (disch := decide) [repAt,sReplace,witness,sEx,sAnd,sAt,sPChange,Replace]

def Trial (e : Enum w) (R : Book w) (h l t i : N) (ok : Bool) :=
  ∃ X Y, NF w R (V w e i) X ∧ Replace w X h l t Y ∧
    (if ok then X = 0 ∨ Y ≠ 0 else X ≠ 0 ∧ Y = 0)
def Pass (e : Enum w) (R : Book w) (h t m j : N) :=
  ∀ i, i < m → Trial w e R h (factor w j) t i true
def Fail (e : Enum w) (R : Book w) (h t m j : N) :=
  ∃ i, i < m ∧ Trial w e R h (factor w j) t i false
theorem sTrial (r : Env w) (e : Enum w) (d a : Bool) :
    S w r (trial (red d) (repAt d) a) ↔
      Trial w e (book w r 110) (r 150) (r 151) (r 154) (r 156) a := by
  cases a <;> simp (disch := decide) [trial,witness,sEx,sAnd,sList,vList w e,sRed,bookHigh,
    sRep,sOr,emptyRow,sNeg,sEq,Trial,← exists_and_left]
theorem sFails (r : Env w) (e : Enum w) (d : Bool) :
    S w r (fails (red d) (repAt d)) ↔
      Fail w e (book w r 110) (r 150) (r 154) (r 153) (r 155) := by
  simp (disch := decide) [fails,witness,sEx,sAnd,sFac,sLt,sTrial _ _ e,bookHigh,Fail]

theorem facD : Delta0 factorTest := nameD .. 
theorem facP : Pos (bind 3 151 factorTest) := bindP (.basic facD)
theorem trialP (a : Bool) : Pos (trial (red true) (repAt true) a) := by
  refine .ex _ (.both (.basic (.mem ..)) (.ex _ (.both (nfP _ _ _ (by decide))
    (.ex _ (.both (.ex _ (.both (atP ..) (changeP ..))) ?_)))))
  cases a
  · exact .both (.basic (.neg (.equal ..))) (.basic (.equal ..))
  · exact .either (.basic (.equal ..)) (.basic (.neg (.equal ..)))
theorem failsP : Pos (fails (red true) (repAt true)) :=
  .ex _ (.both facP (.ex _ (.both (.basic (.cmp true ..)) (trialP false))))

theorem exclusive (e : Enum w) {R : Book w} (g : Good w R) {h t m j} (a : Pass w e R h t m j) :
    ¬ Fail w e R h t m j := by
  rintro ⟨i,hi,X,Y,f,u,k⟩
  obtain ⟨Z,W,b,v',s⟩ := a i hi
  have p : X ≠ 0 ∧ Y = 0 := k
  have z := nfUnique w g b f
  subst Z
  have y : W = Y := cExt w (changeEq w v').2.1 (changeEq w u).2.1 fun n =>
    (replacement w v' n).trans (replacement w u n).symm
  exact (show X = 0 ∨ W ≠ 0 from s).elim p.1 fun h' => h' (y.trans p.2)

theorem completeTrial (e : Enum w) {x h t m j} (g : Good w (state w x)) (a : Row w t)
    (b : ¬ Fail w e (state w x) h t m j) : Pass w e (state w x) h t m j := by
  intro i hi
  obtain ⟨X,f⟩ := nfExists w (coded w x) g (vRow w e i)
  have u := (nfReduced w g f).1
  obtain ⟨Y,v'⟩ := changeExists w (h := h) u (can w u h) (facName w j).1 a
  exact ⟨X,Y,f,v',or_iff_not_imp_left.mpr fun k z => b ⟨i,hi,X,Y,f,v',k,z⟩⟩

theorem onlyOne (e : Enum w) {R : Book w} (g : Good w R) {h t i j k} (a : t ≠ 0)
    (u : Trial w e R h (factor w j) t i false) (v' : Trial w e R h (factor w k) t i false) :
    j = k := by
  obtain ⟨X,Y,f,b,c'⟩ := u
  obtain ⟨Z,W,p,d,_f⟩ := v'
  have z := nfUnique w g p f
  subst Z
  obtain ⟨l,rfl⟩ := (show X ≠ 0 ∧ Y = 0 from c')
  have y : W = 0 := (show X ≠ 0 ∧ W = 0 from _f).2
  subst W
  exact facInj w (uniqueKill w l a b d)

def lost := witness 151 (bind 3 151 factorTest)
  (.conj (lt (v 156) (v 153)) (trial (red true) (repAt true) false))
theorem lostP : Pos lost := .ex _ (.both facP (.both (.basic (.cmp true ..)) (trialP false)))
theorem sLost (r : Env w) (e : Enum w) :
    S w r lost ↔ r 156 < r 153 ∧
      Trial w e (book w r 110) (r 150) (factor w (r 155)) (r 154) (r 156) false := by
  simp (disch := decide) [lost,witness,sEx,sAnd,sFac,sLt,sTrial _ _ e,bookHigh]

theorem safeFactor (e : Enum w) {x h t} (m : N) (g : Good w (state w x)) (a : Row w t)
    (b : t ≠ 0) : ∃ j, j ≤ m ∧ First w (Pass w e (state w x) h t m) j := by
  classical
  let r := putBook w (update (update (update (fun _ => 0) 150 h) 153 m) 154 t) x
  have u : ∃ j, j ≤ m ∧ Pass w e (state w x) h t m j := by
    by_contra bad
    let A := fun j i => m < j ∨ i < m ∧ Trial w e (state w x) h (factor w j) t i false
    have tot (j) : ∃ i, A j i := by
      rcases lt_or_ge m j with l|l
      · exact ⟨0,.inl l⟩
      have fail : Fail w e (state w x) h t m j :=
        Classical.byContradiction fun k => bad ⟨j,l,completeTrial w e g a k⟩
      obtain ⟨i,p⟩ := fail
      exact ⟨i,.inr p⟩
    let f := Formula.disj (lt (v 153) (v 14)) (bind 155 14 (bind 156 15 lost))
    have fp : Pos f := .either (.basic (.cmp true ..)) (bindP (bindP lostP))
    obtain ⟨s,d,p⟩ := tabulate w r fp A (by
      intros
      simp (disch := decide) [f,sOr,sLt,sBind,sLost _ _ e,bookHigh,bookUpdate,r,A]) tot (m+1)
    have key (j) (hj : j < m+1) := (p j hj).resolve_left ((ltNext w).mp hj).not_gt
    have l : m+1 ≤ m := by
      apply RMTables.bound (w := w) (b := s) (d := d)
      intro j hj
      refine ⟨(key j hj).1,?_⟩
      rintro ⟨i,hi,hij⟩
      have u' := (key i (hi.trans hj)).2
      change B s d i = B s d j at hij
      rw [hij] at u'
      exact hi.ne (onlyOne w e g b u' (key j hj).2)
    exact (lt_irrefl m) ((w.discrete ..).mp l)
  obtain ⟨j,l,p⟩ := u
  obtain ⟨k,z⟩ := firstExists w r (bindP (x := 198) (i := 155) failsP)
    (Pass w e (state w x) h t m) (by
      intro i n
      simp (disch := decide) [sBind,sFails _ _ e,bookHigh,r]
      exact ⟨fun v' q => exclusive w e g q v',fun v' =>
        Classical.byContradiction fun q => v' (completeTrial w e g a q)⟩) p
  exact ⟨k,(le_of_not_gt fun f => z.2 j f p).trans l,z⟩

def Choice (e : Enum w) (R : Book w) (h t T' m y : N) :=
  ∃ j, j ≤ m ∧ Pass w e R h T' m j ∧ (∀ k, k < j → Fail w e R h T' m k) ∧
    First w (Append w R h (factor w j) t) y
def Check (e : Enum w) (R : Book w) (h t m x y : N) :=
  ∃ T', NF w R t T' ∧ ((T' = 0 ∧ x = y) ∨ (T' ≠ 0 ∧ Choice w e R h t T' m y))

theorem sChoice (r : Env w) (e : Enum w) (d : Bool) :
    S w r (chooseRule (red d) (repAt d)) ↔
    Choice w e (book w r 110) (r 150) (r 152) (r 154) (r 153) (r 181) := by
  simp (disch := decide) [chooseRule,witness,sEx,sAnd,sLe,sFac,passes,sLoop,sTrial _ _ e,
    sBind _ _ 155 166 _ (by decide),sFails _ _ e,sFirst,bookHigh,Choice,Pass]
theorem sConsider (r : Env w) (e : Enum w) (d : Bool) :
    S w r (consider (red d) (repAt d)) ↔
    Check w e (book w r 110) (r 150) (r 152) (r 153) (r 180) (r 181) := by
  simp (disch := decide) [consider,witness,sEx,sAnd,sRed,sOr,sameCode,emptyRow,sNeg,sEq,
    sChoice _ _ e,bookHigh,Check]

def params (r : Env w) : Env w := fun i => if 300 ≤ i then r i else 0
@[simp] theorem parUp (r : Env w) (i : Nat) (a : N) (h : i < 300) :
    params w (update r i a) = params w r := by
  funext j
  by_cases f : 300 ≤ j
  · simp [params,f,show j ≠ i by omega]
  simp [params,f]
@[simp] theorem parPut (r : Env w) (x : N) : params w (putBook w r x) = params w r := by
  simp (disch := decide) [putBook]
def Pred (r : Env w) (p : Formula) (n i : N) := S w (update (update r 0 n) 1 i) p
def Seen (r : Env w) (p : Formula) (n m : N) := ∃ i, i < m ∧ Pred w r p n i
def DisjointAt (r : Env w) (p q : Formula) :=
  ∀ n, (∃ i, Pred w r p n i) → ¬ ∃ i, Pred w r q n i

variable {p q : Formula}
theorem sPred (r : Env w) (hp : Matrix p) (n i : N) :
    S w (update (update r 0 n) 1 i) p ↔ Pred w (params w r) p n i := by
  apply congSat
  intro j hj
  rcases hp.2.2 _ hj with h|h
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp
  simp [params,h,show j ≠ 0 by omega,show j ≠ 1 by omega]
theorem sSeen (r : Env w) (hp : Matrix p) :
    S w r (seen p) ↔ Seen w (params w r) p (r 163) (r 153) := by
  change S w r (boundedEx false 0 (v 163) (.conj (sameCode 0 163) (.ex 1 (.conj (lt (v 1) (v 153)) p)))) ↔ _
  simp (disch := decide) [sBound,sameCode,sEq,sEx,sAnd,sLt,sPred _ _ hp,Seen]
theorem sHyp (r : Env w) (hp : Matrix p) (hq : Matrix q) :
    S w r (hyp p q) ↔ Enum w ∧ DisjointAt w (params w r) p q := by
  simp only [hyp,sAnd,sEnum,sAll,sImp,sNeg,sEx,sPred _ _ hp,sPred _ _ hq,DisjointAt]

def Visit (e : Enum w) (R : Book w) (h i j m x y : N) (a b : Prop) :=
  (¬ Free w R h ∧ x = y) ∨
    (Free w R h ∧ (( (¬ a ∧ ¬ b) ∧ x = y) ∨
      ∃ t, ((a ∧ t = i) ∨ (b ∧ t = j)) ∧ Check w e R h t m x y))
def clock (u : N) := L w u + H w u + 1
def Tick (e : Enum w) (r : Env w) (p q : Formula) (u x y : N) :=
  let k := H w u
  let n := H w (H w k)
  Visit w e (state w x) (idx w e k) (V w e (L w k)) (V w e (L w (H w k))) (clock w u) x y
    (Seen w r p n (clock w u)) (Seen w r q n (clock w u))
theorem sVisit (r : Env w) (e : Enum w) (d : Bool) (hp : Matrix p) (hq : Matrix q) :
    S w r (visit p q (red d) (repAt d)) ↔
    Visit w e (book w r 110) (r 150) (r 164) (r 165) (r 153) (r 180) (r 181)
      (Seen w (params w r) p (r 163) (r 153)) (Seen w (params w r) q (r 163) (r 153)) := by
  simp (disch := decide) [visit,sOr,sAnd,sNeg,sFree,sameCode,sEq,sSeen _ _ hp,sSeen _ _ hq,
    witness,sEx,sConsider _ _ e,bookHigh,Visit]
theorem sTick (r : Env w) (e : Enum w) (d : Bool) (hp : Matrix p) (hq : Matrix q) :
    S w r (tick p q (red d) (repAt d)) ↔
    Tick w e (params w r) p q (r 182) (r 180) (r 181) := by
  simp (disch := decide) [tick,sBook,sSplit,witness,sEx,sAnd,sEq,ea,sList,vList w e,sLoc,
    sVisit _ _ e _ hp hq,bookHigh,Tick,idx,clock]
def Hist (e : Enum w) (r : Env w) (p q : Formula) :=
  Run w (fun x => x = 0) (Tick w e r p q)
theorem sHist (r : Env w) (e : Enum w) (d : Bool) (hp : Matrix p) (hq : Matrix q) :
    S w r (history p q (red d) (repAt d)) ↔
    Hist w e (params w r) p q (r 185) (r 186) := by
  simp (disch := decide) [history,sEx,sAnd,sRead,sLoop,witness,sTick _ _ e _ hp hq,
    Hist,Run,Trace,and_assoc,eq_comm (a := (0 : N))]
theorem sRun (r : Env w) (e : Enum w) (hp : Matrix p) (hq : Matrix q) :
    S w r (run p q) ↔ Hist w e (params w r) p q (r 185) (r 186) :=
  sHist w r e false hp hq

theorem splitP' {i j k : Nat} {a : Formula} (ha : Pos a) : Pos (splitAt i j k a) :=
  .ex _ (.both (.basic (.cmp false ..)) (.ex _ (.both (.basic (.cmp false ..))
    (.both (.basic (.equal ..)) ha))))
theorem bookP {x : Nat} {a : Formula} (ha : Pos a) : Pos (unpackBook x a) :=
  splitP' (splitP' (splitP' (splitP' (splitP' (splitP' ha)))))
theorem choiceP : Pos (chooseRule (red true) (repAt true)) :=
  .ex _ (.both (.basic (.cmp false ..)) (.ex _ (.both facP
    (.both (.loop _ _ (by decide) (trialP true))
      (.both (.loop _ _ (by decide) (bindP failsP)) (.basic firstD))))))
theorem considerP : Pos (consider (red true) (repAt true)) :=
  .ex _ (.both (nfP _ _ _ (by decide))
    (.either (.both (.basic (.equal ..)) (.basic (.equal ..)))
      (.both (.basic (.neg (.equal ..))) choiceP)))
theorem seenD (hp : Matrix p) : Delta0 (seen p) :=
  .ex false _ _ (by decide) (dc (.equal ..) (.ex true _ _ (by decide) hp.1))
theorem visitP (hp : Matrix p) (hq : Matrix q) :
    Pos (visit p q (red true) (repAt true)) := by
  have f : Delta0 (freeAt 110 150) := dl (by decide) (.neg (readD ..))
  exact .either (.both (.basic (.neg f)) (.basic (.equal ..)))
    (.both (.basic f) (.either
      (.both (.basic (dc (.neg (seenD hp)) (.neg (seenD hq)))) (.basic (.equal ..)))
      (.ex _ (.both (.either (.basic (dc (seenD hp) (.equal ..)))
        (.basic (dc (seenD hq) (.equal ..)))) considerP))))
theorem locP : Pos (location 164 165 171 150) :=
  .ex _ (.both (bindP (bindP (lenP ..))) (.ex _ (.both (bindP (bindP (lenP ..)))
    (.basic (.equal ..)))))
theorem tickP (hp : Matrix p) (hq : Matrix q) : Pos (tick p q (red true) (repAt true)) :=
  bookP (splitP' (.ex _ (.both (.basic (.equal ..)) (splitP' (splitP'
    (.ex _ (.both (.basic (.mem ..)) (.ex _ (.both (.basic (.mem ..))
      (.ex _ (.both locP (visitP hp hq))))))))))))
theorem histP (hp : Matrix p) (hq : Matrix q) : Pos (history p q (red true) (repAt true)) :=
  .ex _ (.ex _ (.both (.basic (readD ..)) (.both (.loop _ _ (by decide)
    (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (readD ..)) (tickP hp hq))))))
    (.basic (readD ..)))))

def validState :=
  unpackBook 204 (boundedAll true 77 (v 110)
    (.ex 78 (.ex 79 (.ex 80 (.conj (dataAt 110 77 78 79 80)
      (.conj (.conj (rat 79) (.conj (emptyRow 79).neg (low 80 78)))
        (boundedAll true 81 (v 77) (cell 111 81 78).neg)))))))
theorem validP : Pos validState :=
  bookP (.loop _ _ (by decide) (.ex _ (.ex _ (.ex _
    (.both (.basic (dc (readD ..) (dc (readD ..) (readD ..))))
      (.both (.both (ratP _) (.both (.basic (.neg (.equal ..))) (lowP ..)))
        (.basic (dl (by decide) (.neg (readD ..))))))))))
theorem sValid (r : Env w) : S w r validState ↔ Good w (state w (r 204)) := by
  rw [validState,sBook _ _ _ _ (by decide),← bookPut w r (r 204)]
  generalize putBook w r (r 204) = u
  simp (disch := decide) [sLoop,sEx,sAnd,dataAt,cell,sRead,sRat,emptyRow,sNeg,sEq,sLow,
    Good,book,ValidRule]

theorem bothBooks (x y : N) : ∃ r, book w r 110 = state w x ∧ book w r 120 = state w y := by
  let a := putBook w (fun _ => 0) x
  let b := putBook w (fun _ => 0) y
  refine ⟨fun i => if i < 120 then a i else b (i-10),?_,?_⟩
  · exact bookPut w (fun _ => 0) x
  · exact bookPut w (fun _ => 0) y

def ZeroAt (x u : N) := NF w (state w x) u 0
structure Effects (e : Enum w) (m x y : N) : Prop where
  good : Good w (state w y)
  forward : ∀ u, ZeroAt w x u → ZeroAt w y u
  back : ∀ i, i < m → ZeroAt w y (V w e i) → ZeroAt w x (V w e i)

theorem noChange (e : Enum w) (m : N) {x y} (g : Good w (state w x)) (a : x = y) :
    Effects w e m x y := by subst y; exact ⟨g,fun _ => id,fun _ _ => id⟩

theorem choiceEffects (e : Enum w) {x y h m t T'} (g : Good w (state w x))
    (f : Free w (state w x) h) (l : size w t ≤ h) (a : NF w (state w x) t T')
    (p : Choice w e (state w x) h t T' m y) : Effects w e m x y := by
  obtain ⟨j,_,pass,_,ap⟩ := p
  have v' : ValidRule w h (factor w j) t := ⟨(facName w j).1,facNZ w j,a.1,l⟩
  have d := extended w g f v' ap
  obtain ⟨r,b,c'⟩ := bothBooks w x y
  refine ⟨d.1,?_,?_⟩
  · intro u z
    obtain ⟨Y,q⟩ := nfExists w (coded w y) d.1 z.1
    have a' : NF w (state w y) 0 Y := by
      unfold ZeroAt at z
      rw [← b,← c'] at d
      rw [← b] at z
      rw [← c'] at q ⊢
      exact transferNF w r d z q
    unfold ZeroAt
    exact (nfFix w a' (reducedZero ..)).symm ▸ q
  · intro i hi z
    obtain ⟨X,Y,u,k,s⟩ := pass i hi
    have n : NF w (state w y) (V w e i) Y := by
      rw [← b,← c'] at d
      rw [← b] at g u a
      rw [← c']
      exact underExtension w r g v' d u a k
    have v0 := (show X = 0 ∨ Y ≠ 0 from s).resolve_right (not_not.mpr (nfUnique w d.1 n z))
    unfold ZeroAt
    exact v0 ▸ u

theorem checkTotal (e : Enum w) {x h m t} (g : Good w (state w x)) (a : Row w t) :
    ∃ y, Check w e (state w x) h t m x y := by
  obtain ⟨T',f⟩ := nfExists w (coded w x) g a
  by_cases z : T' = 0
  · exact ⟨x,T',f,.inl ⟨z,rfl⟩⟩
  have k := (nfReduced w g f).1
  obtain ⟨j,l,p,u⟩ := safeFactor w e (h := h) m g k z
  obtain ⟨y,b⟩ := appendExists w x h (factor w j) t
  refine ⟨y,T',f,.inr ⟨z,j,l,p,?_,b⟩⟩
  exact fun i hi => Classical.byContradiction fun d => u i hi (completeTrial w e g k d)

theorem checkUnique (e : Enum w) {x h m t y z} (g : Good w (state w x))
    (a : Check w e (state w x) h t m x y) (b : Check w e (state w x) h t m x z) : y = z := by
  obtain ⟨T',f,v'⟩ := a
  obtain ⟨U',k,u⟩ := b
  have eq := nfUnique w g k f
  subst U'
  rcases v' with ⟨l,rfl⟩|⟨l,i,_,p,s,d⟩ <;> rcases u with ⟨n,rfl⟩|⟨n,j,_,q,r,c'⟩
  · rfl
  · contradiction
  · contradiction
  have a' : i = j := firstUnique w (A := Pass w e (state w x) h T' m)
    ⟨p,fun k' hk o => exclusive w e g o (s k' hk)⟩
    ⟨q,fun k' hk o => exclusive w e g o (r k' hk)⟩
  subst j
  exact firstUnique w d c'

theorem tickEffects (e : Enum w) {r : Env w} {u x y} (g : Good w (state w x))
    (f : Tick w e r p q u x y) : Effects w e (clock w u) x y := by
  rcases f with ⟨_,a⟩|⟨v',⟨_,a⟩|⟨t,k,T',b,⟨_,a⟩|⟨_,c'⟩⟩⟩
  · exact noChange w e _ g a
  · exact noChange w e _ g a
  · exact noChange w e _ g a
  apply choiceEffects w e g v' _ b c'
  rcases k with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact (high w _ _ _).2.1
  · exact (high w _ _ _).2.2

theorem tickTotal (e : Enum w) (r : Env w) (p q : Formula) (u x : N)
    (g : Good w (state w x)) : ∃ y, Tick w e r p q u x y := by
  let k := H w u
  let n := H w (H w k)
  by_cases f : Free w (state w x) (idx w e k)
  · by_cases a : Seen w r p n (clock w u)
    · obtain ⟨y,b⟩ := checkTotal w e (h := idx w e k) (m := clock w u) g (vRow w e (L w k))
      exact ⟨y,.inr ⟨f,.inr ⟨_,.inl ⟨a,rfl⟩,b⟩⟩⟩
    by_cases b : Seen w r q n (clock w u)
    · obtain ⟨y,c'⟩ := checkTotal w e (h := idx w e k) (m := clock w u) g (vRow w e (L w (H w k)))
      exact ⟨y,.inr ⟨f,.inr ⟨_,.inr ⟨b,rfl⟩,c'⟩⟩⟩
    exact ⟨x,.inr ⟨f,.inl ⟨⟨a,b⟩,rfl⟩⟩⟩
  exact ⟨x,.inl ⟨f,rfl⟩⟩

theorem tickUnique (e : Enum w) {r : Env w} {u x y z} (d : DisjointAt w r p q)
    (g : Good w (state w x)) (a : Tick w e r p q u x y) (b : Tick w e r p q u x z) :
    y = z := by
  have dis {n m} (h : Seen w r p n m) (k : Seen w r q n m) : False :=
    d n ⟨_,h.choose_spec.2⟩ ⟨_,k.choose_spec.2⟩
  rcases a with ⟨v',a⟩|⟨v',a⟩ <;> rcases b with ⟨k,b⟩|⟨k,b⟩
  · exact a.symm.trans b
  · contradiction
  · contradiction
  rcases a with ⟨⟨l,m⟩,a⟩|⟨t,h,a⟩ <;> rcases b with ⟨⟨i,j⟩,b⟩|⟨s,f,b⟩
  · exact a.symm.trans b
  · exact (f.elim (fun z' => l z'.1) (fun z' => m z'.1)).elim
  · exact (h.elim (fun z' => i z'.1) (fun z' => j z'.1)).elim
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases f with ⟨f,rfl⟩|⟨f,rfl⟩
  · exact checkUnique w e g a b
  · exact (dis h f).elim
  · exact (dis f h).elim
  · exact checkUnique w e g a b

theorem initialGood : Good w (state w 0) := by
  have z : L w 0 = 0 := by simpa only [pairZero] using lp w 0 0
  intro i h
  exact ((w.nn i).not_gt (h.trans_eq z)).elim

variable {r : Env w}
theorem histGood {e : Enum w} {n x} (a : Hist w e r p q n x) : Good w (state w x) := by
  obtain ⟨b,d,⟨f,k⟩,rfl⟩ := a
  refine along w r n b d validP (fun _ y => Good w (state w y)) ?_ ?_ ?_
  · intros; simp [sValid]
  · rw [f]; exact initialGood w
  · exact fun i l g => (tickEffects w e g (k i l)).good

theorem histUnique {e : Enum w} {n x y} (h : DisjointAt w r p q)
    (a : Hist w e r p q n x) (b : Hist w e r p q n y) : x = y := by
  obtain ⟨s,d,⟨f,k⟩,rfl⟩ := a
  obtain ⟨t,u,⟨j,l⟩,rfl⟩ := b
  refine agreeInd w s d t u n (f.trans j.symm) ?_
  intro i m z
  have g : Hist w e r p q i (B s d i) := ⟨s,d,⟨f,fun a ha => k a (ha.trans m)⟩,rfl⟩
  apply tickUnique w e h (histGood w g) (k i m)
  rw [z]
  exact l i m

theorem histTotal (e : Enum w) (r : Env w) (hp : Matrix p) (hq : Matrix q) (n : N) :
    ∃ x, Hist w e (params w r) p q n x := by
  refine ind w r 185 (.ex 186 (histP hp hq))
    (fun i => ∃ x, Hist w e (params w r) p q i x) ?_ ?_ ?_ n
  · intro i
    simp (disch := decide) [sEx,sHist _ _ e _ hp hq]
  · exact startRun w (fun x => x = 0) _ ⟨0,rfl⟩
  rintro i ⟨x,f⟩
  obtain ⟨y,t⟩ := tickTotal w e (params w r) p q i x (histGood w f)
  obtain ⟨b,d,⟨a,k⟩,rfl⟩ := f
  obtain ⟨u,v',h,l,z⟩ := advanceRecord w (F' := Tick w e (params w r) p q) a.symm k t
  exact ⟨y,u,v',⟨h.symm,l⟩,z⟩

theorem stages : Expected.stages := by
  intro p q hp hq
  apply prove
  intro W r
  rw [sImp,sHyp _ _ hp hq]
  rintro ⟨e,d⟩
  simp (disch := decide) [sAnd,sEx,sRun _ _ e hp hq,sImp,sBook,sRules,sBind,sameCode,sEq]
  exact ⟨histTotal W e r hp hq _,fun f => ⟨histGood W f,fun k => histUnique W d f k⟩⟩

def endTime (i : N) := P w 0 i + 1
theorem later {i n : N} (l : endTime w i ≤ n) : i < clock w n := by
  apply (ltNext w).mpr
  apply le_of_not_gt
  intro h
  have k := gap w (a := 0) (b := i) (by simpa using h : L w n + H w n < 0+i)
  rw [← splitP] at k
  exact k.asymm ((w.discrete ..).mp l)

def Status (ok : Bool) (x u : N) :=
  ∃ y, NF w (state w x) u y ∧ (if ok then y = 0 else y ≠ 0)
theorem yes (x u : N) : Status w true x u ↔ ZeroAt w x u := by
  simp [Status,ZeroAt]
theorem no {x u : N} (g : Good w (state w x)) (a : Row w u) :
    Status w false x u ↔ ¬ ZeroAt w x u := by
  constructor
  · rintro ⟨y,f,b⟩ z
    exact b (nfUnique w g f z)
  · intro h
    obtain ⟨y,f⟩ := nfExists w (coded w x) g a
    exact ⟨y,f,fun z => h (by subst y; exact f)⟩

def monitor (ok : Bool) :=
  Formula.disj (lt (v 200) (v 205))
    (unpackBook 204 (witness 207 (pNF 110 206 207)
      (if ok then emptyRow 207 else (emptyRow 207).neg)))
theorem monP (ok : Bool) : Pos (monitor ok) := by
  refine .either (.basic (.cmp true ..)) (bookP (.ex _ (.both (nfP _ _ _ (by decide)) ?_)))
  cases ok
  · exact .basic (.neg (.equal ..))
  · exact .basic (.equal ..)
theorem sMon (r : Env w) (ok : Bool) :
    S w r (monitor ok) ↔ r 200 < r 205 ∨ Status w ok (r 204) (r 206) := by
  cases ok <;> simp (disch := decide) [monitor,sOr,sLt,sBook,witness,sEx,sAnd,sPNF,bookHigh,
    emptyRow,sEq,sNeg,Status]

theorem persist {e : Enum w} {m n x y u} (h : DisjointAt w r p q)
    (a : Hist w e r p q m x) (b : Hist w e r p q n y) (l : m ≤ n)
    {ok : Bool} (f : Status w ok x u)
    (step : ∀ i v' z, m ≤ i → Good w (state w v') → Effects w e (clock w i) v' z →
      Status w ok v' u → Status w ok z u) : Status w ok y u := by
  obtain ⟨s,d,⟨j,k⟩,rfl⟩ := b
  have pref (i) (hi : i ≤ n) : Hist w e r p q i (B s d i) :=
    ⟨s,d,⟨j,fun t ht => k t (ht.trans_le hi)⟩,rfl⟩
  have base : Status w ok (B s d m) u := histUnique w h a (pref m l) ▸ f
  let t := update (update r 205 m) 206 u
  suffices n < m ∨ Status w ok (B s d n) u from this.resolve_left l.not_gt
  refine along w t n s d (monP ok) (fun i z => i < m ∨ Status w ok z u) ?_ ?_ ?_
  · intros; simp [sMon,t]
  · rcases (w.nn m).lt_or_eq with k'|k'
    · exact .inl k'
    exact .inr (k'.symm ▸ base)
  intro i hi ih
  rcases lt_trichotomy (i+1) m with v'|v'|v'
  · exact .inl v'
  · exact .inr (v'.symm ▸ base)
  have l' := (ltNext w).mp v'
  exact .inr (step i _ _ l' (histGood w (pref i hi.le)) (tickEffects w e (histGood w (pref i hi.le)) (k i hi))
    (ih.resolve_left l'.not_gt))

theorem forward {e : Enum w} {m n x y u} (h : DisjointAt w r p q)
    (a : Hist w e r p q m x) (b : Hist w e r p q n y) (l : m ≤ n)
    (f : ZeroAt w x u) : ZeroAt w y u := by
  apply (yes w _ _).mp
  exact persist w h a b l ((yes w _ _).mpr f) fun _ _ _ _ _ v' k =>
    (yes w _ _).mpr (v'.forward _ ((yes w _ _).mp k))

def Ever (e : Enum w) (r : Env w) (p q : Formula) (u : N) :=
  ∃ n y, Hist w e r p q n y ∧ ZeroAt w y u

theorem stable {e : Enum w} {i x} (h : DisjointAt w r p q)
    (a : Hist w e r p q (endTime w i) x) :
    ZeroAt w x (V w e i) ↔ Ever w e r p q (V w e i) := by
  refine ⟨fun f => ⟨_,_,a,f⟩,?_⟩
  rintro ⟨n,y,b,k⟩
  rcases le_total n (endTime w i) with l|l
  · exact forward w h b a l k
  by_contra bad
  have row := vRow w e i
  apply (no w (histGood w b) row).mp _ k
  refine persist w h a b l ((no w (histGood w a) row).mpr bad) ?_
  intro j v' z hj good eff f
  apply (no w eff.good row).mpr
  rintro g
  obtain ⟨Y,b',k'⟩ := f
  have old := eff.back _ (later w hj) g
  -- The source state is a prefix of a good run. 
  exact k' (nfUnique w good b' old)

theorem sFinish (r : Env w) (t : Nat) (ht : t ≠ 187) :
    S w r (finish t) ↔ r 185 = endTime w (r t) := by
  simp [finish,witness,sEx,sAnd,sTri,sEq,endTime,ht]
theorem sRed9 (r : Env w) (d : Bool) :
    S w r (red d 9 189) ↔ NF w (book w r 110) (r 9) (r 189) := by
  cases d
  · simp (disch := decide) [red,nf,sAnd,sVec,path,sEx,RMReduction.len,sBind,sLen,
      sLoop,sTransition,sRead,bookUpdate,NF]
  · simp (disch := decide) [red,pNF,sAnd,sVec,witness,sEx,RMReduction.len,sBind,sLen,
      sRuns,bookUpdate,Runs,NF]
theorem sVanish (r : Env w) :
    S w r vanishes ↔ ZeroAt w (r 186) (r 9) := by
  change S w r (unpackBook 186 (witness 189 (red false 9 189) (emptyRow 189))) ↔ _
  simp (disch := decide) [sBook,witness,sEx,sAnd,sRed9,bookHigh,emptyRow,sEq,ZeroAt]
theorem sEver (r : Env w) (e : Enum w) (hp : Matrix p) (hq : Matrix q) :
    S w r (ever p q) ↔ Ever w e (params w r) p q (r 9) := by
  simp (disch := decide) [ever,sEx,witness,sAnd,sRun _ _ e hp hq,sVanish,Ever]

theorem protection : Expected.protection := by
  intro p q hp hq
  apply prove
  intro W r
  rw [sImp,sHyp _ _ hp hq]
  rintro ⟨e,h⟩
  simp only [sImp,sRun _ _ e hp hq,sList,vList _ e,sFinish _ _ 188 (by decide),sIff,sVanish,sEver _ _ e hp hq]
  intro a b c'
  rw [b]
  rw [c'] at a
  exact stable W h a

def Tested (e : Enum w) (r : Env w) (p q : Formula) (ok : Bool) (u : N) :=
  ∃ i, u = V w e i ∧ ∃ x, Hist w e r p q (endTime w i) x ∧ Status w ok x u
theorem sTest (r : Env w) (e : Enum w) (d ok : Bool) (hp : Matrix p) (hq : Matrix q) :
    S w r (test p q (red d) (repAt d) ok) ↔ Tested w e (params w r) p q ok (r 9) := by
  cases ok <;> simp (disch := decide) [test,witness,sEx,sAnd,sList,vList _ e,sFinish,
    sHist _ _ e _ hp hq,sBook,sRed9,bookHigh,emptyRow,sEq,sNeg,Tested,Status]
theorem everRow {e : Enum w} {u} (h : Ever w e r p q u) : Row w u := by
  obtain ⟨_,_,_,z⟩ := h
  exact z.1

theorem testYes (e : Enum w) (r : Env w) (hp : Matrix p) (hq : Matrix q)
    (d : DisjointAt w (params w r) p q) (u : N) :
    Tested w e (params w r) p q true u ↔ Ever w e (params w r) p q u := by
  constructor
  · rintro ⟨i,_,x,a,b⟩
    exact ⟨_,_,a,(yes w x u).mp b⟩
  · intro f
    obtain ⟨i,h⟩ := e.onto _ (everRow w f)
    obtain ⟨x,a⟩ := histTotal w e r hp hq (endTime w i)
    have z := (vList w e i _).mp h
    refine ⟨i,z,x,a,(yes w _ _).mpr ?_⟩
    rw [z] at f ⊢
    exact (stable w d a).mpr f
theorem testNo (e : Enum w) (r : Env w) (hp : Matrix p) (hq : Matrix q)
    (d : DisjointAt w (params w r) p q) (u : N) :
    (¬ Row w u ∨ Tested w e (params w r) p q false u) ↔ ¬ Ever w e (params w r) p q u := by
  constructor
  · rintro (k|⟨i,z,x,a,b⟩) f
    · exact k (everRow w f)
    rw [z] at f b
    exact (no w (histGood w a) (vRow w e i)).mp b ((stable w d a).mpr f)
  · intro h
    apply or_iff_not_imp_left.mpr
    intro k
    obtain ⟨i,l⟩ := e.onto _ (not_not.mp k)
    obtain ⟨x,a⟩ := histTotal w e r hp hq (endTime w i)
    exact ⟨i,(vList w e i _).mp l,x,a,(no w (histGood w a) (not_not.mp k)).mpr
      fun z => h ⟨_,_,a,z⟩⟩

theorem sKernel (r : Env w) (e : Enum w) (hp : Matrix p) (hq : Matrix q)
    (d : DisjointAt w (params w r) p q) :
    S w r (kernelTest p q) ↔ Ever w e (params w r) p q (r 9) :=
  (sTest w r e false true hp hq).trans (testYes w e r hp hq d _)

theorem testP (hp : Matrix p) (hq : Matrix q) (ok : Bool) :
    Pos (test p q (red true) (repAt true) ok) := by
  refine .ex _ (.both (.basic (.mem ..)) (.ex _ (.both
    (.ex _ (.both (.basic (.equal ..)) (.basic (.equal ..))))
    (.ex _ (.both (histP hp hq) (bookP (.ex _ (.both (nfP _ _ _ (by decide)) ?_))))))))
  cases ok
  · exact .basic (.neg (.equal ..))
  · exact .basic (.equal ..)

theorem agreeTest (r : Env w) (p q : Formula) (d : Bool) :
    S w r (test p q (red d) (repAt d) true) ↔ S w r (kernelTest p q) := by
  change _ ↔ S w r (test p q (red false) (repAt false) true)
  simp only [test,history,tick,visit,consider,chooseRule,passes,fails,trial,witness,
    sEx,sAnd,sOr,sNeg,sBook _ _ 180 _ (by decide),sBook _ _ 186 _ (by decide),
    sSplit _ _ 182 170 171 _ (by decide) (by decide) (by decide),
    sSplit _ _ 171 160 161 _ (by decide) (by decide) (by decide),
    sSplit _ _ 161 162 163 _ (by decide) (by decide) (by decide),
    sRed9,sRep,sLoop _ _ 182 185 _ (by decide),sLoop _ _ 156 153 _ (by decide),
    sLoop _ _ 166 155 _ (by decide),sBind _ _ 155 166 _ (by decide),
    sRed _ _ _ 152 154 (by decide) (by decide),sRed _ _ _ 157 158 (by decide) (by decide)]

theorem kernelFresh (hp : Matrix p) (hq : Matrix q) : 0 ∉ (kernelTest p q).fs := by
  simp only [kernelTest,test,history,tick,visit,seen,splitAt,unpackBook,witness,
    boundedEx,boundedAll,Formula.ex,Formula.conj,Formula.disj,Formula.fs,
    Finset.mem_union,not_or,hp.2.1,hq.2.1]
  repeat' apply And.intro
  all_goals decide

def negativeTest (p q : Formula) := Formula.disj (bind 0 9 badRow)
  (test p q (red true) (repAt true) false)

theorem kernelSet (hp : Matrix p) (hq : Matrix q) :
    Derives RCA0 (.imp (hyp p q) (.exSet 0 (defines 0 (kernelTest p q)))) := by
  have negP : Pos (negativeTest p q) := .either (bindP badP) (testP hp hq false)
  obtain ⟨a,ha,da⟩ := RMGraphs.normal _ (testP hp hq true)
  obtain ⟨b,hb,db⟩ := RMGraphs.normal _ negP
  refine setOfTests (kernelFresh hp hq) ha hb (prove _ ?_) (prove _ ?_)
  · intro W r
    rw [sIff,normS _ _ da,agreeTest]
  intro W r
  rw [sImp,sHyp _ _ hp hq,sAll]
  rintro ⟨e,d⟩ i
  rw [sIff,sNeg,normS _ _ da,normS _ _ db,negativeTest,sOr,sBind _ _ 0 9 _ (by decide),sBad,
    sTest _ _ e true true hp hq,sTest _ _ e true false hp hq]
  simp only [update_self,parUp _ _ 9 _ (by decide),testYes W e r hp hq d,testNo W e r hp hq d,
    not_not]

theorem everZero (e : Enum w) (r : Env w) (hp : Matrix p) (hq : Matrix q) :
    Ever w e (params w r) p q 0 := by
  obtain ⟨x,f⟩ := histTotal w e r hp hq 0
  exact ⟨_,_,f,fixedNF w (coded w x) (histGood w f) (reducedZero ..)⟩

theorem everSum {e : Enum w} {a b c'} (d : DisjointAt w r p q)
    (u : Ever w e r p q a) (v' : Ever w e r p q b) (s : Sum w a b c') :
    Ever w e r p q c' := by
  obtain ⟨m,x,f,z⟩ := u
  obtain ⟨n,y,k,l⟩ := v'
  suffices ∀ i t, Hist w e r p q i t → ZeroAt w t a → ZeroAt w t b → Ever w e r p q c' by
    rcases le_total m n with h|h
    · exact this n y k (forward w d f k h z) l
    · exact this m x f z (forward w d k f h l)
  intro i t j h g
  have good := histGood w j
  obtain ⟨Y,o⟩ := nfExists w (coded w t) good s.2.2.1
  have r' := nfSum w (coded w t) good s h g o
  have eq : Y = 0 := cExt w r'.2.2.1 (rowZero w) fun a' => by simpa using sumEq w r' a'
  subst Y
  exact ⟨_,_,j,o⟩

theorem everScale {e : Enum w} {a b c'} (u : Ever w e r p q a) (s : Scale w b a c') :
    Ever w e r p q c' := by
  obtain ⟨m,x,f,z⟩ := u
  have good := histGood w f
  obtain ⟨Y,o⟩ := nfExists w (coded w x) good s.2.2.1
  have j := nfScale w (coded w x) good s z o
  have eq : Y = 0 := cExt w j.2.2.1 (rowZero w) fun i => by simpa using scaleEq w j i
  subst Y
  exact ⟨_,_,f,o⟩

theorem kernel : Expected.kernel := by
  intro p q hp hq
  refine ⟨kernelSet hp hq,prove _ ?_⟩
  intro W r
  rw [sImp,sHyp _ _ hp hq,sAnd,sIff]
  rintro ⟨e,d⟩
  refine ⟨(sKernel W r e hp hq d).trans (sEver W r e hp hq).symm,?_⟩
  have m (s : Env W) (h : params W s = params W r) :
      S W s (kernelTest p q) ↔ Ever W e (params W r) p q (s 9) := by
    rw [sKernel W s e hp hq (by rwa [h]),h]
  simp (disch := first | decide | solve | simp (disch := decide) only [parUp]) only [subspace,sAnd,sAll,sImp,sBind,
    m,emptyRow,sEq,sVec,sCalc,ev,ez,update_self,update_of_ne,forall_eq]
  exact ⟨everZero W e r hp hq,fun _ u => ⟨everRow W u,fun _ _ =>
    ⟨fun v' s => everSum W d u v' s,fun s => everScale W u s⟩⟩⟩

open RMTables (limited Bnd)
theorem cmpVars (i j : Nat) (h : j ∈ (comparison true (v i) (v 1)).fv) :
    j = i ∨ j = 1 := by
  let z := ((succ (v i)).varFinset ∪ (v 1).varFinset).sup id + 1
  change j ∈ (Formula.ex z (.equal (add (v z) (succ (v i))) (v 1))).fv at h
  simp [Formula.ex,Formula.fv,add,succ,v,FirstOrder.Language.Term.varFinset] at h
  grind

theorem limitedVars (xs : List Nat) (a : Formula) (ha : Delta0 a) (hx : 1 ∉ xs) (hs : 0 ∉ a.fs) :
    Delta0 (limited 1 xs a) ∧ 0 ∉ (limited 1 xs a).fs ∧
    ∀ j ∈ (limited 1 xs a).fv, j = 1 ∨ j ∈ (xs.foldr Formula.ex a).fv := by
  induction xs with
  | nil => exact ⟨ha,hs,fun _ h => .inr h⟩
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at hx
    obtain ⟨d,k,f⟩ := ih hx.2
    refine ⟨.ex true _ _ (by simp [v,FirstOrder.Language.Term.varFinset,Ne.symm hx.1]) d,?_,?_⟩
    · have e : (comparison true (v i) (v 1)).fs = ∅ := rfl
      change 0 ∉ (boundedEx true i (v 1) (limited 1 xs a)).fs
      simp [boundedEx,Formula.ex,Formula.conj,Formula.fs,k,show (comparison true
        (.var i) (v 1)).fs = ∅ from e]
    intro j h
    change j ∈ (boundedEx true i (v 1) (limited 1 xs a)).fv at h
    simp only [boundedEx,Formula.ex,Formula.conj,Formula.fv,Finset.mem_erase,
      Finset.mem_union,List.foldr_cons] at h ⊢
    rcases h with ⟨n,l|l⟩
    · exact .inl ((cmpVars i j l).resolve_left n)
    exact (f j l).imp_right (fun u => ⟨n,u⟩)

theorem boundedBlock (xs : List Nat) (a : Formula) (hx : 1 ∉ xs) (ha : 1 ∉ a.fv)
    (σ : Nat → Tm) (t : Tm) :
    w.Sat (update σ 1 t) (limited 1 xs a) ↔ Bnd (w.val t) a xs σ := by
  induction xs generalizing σ with
  | nil => exact idle w a 1 ha σ t
  | cons i xs ih =>
    simp only [List.mem_cons,not_or] at hx
    change w.Sat _ (boundedEx true i (v 1) (limited 1 xs a)) ↔ _
    rw [w.satBL,Bnd]
    simp only [w.eV,update_self,update_comm hx.1,ih hx.2]

theorem blocks : Expected.blocks := by
  intro xs a ha hx h1 hs hf
  obtain ⟨d,k,f⟩ := limitedVars xs a ha hx hs
  refine ⟨⟨d,k,?_⟩,prove _ ?_⟩
  · intro j hj
    rcases f _ hj with rfl|l
    · exact .inl le_rfl
    exact (hf _ l).imp_left (by omega)
  intro W r
  rw [sIff]
  unfold S
  rw [RMTables.satBlock,W.satEx]
  simp only [boundedBlock W xs a hx h1,W.onto.exists]

theorem locationGraph : Expected.locationGraph := by
  have p : Pos (assignment 190 191) := splitP' (splitP'
    (.ex _ (.both (.basic (.mem ..)) (.ex _ (.both (.basic (.mem ..))
      (.ex _ (.both (bindP (bindP (lenP ..))) (.ex _
        (.both (bindP (bindP (lenP ..))) (.basic (.equal ..)))))))))))
  unfold Expected.locationGraph
  apply makeGraph (bindP (bindP p)) (by decide) (by decide)
  apply prove
  intro W r
  rw [sImp,sEnum]
  intro e
  simp (disch := decide) [RMGraphs.function,inputs,RMGraphs.total,unique,sAnd,sAll,sImp,
    sEx,sEq,sBind,sAssign W _ e]

end
end PC2D1.FND05.RMProtection
