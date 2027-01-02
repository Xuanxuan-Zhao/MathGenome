import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSubspaceReverse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_08

namespace PC2D1.FND05.RMSubspaceReverse
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReduction RMProtection D03_08 Function
open D03 hiding unchanged Replace sReplace
open RMVector (witness holds sameCode)
open Arithmetic (zero succ)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {w : World}
local notation "N" => w.Num
local notation "B" => RMGraphs.entry w
local notation "D" => Derives RCA0

open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
theorem liftSet {h a b : Formula} {i : Nat} (hi : i ∉ h.fs)
    (d : D (.imp h (.imp a b))) : D (.imp h (.imp (.exSet i a) (.exSet i b))) := by
  let z := Formula.conj h (.allSet i b.neg)
  have j : D (.imp (.allSet i b.neg) b.neg) :=
    ⟨.instSet i b.neg i b.neg (by simp [Formula.instSet,unchanged,Formula.Alpha])⟩
  have k : D (.imp z a.neg) := by
    apply prove
    intro W r
    simp only [z,sImp,sAnd,sNeg]
    exact fun g e => (sNeg ..).mp ((sImp ..).mp (sound W r j) g.2)
      ((sImp ..).mp ((sImp ..).mp (sound W r d) g.1) e)
  have t : D (.imp z (.allSet i a.neg)) :=
    ⟨.mp (.distSet _ _ _ (by simp [z,Formula.conj,Formula.fs,hi])) (.genSet _ k.some)⟩
  apply prove
  intro W r
  simp only [sImp,Formula.exSet,sNeg]
  exact fun g u v' => u ((sImp ..).mp (sound W r t) ((sAnd ..).mpr ⟨g,v'⟩))

def inside (w : World) (u : Nat) (x : w.Num) := S w (fun _ => x) (holds u 0)
theorem sHold (r : Env w) (u x) : S w r (holds u x) ↔ inside w u (r x) := by
  rfl
theorem sMem (r : Env w) (u : Nat) (t : Tm) : S w r (.mem t u) ↔ inside w u (E w r t) := by
  let z := t.subst (rep w ∘ r)
  change w.Sat (fun _ => z) (holds u 0) ↔ _
  apply congSat
  intro i _
  simp only [comp_apply,vr]
  rfl
theorem sZeroMem (r : Env w) : S w r (.mem zero 2) ↔ inside w 2 0 := by rw [sMem,ez]


variable (A : Data w)
def Sub :=
  inside w 2 0 ∧
  (∀ y, inside w 2 y → Img A y y ∧ ∀ x z,
    (inside w 2 x → OpV A false x y z → inside w 2 z) ∧
    (OpV A true x y z → inside w 2 z)) ∧
  (∃ y, inside w 2 y ∧ y ≠ 0) ∧ ∃ y, Img A y y ∧ ¬ inside w 2 y

theorem sSub (r : Env w) (a : Same A r) : S w r (proper A.p A.q) ↔ Sub A := by
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [proper,Sub,sZeroMem,sAnd,sAll,sImp,sHold,carrier,sImg A,sOpV A,witness,sEx,sNeg,
      emptyRow,sEq,ev,ez,update_self,update_of_ne,ne_eq]

theorem inverse (x : Scalar w) (h : x ≠ 0) : ∃ y : Scalar w, y*x = 1 := by
  let a := rawQ w x
  obtain ⟨i,t⟩ := (invTot w a.p a.n a.d).1
  rcases t with ⟨e,_⟩|⟨j,_,e,k⟩|⟨j,_,e,k⟩
  · exact (h ((isZero w x).mpr e.symm)).elim
  · have r : Represents w ⟨i,k.1⟩ ⟨a.d,0,j+1⟩ := ⟨pos w j,k.2⟩
    refine ⟨_,(r.times (rId w x)).eq (rOne w) ?_⟩
    change Eqv w (M w _ a) _
    simp only [Eqv,C,M,e]
    ring
  · have r : Represents w ⟨i,k.1⟩ ⟨0,a.d,j+1⟩ := ⟨pos w j,k.2⟩
    refine ⟨_,(r.times (rId w x)).eq (rOne w) ?_⟩
    change Eqv w (M w _ a) _
    simp only [Eqv,C,M,e]
    ring

theorem back {x y l} (op : OpV A true l x y) (nz : l ≠ 0) :
    ∃ t, OpV A true t y x := by
  obtain ⟨c',f,z,g,j⟩ := op
  obtain ⟨m,h⟩ := inverse (scalar w l) (fun e => nz ((valScalar w c').symm.trans (congrArg Subtype.val e)))
  have r := imgRow A f
  have s : Scale w m.val z x := by
    refine ⟨m.property,g.2.2.1,r,fun i => ?_⟩
    simp [applyQ,scaleEq w g,ofVal,← mul_assoc,h]
  exact ⟨_,(desc A s (X := m.val) rfl j).mp f⟩


def Exp (x n b d y l t : N) :=
  (Row w t ∧ size w t ≤ n) ∧ ∃ u v', 0 = B u v' 0 ∧
    (∀ i, i < size w t → ∃ z, Scale w (coeff w t i) (B b d i) z ∧
      Sum w (B u v' i) z (B u v' (i+1))) ∧
    ∃ z, Scale w l x z ∧ ∃ s, Sum w z (B u v' (size w t)) s ∧ Img A s y

def searchExp (p q : Formula) := expansion (checked false) (testI p q)
theorem searchP' {p q} (h : Matrix p) (k : Matrix q) (x : Nat) (hx : x ≠ 251) :
    Pos (searchExp p q x) := by
  have t : Pos (step (checked false)) :=
    .ex _ (.both (.basic (readD ..)) (.ex _ (.both (atP ..) (.ex _ (.both (checkedP ..)
      (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (checkedP ..) (.basic (readD ..)))))))))))
  exact .ex _ (.both (bindP (bindP (lenP ..))) (.both (lowP ..) (.ex _ (.ex _
    (.both (.basic (readD ..)) (.both (.loop _ _ (by decide) t) (.ex _ (.both (.basic (readD ..))
      (.ex _ (.both (checkedP ..) (.ex _ (.both (checkedP ..) (testIP h k _ _ hx)))))))))))))

theorem sExp (r : Env w) (a : Same A r) (j : Nat) (h : j = 229 ∨ j = 220) (flag : Bool) :
    S w r ((if flag then searchExp else coordinates) A.p A.q j) ↔
      Exp A (r 240) (r 241) (r 242) (r 243) (r j) (r 230) (r 231) := by
  cases flag <;>
    simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption))
      [searchExp,coordinates,expansion,step,witness,sEx,sAnd,RMReduction.len,sBind,sLen,
       sLow,sLoop,cell,sRead,sAt,sChecked,sCalc,sTestI A,sImg A,update_of_ne,Exp,Scale,RMReduction.Sum]

def Fin (x n b d : N) :=
  inside w 2 x ∧ (∀ i, i < n → inside w 2 (B b d i)) ∧
  (∀ y, inside w 2 y → ∃ l t, Exp A x n b d y l t) ∧
  ∀ l t, Exp A x n b d 0 l t → l = 0 ∧ t = 0
theorem sFin (r : Env w) (a : Same A r) :
    S w r (finite A.p A.q) ↔ Fin A (r 240) (r 241) (r 242) (r 243) := by
  have j (s : Env w) (e : Same A s) := sExp A s e 220 (by decide) false
  simp only [Bool.false_eq_true,ite_false] at j
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [finite,sAnd,sHold,sLoop,witness,sEx,cell,sRead,sAll,sImp,emptyRow,sEq,sNull,j,Fin]

def Line (x y : N) := ∃ l, OpV A true l x y

theorem firstNZ {x n b d} (s : Sub A) (f : Fin A x n b d) : x ≠ 0 := by
  rintro rfl
  have z := (s.2.1 0 s.1).1
  obtain ⟨u,v',e⟩ := push w 0 0 0 0
  have a : Exp A 0 n b d 0 (1 : Scalar w).val 0 := by
    rw [Exp,sizeZero]
    refine ⟨⟨rowZero w,w.nn _⟩,u,v',e.2.symm,fun i l => ((w.nn i).not_gt l).elim,
      0,⟨(1 : Scalar w).property,rowZero w,rowZero w,fun i => by simp [applyQ]⟩,0,?_,z⟩
    rw [e.2]
    exact ⟨rowZero w,rowZero w,rowZero w,fun i => by simp [applyQ]⟩
  exact oneNZ (w := w) (Subtype.ext (f.2.2.2 _ _ a).1)

theorem testLine {x n b d y l t} (s : Sub A) (f : Fin A x n b d)
    (a : Exp A x n b d y l t) : Line A x y ↔ t = 0 := by
  obtain ⟨r,u,v',e,g,z,h,c',m,i⟩ := a
  have X := (s.2.1 x f.1).1
  constructor
  · rintro ⟨k,_,_,p,j,o⟩
    let q := scalar w l - scalar w k
    obtain ⟨z',hz⟩ := calcExists w (p := true) (x := q.val) q.property h.2.1
    obtain ⟨c'',hc⟩ := calcExists w (p := false) (x := z') hz.2.2.1 m.2.1
    have dif : Sum w c'' p c' := by
      refine ⟨hc.2.2.1,j.2.2.1,m.2.2.1,fun a => ?_⟩
      simp only [applyQ,Bool.false_eq_true,ite_false,sumEq w m,sumEq w hc,scaleEq w hz,
        scaleEq w h,scaleEq w j,ofVal,q]
      ring
    have k' : K A c'' := by
      obtain ⟨w',l',t'⟩ := transR A i.1 (symR A o.1)
      rwa [diffUnique dif l']
    have z0 := (s.2.1 0 s.1).1
    have im : Img A c'' 0 := (sameImg A ⟨c'',⟨hc.2.2.1,rowZero w,hc.2.2.1,
      fun a => by simp [applyQ]⟩,k'⟩ _).mpr z0
    exact (f.2.2.2 q.val t ⟨r,u,v',e,g,z',hz,c'',hc,im⟩).2
  · rintro rfl
    rw [sizeZero,← e] at m
    have eq := cExt w m.2.2.1 h.2.2.1 (fun a => by simp [sumEq w m])
    subst c'
    exact ⟨l,h.1,X,z,h,i⟩

def checkLine (p q : Formula) (ok : Bool) :=
  let found := Formula.conj (holds 2 9) (.ex 230 (.ex 231
    (.conj (bind 229 9 (searchExp p q 229))
      (if ok then emptyRow 231 else (emptyRow 231).neg))))
  if ok then found else Formula.disj (holds 2 9).neg found
variable {p q : Formula}
theorem checkP (h : Matrix p) (k : Matrix q) (ok) : Pos (checkLine p q ok) := by
  have t := bindP (i := 229) (x := 9) (searchP' h k 229 (by decide))
  cases ok
  · exact .either (.basic (.neg (.mem ..))) (.both (.basic (.mem ..))
      (.ex _ (.ex _ (.both t (.basic (.neg (.equal ..)))))))
  exact .both (.basic (.mem ..)) (.ex _ (.ex _ (.both t (.basic (.equal ..)))))

theorem sLine (r : Env w) (a : Same A r) :
    S w r (line A.p A.q) ↔ Line A (r 240) (r 9) := by
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [line,sEx,sOpV A,Line]
theorem sCheck (r : Env w) (a : Same A r) (s : Sub A)
    (f : Fin A (r 240) (r 241) (r 242) (r 243)) (ok : Bool) :
    S w r (checkLine A.p A.q ok) ↔
    if ok then Line A (r 240) (r 9) else ¬ Line A (r 240) (r 9) := by
  have j (u : Env w) (e : Same A u) := sExp A u e 229 (by decide) true
  simp only [ite_true] at j
  have l : Line A (r 240) (r 9) → inside w 2 (r 9) :=
    fun ⟨_,op⟩ => ((s.2.1 _ f.1).2 _ _).2 op
  cases ok <;>
    simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
      [checkLine,sAnd,sOr,sNeg,sHold,sEx,sBind,j,emptyRow,sEq,ev,ez,update_self,update_of_ne,
        Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · rintro (h|⟨_,_,_,e,k⟩) m
      · exact h (l m)
      exact k ((testLine A s f e).mp m)
    intro m
    by_cases i : inside w 2 (r 9)
    · obtain ⟨u,t,e⟩ := f.2.2.1 _ i
      exact .inr ⟨i,u,t,e,mt (testLine A s f e).mpr m⟩
    exact .inl i
  constructor
  · rintro ⟨_,_,_,e,k⟩
    exact (testLine A s f e).mpr k
  intro m
  obtain ⟨u,t,e⟩ := f.2.2.1 _ (l m)
  exact ⟨l m,u,t,e,(testLine A s f e).mp m⟩

theorem lineSet (hp : Matrix p) (hq : Matrix q) :
    D (.imp (hyp p q) (.imp (proper p q) (.imp (finite p q) (D03_08.coded (line p q))))) := by
  let h := Formula.conj (hyp p q) (.conj (proper p q) (finite p q))
  have m : D (.imp h (D03_08.coded (line p q))) := by
    refine byTests ?_ (checkP hp hq true) (checkP hp hq false) ?_
    · simp only [line,D03_08.operation,carrier,witness,Formula.ex,Formula.conj,Formula.fs,
        Finset.mem_union,not_or,imgFresh hp hq,ite_true]
      repeat' apply And.intro
      all_goals exact of_decide_eq_true rfl
    intro W r h' i
    obtain ⟨g,k⟩ := (sAnd ..).mp h'
    obtain ⟨e,d⟩ := (sHyp W r hp hq).mp g
    let T : Data W := ⟨e,r,p,q,hp,hq,d⟩
    have s := (sSub T r rfl).mp ((sAnd ..).mp k).1
    have f := (sFin T r rfl).mp ((sAnd ..).mp k).2
    have u : Same T (update r 9 i) := (sameUp T (by decide)).mpr rfl
    exact ⟨(sCheck T _ u s f true).trans (sLine T _ u).symm,
      (sCheck T _ u s f false).trans (not_congr (sLine T _ u)).symm⟩
  apply prove
  intro W r
  simp only [sImp]
  exact fun a b c' => (sImp ..).mp (sound W r m) ((sAnd ..).mpr ⟨a,(sAnd ..).mpr ⟨b,c'⟩⟩)


def sample (gen : Nat → Nat → Formula) (proj : Nat → Nat → Formula) (a : Formula) :=
  witness 260 (tri (v 262) (v 9) (v 260))
    (witness 261 (tri (v 263) (v 260) (v 261))
      (witness 264 (assignment 261 264) (witness 265 (gen 264 265)
        (witness 266 (proj 265 266) (bind 9 266 a)))))
def probe (p q : Formula) (fin : Bool) :=
  sample basis (image p q) (if fin then line p q else holds 2 9)
def probeTest (p q : Formula) (fin ok : Bool) :=
  sample (fun i => checked true false i i) (testI p q)
    (if fin then checkLine p q ok else if ok then holds 2 9 else (holds 2 9).neg)
theorem probeP (h : Matrix p) (k : Matrix q) (fin ok) : Pos (probeTest p q fin ok) := by
  have u : Pos (assignment 261 264) := splitP' (splitP'
    (.ex _ (.both (.basic (.mem ..)) (.ex _ (.both (.basic (.mem ..))
      (.ex _ (.both (bindP (bindP (lenP ..))) (.ex _
        (.both (bindP (bindP (lenP ..))) (.basic (.equal ..)))))))))))
  refine .ex _ (.both (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..)) (.ex _
    (.both u (.ex _ (.both (checkedP ..) (.ex _ (.both (testIP h k _ _ (by decide)) (bindP ?_))))))))))
  cases fin
  · cases ok
    · exact .basic (.neg (.mem ..))
    exact .basic (.mem ..)
  exact checkP h k ok

def Triple (w : World) (i j n : w.Num) := P w i (P w j n)
def At (i j n y : N) := ∃ u, Basis w (idx w A.e (Triple w i j n)) u ∧ Img A u y
def Accept (fin : Bool) (x y : N) := if fin then Line A x y else inside w 2 y
def BasisIf (fin : Bool) (r : Env w) :=
  fin = true → Fin A (r 240) (r 241) (r 242) (r 243)
theorem sProbe (r : Env w) (a : Same A r) (fin) :
    S w r (probe A.p A.q fin) ↔ ∃ y, At A (r 263) (r 262) (r 9) y ∧ Accept A fin (r 240) y := by
  cases fin <;>
    simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
      [probe,sample,witness,sEx,sAnd,sTri,sAssign w _ A.e,sBasis,sImg A,sBind,sHold,sLine A,
        At,Triple,Accept]
  all_goals exact ⟨fun ⟨u,b,y,h,t⟩ => ⟨y,⟨u,b,h⟩,t⟩,fun ⟨y,⟨u,b,h⟩,t⟩ => ⟨u,b,y,h,t⟩⟩

theorem sProbeTest (r : Env w) (a : Same A r) (fin ok) (s : Sub A) (f : BasisIf A fin r) :
    S w r (probeTest A.p A.q fin ok) ↔ ∃ y, At A (r 263) (r 262) (r 9) y ∧
      (if ok then Accept A fin (r 240) y else ¬ Accept A fin (r 240) y) := by
  unfold BasisIf at f
  cases fin <;> cases ok <;>
    simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption) |
      (simp (disch := decide) only [update_of_ne]; exact f rfl))
      [probeTest,sample,witness,sEx,sAnd,sTri,sAssign w _ A.e,sCheckedBasis,sTestI A,
        sBind,sHold,sNeg,sCheck A,At,Triple,Accept]
  all_goals exact ⟨fun ⟨u,b,y,h,t⟩ => ⟨y,⟨u,b,h⟩,t⟩,fun ⟨y,⟨u,b,h⟩,t⟩ => ⟨u,b,y,h,t⟩⟩

theorem atTotal (i j n : N) : ∃ y, At A i j n y := by
  obtain ⟨u,b⟩ := basisExists w (idx w A.e (Triple w i j n))
  obtain ⟨y,h⟩ := existsImg A b.1
  exact ⟨y,u,b,h⟩
theorem atUnique {i j n x y} (h : At A i j n x) (k : At A i j n y) : x = y := by
  obtain ⟨u,b,t⟩ := h
  obtain ⟨v',d,m⟩ := k
  have e := cExt w b.1 d.1 fun i => (b.2 i).trans (d.2 i).symm
  subst v'
  exact firstUnique w t m

theorem atLeft {i j n y} (h : At A i j n y) (p' : Occurs A A.p n)
    (nz : V w A.e i ≠ 0) (f : Img A (V w A.e i) (V w A.e i)) :
    ∃ l, OpV A true l (V w A.e i) y := by
  obtain ⟨u,b,t⟩ := h
  obtain ⟨z,g,k⟩ := mult A b t (t := V w A.e i) (.inl (by simp [Triple,p']))
  have e := firstUnique w g f
  subst z
  obtain ⟨l,_,_,m⟩ := k nz
  exact ⟨l,m⟩
theorem atRight {i j n y} (h : At A i j n y) (q' : Occurs A A.q n)
    (nz : V w A.e j ≠ 0) (f : Img A (V w A.e j) (V w A.e j)) :
    ∃ l, OpV A true l y (V w A.e j) := by
  obtain ⟨u,b,t⟩ := h
  obtain ⟨z,g,k⟩ := mult A b t (t := V w A.e j) (.inr (by simp [Triple,q']))
  have e := firstUnique w g f
  subst z
  obtain ⟨l,_,m,o⟩ := k nz
  exact back A o m

theorem atNegative {i n y} (h : At A i i n y) (a : ¬ Occurs A A.p n)
    (b : ¬ Occurs A A.q n) : ¬ Line A (V w A.e i) y := by
  obtain ⟨u,e,g⟩ := h
  rintro ⟨_,_,_,z,s,t⟩
  refine outsideSpan A e g (by simpa [Triple]) (by simpa [Triple]) ((sizeScale w s).trans ?_) t
  simp only [idx,Triple,lp]
  exact (high w _ _ _).2.1

def anchors (p q : Formula) (fin : Bool) :=
  if fin then Formula.conj (finite p q) (.conj (listed 263 240) (sameCode 262 263))
  else Formula.conj (witness 220 (listed 263 220) (.conj (holds 2 220) (emptyRow 220).neg))
    (witness 220 (listed 262 220) (.conj (carrier p q 220) (holds 2 220).neg))
def ready (p q : Formula) (fin : Bool) :=
  Formula.conj (hyp p q) (.conj (proper p q) (anchors p q fin))
def Anchors (fin : Bool) (r : Env w) :=
  if fin then Fin A (r 240) (r 241) (r 242) (r 243) ∧
    r 240 = V w A.e (r 263) ∧ r 262 = r 263
  else (inside w 2 (V w A.e (r 263)) ∧ V w A.e (r 263) ≠ 0) ∧
    Img A (V w A.e (r 262)) (V w A.e (r 262)) ∧ ¬ inside w 2 (V w A.e (r 262))
theorem sReady (r : Env w) (a : Same A r) (fin) :
    S w r (ready A.p A.q fin) ↔ Sub A ∧ Anchors A fin r := by
  have h : S w r (hyp A.p A.q) :=
    (sHyp w r A.hp A.hq).mpr ⟨A.e,by rw [show params w r = _ from a]; exact A.d⟩
  cases fin <;>
    simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
      [ready,h,sAnd,sSub A,anchors,Anchors,sFin A,sList,vList w A.e,sameCode,sEq,
        witness,sEx,sHold,sNeg,emptyRow,carrier,sImg A]

theorem freshReady (h : Matrix p) (k : Matrix q) (fin) : 0 ∉ (ready p q fin).fs := by
  cases fin <;>
    simp only [ready,hyp,proper,anchors,finite,coordinates,expansion,D03_08.operation,carrier,
      witness,Formula.conj,Formula.ex,Formula.fs,Finset.mem_union,not_or,h.2.1,k.2.1,
      imgFresh h k,ite_true,Bool.false_eq_true,ite_false,boundedAll]
  all_goals repeat' apply And.intro
  all_goals exact of_decide_eq_true rfl

theorem probeSet (h : Matrix p) (k : Matrix q) (fin) :
    D (.imp (ready p q fin) (D03_08.coded (probe p q fin))) := by
  refine byTests ?_ (probeP h k fin true) (probeP h k fin false) ?_
  · cases fin <;>
      simp only [probe,sample,RMReduction.bind,line,D03_08.operation,carrier,
        witness,Formula.conj,Formula.ex,Formula.fs,Finset.mem_union,not_or,
        imgFresh h k,ite_true,Bool.false_eq_true,ite_false]
    all_goals repeat' apply And.intro
    all_goals exact of_decide_eq_true rfl
  intro W r H' i
  obtain ⟨e,d⟩ := (sHyp W r h k).mp ((sAnd ..).mp H').1
  let T : Data W := ⟨e,r,p,q,h,k,d⟩
  obtain ⟨s,f⟩ := (sReady T r rfl fin).mp H'
  have a : Same T (update r 9 i) := (sameUp T (by decide)).mpr rfl
  have b : BasisIf T fin (update r 9 i) := by
    unfold BasisIf
    rintro rfl
    simpa (disch := decide) using (show Fin T (r 240) (r 241) (r 242) (r 243) from
      (show _ ∧ _ ∧ _ from f).1)
  refine ⟨(sProbeTest T _ a fin true s b).trans (sProbe T _ a fin).symm,?_⟩
  refine (sProbeTest T _ a fin false s b).trans (Iff.trans ?_ (not_congr (sProbe T _ a fin)).symm)
  simp only [Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨y,l,m⟩ ⟨x,t,u⟩
    exact m (atUnique T t l ▸ u)
  intro u
  obtain ⟨y,t⟩ := atTotal T ((update r 9 i) 263) ((update r 9 i) 262) ((update r 9 i) 9)
  exact ⟨y,t,fun l => u ⟨y,t,l⟩⟩

def report (p q : Formula) (fin : Bool) :=
  Formula.all 0 (if fin then .iff (holds 0 0) (.ex 1 p)
    else .conj (.imp (.ex 1 p) (holds 0 0)) (.imp (.ex 1 q) (holds 0 0).neg))
theorem readReport (fin) (nq : fin = true → A.q = never) (s : Sub A)
    (f : Anchors A fin A.r) (m : S w A.r (defines 0 (probe A.p A.q fin))) :
    S w A.r (report A.p A.q fin) := by
  have a : Same A A.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [defines,sAll,sIff,sMem,ev,sProbe A,update_self,update_of_ne] at m
  cases fin
  · simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
      [report,sAll,sAnd,sImp,sOccurs A _ _ A.hp,sOccurs A _ _ A.hq,sHold,sNeg,m,Accept]
    simp only [Anchors,Bool.false_eq_true,ite_false] at f
    intro n
    constructor
    · intro l
      obtain ⟨y,t⟩ := atTotal A (A.r 263) (A.r 262) n
      obtain ⟨j,o⟩ := atLeft A t l f.1.2 (s.2.1 _ f.1.1).1
      exact ⟨y,t,((s.2.1 _ f.1.1).2 j y).2 o⟩
    intro l y t u
    have nz : V w A.e (A.r 262) ≠ 0 := fun e => f.2.2 (e.symm ▸ s.1)
    obtain ⟨j,o⟩ := atRight A t l nz f.2.1
    exact f.2.2 (((s.2.1 _ u).2 _ _).2 o)
  simp only [Anchors,ite_true] at f
  have X := (s.2.1 _ f.1.1).1
  have z := firstNZ A s f.1
  rw [f.2.1] at X z
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [report,sAll,sIff,sOccurs A _ _ A.hp,sHold,m,Accept,f.2.1,f.2.2]
  intro n
  constructor
  · rintro ⟨y,t,l⟩
    by_contra b
    refine atNegative A t b ?_ l
    rw [nq rfl]
    simp [Occurs,Pred,never,sNeg,sEq]
  intro l
  obtain ⟨y,t⟩ := atTotal A (A.r 263) (A.r 263) n
  exact ⟨y,t,atLeft A t l z X⟩


theorem produce (h : Matrix p) (k : Matrix q) (fin : Bool) (nq : fin = true → q = never) :
    D (.imp (ready p q fin) (.exSet 0 (report p q fin))) := by
  have d : D (.imp (ready p q fin) (.imp (defines 0 (probe p q fin)) (report p q fin))) := by
    apply prove
    intro W r
    rw [sImp,sImp]
    intro b m
    obtain ⟨e,t⟩ := (sHyp W r h k).mp ((sAnd ..).mp b).1
    let T : Data W := ⟨e,r,p,q,h,k,t⟩
    obtain ⟨s,f⟩ := (sReady T r rfl fin).mp b
    exact readReport T fin nq s f m
  exact applyD (liftSet (freshReady h k fin) d) (probeSet h k fin)

theorem reportSame (h : Matrix p) (k : Matrix q) (fin : Bool) (r : Env w)
    (u : Same A r) :
    S w r (.exSet 0 (report p q fin)) ↔ S w A.r (.exSet 0 (report p q fin)) := by
  apply congSat
  intro i hi
  have t : 300 ≤ i := by
    have m (l : i ∈ p.fv) := h.2.2 i l
    have n (l : i ∈ q.fv) := k.2.2 i l
    cases fin <;> simp [Formula.exSet,report,Formula.ex,Formula.conj,Formula.iff,
      holds,v,Formula.fv,FirstOrder.Language.Term.varFinset] at hi <;> grind
  simpa [params,t] using congrFun (show params w r = params w A.r from u) i

theorem resultAtData (fin : Bool) (nq : fin = true → A.q = never)
    (s : Sub A) (f : fin = true → ∃ x n b d, Fin A x n b d) :
    S w A.r (.exSet 0 (report A.p A.q fin)) := by
  suffices ∃ r, Same A r ∧ Anchors A fin r by
    obtain ⟨r,a,t⟩ := this
    apply (reportSame A A.hp A.hq fin r a).mp
    exact (sImp ..).mp (sound w r (produce A.hp A.hq fin nq)) ((sReady A r a fin).mpr ⟨s,t⟩)
  cases fin
  · obtain ⟨x,u,z⟩ := s.2.2.1
    obtain ⟨y,v',l⟩ := s.2.2.2
    obtain ⟨i,g⟩ := A.e.onto _ (imgRow A (s.2.1 _ u).1)
    obtain ⟨j,o⟩ := A.e.onto _ (imgRow A v')
    refine ⟨update (update A.r 263 i) 262 j,by simp (disch := decide) [Same],?_⟩
    simpa (disch := decide) [Anchors,← (vList w A.e i x).mp g,← (vList w A.e j y).mp o]
      using And.intro (And.intro u z) (And.intro v' l)
  obtain ⟨x,n,b,d,t⟩ := f rfl
  obtain ⟨i,g⟩ := A.e.onto _ (imgRow A (s.2.1 _ t.1).1)
  refine ⟨update (update (update (update (update (update A.r 240 x) 241 n) 242 b) 243 d)
    263 i) 262 i,by simp (disch := decide) [Same],?_⟩
  simpa (disch := decide) [Anchors] using And.intro t ((vList w A.e i x).mp g)

theorem eliminate {h a b : Formula} {i : Nat} (hi : i ∉ h.fs) (bi : i ∉ b.fs)
    (d : D (.imp h (.imp a b))) : D (.imp h (.imp (.exSet i a) b)) := by
  have j : D (.imp b.neg (.allSet i b.neg)) :=
    ⟨.mp (.distSet _ _ _ bi) (.genSet _ (assumeD b.neg).some)⟩
  apply prove
  intro W r
  rw [sImp,sImp]
  intro m l
  by_contra g
  exact (sNeg ..).mp ((sImp ..).mp ((sImp ..).mp (sound W r (liftSet hi d)) m) l)
    ((sImp ..).mp (sound W r j) ((sNeg ..).mpr g))

theorem general (hp : admissibleMatrix p) (hq : admissibleMatrix q) (fin : Bool)
    (nq : fin = true → q = never) :
    D (.imp (hyp p q) (.imp (hasSpace p q fin) (.exSet 0 (report p q fin)))) := by
  unfold hasSpace
  apply eliminate
  · simp only [hyp,Formula.conj,Formula.ex,Formula.fs,Finset.mem_union,not_or,hp.2.2,hq.2.2]
    decide
  · cases fin <;> simp [Formula.exSet,report,Formula.ex,Formula.fs,Formula.conj,
      Formula.iff,holds,hp.2.2,hq.2.2]
  apply prove
  intro W r
  rw [sImp,sHyp W r hp.1 hq.1,sImp,sAnd]
  rintro ⟨e,d⟩ ⟨s,t⟩
  let T : Data W := ⟨e,r,p,q,hp.1,hq.1,d⟩
  apply resultAtData T fin nq ((sSub T r rfl).mp s)
  rintro rfl
  change S W r (.ex 240 (.ex 241 (.ex 242 (.ex 243 (finite T.p T.q))))) at t
  have a : Same T r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption))
    [sEx,sFin T] at t
  exact t

theorem ranges (hp : admissibleMatrix p) :
    D (.imp enumeration (.imp (hasSpace p never true) (ran p))) := by
  have k : admissibleMatrix never :=
    ⟨⟨.neg (.equal ..),by decide,by simp [never,Formula.fv,Arithmetic.zero]⟩,by decide,by decide⟩
  apply prove
  intro W r
  rw [sImp,sEnum]
  intro e
  apply (sImp ..).mp (sound W r (general hp k true (fun _ => rfl)))
  rw [sHyp W r hp.1 k.1]
  exact ⟨e,by simp [DisjointAt,Pred,never,sNeg,sEq]⟩


/-- The identity on row codes, completed by the empty row. -/
def listing := Formula.disj (.conj (RMVector.row 0) (sameCode 3 0))
  (.conj badRow (emptyRow 3))
def Listed (w : World) (x y : w.Num) :=
  (Row w x ∧ y = x) ∨ (¬ Row w x ∧ y = 0)
theorem sListing (r : Env w) : S w r listing ↔ Listed w (r 0) (r 3) := by
  simp (disch := decide) [listing,sOr,sAnd,sRow,sBad,sameCode,emptyRow,sEq,Listed]
theorem listingTotal (x : N) : Tot w (Listed w x) := by
  by_cases h : Row w x <;> simp [Tot,Un,Listed,h]
theorem listingCoded : D (.exSet 0 (defines 0 (code false listing))) := by
  have u : Pos listing := .either (.both (rowP _) (.basic (.equal ..)))
    (.both badP (.basic (.equal ..)))
  have t : D (.imp (.equal zero zero) (function false listing)) := by
    apply prove
    intro W r
    simp (disch := decide) [sImp,sEq,function,inputs,sAll,sTotal _ _ 3 listing (by decide)
      (by decide),sListing]
    exact fun x => listingTotal x
  obtain ⟨_,_,p',q',_,a,b,_,_,_,c',d,_⟩ := makeGraph u (by decide) (by decide) t
  exact mp (setOfTests (by decide) a b c' d) (prove _ (fun W r => (sEq ..).mpr rfl))

open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
theorem renameCode (a : Formula) (h : 1 ∉ a.fs) (h0 : 0 ∉ a.fs) (t : D (.exSet 0 (defines 0 a))) :
    D (.exSet 1 (defines 1 a)) := by
  have e : ((defines 1 a).neg.instSet 1 0).Alpha (defines 0 a).neg := by
    have d := RMLogic.Derivation.substCongr (.all 9 a) (.all 9 a) FirstOrder.Language.Term.var
      FirstOrder.Language.Term.var (update id 1 0) id rfl (fun _ _ => rfl)
      (fun i hi => update_of_ne (show i ≠ 1 from fun e => h (e ▸ hi)) ..)
    simp [Formula.Alpha,Formula.alphaCode,Formula.subst,Formula.binder] at d
    simp [Formula.instSet,defines,Formula.Alpha,Formula.alphaCode,Formula.subst,Formula.binder,
      unchanged,Formula.iff,Formula.conj,tid,d]
  have j : D (.imp (.allSet 1 (defines 1 a).neg) (defines 0 a).neg) :=
    ⟨.instSet _ _ _ _ e⟩
  have k : D (.imp (.allSet 1 (defines 1 a).neg) (.allSet 0 (defines 0 a).neg)) := by
    exact ⟨.mp (.distSet _ _ _ (by simp [Formula.fs,defines,Formula.iff,Formula.conj,h0])) (.genSet _ j.some)⟩
  apply prove
  intro W r
  exact (sNeg ..).mpr fun l => (sNeg ..).mp (sound W r t) ((sImp ..).mp (sound W r k) l)

theorem enumerate : D (.exSet 1 enumeration) := by
  have d : D (.imp (.equal zero zero) (.imp (defines 1 (code false listing)) enumeration)) := by
    apply prove
    intro W r
    rw [sImp,sImp,sEnum]
    intro _ g
    have j (x y : W.Num) : ListAt W x y ↔ Listed W x y := by
      have t := (sIff ..).mp ((sAll ..).mp g (pairN W x y))
      simp (disch := decide) [sMem,code,sEx,sAnd,sEq,ep,sListing] at t
      simp (disch := decide) [ListAt,listed,graphAt,pairMem,sMem,ep,t]
      constructor
      · rintro ⟨a,b,e,l⟩
        obtain ⟨rfl,rfl⟩ := pInj W e
        exact l
      exact fun l => ⟨x,y,rfl,l⟩
    constructor
    · intro i
      obtain ⟨⟨x,h⟩,k⟩ := listingTotal (w := W) i
      refine ⟨x,(j i x).mpr h,?_,fun y l => k x h y ((j i y).mp l)⟩
      rcases h with ⟨l,rfl⟩|⟨_,rfl⟩
      · exact l
      exact rowZero W
    exact fun x h => ⟨x,(j x x).mpr (.inl ⟨h,rfl⟩)⟩
  exact mp (mp (liftSet (i := 1) (by decide) d) (prove _ (fun W r => (sEq ..).mpr rfl)))
    (renameCode _ (by decide) (by decide) listingCoded)

theorem injectionAdmissible : admissibleMatrix injectionRange := by
  refine ⟨⟨.mem ..,by decide,?_⟩,by decide,by decide⟩
  simp [injectionRange,graphAt,pairMem,pair,Formula.fv,Arithmetic.succ,Arithmetic.add,
    Arithmetic.mul,v,FirstOrder.Language.Term.varFinset]
  grind

theorem reversals : Expected := by
  exact ⟨enumerate,fun _ _ hp hq => general hp hq false (by simp),fun _ _ => lineSet,
    fun _ => ranges,ranges injectionAdmissible⟩

end
end PC2D1.FND05.RMSubspaceReverse
