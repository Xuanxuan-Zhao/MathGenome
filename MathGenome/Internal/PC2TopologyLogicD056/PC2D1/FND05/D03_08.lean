import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProtection

namespace PC2D1.FND05.D03_08
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReduction RMProtection Function
open D03 hiding Replace sReplace
open RMVector (witness sameCode)
open Arithmetic (zero succ add)
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
variable {w : World}
local notation "N" => w.Num
local notation "B" => RMGraphs.entry w

structure Data (w : World) where
  e : Enum w
  r : Env w
  p : Formula
  q : Formula
  hp : Matrix p
  hq : Matrix q
  d : DisjointAt w (params w r) p q

variable (D : Data w)
def K (x : N) := Ever w D.e (params w D.r) D.p D.q x
def Rel (x y : N) := ∃ z, Sum w z y x ∧ K D z
def Img (x : N) := First w (Rel D x)
def OpV (b : Bool) (x y z : N) :=
  (if b then Canon w true x else Img D x x) ∧ Img D y y ∧
  ∃ u, Calc w b x y u ∧ Img D u z

theorem k0 : K D 0 := everZero w D.e D.r D.hp D.hq
theorem reflR {x} (a : Row w x) : Rel D x x :=
  ⟨0,⟨rowZero w,a,a,fun i => by simp [applyQ]⟩,k0 D⟩

theorem diffExists {x y : N} (a : Row w x) (b : Row w y) : ∃ z, Sum w z y x := by
  obtain ⟨t,l⟩ := calcExists w (p := true) (x := (-1 : Scalar w).val) (-1 : Scalar w).property b
  obtain ⟨z,h⟩ := calcExists w (p := false) (x := x) a l.2.2.1
  refine ⟨z,h.2.2.1,b,a,fun i => ?_⟩
  change _ = c w z i + _
  rw [sumEq w h,scaleEq w l,ofVal]
  simp

theorem calcUnique {b x y u v' } (s : Calc w b x y u) (t : Calc w b x y v') : u = v' :=
  cExt w s.2.2.1 t.2.2.1 fun i => (s.2.2.2 i).trans (t.2.2.2 i).symm

theorem diffUnique {x y u v' : N} (s : Sum w u y x) (t : Sum w v' y x) : u = v' :=
  cExt w s.1 t.1 fun i => add_right_cancel ((sumEq w s i).symm.trans (sumEq w t i))

theorem symR {x y} (h : Rel D x y) : Rel D y x := by
  obtain ⟨z,s,k⟩ := h
  obtain ⟨t,l⟩ := calcExists w (p := true) (x := (-1 : Scalar w).val) (-1 : Scalar w).property (everRow w k)
  refine ⟨t,⟨l.2.2.1,s.2.2.1,s.2.1,fun i => ?_⟩,everScale w k l⟩
  change _ = c w t i + _
  rw [scaleEq w l,ofVal,sumEq w s]
  simp

theorem transR {x y z} (h : Rel D x y) (g : Rel D y z) : Rel D x z := by
  obtain ⟨t,s,k⟩ := h
  obtain ⟨u,l,m⟩ := g
  obtain ⟨a,f⟩ := calcExists w (p := false) (x := t) (everRow w k) (everRow w m)
  refine ⟨a,⟨f.2.2.1,l.2.1,s.2.2.1,fun i => ?_⟩,everSum w D.d k m f⟩
  change _ = c w a i + _
  rw [sumEq w s,sumEq w l,sumEq w f,add_assoc]

theorem sameImg {x y} (h : Rel D x y) (z) : Img D x z ↔ Img D y z := by
  have e : Rel D x = Rel D y := funext fun i => propext
    ⟨transR D (symR D h),transR D h⟩
  unfold Img
  rw [e]

theorem fixed {x y} (h : Img D x y) : Img D y y := (sameImg D h.1 _).mp h
theorem imgRow {x y} (h : Img D x y) : Row w y := by
  obtain ⟨_,s,_⟩ := h.1
  exact s.2.1

theorem zeroImg {x y} (h : Img D x y) : y = 0 ↔ K D x := by
  constructor
  · rintro rfl
    obtain ⟨z,s,k⟩ := h.1
    have u : x = z := cExt w s.2.2.1 s.1 fun i => by simp [sumEq w s]
    rwa [u]
  · intro k
    have a := everRow w k
    exact firstUnique w h ⟨⟨x,⟨a,rowZero w,a,fun i => by simp [applyQ]⟩,k⟩,
      fun i l => ((w.nn i).not_gt l).elim⟩

theorem respects {b x y X Y z Z'} (s : Calc w b x y z) (t : Calc w b X Y Z')
    (a : if b then x = X else Rel D x X) (d : Rel D y Y) : Rel D z Z' := by
  obtain ⟨u,l,k⟩ := d
  cases b
  · obtain ⟨v',m,j⟩ := (show Rel D x X from a)
    obtain ⟨r,f⟩ := calcExists w (p := false) (x := v') (everRow w j) (everRow w k)
    refine ⟨r,⟨f.2.2.1,t.2.2.1,s.2.2.1,fun i => ?_⟩,everSum w D.d j k f⟩
    change _ = c w r i + _
    rw [sumEq w s,sumEq w t,sumEq w m,sumEq w l,sumEq w f]
    ring
  · have e : x = X := a
    subst X
    obtain ⟨r,f⟩ := calcExists w (p := true) (x := x) s.1 (everRow w k)
    refine ⟨r,⟨f.2.2.1,t.2.2.1,s.2.2.1,fun i => ?_⟩,everScale w k f⟩
    change _ = c w r i + _
    rw [scaleEq w s,scaleEq w t,sumEq w l,scaleEq w f,mul_add]

def testR (p q : Formula) (ok : Bool) (x y : Nat) :=
  witness 250 (checked false false 250 y x)
    (bind 9 250 (test p q (red true) (repAt true) ok))
def invalid (x : Nat) := bind 0 x badRow
def noR (p q : Formula) (x y : Nat) :=
  Formula.disj (invalid x) (.disj (invalid y) (testR p q false x y))
def testI (p q : Formula) (x y : Nat) :=
  Formula.conj (testR p q true x y) (boundedAll true 251 (v y) (noR p q x 251))
def noI (p q : Formula) (x y : Nat) :=
  Formula.disj (noR p q x y) (witness 251 (lt (v 251) (v y)) (testR p q true x 251))

theorem testRP {p q} (hp : Matrix p) (hq : Matrix q) (ok x y) : Pos (testR p q ok x y) :=
  .ex _ (.both (checkedP ..) (bindP (testP hp hq ok)))
theorem invalidP (x) : Pos (invalid x) := bindP badP
theorem noRP {p q} (hp : Matrix p) (hq : Matrix q) (x y) : Pos (noR p q x y) :=
  .either (invalidP _) (.either (invalidP _) (testRP hp hq ..))
theorem testIP {p q} (hp : Matrix p) (hq : Matrix q) (x y) (h : y ≠ 251) : Pos (testI p q x y) :=
  .both (testRP hp hq ..) (.loop _ _ h.symm (noRP hp hq ..))
theorem noIP {p q} (hp : Matrix p) (hq : Matrix q) (x y) : Pos (noI p q x y) :=
  .either (noRP hp hq ..) (.ex _ (.both (.basic (.cmp true ..)) (testRP hp hq ..)))

def Same (r : Env w) := params w r = params w D.r
@[simp] theorem sameUp {r : Env w} {i : Nat} {z : N} (h : i < 300) :
    Same D (update r i z) ↔ Same D r := by simp [Same,h]

theorem sK (r : Env w) (a : Same D r) : S w r (kernelTest D.p D.q) ↔ K D (r 9) := by
  unfold Same at a
  rw [sKernel w r D.e D.hp D.hq (by rw [a]; exact D.d),a]
  rfl
theorem sRel (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 5 < x) (hy : 5 < y) (i : x ≠ 250) (j : y ≠ 250) :
    S w r (relatedRows D.p D.q x y) ↔ Rel D (r x) (r y) := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [relatedRows,witness,sEx,sAnd,sCalc,sBind,sK D,update_self,update_of_ne,Rel,RMReduction.Sum]
theorem sImg (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 5 < x) (hy : 5 < y) (i : x ≠ 250) (j : y ≠ 250) (l : x ≠ 251) (m : y ≠ 251) :
    S w r (image D.p D.q x y) ↔ Img D (r x) (r y) := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [image,sAnd,sLoop,sNeg,sRel D,update_self,update_of_ne,Img,First]
theorem sInvalid (r : Env w) (x) (h : x ≠ 0) :
    S w r (invalid x) ↔ ¬ Row w (r x) := by rw [invalid,sBind _ _ _ _ _ h,sBad,update_self]
theorem sT (r : Env w) (a : Same D r) (ok) :
    S w r (test D.p D.q (red true) (repAt true) ok) ↔
    Tested w D.e (params w D.r) D.p D.q ok (r 9) := by
  rw [sTest _ _ D.e _ _ D.hp D.hq,a]
theorem sTestR (r : Env w) (a : Same D r) (ok) (x y : Nat)
    (hx : 68 < x) (hy : 68 < y) (i : x ≠ 250) (j : y ≠ 250) :
    S w r (testR D.p D.q ok x y) ↔
    ∃ z, Sum w z (r y) (r x) ∧ Tested w D.e (params w D.r) D.p D.q ok z := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [testR,witness,sEx,sAnd,sChecked,sBind,sT D,update_self,update_of_ne,RMReduction.Sum]
theorem sYesR (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 68 < x) (hy : 68 < y) (i : x ≠ 250) (j : y ≠ 250) :
    S w r (testR D.p D.q true x y) ↔ Rel D (r x) (r y) := by
  simp only [sTestR D r a true x y hx hy i j,testYes w D.e D.r D.hp D.hq D.d,Rel,K]
theorem sNoR (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 68 < x) (hy : 68 < y) (i : x ≠ 250) (j : y ≠ 250) :
    S w r (noR D.p D.q x y) ↔ ¬ Rel D (r x) (r y) := by
  rw [noR,sOr,sOr,sInvalid _ _ (by omega),sInvalid _ _ (by omega),sTestR D r a false x y hx hy i j]
  constructor
  · rintro (h|h|⟨z,s,t⟩) ⟨u,l,k⟩
    · exact h l.2.2.1
    · exact h l.2.1
    · have e := diffUnique s l
      subst u
      exact (testNo w D.e D.r D.hp D.hq D.d z).mp (.inr t) k
  · intro h
    by_cases f : Row w (r x)
    · by_cases g : Row w (r y)
      · obtain ⟨z,s⟩ := diffExists f g
        exact .inr (.inr ⟨z,s,((testNo w D.e D.r D.hp D.hq D.d z).mpr
          (fun k => h ⟨z,s,k⟩)).resolve_left (not_not.mpr s.1)⟩)
      exact .inr (.inl g)
    exact .inl f

theorem sTestI (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 68 < x) (hy : 68 < y) (i : x ≠ 250) (j : y ≠ 250) (l : x ≠ 251) (m : y ≠ 251) :
    S w r (testI D.p D.q x y) ↔ Img D (r x) (r y) := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [testI,sAnd,sLoop,sYesR D,sNoR D,update_self,update_of_ne,Img,First]
theorem sNoI (r : Env w) (a : Same D r) (x y : Nat)
    (hx : 68 < x) (hy : 68 < y) (i : x ≠ 250) (j : y ≠ 250) (l : x ≠ 251) (m : y ≠ 251) :
    S w r (noI D.p D.q x y) ↔ ¬ Img D (r x) (r y) := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [noI,sOr,witness,sEx,sAnd,sLt,ev,sYesR D,sNoR D,update_self,update_of_ne,Img,First]
  simp [or_iff_not_imp_left]

theorem existsImg {x} (h : Row w x) : ∃ y, Img D x y := by
  refine firstExists w (update D.r 220 x) (noRP D.hp D.hq 220 198) (Rel D x) ?_ (reflR D h)
  intro i n
  rw [sNoR D _ (by simp (disch := decide) [Same]) _ _ (by decide) (by decide) (by decide) (by decide)]
  simp

theorem sOpV (r : Env w) (a : Same D r) (b : Bool) (x y z : Nat)
    (hx : 5 < x) (hy : 5 < y) (hz : 5 < z) (i : x < 250) (j : y < 250) (k : z < 250) :
    S w r (operation D.p D.q b x y z) ↔ OpV D b (r x) (r y) (r z) := by
  cases b <;> simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [operation,carrier,witness,sAnd,sRat,sEx,sCalc,sImg D,update_of_ne,OpV,update_self,Bool.false_eq_true,ite_false,ite_true]

theorem inputsV {b : Bool} {x y : N} (a : if b then Canon w true x else Img D x x)
    (d : Img D y y) : ∃ u, Calc w b x y u := by
  refine calcExists w ?_ (imgRow D d)
  cases b
  · exact imgRow D a
  exact a

theorem desc {b : Bool} {x y u X Y Z' : N} (s : Calc w b x y u)
    (a : if b then x = X else Img D x X) (d : Img D y Y) :
    Img D u Z' ↔ OpV D b X Y Z' := by
  have f : if b then Canon w true X else Img D X X := by
    cases b
    · exact fixed D a
    have e : x = X := a
    rw [← e]
    exact s.1
  have l : if b then x = X else Rel D x X := by
    cases b
    · exact (show Img D x X from a).1
    exact a
  constructor
  · intro h
    obtain ⟨v',t⟩ := inputsV D f (fixed D d)
    exact ⟨f,fixed D d,v',t,(sameImg D (respects D s t l d.1) _).mp h⟩
  · rintro ⟨_,_,v',t,h⟩
    exact (sameImg D (respects D s t l d.1) _).mpr h

theorem func {b : Bool} {x y : N} (a : if b then Canon w true x else Img D x x)
    (d : Img D y y) : ∃ z, OpV D b x y z ∧ Img D z z ∧ ∀ u, OpV D b x y u → u = z := by
  obtain ⟨v',t⟩ := inputsV D a d
  obtain ⟨z,h⟩ := existsImg D t.2.2.1
  refine ⟨z,⟨a,d,v',t,h⟩,fixed D h,?_⟩
  rintro u ⟨_,_,v'',t',h'⟩
  have e := calcUnique t t'
  subst v''
  exact firstUnique w h' h

theorem projectionSat : S w D.r (projection D.p D.q) := by
  have a : Same D D.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [projection,sAnd,sImp,sVec,sEx,sImg D,carrier,sameCode,sEq,sIff,emptyRow,sBind,sK D,
      update_self,update_of_ne,ev,ez]
  exact ⟨existsImg D,fun h => ⟨fixed D h,fun g => firstUnique w h g,zeroImg D h⟩⟩

theorem descSat (b : Bool) : S w D.r (descends D.p D.q b) := by
  have a : Same D D.r := rfl
  cases b <;> simp (disch := first | decide | assumption) [descends,sImp,sCalc,sImg D,sameCode,
    sEq,sIff,sOpV D]
  · exact fun s h k => desc D s h k
  · exact fun s h k => desc D s h k

theorem funcSat (b : Bool) : S w D.r (functional D.p D.q b) := by
  have a : Same D D.r := rfl
  cases b <;> simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [functional,sImp,carrier,sRat,sImg D,witness,sEx,sAnd,sAll,sameCode,sEq,sOpV D,ev,update_of_ne,update_self,Bool.false_eq_true,ite_false,ite_true]
  · exact fun h k => func D (b := false) h k
  · exact fun h k => func D (b := true) h k

variable {p q : Formula}

theorem underHyp (hp : Matrix p) (hq : Matrix q) (f : Formula → Formula → Formula)
    (a : ∀ {W : World} (d : Data W), S W d.r (f d.p d.q)) :
    Derives RCA0 (.imp (hyp p q) (f p q)) := by
  apply prove
  intro W r
  rw [sImp,sHyp W r hp hq]
  rintro ⟨e,k⟩
  exact a ⟨e,r,p,q,hp,hq,k⟩

/-- Transport comprehension through an equivalence conditional on the data. -/
theorem byTests {h a b c' : Formula} (ha : 0 ∉ a.fs) (pb : Pos b) (pc : Pos c')
    (t : ∀ (W : World) (r : Env W), S W r h → ∀ i,
      (S W (update r 9 i) b ↔ S W (update r 9 i) a) ∧
      (S W (update r 9 i) c' ↔ ¬ S W (update r 9 i) a)) :
    Derives RCA0 (.imp h (coded a)) := by
  obtain ⟨u,hu,du⟩ := RMGraphs.normal _ pb
  obtain ⟨v',hv,dv⟩ := RMGraphs.normal _ pc
  let z := Formula.conj h (.allSet 0 (defines 0 a).neg)
  let l := u.fs ∪ v'.fs ∪ z.fs
  let j := fresh l
  have hj : j ∉ u.fs ∪ v'.fs ∪ z.fs := fun e => lt_irrefl _ (freshGt l _ e)
  simp only [Finset.mem_union,not_or] at hj
  have mem : deltaInstance 9 j u v' ∈ RCA0 :=
    Or.inr ⟨9,j,u,v',hu,hv,hj.1.1,hj.1.2,rfl⟩
  have ex : Derives RCA0 (.imp h (.exSet j (defines j u))) := by
    refine applyD (liftD h (RMLogic.specializeClosure ⟨.premise _ mem⟩)) (prove _ ?_)
    intro W r
    rw [sImp]
    intro H'
    rw [sAll]
    intro i
    rw [sIff,sNeg,normS _ _ du,normS _ _ dv,(t W r H' i).1,(t W r H' i).2,not_not]
  have inst : Derives RCA0 (.imp (.allSet 0 (defines 0 a).neg) (defines j a).neg) :=
    ⟨.instSet _ _ _ _ (alphaDefine j a ha)⟩
  have aux : Derives RCA0 (.imp z (defines j u).neg) := by
    apply prove
    intro W r
    rw [sImp,sNeg]
    intro k g
    obtain ⟨f,m⟩ := (sAnd ..).mp k
    apply (sNeg ..).mp ((sImp ..).mp (sound W r inst) m)
    rw [defines,sAll]
    intro i
    rw [sIff,← (t W r f i).1,← normS _ _ du]
    exact (sIff ..).mp ((sAll ..).mp g i)
  have allJ : Derives RCA0 (.imp z (.allSet j (defines j u).neg)) :=
    ⟨.mp (.distSet _ _ _ hj.2) (.genSet _ aux.some)⟩
  apply prove
  intro W r
  rw [sImp,coded,Formula.exSet,sNeg]
  exact fun f g => (sNeg ..).mp ((sImp ..).mp (sound W r ex) f)
    ((sImp ..).mp (sound W r allJ) ((sAnd ..).mpr ⟨f,g⟩))

theorem imgFresh (hp : Matrix p) (hq : Matrix q) (x y) : 0 ∉ (image p q x y).fs := by
  simp only [image,relatedRows,RMReduction.bind,witness,boundedAll,Formula.ex,Formula.conj,Formula.fs,
    Finset.mem_union,not_or,kernelFresh hp hq]
  repeat' apply And.intro
  all_goals exact of_decide_eq_true rfl

theorem carrierSet (hp : Matrix p) (hq : Matrix q) :
    Derives RCA0 (.imp (hyp p q) (coded (bind 220 9 (carrier p q 220)))) := by
  refine byTests ?_ (bindP (i := 220) (x := 9) (testIP hp hq 220 220 (by decide)))
    (bindP (i := 220) (x := 9) (noIP hp hq 220 220)) ?_
  · simp [RMReduction.bind,witness,Formula.ex,Formula.conj,Formula.fs,carrier,imgFresh hp hq,sameCode]
  intro W r h i
  obtain ⟨e,d⟩ := (sHyp W r hp hq).mp h
  let A : Data W := ⟨e,r,p,q,hp,hq,d⟩
  have m : Same A (update (update r 9 i) 220 i) := by simp (disch := decide) [Same,A]
  change (S W _ (bind 220 9 (testI A.p A.q 220 220)) ↔ S W _ (bind 220 9 (carrier A.p A.q 220))) ∧
    (S W _ (bind 220 9 (noI A.p A.q 220 220)) ↔ ¬ S W _ (bind 220 9 (carrier A.p A.q 220)))
  simp (disch := first | decide | assumption) only
    [sBind,carrier,update_self,sTestI A,sNoI A,sImg A,iff_self,and_self]

def Complement (w : World) (r : Env w) (a b c' : Formula) :=
  (S w r b ↔ S w r a) ∧ (S w r c' ↔ ¬ S w r a)

theorem graphSet {a b c' : Formula} (d : Bool) (ha : 0 ∉ (code d a).fs) (pb : Pos b) (pc : Pos c')
    (t : ∀ (W : World) (r : Env W), S W r (hyp p q) → ∀ s, params W s = params W r →
      Complement W s a b c') :
    Derives RCA0 (.imp (hyp p q) (coded (code d a))) := by
  refine byTests ha (codeP d pb) (.either (.basic (.neg (rangeD d))) (codeP d pc)) ?_
  intro W r h i
  have T (s : Env W) (e : params W s = params W r) := t W r h s e
  have Y (s : Env W) (e : params W s = params W r) := (T s e).1
  have Z' (s : Env W) (e : params W s = params W r) := (T s e).2
  cases d
  · simp (disch := first | decide | (simp (disch := decide) only [parUp] <;> done)) only
      [code,sEx,sAnd,sEq,ep,ev,update_self,update_of_ne,sOr,sNeg,range1,Y,Z',
       Bool.false_eq_true,ite_false,iff_self,true_and]
    constructor
    · rintro (k|⟨x,y,j,u⟩) ⟨X,Y',l,v'⟩
      · exact k ⟨X,Y',l⟩
      obtain ⟨rfl,rfl⟩ := pInj W (j.symm.trans l)
      exact u v'
    · intro k
      by_cases m : ∃ x y, i = pairN W x y
      · obtain ⟨x,y,j⟩ := m
        exact .inr ⟨x,y,j,fun u => k ⟨x,y,j,u⟩⟩
      exact .inl m
  · simp (disch := first | decide | (simp (disch := decide) only [parUp] <;> done)) only
      [code,sEx,sAnd,sEq,ep,ev,update_self,update_of_ne,sOr,sNeg,range2,Y,Z',
        ite_true,iff_self,true_and]
    constructor
    · rintro (k|⟨x,y,z,j,u⟩) ⟨X,Y',Z,l,v'⟩
      · exact k ⟨X,Y',Z,l⟩
      obtain ⟨e,rfl⟩ := pInj W (j.symm.trans l)
      obtain ⟨rfl,rfl⟩ := pInj W e
      exact u v'
    · intro k
      by_cases m : ∃ x y z, i = pairN W (pairN W x y) z
      · obtain ⟨x,y,z,j⟩ := m
        exact .inr ⟨x,y,z,j,fun u => k ⟨x,y,z,j,u⟩⟩
      exact .inl m

theorem mapSet (hp : Matrix p) (hq : Matrix q) :
    Derives RCA0 (.imp (hyp p q) (coded (mapCode p q))) := by
  refine graphSet false ?_
    (bindP (i := 220) (x := 0) (bindP (i := 221) (x := 3) (testIP hp hq 220 221 (by decide))))
    (bindP (i := 220) (x := 0) (bindP (i := 221) (x := 3) (noIP hp hq 220 221))) ?_
  · simp [code,RMReduction.bind,witness,Formula.ex,Formula.conj,Formula.fs,imgFresh hp hq,sameCode]
  intro W r h s e
  obtain ⟨E',d⟩ := (sHyp W r hp hq).mp h
  let A : Data W := ⟨E',r,p,q,hp,hq,d⟩
  have m : Same A s := e
  have aux (D' : Data W) (u : Same D' s) :
      Complement W s (bind 220 0 (bind 221 3 (image D'.p D'.q 220 221)))
        (bind 220 0 (bind 221 3 (testI D'.p D'.q 220 221)))
        (bind 220 0 (bind 221 3 (noI D'.p D'.q 220 221))) := by
    simp (disch := first | decide | (simp (disch := decide) [u] <;> done)) only
      [Complement,sBind,sTestI D',sNoI D',sImg D',iff_self,and_self]
  exact aux A m

def yesOp (p q : Formula) (b : Bool) :=
  Formula.conj (if b then rat 220 else testI p q 220 220)
    (.conj (testI p q 221 221) (witness 252 (checked false b 220 221 252) (testI p q 252 222)))
def noOp (p q : Formula) (b : Bool) :=
  Formula.disj (if b then bind 3 220 (domain true 3).neg else noI p q 220 220)
    (.disj (noI p q 221 221) (witness 252 (checked false b 220 221 252) (noI p q 252 222)))
def args (a : Formula) := bind 220 0 (bind 221 7 (bind 222 3 a))
theorem argsP {a} (h : Pos a) : Pos (args a) := bindP (bindP (bindP h))
theorem yesOpP (hp : Matrix p) (hq : Matrix q) (b) : Pos (yesOp p q b) := by
  refine .both ?_ (.both (testIP hp hq _ _ (by decide)) (.ex _ (.both (checkedP ..)
    (testIP hp hq _ _ (by decide)))))
  cases b
  · exact testIP hp hq 220 220 (by decide)
  exact ratP _
theorem noOpP (hp : Matrix p) (hq : Matrix q) (b) : Pos (noOp p q b) := by
  refine .either ?_ (.either (noIP hp hq ..) (.ex _ (.both (checkedP ..) (noIP hp hq ..))))
  cases b
  · exact noIP hp hq 220 220
  exact bindP (.basic (.neg (unpackD (by decide) (minD _ _ _ (by decide)))))

theorem notOp {b : Bool} {x y z : N} :
    ((¬ (if b then Canon w true x else Img D x x)) ∨ ¬ Img D y y ∨
      ∃ u, Calc w b x y u ∧ ¬ Img D u z) ↔ ¬ OpV D b x y z := by
  constructor
  · rintro (h|h|⟨u,s,h⟩) ⟨a,d,v',t,k⟩
    · exact h a
    · exact h d
    · have e := calcUnique s t
      subst u
      exact h k
  · intro h
    apply or_iff_not_imp_left.mpr
    intro a
    apply or_iff_not_imp_left.mpr
    intro d
    obtain ⟨u,s⟩ := inputsV D (b := b) (x := x) (not_not.mp a) (not_not.mp d)
    exact ⟨u,s,fun k => h ⟨not_not.mp a,not_not.mp d,u,s,k⟩⟩

theorem opTests (b : Bool) (s : Env w) (a : Same D s) :
    Complement w s (operation D.p D.q b 220 221 222) (yesOp D.p D.q b) (noOp D.p D.q b) := by
  rw [Complement,sOpV D s a _ _ _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide),← notOp]
  cases b <;> simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [yesOp,noOp,witness,sEx,sAnd,sOr,sChecked,sTestI D,sNoI D,sRat,sBind,sNeg,sDomain,
     OpV,update_of_ne,update_self,Bool.false_eq_true,ite_false,ite_true,iff_self,and_self]

theorem opSet (hp : Matrix p) (hq : Matrix q) (b) :
    Derives RCA0 (.imp (hyp p q) (coded (opCode p q b))) := by
  refine graphSet true ?_ (argsP (yesOpP hp hq b)) (argsP (noOpP hp hq b)) ?_
  · cases b <;> simp only [code,RMReduction.bind,witness,Formula.ex,Formula.conj,Formula.fs,
      operation,carrier,Finset.mem_union,not_or,imgFresh hp hq,ite_true,ite_false,Bool.false_eq_true]
    all_goals repeat' apply And.intro
    all_goals decide
  intro W r h s e
  obtain ⟨E',d⟩ := (sHyp W r hp hq).mp h
  let A : Data W := ⟨E',r,p,q,hp,hq,d⟩
  have m : Same A s := e
  simp (disch := decide) only [Complement,args,sBind]
  exact opTests A b _ (by simp (disch := decide) [m])

/- Track one coordinate through a history of arbitrary internal length.
The optional alternative records the unique possible right-hand row. -/
def mark (allow : Bool) :=
  unpackBook 204 (if allow then .disj (freeAt 110 205) (.ex 207 (rule 110 205 207 206))
    else freeAt 110 205)
def Marked (allow : Bool) (x h t : N) :=
  Free w (state w x) h ∨ allow = true ∧ ∃ l, Has w (state w x) h l t
theorem markP (allow : Bool) : Pos (mark allow) := by
  have f : Pos (freeAt 110 205) := .basic (dl (by decide) (.neg (readD ..)))
  cases allow
  · exact bookP f
  exact bookP (.either f (.ex _ (.basic (ruleD _ _ _ _ (by decide)))))
theorem sMark (s : Env w) (allow : Bool) :
    S w s (mark allow) ↔ Marked allow (s 204) (s 205) (s 206) (w := w) := by
  cases allow <;> simp (disch := decide) [mark,sBook,sOr,sFree,sEx,sRule,bookHigh,Marked]

def Occurs (p : Formula) (n : N) := ∃ i, Pred w (params w D.r) p n i
def Selected (k t : N) :=
  (Occurs D D.p (H w (H w k)) ∧ t = V w D.e (L w k)) ∨
  (Occurs D D.q (H w (H w k)) ∧ t = V w D.e (L w (H w k)))
abbrev Trace (n x : N) := Hist w D.e (params w D.r) D.p D.q n x

theorem track {h t : N} {allow : Bool}
    (ok : ∀ k u, h = idx w D.e k → Selected D k u → allow = true ∧ u = t)
    {n x} (a : Trace D n x) : Marked (w := w) allow x h t := by
  obtain ⟨b,d,⟨f,j⟩,rfl⟩ := a
  refine along w (update (fun _ => h) 206 t) n b d (markP allow)
    (fun _ y => Marked (w := w) allow y h t) ?_ ?_ ?_
  · intros; simp [sMark]
  · rw [f]
    left
    have z : L w 0 = 0 := by simpa only [pairZero] using lp w 0 0
    intro i l
    exact ((w.nn i).not_gt (l.trans_eq z)).elim
  intro i l ih
  have tr : Trace D i (B b d i) := ⟨b,d,⟨f,fun a ha => j a (ha.trans l)⟩,rfl⟩
  rcases j i l with ⟨_,a⟩|⟨fr,⟨_,a⟩|⟨u,k,T',g,⟨_,a⟩|⟨_,c'⟩⟩⟩
  · rwa [← a]
  · rwa [← a]
  · rwa [← a]
  obtain ⟨m,_,_,_,ap⟩ := c'
  have sel : Selected D (H w i) u := by
    rcases k with ⟨⟨y,_,p'⟩,z⟩|⟨⟨y,_,q'⟩,z⟩
    · exact .inl ⟨⟨y,p'⟩,z⟩
    exact .inr ⟨⟨y,q'⟩,z⟩
  have low' : size w u ≤ idx w D.e (H w i) := by
    rcases sel with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (high w _ _ _).2.1
    exact (high w _ _ _).2.2
  have ext := extended w (histGood w tr) fr ⟨(facName w m).1,facNZ w m,g.1,low'⟩ ap
  by_cases eq : h = idx w D.e (H w i)
  · obtain ⟨en,et⟩ := ok _ _ eq sel
    exact .inr ⟨en,_,(ext.2 _ _ _).mpr (.inr ⟨eq,rfl,et.symm⟩)⟩
  rcases ih with free|⟨en,m',old⟩
  · left
    intro z hz e
    let r := state w (B b d (i+1))
    have has : Has w r h (r.factor z) (r.rhs z) := ⟨z,hz,e,rfl,rfl⟩
    rcases (ext.2 ..).mp has with old|add'
    · exact notFree w old free
    exact eq add'.1
  exact .inr ⟨en,m',(ext.2 ..).mpr (.inl old)⟩

theorem alwaysFree {h : N} (no : ∀ k u, h = idx w D.e k → ¬ Selected D k u)
    {n x} (a : Trace D n x) : Free w (state w x) h := by
  have f := track D (h := h) (t := 0) (allow := false)
    (fun k u l j => (no k u l j).elim) a
  simpa [Marked] using f

theorem selectedUnique {k t u} (a : Selected D k t) (b : Selected D k u) : t = u := by
  rcases a with ⟨p',rfl⟩|⟨q',rfl⟩ <;> rcases b with ⟨p'',rfl⟩|⟨q'',rfl⟩
  · rfl
  · exact (D.d _ p' q'').elim
  · exact (D.d _ p'' q').elim
  · rfl

theorem action {k t} (sel : Selected D k t) (nz : ¬ K D t) :
    ∃ n x l, Trace D n x ∧ Has w (state w x) (idx w D.e k) l t := by
  obtain ⟨m,seen⟩ : ∃ m, Seen w (params w D.r) D.p (H w (H w k)) (m+k+1) ∨
      Seen w (params w D.r) D.q (H w (H w k)) (m+k+1) := by
    have l (m : N) : m < m+k+1 := (ltNext w).mpr (by simpa using add_le_add_right (w.nn k) m)
    rcases sel with ⟨⟨m,h⟩,_⟩|⟨⟨m,h⟩,_⟩
    · exact ⟨m,.inl ⟨m,l m,h⟩⟩
    exact ⟨m,.inr ⟨m,l m,h⟩⟩
  let i := P w m k
  obtain ⟨y,b,d,⟨f,j⟩,rfl⟩ := histTotal w D.e D.r D.hp D.hq (i+1)
  have a : Trace D i (B b d i) := ⟨b,d,⟨f,fun z hz => j z (hz.trans ((ltNext w).mpr le_rfl))⟩,rfl⟩
  have a' : Trace D (i+1) (B b d (i+1)) := ⟨b,d,⟨f,j⟩,rfl⟩
  have tick := j i ((ltNext w).mpr le_rfl)
  simp only [Tick,clock,i,lp,hp] at tick
  rcases tick with ⟨nf',_⟩|⟨fr,⟨⟨p',q'⟩,_⟩|⟨u,s,T',g,⟨z,_⟩|⟨_,c'⟩⟩⟩
  · have inv := track D (h := idx w D.e k) (t := t) (allow := true)
      (fun k' u eq s => ⟨rfl,selectedUnique D ((idxInj w D.e eq) ▸ s) sel⟩) a
    obtain ⟨l,r⟩ := (inv.resolve_left nf').2
    exact ⟨_,_,l,a,r⟩
  · exact (seen.elim p' q').elim
  all_goals
    have su : Selected D k u := by
      rcases s with ⟨⟨v',_,p'⟩,e⟩|⟨⟨v',_,q'⟩,e⟩
      · exact .inl ⟨⟨v',p'⟩,e⟩
      exact .inr ⟨⟨v',q'⟩,e⟩
    have eq := selectedUnique D su sel
    subst u
  · subst T'
    exact (nz ⟨_,_,a,g⟩).elim
  obtain ⟨l,_,_,_,ap⟩ := c'
  obtain ⟨cnt,_,_,_,e1,e2,e3⟩ := ap.1
  exact ⟨_,_,_,a',_,(ltNext w).mpr le_rfl |>.trans_eq cnt.symm,e1,e2,e3⟩

theorem fromStage {n x u v' z} (tr : Trace D n x)
    (a : NF w (state w x) u z) (b : NF w (state w x) v' z) : Rel D u v' := by
  obtain ⟨t,f⟩ := diffExists a.1 b.1
  have g := histGood w tr
  obtain ⟨T',k⟩ := nfExists w (RMProtection.coded w x) g (x := t) f.1
  have s := nfSum w (RMProtection.coded w x) g f k b a
  have e : T' = 0 := cExt w s.1 (rowZero w) fun i =>
    add_right_cancel ((sumEq w s i).symm.trans (by simp))
  subst T'
  exact ⟨t,f,_,_,tr,k⟩

theorem toStage {u v'} (h : Rel D u v') :
    ∃ n x z, Trace D n x ∧ NF w (state w x) u z ∧ NF w (state w x) v' z := by
  obtain ⟨t,f,n,x,tr,k⟩ := h
  have g := histGood w tr
  obtain ⟨X,a⟩ := nfExists w (RMProtection.coded w x) g f.2.2.1
  obtain ⟨Y,b⟩ := nfExists w (RMProtection.coded w x) g f.2.1
  have s := nfSum w (RMProtection.coded w x) g f k b a
  have e : X = Y := cExt w s.2.2.1 s.2.1 fun i => by simp [sumEq w s]
  subst Y
  exact ⟨_,_,_,tr,a,b⟩

theorem freeBasis {h u : N} {R : Book w} (fr : Free w R h) (a : Basis w h u) :
    Reduced w R u := by
  refine ⟨a.1,fun i l => ?_⟩
  rw [← vC w a.1,a.2,ite_eq_right (fr i l).symm]
  rfl

theorem oneNZ : (1 : Scalar w) ≠ 0 := by
  intro e
  have f := (rOne w).eqv
  rw [e] at f
  change Eqv w (valF w true 0) _ at f
  simp [rawZero,Eqv,C] at f

theorem outsideSpan {k u X} (b : Basis w (idx w D.e k) u) (j : Img D u X)
    (np : ¬ Occurs D D.p (H w (H w k))) (nq : ¬ Occurs D D.q (H w (H w k)))
    {v'} (low' : size w v' ≤ idx w D.e k) (f : Img D v' X) : False := by
  obtain ⟨n,x,z,tr,a,d⟩ := toStage D (transR D j.1 (symR D f.1))
  have fr : Free w (state w x) (idx w D.e k) := by
    refine alwaysFree D ?_ tr
    intro i t e s
    have eq := idxInj w D.e e
    subst i
    exact s.elim (fun h => np h.1) (fun h => nq h.1)
  have e := nfFix w a (freeBasis fr b)
  subst z
  have l := (nfLow w (histGood w tr) d low').2
  exact oneNZ (w := w) (by simpa [b.2] using cOutside w l)

theorem mult {k t u X} (b : Basis w (idx w D.e k) u) (j : Img D u X)
    (sel : Selected D k t) :
    ∃ y, Img D t y ∧ (y ≠ 0 → ∃ l, Canon w true l ∧ l ≠ 0 ∧ OpV D true l y X) := by
  have row' : Row w t := by
    rcases sel with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact vRow w D.e _
  obtain ⟨y,f⟩ := existsImg D row'
  refine ⟨y,f,fun nz => ?_⟩
  obtain ⟨n,x,l,tr,r⟩ := action D sel (fun h => nz ((zeroImg D f).mpr h))
  have g := histGood w tr
  have v' := validOfHas w g r
  obtain ⟨z,s⟩ := calcExists w (p := true) (x := l) v'.1 row'
  obtain ⟨U',a⟩ := nfExists w (RMProtection.coded w x) g b.1
  have eq := fromStage D tr a (nfRule w (RMProtection.coded w x) g r b s a)
  exact ⟨l,v'.1,v'.2.1,(desc D s (X := l) rfl f).mp ((sameImg D eq _).mp j)⟩

theorem independentRows {u v' l m a b z Z'} (e : Basis w 0 u) (f : Basis w 1 v')
    (s : Scale w l u a) (t : Scale w m v' b) (j : Sum w a b z)
    (i : Img D z Z') (h : Z' = 0) : l = 0 ∧ m = 0 := by
  obtain ⟨n,x,tr,k⟩ := (zeroImg D i).mp h
  have small (o : N) (lo : o ≤ 1) : Free w (state w x) o := by
    refine alwaysFree D ?_ tr
    intro y _ eq _
    exact (high w _ _ _).1.not_ge (eq ▸ lo : idx w D.e y ≤ 1)
  have g := histGood w tr
  have c' := RMProtection.coded w x
  have r := fixedNF w c' g (freeBasis (small 0 zero_le_one) e)
  have r' := fixedNF w c' g (freeBasis (small 1 le_rfl) f)
  obtain ⟨A,p'⟩ := nfExists w c' g s.2.2.1
  obtain ⟨B',q'⟩ := nfExists w c' g t.2.2.1
  have sum := nfSum w c' g j p' q' k
  have eq (o) := sumEq w sum o
  have E (o) := scaleEq w (nfScale w c' g s r p') o
  have F (o) := scaleEq w (nfScale w c' g t r' q') o
  have l0 : scalar w l = 0 := by simpa [E,F,e.2,f.2] using (eq 0).symm
  have m0 : scalar w m = 0 := by simpa [E,F,e.2,f.2] using (eq 1).symm
  rw [← valScalar w (x := l) s.1,← valScalar w (x := m) t.1,l0,m0]
  exact ⟨rfl,rfl⟩

theorem independentSat : S w D.r (independent D.p D.q) := by
  have a : Same D D.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [independent,sBind,sImp,sEq,ev,ez,eo,witness,sEx,sAnd,sBasis,sAll,sCalc,sImg D,
      emptyRow,sNull,update_of_ne,update_self]
  intro h k
  rw [h,k]
  obtain ⟨u,e⟩ := basisExists w 0
  obtain ⟨v',f⟩ := basisExists w 1
  exact ⟨u,e,v',f,fun _ _ _ _ _ _ => independentRows D e f⟩

theorem sOccurs (s : Env w) (a : Same D s) (hp : Matrix p) :
    S w s (.ex 1 p) ↔ Occurs D p (s 0) := by
  have e := sPred w s hp (s 0)
  rw [update_eq_self] at e
  simp only [sEx,e,Occurs,show params w s = params w D.r from a]

theorem sMult (s : Env w) (a : Same D s) (x : Nat) (h : 220 < x) (l : x < 223) :
    S w s (multiple D.p D.q x) ↔
    ∃ y, Img D (s x) y ∧ (y ≠ 0 → ∃ m, Canon w true m ∧ m ≠ 0 ∧ OpV D true m y (s 225)) := by
  simp (disch := first | omega | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [multiple,witness,sEx,sAnd,sImg D,sImp,sNeg,emptyRow,sEq,ev,ez,sRat,sNull,sOpV D,
      update_of_ne,update_self,ne_eq]

theorem reqSat : S w D.r (requirements D.p D.q) := by
  have a : Same D D.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [requirements,sSplit,witness,sEx,sAnd,sList,vList w D.e,sAssign w _ D.e,sLow,sBasis,
      sImg D,sBind,sImp,sOccurs D _ _ D.hp,sOccurs D _ _ D.hq,sMult D,sNeg,sAll,
      update_of_ne,update_self]
  let k := D.r 220
  obtain ⟨u,b⟩ := basisExists w (idx w D.e k)
  obtain ⟨X,j⟩ := existsImg D b.1
  refine ⟨_,rfl,_,rfl,_,rfl,⟨vRow w D.e _,(high w _ _ _).2.1⟩,
    ⟨vRow w D.e _,(high w _ _ _).2.2⟩,u,b,X,j,?_,?_,?_⟩
  · exact fun h => mult D b j (.inl ⟨h,rfl⟩)
  · exact fun h => mult D b j (.inr ⟨h,rfl⟩)
  exact fun h _ l => outsideSpan D b j h.1 h.2 l.2

theorem addSat : S w D.r (addLaws D.p D.q) := by
  have a : Same D D.r := rfl
  simp (disch := first | decide | assumption | (simp (disch := decide) only [sameUp]; assumption)) only
    [addLaws,sAnd,sImp,emptyRow,sEq,ez,ev,carrier,sImg D,sOpV D,sEx,update_self,update_of_ne]
  refine ⟨?_,?_,?_⟩
  · intro e
    rw [e]
    have z : Img D 0 0 := ⟨reflR D (rowZero w),fun i l => ((w.nn i).not_gt l).elim⟩
    refine ⟨z,fun h => ?_⟩
    have r := imgRow D h
    obtain ⟨t,f⟩ := calcExists w (p := true) (x := (-1 : Scalar w).val) (-1 : Scalar w).property r
    obtain ⟨u,j⟩ := existsImg D f.2.2.1
    have s : Sum w (D.r 220) t 0 := by
      refine ⟨r,f.2.2.1,rowZero w,fun i => ?_⟩
      change _ = _ + c w t i
      simp [scaleEq w f,ofVal]
    exact ⟨⟨h,z,_,⟨r,rowZero w,r,fun i => by simp [applyQ]⟩,h⟩,u,
      (desc D s (X := D.r 220) h j).mp z⟩
  · rintro ⟨x,y,t,s,h⟩
    exact ⟨y,x,t,⟨s.2.1,s.1,s.2.2.1,fun i => by simp [applyQ,sumEq w s,add_comm]⟩,h⟩
  · rintro ⟨x,y,t,s,h⟩ ⟨_,z,u,l,j⟩ g
    obtain ⟨v',m⟩ := calcExists w (p := false) (x := t) s.2.2.1 l.2.1
    have f := (desc D m (X := D.r 223) h z).mpr g
    have k : Sum w (D.r 220) u v' := by
      refine ⟨s.1,l.2.2.1,m.2.2.1,fun i => ?_⟩
      simp [applyQ,sumEq w s,sumEq w l,sumEq w m,add_assoc]
    exact (desc D k (X := D.r 220) x j).mp f

theorem scalarSat : S w D.r (scalarLaws D.p D.q) := by
  have a : Same D D.r := rfl
  simp (disch := first | decide | assumption) only
    [scalarLaws,sAnd,sImp,sUnit,carrier,sImg D,sOpV D,sRat]
  refine ⟨?_,?_,?_⟩
  · intro e h
    rw [e]
    have r := imgRow D h
    have c' := (1 : Scalar w).property
    exact ⟨c',h,_,⟨c',r,r,fun i => by simp [applyQ,ofVal]⟩,h⟩
  · rintro ⟨_,_,t,s,h⟩ ⟨_,_,u,l,j⟩ ⟨_,_,v',m,k⟩ g
    obtain ⟨z,f⟩ := calcExists w (p := true) (x := D.r 13) l.1 s.2.2.1
    have eq := (desc D f (X := D.r 13) rfl h).mpr g
    have n : Sum w u v' z := by
      refine ⟨l.2.2.1,m.2.2.1,f.2.2.1,fun i => ?_⟩
      simp [applyQ,scaleEq w f,scaleEq w l,scaleEq w m,sumEq w s,mul_add]
    exact (desc D n (X := D.r 223) j k).mp eq
  intro l m
  rw [sOp _ _ true l m,sOp _ _ false l m]
  constructor
  · rintro e ⟨_,_,t,s,h⟩ ⟨_,_,u,f,j⟩
    have n : Scale w (D.r 13) t u := by
      refine ⟨l,s.2.2.1,f.2.2.1,fun i => ?_⟩
      simp [applyQ,scaleEq w f,scaleEq w s,e,ofVal,mul_assoc]
    exact (desc D n (X := D.r 13) rfl h).mp j
  · rintro e ⟨_,_,t,s,h⟩ ⟨_,_,u,f,j⟩ ⟨_,_,v',g,k⟩
    have n : Sum w t u v' := by
      refine ⟨s.2.2.1,f.2.2.1,g.2.2.1,fun i => ?_⟩
      simp [applyQ,scaleEq w g,scaleEq w f,scaleEq w s,e,ofVal,add_mul]
    exact (desc D n (X := D.r 223) h j).mp k

theorem quotient : Expected := by
  refine ⟨RMArithmetic.arithmetic,blocks,locations,locationGraph,RMProtection.kernel,?_⟩
  intro p q hp hq
  exact ⟨mapSet hp hq,carrierSet hp hq,fun b => ⟨opSet hp hq b,
    underHyp hp hq (fun p q => functional p q b) (fun d => funcSat d b),
    underHyp hp hq (fun p q => descends p q b) (fun d => descSat d b)⟩,
    underHyp hp hq projection projectionSat,underHyp hp hq addLaws addSat,
    underHyp hp hq scalarLaws scalarSat,underHyp hp hq independent independentSat,
    underHyp hp hq requirements reqSat⟩

end
end PC2D1.FND05.D03_08
