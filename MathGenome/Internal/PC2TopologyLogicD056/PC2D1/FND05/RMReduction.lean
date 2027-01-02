import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMArithmetic

namespace PC2D1.FND05.RMReduction
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic Function
open D03 hiding unchanged
open Arithmetic (zero succ add)
open RMVector (sameCode witness row lengthIs coordinate supportBelow generator rowOperation rationalOp)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num
local notation "B" => RMGraphs.entry w

def size (x : N) := (decode w x).choose
def dividend (x : N) := (decode w x).choose_spec.choose
def stride (x : N) := (decode w x).choose_spec.choose_spec.choose
theorem packed (x : N) : Pack w false (size w x) (dividend w x) (stride w x) x :=
  (decode w x).choose_spec.choose_spec.choose_spec.2
def digitAt (x i : N) := B (dividend w x) (stride w x) i
def coeff (x i : N) := if i < size w x then digitAt w x i else 0
def Row (x : N) := ∀ i, i < size w x →
  Canon w true (digitAt w x i) ∧ (i+1 = size w x → digitAt w x i ≠ 0)

theorem sizeZero : size w 0 = 0 :=
  le_antisymm (decode w 0).choose_spec.choose_spec.choose_spec.1 (w.nn _)
theorem empty {x : N} (h : size w x = 0) : x = 0 := by
  obtain ⟨s,q,_,e,k⟩ := packed w x
  rw [h] at k
  exact e.trans k.symm
theorem outside {x i : N} (h : size w x ≤ i) : coeff w x i = 0 := ite_eq_right h.not_gt
theorem last {x h : N} (a : Row w x) (e : size w x = h+1) : coeff w x h ≠ 0 := by
  have l : h < size w x := e.symm ▸ (ltNext w).mpr le_rfl
  rw [coeff, ite_eq_left l]
  exact (a _ l).2 e.symm
theorem short {x k : N} (a : Row w x) (f : ∀ i, k ≤ i → coeff w x i = 0) :
    size w x ≤ k := by
  rcases splitN w (size w x) with h|⟨i,h⟩
  · rw [h]; exact w.nn _
  exact le_of_not_gt fun l => last w a h (f i ((ltNext w).mp (l.trans_eq h)))
theorem rowExt {x y : N} (a : Row w x) (b : Row w y)
    (f : ∀ i, coeff w x i = coeff w y i) : x = y := by
  have e := le_antisymm (short w a fun i h => (f i).trans (outside w h))
    (short w b fun i h => (f i).symm.trans (outside w h))
  have p := packed w y
  rw [← e] at p
  apply (eqPack w (packed w x) p).mpr
  intro i hi
  simpa only [coeff,← e,ite_eq_left hi,digitAt] using f i

theorem pairZero : P w 0 0 = 0 := by simp [P]
theorem rawZero : valF w true 0 = (⟨0,0,1⟩ : F N) := by
  have l : L w 0 = 0 := by simpa only [pairZero] using lp w 0 0
  have h : H w 0 = 0 := by simpa only [pairZero] using hp w 0 0
  simp [valF,l,h,digit]
theorem zeroName : Name w true 0 ⟨0,0,1⟩ :=
  ⟨fun j l => ((w.nn j).not_gt l).elim, by rw [rawZero]; rfl⟩
theorem sZero (r : Env w) (i : Nat) (h : i < 30) :
    S w r (names true i Z) ↔ r i = 0 := by
  have m : S w r (names true i Z) ↔ Name w true (r i) ⟨0,0,1⟩ := by
    simp only [names,sUnpack _ _ i 30 _ h,sAnd,sMin _ _ true i (by omega),sEqF]
    simp [raw,digit,Name,Canon,valF,Z,natF,evalF,show i ≠ 30 by omega,show i ≠ 31 by omega,
      show i ≠ 32 by omega,show i ≠ 33 by omega]
  rw [m]
  exact ⟨uniqueName w true zero_lt_one (zeroName w),fun e => e.symm ▸ zeroName w⟩

theorem sLen (r : Env w) (x n : Nat) (hx : x < 16) (hn : n < 17) :
    S w r (lengthIs x n) ↔ r n = size w (r x) := by
  simp only [lengthIs,sEx,sPack _ _ false n 17 18 x (by omega) (by decide) (by decide) (by omega),
    update_self,update_of_ne (show x ≠ 17 by omega),update_of_ne (show x ≠ 18 by omega),
    update_of_ne (show n ≠ 17 by omega),update_of_ne (show n ≠ 18 by omega),
    update_of_ne (show 17 ≠ 18 by decide)]
  exact ⟨fun ⟨_,_,p⟩ => lenEq w p (packed ..),fun e => ⟨_,_,e.symm ▸ packed w (r x)⟩⟩

theorem sEntry (r : Env w) (x i a : Nat) (hx : x < 16) (hi : i < 16) (ha : a < 16) :
    S w r (RMVector.entry x i a) ↔ (r i) < size w (r x) ∧ r a = digitAt w (r x) (r i) := by
  simp [RMVector.entry,sEx,sAnd,sLt,sRead,
    sPack _ _ false 16 17 18 x (by decide) (by decide) (by decide) (by omega),
    show x ≠ 16 by omega,show x ≠ 17 by omega,show x ≠ 18 by omega,
    show i ≠ 16 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega,
    show a ≠ 16 by omega,show a ≠ 17 by omega,show a ≠ 18 by omega]
  constructor
  · rintro ⟨n,b,d,p,l,e⟩
    exact ⟨l.trans_eq (lenEq w p (packed ..)),e.trans (dataEq w p (packed ..) _ l)⟩
  · exact fun ⟨l,e⟩ => ⟨_,_,_,packed ..,l,e⟩

theorem sCoord (r : Env w) (x i a : Nat) (hx : x < 16) (hi : i < 16) (ha : a < 16) :
    S w r (coordinate x i a) ↔ r a = coeff w (r x) (r i) := by
  simp [coordinate,witness,sOr,sEntry _ _ x i a hx hi ha,sEx,sAnd,
    sLen _ _ x 16 hx (by decide),sLe,sZero _ _ a (by omega),
    show x ≠ 16 by omega,show i ≠ 16 by omega,show a ≠ 16 by omega,coeff]
  split <;> rename_i h
  · simp [h,h.not_ge]
  · simp [h,le_of_not_gt h]

theorem sRow (r : Env w) (x : Nat) (hx : x < 9) : S w r (row x) ↔ Row w (r x) := by
  simp [row,witness,sEx,sAnd,sLen _ _ x 9 (by omega) (by decide),sLoop _ _ 10 9 _ (by decide),
    sEntry _ _ x 10 11 (by omega) (by decide) (by decide),sDomain _ _ true 11 (by decide),
    sImp,sEq,sNeg,sZero _ _ 11 (by decide),show x ≠ 9 by omega,show x ≠ 10 by omega,
    show x ≠ 11 by omega,Row]
  exact ⟨fun h i l => (h i l).2,fun h i l => ⟨l,h i l⟩⟩

theorem sBind (r : Env w) (i x : Nat) (a : Formula) (h : x ≠ i) :
    S w r (bind i x a) ↔ S w (update r i (r x)) a := by
  simp [bind,witness,sameCode,sEx,sAnd,sEq,h]

theorem sVec (r : Env w) (x : Nat) (h : 5 < x) : S w r (vec x) ↔ Row w (r x) := by
  simp [vec,sBind _ _ 3 x _ (by omega),sRow _ _ 3 (by decide)]
theorem sRat (r : Env w) (x : Nat) (h : 5 < x) : S w r (rat x) ↔ Canon w true (r x) := by
  simp [rat,sBind _ _ 3 x _ (by omega),sDomain _ _ true 3 (by decide)]
theorem sNull (r : Env w) (x : Nat) (h : 5 < x) : S w r (nullQ x) ↔ r x = 0 := by
  simp [nullQ,sBind _ _ 3 x _ (by omega),sZero _ _ 3 (by decide)]
theorem sLow (r : Env w) (x i : Nat) (hx : 5 < x) (hi : 5 < i) :
    S w r (low x i) ↔ Row w (r x) ∧ size w (r x) ≤ r i := by
  simp [low,sBind _ _ 3 x _ (by omega),sBind _ _ 4 i _ (by omega),supportBelow,
    sAnd,sRow _ _ 3 (by decide),witness,sEx,sLen _ _ 3 9 (by decide) (by decide),
    sLe,show i ≠ 3 by omega]
theorem sAt (r : Env w) (x i a : Nat) (hx : 5 < x) (hi : 5 < i) (ha : 5 < a) :
    S w r (atQ x i a) ↔ r a = coeff w (r x) (r i) := by
  simp [atQ,sBind _ _ 3 x _ (by omega),sBind _ _ 4 i _ (by omega),sBind _ _ 5 a _ (by omega),
    sCoord _ _ 3 4 5 (by decide) (by decide) (by decide),show i ≠ 3 by omega,
    show a ≠ 3 by omega,show a ≠ 4 by omega]

abbrev Scalar := {x : N // Canon w true x}
def rawQ (x : Scalar w) := valF w true x.val
theorem positive (x : Scalar w) : 0 < (rawQ w x).d := den ..
def nameOf (x : F N) (h : 0 < x.d) : Scalar w :=
  let t := (nameTot w true x h (by simp)).1
  ⟨t.choose,t.choose_spec.1⟩
theorem represented (x : F N) (h : 0 < x.d) : Eqv w (rawQ w (nameOf w x h)) x :=
  (nameTot w true x h (by simp)).1.choose_spec.2
instance : Zero (Scalar w) := ⟨⟨0,(zeroName w).1⟩⟩
instance : One (Scalar w) := ⟨nameOf w ⟨1,0,1⟩ zero_lt_one⟩
instance : Add (Scalar w) :=
  ⟨fun x y => nameOf w (A w (rawQ w x) (rawQ w y)) (mul_pos (positive ..) (positive ..))⟩
instance : Mul (Scalar w) :=
  ⟨fun x y => nameOf w (M w (rawQ w x) (rawQ w y)) (mul_pos (positive ..) (positive ..))⟩
def opposite (x : F N) : F N := ⟨x.n,x.p,x.d⟩
instance : Neg (Scalar w) :=
  ⟨fun x => nameOf w (opposite w (rawQ w x)) (positive ..)⟩

theorem scalarEq {x y : Scalar w} (e : Eqv w (rawQ w x) (rawQ w y)) : x = y :=
  Subtype.ext (uniqueName w true (positive w y) ⟨y.property,rfl⟩ ⟨x.property,e⟩)
theorem eqTrans {x y z : F N} (hx : 0 < x.d) (hy : 0 < y.d)
    (e : Eqv w x y) (f : Eqv w y z) : Eqv w x z := (transfer w hx hy e).1.mpr f
theorem eqSymm {x y : F N} (e : Eqv w x y) : Eqv w y x := Eq.symm e

structure Represents (x : Scalar w) (a : F N) : Prop where
  pos : 0 < a.d
  eqv : Eqv w (rawQ w x) a

variable {w} in
theorem Represents.eq {x y : Scalar w} {a b : F N}
    (p : Represents w x a) (q : Represents w y b) (e : Eqv w a b) : x = y :=
  scalarEq w (eqTrans w (positive ..) p.pos p.eqv (eqTrans w p.pos q.pos e (eqSymm w q.eqv)))
theorem rId (x : Scalar w) : Represents w x (rawQ w x) := ⟨positive ..,rfl⟩
theorem rZero : Represents w 0 ⟨0,0,1⟩ := ⟨zero_lt_one,(zeroName w).2⟩
theorem rOne : Represents w 1 ⟨1,0,1⟩ := ⟨zero_lt_one,represented ..⟩
theorem rNeg (x : Scalar w) : Represents w (-x) (opposite w (rawQ w x)) :=
  ⟨positive w x,represented ..⟩
theorem aSwap (x y : F N) : A w x y = A w y x := by unfold A; congr 1 <;> ring
theorem mSwap (x y : F N) : M w x y = M w y x := by unfold M; congr 1 <;> ring

variable {w} in
theorem Represents.plus {x y : Scalar w} {a b : F N}
    (p : Represents w x a) (q : Represents w y b) : Represents w (x+y) (A w a b) := by
  refine ⟨mul_pos p.pos q.pos,eqTrans w (positive ..) (show 0 < (A w (rawQ w x) (rawQ w y)).d from
    mul_pos (positive ..) (positive ..)) (represented ..) ?_⟩
  refine eqTrans w (mul_pos (positive ..) (positive ..))
    (show 0 < (A w a (rawQ w y)).d from mul_pos p.pos (positive ..))
    ((addRules w _ _ _ (positive ..)).2 p.eqv) ?_
  rw [aSwap w a,aSwap w a b]
  exact (addRules w _ _ _ p.pos).2 q.eqv

variable {w} in
theorem Represents.times {x y : Scalar w} {a b : F N}
    (p : Represents w x a) (q : Represents w y b) : Represents w (x*y) (M w a b) := by
  refine ⟨mul_pos p.pos q.pos,eqTrans w (positive ..) (show 0 < (M w (rawQ w x) (rawQ w y)).d from
    mul_pos (positive ..) (positive ..)) (represented ..) ?_⟩
  refine eqTrans w (mul_pos (positive ..) (positive ..))
    (show 0 < (M w a (rawQ w y)).d from mul_pos p.pos (positive ..))
    (mulRule w _ _ _ p.eqv) ?_
  rw [mSwap w a,mSwap w a b]
  exact mulRule w _ _ _ q.eqv

instance : CommRing (Scalar w) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := (((rId w x).plus (rId w y)).plus (rId w z)).eq ((rId w x).plus ((rId w y).plus (rId w z))) (by
    simp only [Eqv,C,A]; ring)
  add_comm x y := ((rId w x).plus (rId w y)).eq ((rId w y).plus (rId w x)) (by
    simp only [Eqv,C,A]; ring)
  add_zero x := ((rId w x).plus (rZero w)).eq (rId w x) (by
    simp only [Eqv,C,A]; ring)
  zero_add x := ((rZero w).plus (rId w x)).eq (rId w x) (by
    simp only [Eqv,C,A]; ring)
  neg_add_cancel x := ((rNeg w x).plus (rId w x)).eq (rZero w) (by
    simp only [Eqv,C,A, opposite]; ring)
  mul_assoc x y z := (((rId w x).times (rId w y)).times (rId w z)).eq ((rId w x).times ((rId w y).times (rId w z))) (by
    simp only [Eqv,C,M]; ring)
  mul_comm x y := ((rId w x).times (rId w y)).eq ((rId w y).times (rId w x)) (by
    simp only [Eqv,C,M]; ring)
  mul_zero x := ((rId w x).times (rZero w)).eq (rZero w) (by
    simp only [Eqv,C,M]; ring)
  zero_mul x := ((rZero w).times (rId w x)).eq (rZero w) (by
    simp only [Eqv,C,M]; ring)
  mul_one x := ((rId w x).times (rOne w)).eq (rId w x) (by
    simp only [Eqv,C,M]; ring)
  one_mul x := ((rOne w).times (rId w x)).eq (rId w x) (by
    simp only [Eqv,C,M]; ring)
  left_distrib x y z := ((rId w x).times ((rId w y).plus (rId w z))).eq (((rId w x).times (rId w y)).plus ((rId w x).times (rId w z))) (by
    simp only [Eqv,C,A, M]; ring)
  right_distrib x y z := (((rId w x).plus (rId w y)).times (rId w z)).eq (((rId w x).times (rId w z)).plus ((rId w y).times (rId w z))) (by
    simp only [Eqv,C,A, M]; ring)

theorem isZero (x : Scalar w) : x = 0 ↔ (rawQ w x).n = (rawQ w x).p := by
  constructor
  · rintro rfl
    change (valF w true 0).n = (valF w true 0).p
    rw [rawZero]
  · intro h
    exact (rId w x).eq (rZero w) (by simp [Eqv,C,h])

instance : NoZeroDivisors (Scalar w) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    have e := ((rId w x).times (rId w y)).eqv
    rw [h] at e
    change Eqv w (valF w true 0) _ at e
    rw [rawZero] at e
    simp only [Eqv,C,zero_mul,add_zero,zero_add,mul_one] at e
    rw [isZero,isZero]
    generalize rawQ w x = a, rawQ w y = b at *
    rcases lt_trichotomy a.n a.p with i|i|i <;> rcases lt_trichotomy b.n b.p with j|j|j
    all_goals try first | exact Or.inl i | exact Or.inr j
    · exact ((posMul w a b i j).ne e).elim
    · have k := posMul w a (opposite w b) i j
      simp only [M,opposite] at k e
      rw [add_comm,add_comm (a.p*b.n)] at k
      exact (k.ne e.symm).elim
    · have k := posMul w (opposite w a) b i j
      simp only [M,opposite] at k e
      exact (k.ne e.symm).elim
    · have k := posMul w (opposite w a) (opposite w b) i j
      simp only [M,opposite] at k e
      rw [add_comm,add_comm (a.n*b.n)] at k
      exact (k.ne e).elim

open Classical in
def scalar (x : N) : Scalar w := if h : Canon w true x then ⟨x,h⟩ else 0
theorem valScalar {x : N} (a : Canon w true x) : (scalar w x).val = x := by simp [scalar,a]
theorem ofVal (x : Scalar w) : scalar w x.val = x := Subtype.ext (valScalar w x.property)
@[simp] theorem scalarZero : scalar w 0 = 0 := ofVal w 0
def c (x i : N) := scalar w (coeff w x i)
theorem can {x : N} (a : Row w x) (i : N) : Canon w true (coeff w x i) := by
  unfold coeff
  split
  · exact (a _ ‹_›).1
  · exact (zeroName w).1
theorem vC {x : N} (a : Row w x) (i : N) : (c w x i).val = coeff w x i := valScalar w (can w a i)
theorem cExt {x y : N} (a : Row w x) (b : Row w y) (f : ∀ i, c w x i = c w y i) :
    x = y := rowExt w a b fun i => by rw [← vC w a,← vC w b,f]
theorem rowZero : Row w 0 := fun i l => ((w.nn i).not_gt (l.trans_eq (sizeZero w))).elim
theorem cOutside {x i : N} (h : size w x ≤ i) : c w x i = 0 := by rw [c,outside w h,scalarZero]
@[simp] theorem cZero (i : N) : c w 0 i = 0 := cOutside w (by rw [sizeZero]; exact w.nn _)
theorem nontrivialRow {x : N} (a : Row w x) (h : x ≠ 0) : ∃ i, c w x i ≠ 0 := by
  by_contra! b
  exact h (cExt w a (rowZero w) fun i => (b i).trans (cZero w i).symm)

theorem sNameAt (r : Env w) (i : Nat) (hi : i < 30) (t : R) :
    S w r (names true i t) ↔ Name w true (r i) (evalF w (put w r 30 (r i)) t) := by
  simp [names,sUnpack _ _ i 30 _ hi,sAnd,sMin _ _ true i (by omega),evalRaw,
    sEqF,Name,Canon,valF,put,show i ≠ 30 by omega,show i ≠ 31 by omega,
    show i ≠ 32 by omega,show i ≠ 33 by omega]
theorem named {x : Scalar w} {a : F N} (h : Represents w x a) (z : N) :
    Name w true z a ↔ z = x.val :=
  ⟨uniqueName w true h.pos ⟨x.property,h.eqv⟩,fun e => e.symm ▸ And.intro x.property h.eqv⟩
theorem sUnit (r : Env w) :
    S w r (names true 13 U) ↔ r 13 = (1 : Scalar w).val := by
  rw [sNameAt _ _ _ (by decide)]
  simp [U,natF,evalF,named w (rOne w)]

def applyQ (p : Bool) (x y : Scalar w) := if p then x*y else x+y
theorem sOp (r : Env w) (p : Bool) (x : Canon w true (r 13)) (y : Canon w true (r 14)) :
    S w r (rationalOp p 13 14 15) ↔
      r 15 = (applyQ w p (scalar w (r 13)) (scalar w (r 14))).val := by
  have a := rId w (scalar w (r 13))
  have b := rId w (scalar w (r 14))
  have d := named w (a.plus b) (r 15)
  have e := named w (a.times b) (r 15)
  simp only [rawQ,valScalar w x,valScalar w y,valF] at d e
  cases p <;> simp [rationalOp,sUnpack _ _ 13 50 _ (by decide),sUnpack _ _ 14 60 _ (by decide),
    sNameAt _ _ 15 (by decide),evA,evM,evalRaw,put,applyQ] <;> assumption

def Basis (h x : N) := Row w x ∧ ∀ i, c w x i = if i = h then 1 else 0
theorem sGen (r : Env w) : S w r generator ↔ Basis w (r 3) (r 5) := by
  simp [generator,sAnd,sRow _ _ 5 (by decide),sAll,witness,sEx,
    sCoord _ _ 5 12 13 (by decide) (by decide) (by decide),sImp,sNeg,sameCode,sEq,
    sUnit,sZero _ _ 13 (by decide),Basis]
  intro a
  apply forall_congr'
  intro i
  rw [← vC w a,← Subtype.val_inj]
  by_cases h : i = r 3 <;> simp [h]
  rfl

def Calc (p : Bool) (x y z : N) :=
  (if p then Canon w true x else Row w x) ∧ Row w y ∧ Row w z ∧
  ∀ i, c w z i = applyQ w p (if p then scalar w x else c w x i) (c w y i)

theorem sRowOp (r : Env w) (p : Bool) :
    S w r (rowOperation p) ↔ Calc w p (r 3) (r 4) (r 5) := by
  have m (a b d : N) (i : N) (ha : Canon w true a) (hb : Canon w true b)
      (hd : Canon w true d) :
      S w (update (update (update (update r 12 i) 13 a) 14 b) 15 d) (rationalOp p 13 14 15) ↔
        scalar w d = applyQ w p (scalar w a) (scalar w b) := by
    rw [sOp _ _ _ (by simpa using ha) (by simpa using hb)]
    simp [← Subtype.val_inj,valScalar w hd]
  cases p <;> simp [rowOperation,sAnd,sAll,witness,sEx,sDomain _ _ true 3 (by decide),
    sRow _ _ 3 (by decide),sRow _ _ 4 (by decide),sRow _ _ 5 (by decide),sameCode,sEq,
    sCoord _ _ 3 12 13 (by decide) (by decide) (by decide),
    sCoord _ _ 4 12 14 (by decide) (by decide) (by decide),
    sCoord _ _ 5 12 15 (by decide) (by decide) (by decide),Calc]
  · intro x y z
    exact forall_congr' fun i => m _ _ _ i (can w x i) (can w y i) (can w z i)
  · intro x y z
    exact forall_congr' fun i => m _ _ _ i x (can w y i) (can w z i)

theorem sCalc (r : Env w) (p : Bool) (x y z : Nat) (hx : 5 < x) (hy : 5 < y) (hz : 5 < z) :
    S w r (calcRow p x y z) ↔ Calc w p (r x) (r y) (r z) := by
  simp [calcRow,sBind _ _ 3 x _ (by omega),sBind _ _ 4 y _ (by omega),sBind _ _ 5 z _ (by omega),
    sRowOp,show y ≠ 3 by omega,show z ≠ 3 by omega,show z ≠ 4 by omega]
theorem sBasis (r : Env w) (h x : Nat) (hh : 5 < h) (hx : 5 < x) :
    S w r (basis h x) ↔ Basis w (r h) (r x) := by
  simp [basis,sBind _ _ 3 h _ (by omega),sBind _ _ 5 x _ (by omega),sGen,show x ≠ 3 by omega]

def Change (x h l t a y : N) := ∃ e u b d z, Basis w h e ∧ Calc w true a e u ∧
  Calc w true l t b ∧ Calc w true a b d ∧ Calc w false y u z ∧ Calc w false x d z

theorem changeEq {x h l t a y : N} (g : Change w x h l t a y) :
    Row w x ∧ Row w y ∧ Canon w true a ∧ Canon w true l ∧ Row w t ∧
    ∀ i, c w y i + scalar w a * (if i = h then 1 else 0) =
      c w x i + scalar w a * (scalar w l * c w t i) := by
  unfold Change Calc applyQ at g
  simp only [ite_true,Bool.false_eq_true,ite_false] at g
  obtain ⟨e,u,b,d,z,f,j,k,m,n,o⟩ := g
  refine ⟨o.1,n.1,j.1,k.1,k.2.1,fun i => ?_⟩
  have eq := (n.2.2.2 i).symm.trans (o.2.2.2 i)
  rw [j.2.2.2,f.2,m.2.2.2,k.2.2.2] at eq
  exact eq

theorem sChange (r : Env w) (x h l t a y : Nat) (hx : 74 < x) (hh : 74 < h)
    (hl : 74 < l) (ht : 74 < t) (ha : 74 < a) (hy : 74 < y) :
    S w r (changeBy x h l t a y) ↔ Change w (r x) (r h) (r l) (r t) (r a) (r y) := by
  simp (disch := omega) [changeBy,witness,sEx,sAnd,sBasis,sCalc,update_of_ne,
    Change,← exists_and_left]

def Replace (x h l t y : N) := Change w x h l t (coeff w x h) y
theorem sReplace (r : Env w) (x h l t y : Nat) (hx : 75 < x) (hh : 75 < h)
    (hl : 75 < l) (ht : 75 < t) (hy : 75 < y) :
    S w r (replaceAt x h l t y) ↔ Replace w (r x) (r h) (r l) (r t) (r y) := by
  simp (disch := omega) [replaceAt,witness,sEx,sAnd,sAt,sChange,update_of_ne,Replace]

theorem replacement {x h l t y : N} (f : Replace w x h l t y) (i : N) :
    c w y i = c w x i + c w x h * (scalar w l * c w t i) -
      c w x h * (if i = h then 1 else 0) :=
  eq_sub_iff_add_eq.mpr ((changeEq w f).2.2.2.2.2 i)

theorem stationary {x h l t y : N} (f : Replace w x h l t y) (a : c w x h = 0) : y = x := by
  apply cExt w (changeEq w f).2.1 (changeEq w f).1
  intro i
  simp [replacement w f i,a]

theorem uniqueKill {x h l m t : N} (a : x ≠ 0) (b : t ≠ 0)
    (f : Replace w x h l t 0) (g : Replace w x h m t 0) : l = m := by
  have d : c w x h ≠ 0 := fun e => a (stationary w f e).symm
  obtain ⟨i,k⟩ := nontrivialRow w (changeEq w f).2.2.2.2.1 b
  have j := (replacement w f i).symm.trans (replacement w g i)
  have z := add_left_cancel (sub_left_inj.mp j)
  have eq := mul_right_cancel₀ k (mul_left_cancel₀ d z)
  rw [← valScalar w (changeEq w f).2.2.2.1,← valScalar w (changeEq w g).2.2.2.1,eq]

/-- Local uniqueness in normal coordinates, independent of how they were obtained. -/
theorem replacementUnique : Derives RCA0
    (.imp (emptyRow 100).neg (.imp (emptyRow 104).neg (.imp (emptyRow 106)
      (.imp (replaceAt 100 102 103 104 106) (.imp (replaceAt 100 102 108 104 106)
        (sameCode 103 108)))))) := by
  apply prove
  intro W r
  simp (disch := decide) [sImp,sNeg,emptyRow,sEq,sameCode,sReplace]
  intro a b e f g
  rw [e] at f g
  exact uniqueKill W a b f g

structure Book where
  count : N
  left : N → N
  factor : N → N
  rhs : N → N

def book (r : Env w) (n : Nat) : Book w :=
  ⟨r n,B (r (n+1)) (r (n+2)),B (r (n+3)) (r (n+4)),B (r (n+5)) (r (n+6))⟩
def ValidRule (h l t : N) := Canon w true l ∧ l ≠ 0 ∧ Row w t ∧ size w t ≤ h
def Good (R : Book w) := ∀ i, i < R.count →
  ValidRule w (R.left i) (R.factor i) (R.rhs i) ∧ ∀ j, j < i → R.left i ≠ R.left j
def Has (R : Book w) (h l t : N) :=
  ∃ i, i < R.count ∧ h = R.left i ∧ l = R.factor i ∧ t = R.rhs i
def Free (R : Book w) (h : N) := ∀ i, i < R.count → h ≠ R.left i
def Reduced (R : Book w) (x : N) :=
  Row w x ∧ ∀ i, i < R.count → coeff w x (R.left i) = 0
def StepAt (R : Book w) (h x y : N) :=
  (Free w R h ∧ x = y) ∨ ∃ l t, Has w R h l t ∧ Replace w x h l t y
def Transition (R : Book w) (n i x y : N) := ∃ h, i+h+1 = n ∧ StepAt w R h x y
def NF (R : Book w) (x y : N) :=
  Row w x ∧ ∃ b d, x = B b d 0 ∧
    (∀ i, i < size w x → Transition w R (size w x) i (B b d i) (B b d (i+1))) ∧
    y = B b d (size w x)

theorem sValidRule (r : Env w) (h l t : Nat) (hh : 5 < h) (hl : 5 < l) (ht : 5 < t) :
    S w r (admissible h l t) ↔ ValidRule w (r h) (r l) (r t) := by
  simp (disch := omega) [admissible,sAnd,sNeg,sRat,sNull,sLow,ValidRule]
theorem sRules (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (rules n) ↔ Good w (book w r n) := by
  simp (disch := omega) [rules,dataAt,cell,sLoop,sEx,sAnd,sNeg,sRead,sValidRule,
    update_of_ne,Good,book]
theorem sReduced (r : Env w) (n x : Nat) (hn : 99 < n) (hx : 99 < x) :
    S w r (reduced n x) ↔ Reduced w (book w r n) (r x) := by
  simp (disch := omega) [reduced,witness,cell,sVec,sAnd,sLoop,sEx,sRead,sAt,sNull,
    update_of_ne,Reduced,book]
theorem sFree (r : Env w) (n h : Nat) (hn : 99 < n) (hh : 76 < h) :
    S w r (freeAt n h) ↔ Free w (book w r n) (r h) := by
  simp (disch := omega) [freeAt,cell,sLoop,sNeg,sRead,update_of_ne,Free,book]
theorem sRule (r : Env w) (n h l t : Nat) (hn : 99 < n) (hh : 76 < h) (hl : 76 < l) (ht : 76 < t) :
    S w r (rule n h l t) ↔ Has w (book w r n) (r h) (r l) (r t) := by
  change S w r (.ex 76 (.conj (lt (v 76) (v n)) (dataAt n 76 h l t))) ↔ _
  simp (disch := omega) [dataAt,cell,sEx,sAnd,sRead,sLt,update_of_ne,Has,book]
theorem bookUpdate (r : Env w) (n i : Nat) (u : N) (h : i < n) :
    book w (update r i u) n = book w r n := by
  simp (disch := omega) [book,update_of_ne]
theorem sStepAt (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (step n 91 88 90) ↔ StepAt w (book w r n) (r 91) (r 88) (r 90) := by
  simp (disch := omega) [step,sOr,sAnd,sFree,sameCode,sEq,sEx,sRule,sReplace,bookUpdate,StepAt]
theorem sTransition (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (transition true n) ↔ Transition w (book w r n) (r 85) (r 89)
      (B (r 86) (r 87) (r 89)) (B (r 86) (r 87) (r 89+1)) := by
  simp (disch := omega) [transition,witness,sEx,sAnd,sRead,sEq,ea,sStepAt,bookUpdate,Transition]
theorem sLength (r : Env w) (x : Nat) (hx : 99 < x) :
    S w r (len x 85) ↔ r 85 = size w (r x) := by
  simp (disch := omega) [len,sBind,sLen,update_of_ne]
theorem sNF (r : Env w) (n x y : Nat) (hn : 99 < n) (hx : 99 < x) (hy : 99 < y) :
    S w r (nf n x y) ↔ NF w (book w r n) (r x) (r y) := by
  simp (disch := omega) [nf,sAnd,sVec,path,sEx,sLength,sLoop,sTransition,sRead,
    bookUpdate,update_of_ne,NF]

theorem lenP (x n : Nat) : Pos (lengthIs x n) := .ex _ (.ex _ (packP ..))
theorem entryP (x i a : Nat) : Pos (RMVector.entry x i a) :=
  .ex _ (.ex _ (.ex _ (.both (packP ..) (.both (.basic (.cmp true ..)) (.basic (readD ..))))))
theorem coordP (x i : Nat) : Pos (coordinate x i 5) :=
  .either (entryP ..) (.ex _ (.both (lenP ..) (.both (.basic (.cmp false ..))
    (.basic (unpackD (by decide : 5 < 30) (dc (minD _ _ _ (by decide)) (.equal ..)))))))
theorem rowP (x : Nat) : Pos (row x) :=
  .ex _ (.both (lenP ..) (.loop _ _ (by decide) (.ex _ (.both (entryP ..)
    (.basic (dc (unpackD (by decide : 11 < 30) (minD _ _ _ (by decide)))
      (.imp (.equal ..) (.neg (unpackD (by decide : 11 < 30)
        (dc (minD _ _ _ (by decide)) (.equal ..)))))))))))
theorem bindP {i x a} (p : Pos a) : Pos (bind i x a) :=
  .ex _ (.both (.basic (.equal ..)) p)
theorem vecP (x : Nat) : Pos (vec x) := bindP (rowP _)
theorem lowP (x i : Nat) : Pos (low x i) := bindP (bindP
  (.both (rowP _) (.ex _ (.both (lenP ..) (.basic (.cmp false ..))))))
theorem atP (x i a : Nat) : Pos (atQ x i a) := bindP (bindP (bindP (coordP ..)))

/-- Internal induction along an existing beta record. Slots 200 through
203 are time, end time, dividend and stride. Slot 204 is current state. -/
theorem along (r : Env w) (n b d : N) {f : Formula} (p : Pos f) (I : N → N → Prop)
    (e : ∀ i x, S w (update (update (update (update (update r 201 n) 202 b)
      203 d) 200 i) 204 x) f ↔ I i x)
    (a : I 0 (B b d 0))
    (j : ∀ i, i < n → I i (B b d i) → I (i+1) (B b d (i+1))) :
    I n (B b d n) := by
  let u := update (update (update r 201 n) 202 b) 203 d
  let g := Formula.disj (lt (v 201) (v 200))
    (witness 204 (read (v 202) (v 203) (v 200) (v 204)) f)
  have q : Pos g := .either (.basic (.cmp true ..)) (.ex _ (.both (.basic (readD ..)) p))
  suffices n < n ∨ I n (B b d n) from this.resolve_left (lt_irrefl n)
  refine ind w u 200 q (fun i => n < i ∨ I i (B b d i)) ?_ (Or.inr a) ?_ n
  · intro i
    simp [g,u,sOr,sLt,witness,sEx,sAnd,sRead,e]
  · intro i h
    by_cases l : i < n
    · exact Or.inr (j i l (h.resolve_left l.asymm))
    · exact Or.inl ((ltNext w).mpr (le_of_not_gt l))

theorem validOfHas {R : Book w} {h l t} (g : Good w R) (a : Has w R h l t) :
    ValidRule w h l t := by
  obtain ⟨i,k,rfl,rfl,rfl⟩ := a
  exact (g i k).1

theorem stepLow {R : Book w} {x h y k} (g : Good w R) (f : StepAt w R h x y)
    (a : Row w x ∧ size w x ≤ k) : Row w y ∧ size w y ≤ k := by
  rcases f with ⟨_,rfl⟩|⟨l,t,u,v'⟩
  · exact a
  rcases le_or_gt k h with j|j
  · rwa [stationary w v' (cOutside w (a.2.trans j))]
  have b := (changeEq w v').2.1
  refine ⟨b,short w b fun i hi => ?_⟩
  have l' := j.trans_le hi
  rw [← vC w b,replacement w v',cOutside w (a.2.trans hi),
    cOutside w ((validOfHas w g u).2.2.2.trans l'.le)]
  simp [l'.ne']
  rfl

theorem nfLow {R : Book w} {x y k} (g : Good w R) (f : NF w R x y)
    (a : size w x ≤ k) : Row w y ∧ size w y ≤ k := by
  obtain ⟨b',b,d,e,t,rfl⟩ := f
  refine along w (fun _ => k) _ _ _ (lowP 204 205)
    (fun _ z => Row w z ∧ size w z ≤ k) ?_ (by rw [← e]; exact ⟨b',a⟩) ?_
  · intro i z; simp [sLow _ _ 204 205 (by decide) (by decide)]
  · intro i l p
    obtain ⟨_,_,u⟩ := t i l
    exact stepLow w g u p

theorem nfFix {R : Book w} {x y} (f : NF w R x y) (a : Reduced w R x) : x = y := by
  obtain ⟨_,b,d,e,t,rfl⟩ := f
  refine along w (fun _ => x) _ _ _ (f := sameCode 205 204) (.basic (.equal ..))
    (fun _ z => x = z) ?_ e ?_
  · intro i z; simp [sameCode,sEq]
  · intro i l p
    obtain ⟨h,_,u⟩ := t i l
    rw [← p] at u
    rcases u with ⟨_,q⟩|⟨_,_,⟨m,j,rfl,_,_⟩,q⟩
    · exact q
    · exact (stationary w q (by rw [c,a.2 m j,scalarZero])).symm

theorem stepCleared {R : Book w} {x y h k} (g : Good w R) (f : StepAt w R h x y)
    (a : ¬ Free w R k) (b : h ≤ k) (d : h < k → coeff w x k = 0) :
    coeff w y k = 0 := by
  rcases f with ⟨j,rfl⟩|⟨l,t,m,u⟩
  · exact d (lt_of_le_of_ne b (fun e => a (e ▸ j)))
  rw [← vC w (changeEq w u).2.1,replacement w u,
    cOutside w ((validOfHas w g m).2.2.2.trans b)]
  rcases b.lt_or_eq with e|rfl
  · simp [e.ne',c,d e]; rfl
  · simp; rfl

theorem nfCleared {R : Book w} {x y k} (g : Good w R) (f : NF w R x y)
    (a : ¬ Free w R k) : coeff w y k = 0 := by
  obtain ⟨_,b,d,e,t,rfl⟩ := f
  let p := Formula.disj (lt (add (v 200) (v 205)) (v 201))
    (witness 206 (atQ 204 205 206) (.equal (v 206) zero))
  have q : Pos p := .either (.basic (.cmp true ..)) (.ex _ (.both (atP ..) (.basic (.equal ..))))
  have j : size w x ≤ size w x + k := le_add_of_nonneg_right (w.nn _)
  suffices size w x + k < size w x ∨ coeff w (B b d (size w x)) k = 0 from this.resolve_left j.not_gt
  refine along w (fun _ => k) _ _ _ q
    (fun i z => i+k < size w x ∨ coeff w z k = 0) ?_ ?_ ?_
  · intro i z
    simp [p,sOr,sLt,ea,witness,sEx,sAnd,sAt _ _ 204 205 206 (by decide) (by decide) (by decide),sEq]
  · rw [zero_add,← e]
    exact (lt_or_ge k (size w x)).imp_right (outside w)
  · intro i l u
    obtain ⟨h,v',m⟩ := t i l
    rw [← v',add_right_comm,add_lt_add_iff_right,add_lt_add_iff_left]
    rcases lt_or_ge k h with j'|j'
    · exact Or.inl j'
    refine Or.inr (stepCleared w g m a j' fun hk => u.resolve_left ?_)
    rw [← v']
    exact ((w.discrete ..).mpr (add_lt_add_right hk i)).not_gt

theorem nfReduced {R : Book w} {x y} (g : Good w R) (f : NF w R x y) : Reduced w R y :=
  ⟨(nfLow w g f le_rfl).1,fun i l => nfCleared w g f fun p => p i l rfl⟩

theorem normal : Expected.normal := by
  apply prove
  intro W r
  simp (disch := decide) [sImp,sAnd,sRules,sNF,sReduced,sameCode,sEq,sLow]
  intro g f
  exact ⟨nfReduced W g f,nfFix W f,fun _ l => nfLow W g f l⟩

/- Trim a computed finite table. The induction witness is zero or
one plus the last nonzero position in the prefix examined. -/
def cutTest :=
  Formula.ex 3 (.conj (le (v 3) (v 0))
    (.conj (.disj (.equal (v 3) zero)
      (.ex 4 (.conj (.equal (succ (v 4)) (v 3)) (read (v 1) (v 2) (v 4) zero).neg)))
      (boundedAll true 4 (v 0) (.imp (le (v 3) (v 4)) (read (v 1) (v 2) (v 4) zero)))))
theorem trim (b d n : N) : ∃ k, k ≤ n ∧ (k = 0 ∨ ∃ i, i+1 = k ∧ B b d i ≠ 0) ∧
    ∀ i, i < n → k ≤ i → B b d i = 0 := by
  let r : Env w := update (fun _ => b) 2 d
  have p : Pos cutTest := .ex _ (.both (.basic (.cmp false ..)) (.both
    (.either (.basic (.equal ..)) (.ex _ (.both (.basic (.equal ..)) (.basic (.neg (readD ..))))))
    (.basic (dl (by decide) (.imp (.cmp false ..) (readD ..))))))
  refine ind w r 0 p (fun m => ∃ k, k ≤ m ∧ (k = 0 ∨ ∃ i, i+1 = k ∧ B b d i ≠ 0) ∧
    ∀ i, i < m → k ≤ i → B b d i = 0) ?_
    ⟨0,le_rfl,Or.inl rfl,fun i l => ((w.nn i).not_gt l).elim⟩ ?_ n
  · intro i
    simp [r,cutTest,sEx,sAnd,sLe,sOr,sEq,sRead,sNeg,sLoop _ _ 4 0 _ (by decide),sImp,
      @eq_comm _ (0 : N)]
  · rintro i ⟨k,l,a,t⟩
    by_cases e : B b d i = 0
    · refine ⟨k,(ltNext w).mpr l |>.le,a,fun j h m => ?_⟩
      rcases below w h with h|rfl
      · exact t j h m
      · exact e
    · exact ⟨i+1,le_rfl,Or.inr ⟨i,rfl,e⟩,fun _ h m => (h.not_ge m).elim⟩

theorem buildRow (r : Env w) {f : Formula} (p : Pos f) (g : N → Scalar w)
    (e : ∀ n b d i y, S w (update (update (update (update (update r 11 n) 12 b)
      13 d) 14 i) 15 y) f ↔ y = (g i).val)
    (m : N) (z : ∀ i, m ≤ i → g i = 0) :
    ∃ x, Row w x ∧ ∀ i, c w x i = g i := by
  obtain ⟨b,d,t⟩ := tabulate w r p (fun i y => y = (g i).val) e (fun i => ⟨_,rfl⟩) m
  obtain ⟨k,h,l,a⟩ := trim w b d m
  obtain ⟨x,u⟩ := encode w false k b d
  have s := lenEq w (packed w x) u
  have j (i) (hi : i < size w x) : digitAt w x i = B b d i := dataEq w (packed w x) u i hi
  refine ⟨x,fun i hi => ?_,fun i => ?_⟩
  · rw [j i hi]
    refine ⟨by rw [t i ((hi.trans_eq s).trans_le h)]; exact (g i).property,fun eq => ?_⟩
    rcases l with rfl|⟨i',hi',e'⟩
    · exact ((w.nn i).not_gt (hi.trans_eq s)).elim
    · rwa [add_right_cancel ((eq.trans s).trans hi'.symm)]
  · rcases lt_or_ge i (size w x) with hi|hi
    · rw [c,coeff,ite_eq_left hi,j i hi,t i ((hi.trans_eq s).trans_le h),ofVal]
    rw [cOutside w hi]
    rcases lt_or_ge i m with v'|v'
    · exact Subtype.ext ((a i v' (s ▸ hi)).symm.trans (t i v'))
    · exact (z i v').symm

def basisCell (h i y : Nat) :=
  bind 3 h (bind 4 i (bind 5 y
    (.conj (.imp (sameCode 4 3) (names true 5 U))
      (.imp (sameCode 4 3).neg (names true 5 Z)))))

theorem nameAtD (x : R) : Delta0 (names true 5 x) :=
  unpackD (by decide) (dc (minD _ _ _ (by decide)) (.equal ..))
theorem basisCellP (h i y) : Pos (basisCell h i y) :=
  bindP (bindP (bindP (.basic (dc (.imp (.equal ..) (nameAtD _))
    (.imp (.neg (.equal ..)) (nameAtD _))))))
theorem sBasisCell (r : Env w) (h i y : Nat) (hh : 5 < h) (hi : 5 < i) (hy : 5 < y) :
    S w r (basisCell h i y) ↔ r y = (if r i = r h then (1 : Scalar w) else 0).val := by
  simp (disch := omega) [basisCell,sBind,update_of_ne,sAnd,sImp,sNeg,sameCode,sEq,
    sNameAt _ _ 5 (by decide),U,Z,natF,evalF,named w (rOne w),named w (rZero w)]
  by_cases h' : r i = r h <;> simp [h']

theorem basisExists (h : N) : ∃ x, Basis w h x := by
  refine buildRow w (fun _ => h) (basisCellP 100 14 15) (fun i => if i = h then 1 else 0)
    ?_ (h+1) ?_
  · intros; simp (disch := decide) [sBasisCell]
  · intro i l; simp [((w.discrete ..).mp l).ne']

def qOp (p : Bool) (a b y : Nat) :=
  bind 3 a (bind 4 b (bind 5 y (bind 13 3 (bind 14 4 (bind 15 5 (rationalOp p 13 14 15))))))
theorem qOpP (p a b y) : Pos (qOp p a b y) := by
  refine bindP (bindP (bindP (bindP (bindP (bindP (.basic ?_))))))
  exact unpackD (by decide) (unpackD (by decide)
    (unpackD (by decide) (dc (minD _ _ _ (by decide)) (.equal ..))))
theorem sQOp (r : Env w) (p : Bool) (a b y : Nat) (ha : 5 < a) (hb : 5 < b) (hy : 5 < y)
    (x : Canon w true (r a)) (z : Canon w true (r b)) :
    S w r (qOp p a b y) ↔ r y = (applyQ w p (scalar w (r a)) (scalar w (r b))).val := by
  simp (disch := omega) [qOp,sBind,update_of_ne]
  rw [sOp _ _ _ (by simpa using x) (by simpa using z)]
  simp

def In1 (p : Bool) (x : N) := if p then Canon w true x else Row w x
def resultAt (p : Bool) (x y i : N) :=
  applyQ w p (if p then scalar w x else c w x i) (c w y i)
def cellOp (p : Bool) (x y i z : Nat) :=
  witness 64 (if p then sameCode 64 x else atQ x i 64)
    (witness 65 (atQ y i 65) (qOp p 64 65 z))
theorem cellOpP (p x y i z) : Pos (cellOp p x y i z) :=
  .ex _ (.both (by cases p; exact atP ..; exact .basic (.equal ..))
    (.ex _ (.both (atP ..) (qOpP ..))))
theorem sCellOp (r : Env w) (p : Bool) (x y i z : Nat)
    (hx : 65 < x) (hy : 65 < y) (hi : 5 < i) (iz : i ≠ 64) (iz' : i ≠ 65)
    (hz : 5 < z) (z1 : z ≠ 64) (z2 : z ≠ 65)
    (a : In1 w p (r x)) (b : Row w (r y)) :
    S w r (cellOp p x y i z) ↔ r z = (resultAt w p (r x) (r y) (r i)).val := by
  cases p <;> simp (disch := omega) [cellOp,witness,sEx,sAnd,sAt,sameCode,sEq,
    resultAt,update_of_ne]
  · rw [sQOp _ _ _ _ _ _ (by decide) (by decide) hz (by simpa using can w a (r i))
      (by simp [can w b])]
    simp [z1,z2,c]
  · rw [sQOp _ _ _ _ _ _ (by decide) (by decide) hz (by simpa using (show Canon w true (r x) from a))
      (by simp [can w b])]
    simp [z1,z2,c]
theorem tailResult {p x y i} (h : size w x ≤ i) (k : size w y ≤ i) :
    resultAt w p x y i = 0 := by cases p <;> simp [resultAt,applyQ,cOutside w h,cOutside w k]
theorem calcExists {p x y} (a : In1 w p x) (b : Row w y) : ∃ z, Calc w p x y z := by
  let r := update (fun _ : Nat => x) 101 y
  have j : ∃ z, Row w z ∧ ∀ i, c w z i = resultAt w p x y i := by
    refine buildRow w r (cellOpP p 100 101 14 15) _ ?_ (max (size w x) (size w y))
      (fun _ l => tailResult w (le_trans (le_max_left ..) l) (le_trans (le_max_right ..) l))
    intro n u d i z
    rw [sCellOp _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simpa [r] using a) (by simpa [r] using b)]
    simp [r]
  obtain ⟨z,u,v'⟩ := j
  exact ⟨z,a,b,u,v'⟩

theorem mkChange {x h l t a y : N} (u : Row w x) (v' : Row w y) (j : Canon w true a)
    (k : Canon w true l) (m : Row w t)
    (e : ∀ i, c w y i + scalar w a * (if i = h then 1 else 0) =
      c w x i + scalar w a * (scalar w l * c w t i)) : Change w x h l t a y := by
  obtain ⟨g,f⟩ := basisExists w h
  obtain ⟨b,b'⟩ := calcExists w (p := true) (x := a) j f.1
  obtain ⟨s,s'⟩ := calcExists w (p := true) (x := l) k m
  obtain ⟨d,d'⟩ := calcExists w (p := true) (x := a) j s'.2.2.1
  obtain ⟨z,z'⟩ := calcExists w (p := false) (x := y) v' b'.2.2.1
  refine ⟨g,b,s,d,z,f,b',s',d',z',u,d'.2.2.1,z'.2.2.1,fun i => ?_⟩
  simpa [z'.2.2.2,b'.2.2.2,d'.2.2.2,s'.2.2.2,f.2,applyQ] using e i
theorem changeExists {x h l t a : N} (u : Row w x) (j : Canon w true a)
    (k : Canon w true l) (m : Row w t) : ∃ y, Change w x h l t a y := by
  obtain ⟨g,f⟩ := basisExists w h
  obtain ⟨b,b'⟩ := calcExists w (p := true) (x := (-scalar w a).val) (-scalar w a).property f.1
  obtain ⟨s,s'⟩ := calcExists w (p := true) (x := l) k m
  obtain ⟨d,d'⟩ := calcExists w (p := true) (x := a) j s'.2.2.1
  obtain ⟨z,z'⟩ := calcExists w (p := false) (x := x) u b'.2.2.1
  obtain ⟨y,y'⟩ := calcExists w (p := false) (x := z) z'.2.2.1 d'.2.2.1
  refine ⟨y,mkChange w u y'.2.2.1 j k m fun i => ?_⟩
  simp only [y'.2.2.2,z'.2.2.2,b'.2.2.2,d'.2.2.2,s'.2.2.2,f.2,applyQ,ofVal,
    ite_true,Bool.false_eq_true,ite_false]
  ring

theorem stepExists {R : Book w} (g : Good w R) (h : N) {x} (a : Row w x) :
    ∃ y, StepAt w R h x y := by
  by_cases j : Free w R h
  · exact ⟨x,Or.inl ⟨j,rfl⟩⟩
  unfold Free at j
  push Not at j
  obtain ⟨i,l,rfl⟩ := j
  obtain ⟨y,t⟩ := changeExists w (h := R.left i) a (can w a (R.left i))
    (g i l).1.1 (g i l).1.2.2.1
  exact ⟨y,Or.inr ⟨_,_,⟨i,l,rfl,rfl,rfl⟩,t⟩⟩

theorem hasUnique {R : Book w} (g : Good w R) {h l t m u}
    (a : Has w R h l t) (b : Has w R h m u) : l = m ∧ t = u := by
  obtain ⟨i,p,rfl,rfl,rfl⟩ := a
  obtain ⟨j,q,e,rfl,rfl⟩ := b
  rcases lt_trichotomy i j with k|rfl|k
  · exact ((g j q).2 i k e.symm).elim
  · exact ⟨rfl,rfl⟩
  · exact ((g i p).2 j k e).elim
theorem notFree {R : Book w} {h l t} (a : Has w R h l t) : ¬ Free w R h := by
  obtain ⟨i,p,rfl,_⟩ := a
  exact fun f => f i p rfl
theorem stepUnique {R : Book w} (g : Good w R) {h x y z} (a : StepAt w R h x y)
    (b : StepAt w R h x z) : y = z := by
  rcases a with ⟨j,rfl⟩|⟨l,t,k,f⟩ <;> rcases b with ⟨u,rfl⟩|⟨m,s,d,o⟩
  · rfl
  · exact (notFree w d j).elim
  · exact (notFree w k u).elim
  obtain ⟨rfl,rfl⟩ := hasUnique w g k d
  exact cExt w (changeEq w f).2.1 (changeEq w o).2.1 fun i =>
    (replacement w f i).trans (replacement w o i).symm

/-- Positive bounded counterpart of the universal coordinate checks.
The bound covers the entire input and output, including position h
in the generator case. -/
def checked (gen p : Bool) (x y z : Nat) :=
  Formula.conj (if gen then .equal zero zero else
    .conj (if p then rat x else vec x) (vec y))
    (.ex 66 (.conj (low z 66) (.conj
      (if gen then lt (v x) (v 66) else .conj (if p then .equal zero zero else low x 66) (low y 66))
      (boundedAll true 67 (v 66) (witness 68 (atQ z 67 68)
        (if gen then basisCell x 67 68 else cellOp p x y 67 68))))))
theorem ratP (x) : Pos (rat x) := bindP (.basic (unpackD (by decide) (minD _ _ _ (by decide))))
theorem checkedP (g p x y z) : Pos (checked g p x y z) := by
  refine .both ?_ (.ex _ (.both (lowP ..) (.both ?_ (.loop _ _ (by decide)
    (.ex _ (.both (atP ..) ?_))))))
  · cases g
    · exact .both (by cases p; exact vecP _; exact ratP _) (vecP _)
    · exact .basic (.equal ..)
  · cases g
    · exact .both (by cases p; exact lowP ..; exact .basic (.equal ..)) (lowP ..)
    · exact .basic (.cmp true ..)
  · cases g
    · exact cellOpP ..
    · exact basisCellP ..

theorem sCheckedBasis (r : Env w) (x z : Nat) (hx : 68 < x) (hz : 68 < z) :
    S w r (checked true false x x z) ↔ Basis w (r x) (r z) := by
  simp (disch := omega) [checked,sAnd,sEq,sEx,sLow,sLt,sLoop,witness,sAt,sBasisCell,update_of_ne]
  constructor
  · rintro ⟨m,⟨a,b⟩,l,t⟩
    refine ⟨a,fun i => ?_⟩
    rcases lt_or_ge i m with j|j
    · exact Subtype.ext ((vC w a i).trans (t i j))
    · simp [cOutside w (b.trans j),(l.trans_le j).ne']
  · rintro ⟨a,t⟩
    refine ⟨max (size w (r z)) (r x+1),⟨a,le_max_left ..⟩,
      (w.discrete ..).mp (le_max_right ..),fun i _ => ?_⟩
    rw [← vC w a,t]

def BoundIn (p : Bool) (x y m : N) :=
  (if p then True else Row w x ∧ size w x ≤ m) ∧ Row w y ∧ size w y ≤ m
theorem sChecked (r : Env w) (p : Bool) (x y z : Nat) (hx : 68 < x) (hy : 68 < y) (hz : 68 < z) :
    S w r (checked false p x y z) ↔ Calc w p (r x) (r y) (r z) := by
  have e : S w r (checked false p x y z) ↔ (In1 w p (r x) ∧ Row w (r y)) ∧
      ∃ m, (Row w (r z) ∧ size w (r z) ≤ m) ∧ BoundIn w p (r x) (r y) m ∧
      ∀ i, i < m → S w (update (update (update r 66 m) 67 i) 68 (coeff w (r z) i))
        (cellOp p x y 67 68) := by
    cases p <;> simp (disch := omega) [checked,sAnd,sVec,sRat,sEq,sEx,sLow,sLoop,
      witness,sAt,update_of_ne,In1,BoundIn]
  rw [e]
  have j (a : In1 w p (r x)) (b : Row w (r y)) (m i : N) :
      S w (update (update (update r 66 m) 67 i) 68 (coeff w (r z) i)) (cellOp p x y 67 68) ↔
      coeff w (r z) i = (resultAt w p (r x) (r y) i).val := by
    rw [sCellOp _ _ _ _ _ _ _ (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    all_goals simp (disch := omega) [update_of_ne,a,b]
  constructor
  · rintro ⟨⟨a,b⟩,m,⟨u,l⟩,⟨f,k,q⟩,t⟩
    refine ⟨a,b,u,fun i => ?_⟩
    rcases lt_or_ge i m with h|h
    · exact Subtype.ext ((vC w u i).trans ((j a b m i).mp (t i h)))
    rw [cOutside w (l.trans h),cOutside w (q.trans h)]
    cases p
    · simp [applyQ,cOutside w (f.2.trans h)]
    · simp [applyQ]
  · rintro ⟨a,b,u,t⟩
    let m := max (size w (r z)) (max (size w (r x)) (size w (r y)))
    refine ⟨⟨a,b⟩,m,⟨u,le_max_left ..⟩,⟨?_,b,le_trans (le_max_right ..) (le_max_right ..)⟩,fun i _ => ?_⟩
    · cases p
      · exact ⟨a,le_trans (le_max_left ..) (le_max_right ..)⟩
      · trivial
    · apply (j a b m i).mpr
      rw [← vC w u,t]; rfl

def pChange (x h l t a y : Nat) :=
  witness 70 (checked true false h h 70)
    (witness 71 (checked false true a 70 71)
    (witness 72 (checked false true l t 72)
    (witness 73 (checked false true a 72 73)
    (witness 74 (checked false false y 71 74) (checked false false x 73 74)))))
theorem changeP (x h l t a y) : Pos (pChange x h l t a y) :=
  .ex _ (.both (checkedP ..) (.ex _ (.both (checkedP ..) (.ex _ (.both (checkedP ..)
    (.ex _ (.both (checkedP ..) (.ex _ (.both (checkedP ..) (checkedP ..))))))))))
theorem sPChange (r : Env w) (x h l t a y : Nat) (hx : 74 < x) (hh : 74 < h)
    (hl : 74 < l) (ht : 74 < t) (ha : 74 < a) (hy : 74 < y) :
    S w r (pChange x h l t a y) ↔ Change w (r x) (r h) (r l) (r t) (r a) (r y) := by
  simp (disch := omega) [pChange,witness,sEx,sAnd,sCheckedBasis,sChecked,update_of_ne,
    Change,← exists_and_left]

def pStep (n : Nat) :=
  Formula.disj (.conj (freeAt n 91) (sameCode 88 90))
    (.ex 82 (.ex 83 (.conj (rule n 91 82 83)
      (witness 75 (atQ 88 91 75) (pChange 88 91 82 83 75 90)))))
def pTransition (n : Nat) :=
  witness 88 (read (v 86) (v 87) (v 89) (v 88))
    (witness 90 (read (v 86) (v 87) (succ (v 89)) (v 90))
      (witness 91 (.equal (succ (add (v 89) (v 91))) (v 85)) (pStep n)))
theorem ruleD (n h l t : Nat) (hn : 99 < n) : Delta0 (rule n h l t) :=
  .ex true _ _ (by simp [v,FirstOrder.Language.Term.varFinset]; omega)
    (dc (readD ..) (dc (readD ..) (readD ..)))
theorem transP (n : Nat) (hn : 99 < n) : Pos (pTransition n) :=
  .ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (readD ..)) (.ex _
    (.both (.basic (.equal ..)) (.either
      (.basic (dc (dl (by omega) (.neg (readD ..))) (.equal ..)))
      (.ex _ (.ex _ (.both (.basic (ruleD _ _ _ _ hn))
        (.ex _ (.both (atP ..) (changeP ..))))))))))))
theorem sPStep (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (pStep n) ↔ StepAt w (book w r n) (r 91) (r 88) (r 90) := by
  simp (disch := omega) [pStep,sOr,sAnd,sFree,sameCode,sEq,sEx,sRule,witness,sAt,
    sPChange,bookUpdate,StepAt,Replace]
theorem sPTrans (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (pTransition n) ↔ Transition w (book w r n) (r 85) (r 89)
      (B (r 86) (r 87) (r 89)) (B (r 86) (r 87) (r 89+1)) := by
  simp (disch := omega) [pTransition,witness,sEx,sAnd,sRead,sEq,ea,sPStep,bookUpdate,Transition]

def runF (n : Nat) :=
  Formula.ex 86 (.ex 87 (.conj (read (v 86) (v 87) zero (v 96))
    (.conj (boundedAll true 89 (v 95) (pTransition n))
      (read (v 86) (v 87) (v 95) (v 97)))))
def Runs (R : Book w) (m i x y : N) := ∃ b d, x = B b d 0 ∧
    (∀ j, j < i → Transition w R m j (B b d j) (B b d (j+1))) ∧ y = B b d i
theorem runP (n) (hn : 99 < n) : Pos (runF n) :=
  .ex _ (.ex _ (.both (.basic (readD ..))
    (.both (.loop _ _ (by decide) (transP _ hn)) (.basic (readD ..)))))
theorem sRuns (r : Env w) (n) (hn : 99 < n) :
    S w r (runF n) ↔ Runs w (book w r n) (r 85) (r 95) (r 96) (r 97) := by
  simp (disch := omega) [runF,sEx,sAnd,sRead,sLoop,sPTrans,bookUpdate,Runs]

def Coded (R : Book w) := ∃ r n, 99 < n ∧ R = book w r n
theorem existsIndex {i m : N} (l : i < m) : ∃ h, i+h+1 = m := by
  obtain ⟨h,e⟩ := w.diff ((w.discrete ..).mpr l)
  exact ⟨h,(add_right_comm ..).trans e⟩

theorem advanceRecord {F' : N → N → N → Prop} {x i b d y : N} (a : x = B b d 0)
    (f : ∀ j, j < i → F' j (B b d j) (B b d (j+1))) (k : F' i (B b d i) y) :
    ∃ u t, x = B u t 0 ∧ (∀ j, j < i+1 → F' j (B u t j) (B u t (j+1))) ∧ y = B u t (i+1) := by
  obtain ⟨u,t,p,q⟩ := push w b d (i+1) y
  refine ⟨u,t,a.trans (p _ ((ltNext w).mpr (w.nn _))).symm,fun j l => ?_,q.symm⟩
  rw [p _ l]
  rcases below w l with e|rfl
  · rw [p _ (add_lt_add_left e _)]; exact f _ e
  · rw [q]; exact k

theorem runExists {R : Book w} (u : Coded w R) (g : Good w R) (m : N) {x} (a : Row w x) :
    ∃ y, Runs w R m m x y ∧ Row w y := by
  obtain ⟨r,n,hn,rfl⟩ := u
  let s := update (update r 85 m) 96 x
  let f := Formula.disj (lt (v 85) (v 95)) (witness 97 (runF n) (vec 97))
  have p : Pos f := .either (.basic (.cmp true ..)) (.ex _ (.both (runP _ hn) (vecP ..)))
  suffices m < m ∨ ∃ y, Runs w (book w r n) m m x y ∧ Row w y from this.resolve_left (lt_irrefl _)
  refine ind w s 95 p (fun i => m < i ∨ ∃ y, Runs w (book w r n) m i x y ∧ Row w y) ?_ ?_ ?_ m
  · intro i
    simp (disch := omega) [s,f,sOr,sLt,witness,sEx,sAnd,sRuns,sVec,bookUpdate]
  · obtain ⟨b,d,_,e⟩ := push w 0 0 0 x
    exact Or.inr ⟨x,⟨b,d,e.symm,fun i l => ((w.nn i).not_gt l).elim,e.symm⟩,a⟩
  · intro i h
    rcases lt_or_ge i m with l|l
    · obtain ⟨y,⟨b,d,e,t,rfl⟩,j⟩ := h.resolve_left l.asymm
      obtain ⟨k,hk⟩ := existsIndex w l
      obtain ⟨z,o⟩ := stepExists w g k j
      exact Or.inr ⟨z,advanceRecord w e t ⟨k,hk,o⟩,(stepLow w g o ⟨j,le_rfl⟩).1⟩
    · exact Or.inl ((ltNext w).mpr l)

theorem runUnique {R : Book w} (g : Good w R) {m i x y z}
    (a : Runs w R m i x y) (f : Runs w R m i x z) : y = z := by
  obtain ⟨b,d,e,t,rfl⟩ := a
  obtain ⟨u,v',p,q,rfl⟩ := f
  refine agreeInd w b d u v' i (e.symm.trans p) fun j l eq => ?_
  obtain ⟨h,a',b'⟩ := t j l
  obtain ⟨k,c',d'⟩ := q j l
  obtain rfl := add_left_cancel (add_right_cancel (a'.trans c'.symm))
  rw [eq] at b'
  exact stepUnique w g b' d'

theorem nfExists {R : Book w} (u : Coded w R) (g : Good w R) {x} (a : Row w x) :
    ∃ y, NF w R x y := by
  obtain ⟨y,h,_⟩ := runExists w u g (size w x) a
  exact ⟨y,a,h⟩
theorem nfUnique {R : Book w} (g : Good w R) {x y z} (a : NF w R x y) (b : NF w R x z) :
    y = z := runUnique w g (m := size w x) (i := size w x) (x := x) a.2 b.2

theorem sMap (r : Env w) : S w r mapFormula ↔ NF w (book w r 110) (r 0) (r 3) := by
  simp (disch := decide) [mapFormula,sBind,sNF,bookUpdate]
theorem mapTotal : Derives RCA0 (.imp mapHyp (RMGraphs.total 3 mapFormula)) := by
  apply prove
  intro W r
  simp (disch := decide) [mapHyp,sImp,sAnd,vec,sBind,sRow,sRules,RMGraphs.total,unique,
    sEx,sAll,sEq,sMap,bookUpdate]
  intro g a
  exact ⟨nfExists W ⟨r,110,by decide,rfl⟩ g a,fun _ f _ j => nfUnique W g j f⟩

def pNF (n x y : Nat) :=
  Formula.conj (vec x) (witness 85 (len x 85)
    (bind 96 x (bind 97 y (bind 95 85 (runF n)))))
theorem nfP (n x y : Nat) (hn : 99 < n) : Pos (pNF n x y) :=
  .both (vecP _) (.ex _ (.both (bindP (bindP (lenP ..))) (bindP (bindP (bindP (runP _ hn))))))
theorem sPNF (r : Env w) (n x y : Nat) (hn : 99 < n) (hx : 99 < x) (hy : 99 < y) :
    S w r (pNF n x y) ↔ NF w (book w r n) (r x) (r y) := by
  simp (disch := omega) [pNF,sAnd,sVec,witness,sEx,sLength,sBind,sRuns,
    bookUpdate,update_of_ne,Runs,NF]

def badRow := witness 9 (lengthIs 0 9)
  (.ex 10 (.conj (lt (v 10) (v 9))
    (witness 11 (RMVector.entry 0 10 11) (.disj (domain true 11).neg
      (.conj (.equal (succ (v 10)) (v 9)) (names true 11 Z))))))
theorem badP : Pos badRow :=
  .ex _ (.both (lenP ..) (.ex _ (.both (.basic (.cmp true ..))
    (.ex _ (.both (entryP ..) (.either
      (.basic (.neg (unpackD (by decide) (minD _ _ _ (by decide)))))
      (.basic (dc (.equal ..) (unpackD (by decide)
        (dc (minD _ _ _ (by decide)) (.equal ..)))))))))))
theorem sBad (r : Env w) : S w r badRow ↔ ¬ Row w (r 0) := by
  simp (disch := decide) [badRow,witness,sEx,sAnd,sLen,sEntry,sLt,sOr,sNeg,sDomain,sEq,sZero,Row]
  apply exists_congr
  intro i
  by_cases h : Canon w true (digitAt w (r 0) i) <;> simp [h]

def pMap := bind 100 0 (bind 101 3 (pNF 110 100 101))
def noMap := Formula.disj badRow (Formula.ex 98
  (.conj (sameCode 98 3) (.ex 3 (.conj pMap (sameCode 3 98).neg))))
def noCode := Formula.disj (rangeTest false).neg (code false noMap)
theorem pMapP : Pos pMap := bindP (bindP (nfP _ _ _ (by decide)))
theorem noCodeP : Pos noCode :=
  .either (.basic (.neg (rangeD _))) (codeP _ (.either badP
    (.ex _ (.both (.basic (.equal ..)) (.ex _ (.both pMapP (.basic (.neg (.equal ..)))))))))
theorem sPMap (r : Env w) : S w r pMap ↔ NF w (book w r 110) (r 0) (r 3) := by
  simp (disch := decide) [pMap,sBind,sPNF,bookUpdate]
theorem sNoMap (r : Env w) (g : Good w (book w r 110)) :
    S w r noMap ↔ ¬ NF w (book w r 110) (r 0) (r 3) := by
  simp (disch := decide) [noMap,sOr,sBad,sEx,sAnd,sameCode,sEq,sPMap,sNeg,bookUpdate]
  constructor
  · rintro (a|⟨y,b,d⟩) f
    · exact a f.1
    · exact d (nfUnique w g b f)
  · intro a
    by_cases b : Row w (r 0)
    · obtain ⟨y,f⟩ := nfExists w ⟨r,110,by decide,rfl⟩ g b
      exact Or.inr ⟨y,f,fun h => a (h ▸ f)⟩
    · exact Or.inl b
theorem sNoCode (r : Env w) (g : Good w (book w r 110)) :
    S w r (code false pMap) ↔ ¬ S w r noCode := by
  have j (x y : N) := sNoMap w (update (update r 0 x) 3 y)
    (by simpa (disch := decide) [bookUpdate] using g)
  simp only [noCode,sOr,sNeg,range1,code,Bool.false_eq_true,ite_false,sEx,sAnd,sEq,ep,ev,j,sPMap]
  simp (disch := decide) only [bookUpdate,update_self,update_of_ne]
  constructor
  · rintro ⟨x,y,h,f⟩ (a|⟨u,t,k,q⟩)
    · exact a ⟨x,y,h⟩
    · obtain ⟨rfl,rfl⟩ := pInj w (h.symm.trans k)
      exact q f
  · intro a
    obtain ⟨x,y,h⟩ := not_not.mp (not_or.mp a).1
    exact ⟨x,y,h,not_not.mp fun k => a (Or.inr ⟨x,y,h,k⟩)⟩

theorem graphNoSet : 0 ∉ graphCode.fs := by decide

def defines (u : Nat) (a : Formula) := Formula.all 9 (.iff (.mem (v 9) u) a)

open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
theorem alphaDefine (u : Nat) (a : Formula) (h : 0 ∉ a.fs) :
    ((defines 0 a).neg.instSet 0 u).Alpha (defines u a).neg := by
  have d := RMLogic.Derivation.substCongr (.all 9 a) (.all 9 a) FirstOrder.Language.Term.var
    FirstOrder.Language.Term.var (update id 0 u) id rfl (fun _ _ => rfl)
    (fun i hi => update_of_ne (show i ≠ 0 from fun e => h (e ▸ hi)) ..)
  simp [Formula.Alpha,Formula.alphaCode,Formula.subst,Formula.binder] at d
  simp [Formula.instSet,defines,Formula.Alpha,Formula.alphaCode,Formula.subst,Formula.binder,
    unchanged,Formula.iff,Formula.conj,tid,d]

theorem setOfTests {h a p q : Formula} (ha : 0 ∉ a.fs) (hp : Sigma1 p) (hq : Sigma1 q)
    (dp : Derives RCA0 (.iff a p)) (dq : Derives RCA0 (.imp h (.all 9 (.iff p q.neg)))) :
    Derives RCA0 (.imp h (.exSet 0 (defines 0 a))) := by
  let z := Formula.conj h (.allSet 0 (defines 0 a).neg)
  let l := p.fs ∪ q.fs ∪ z.fs
  let u := fresh l
  have hu : u ∉ p.fs ∪ q.fs ∪ z.fs := fun e => lt_irrefl _ (freshGt l _ e)
  simp only [Finset.mem_union,not_or] at hu
  have mem : deltaInstance 9 u p q ∈ RCA0 :=
    Or.inr ⟨9,u,p,q,hp,hq,hu.1.1,hu.1.2,rfl⟩
  have c : Derives RCA0 (.imp h (.exSet u (defines u p))) :=
    applyD (liftD h (RMLogic.specializeClosure ⟨.premise _ mem⟩)) dq
  have j : Derives RCA0 (.imp (.allSet 0 (defines 0 a).neg) (defines u a).neg) :=
    ⟨.instSet _ _ _ _ (alphaDefine u a ha)⟩
  have d : Derives RCA0 (.imp z (defines u p).neg) := by
    apply prove
    intro W r
    have k := (sImp ..).mp (sound W r j)
    rw [sImp,sNeg]
    intro f g
    apply (sNeg ..).mp (k ((sAnd ..).mp f).2)
    simp only [defines,sAll,sIff,normS _ _ dp] at g ⊢
    exact g
  have t : Derives RCA0 (.imp z (.allSet u (defines u p).neg)) :=
    ⟨.mp (.distSet _ _ _ hu.2) (.genSet _ d.some)⟩
  apply prove
  intro W r
  rw [sImp,Formula.exSet,sNeg]
  exact fun f g => (sNeg ..).mp ((sImp ..).mp (sound W r c) f)
    ((sImp ..).mp (sound W r t) ((sAnd ..).mpr ⟨f,g⟩))

theorem total : Expected.total := by
  obtain ⟨p,hp,dp⟩ := RMGraphs.normal _ (codeP false pMapP)
  obtain ⟨q,hq,dq⟩ := RMGraphs.normal _ noCodeP
  refine ⟨mapTotal,setOfTests graphNoSet hp hq (prove _ ?_) (prove _ ?_)⟩
  · intro W r
    rw [sIff,normS _ _ dp]
    simp [graphCode,code,sEx,sAnd,sMap,sPMap]
  · intro W r
    simp only [sImp,sRules _ _ 110 (by decide),sAll,sIff,sNeg,normS _ _ dp,normS _ _ dq]
    intro g i
    exact sNoCode W _ (by simpa [bookUpdate _ _ 110 9 _ (by decide)] using g)

theorem suffixEq {R : Book w} (g : Good w R) {m k n b d x y}
    (e : k+n = m) (a : x = B b d k)
    (t : ∀ i, i < m → Transition w R m i (B b d i) (B b d (i+1)))
    (f : Runs w R n n x y) : y = B b d m := by
  obtain ⟨u,v',j,q,rfl⟩ := f
  let r := update (update (fun _ : Nat => b) 206 d) 207 k
  rw [← e]
  refine along w r n u v' (f := read (v 205) (v 206) (add (v 207) (v 200)) (v 204))
    (.basic (readD ..)) (fun i z => z = B b d (k+i)) ?_ ?_ ?_
  · intro i z; simp [sRead,ea,r]
  · rw [add_zero,← j,a]
  · intro i l eq
    obtain ⟨h,p,o⟩ := q i l
    obtain ⟨h',p',o'⟩ := t (k+i) ((add_lt_add_right l k).trans_eq e)
    have d' : k+i+h+1 = m := by rw [add_assoc k i h,add_assoc,p,e]
    obtain rfl := add_left_cancel (add_right_cancel (d'.trans p'.symm))
    rw [eq] at o
    rw [← add_assoc]
    exact stepUnique w g o o'

theorem pad {R : Book w} (g : Good w R) {m x y z} (l : size w x ≤ m)
    (a : NF w R x y) (f : Runs w R m m x z) : y = z := by
  obtain ⟨b,d,e,t,rfl⟩ := f
  obtain ⟨k,j⟩ := w.diff l
  rw [add_comm] at j
  refine suffixEq w g j ?_ t a.2
  refine along w (fun _ => x) k b d (f := sameCode 205 204) (.basic (.equal ..))
    (fun _ z => x = z) ?_ e ?_
  · intro i u; simp [sameCode,sEq]
  · intro i p v'
    obtain ⟨h,q,o⟩ := t i ((p.trans_le (le_add_of_nonneg_right (w.nn _))).trans_eq j)
    have l' : size w x ≤ h := by
      apply le_of_add_le_add_left (a := i+1)
      rw [add_right_comm i 1 h,q,← j]
      exact add_le_add_left ((w.discrete ..).mpr p) _
    rw [← v'] at o
    rcases o with ⟨_,a'⟩|⟨_,_,_,a'⟩
    · exact a'
    · exact (stationary w a' (cOutside w l')).symm

theorem padded {R : Book w} (u : Coded w R) (g : Good w R) {x y m}
    (f : NF w R x y) (l : size w x ≤ m) : Runs w R m m x y := by
  obtain ⟨z,j,_⟩ := runExists w u g m f.1
  rwa [pad w g l f j]

theorem forced {R : Book w} (g : Good w R) {h l t x y}
    (a : Has w R h l t) (f : StepAt w R h x y) : Replace w x h l t y := by
  rcases f with ⟨j,_⟩|⟨_,_,k,o⟩
  · exact (notFree w a j).elim
  obtain ⟨rfl,rfl⟩ := hasUnique w g a k
  exact o
theorem freeStep {R : Book w} {h x y} (a : Free w R h) (f : StepAt w R h x y) : x = y := by
  rcases f with ⟨_,e⟩|⟨_,_,k,_⟩
  · exact e
  · exact (notFree w k a).elim

def Sum (x y z : N) := Calc w false x y z
def Scale (x y z : N) := Calc w true x y z
theorem sumEq {x y z} (a : Sum w x y z) (i) : c w z i = c w x i + c w y i := a.2.2.2 i
theorem scaleEq {x y z} (a : Scale w x y z) (i) : c w z i = scalar w x * c w y i := a.2.2.2 i

theorem stepSum {R : Book w} (g : Good w R) {h x y z X Y Z'}
    (a : Sum w x y z) (b : StepAt w R h x X) (d : StepAt w R h y Y)
    (e : StepAt w R h z Z') : Sum w X Y Z' := by
  rcases e with ⟨j,rfl⟩|⟨l,t,k,o⟩
  · rwa [← freeStep w j b,← freeStep w j d]
  have f := forced w g k b
  have q := forced w g k d
  refine ⟨(changeEq w f).2.1,(changeEq w q).2.1,(changeEq w o).2.1,fun i => ?_⟩
  change c w Z' i = c w X i + c w Y i
  rw [replacement w o,replacement w f,replacement w q,sumEq w a,sumEq w a]
  ring
theorem stepScale {R : Book w} (g : Good w R) {h x y z Y Z'}
    (a : Scale w x y z) (d : StepAt w R h y Y) (e : StepAt w R h z Z') : Scale w x Y Z' := by
  rcases e with ⟨j,rfl⟩|⟨l,t,k,o⟩
  · rwa [← freeStep w j d]
  have q := forced w g k d
  refine ⟨a.1,(changeEq w q).2.1,(changeEq w o).2.1,fun i => ?_⟩
  change c w Z' i = scalar w x * c w Y i
  rw [replacement w o,replacement w q,scaleEq w a,scaleEq w a]
  ring
theorem sameStep {R : Book w} {n i h x y} (a : Transition w R n i x y)
    (e : i+h+1 = n) : StepAt w R h x y := by
  obtain ⟨k,l,f⟩ := a
  obtain rfl := add_left_cancel (add_right_cancel (e.trans l.symm))
  exact f

theorem nfSum {R : Book w} (u : Coded w R) (g : Good w R) {x y z X Y Z'}
    (a : Sum w x y z) (b : NF w R x X) (d : NF w R y Y) (e : NF w R z Z') :
    Sum w X Y Z' := by
  let m := max (size w x) (max (size w y) (size w z))
  obtain ⟨b1,d1,e1,t1,rfl⟩ := padded w u g (m := m) b (le_max_left ..)
  obtain ⟨b2,d2,e2,t2,rfl⟩ := padded w u g (m := m) d (le_trans (le_max_left ..) (le_max_right ..))
  obtain ⟨b3,d3,e3,t3,rfl⟩ := padded w u g (m := m) e (le_trans (le_max_right ..) (le_max_right ..))
  let r := update (update (update (fun _ : Nat => b1) 206 d1) 207 b2) 208 d2
  let f := witness 209 (read (v 205) (v 206) (v 200) (v 209))
    (witness 210 (read (v 207) (v 208) (v 200) (v 210)) (checked false false 209 210 204))
  have p : Pos f := .ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (readD ..)) (checkedP ..))))
  refine along w r m b3 d3 p (fun i z => Sum w (B b1 d1 i) (B b2 d2 i) z) ?_ ?_ ?_
  · intro i z; simp (disch := decide) [f,witness,sEx,sAnd,sRead,sChecked,r,Sum]
  · rwa [← e1,← e2,← e3]
  · intro i l j
    obtain ⟨h,v',k⟩ := t3 i l
    exact stepSum w g j (sameStep w (t1 i l) v') (sameStep w (t2 i l) v') k

theorem nfScale {R : Book w} (u : Coded w R) (g : Good w R) {x y z Y Z'}
    (a : Scale w x y z) (d : NF w R y Y) (e : NF w R z Z') : Scale w x Y Z' := by
  let m := max (size w y) (size w z)
  obtain ⟨b2,d2,e2,t2,rfl⟩ := padded w u g (m := m) d (le_max_left ..)
  obtain ⟨b3,d3,e3,t3,rfl⟩ := padded w u g (m := m) e (le_max_right ..)
  let r := update (update (fun _ : Nat => x) 207 b2) 208 d2
  let f := witness 210 (read (v 207) (v 208) (v 200) (v 210)) (checked false true 205 210 204)
  have p : Pos f := .ex _ (.both (.basic (readD ..)) (checkedP ..))
  refine along w r m b3 d3 p (fun i z => Scale w x (B b2 d2 i) z) ?_ ?_ ?_
  · intro i z; simp (disch := decide) [f,witness,sEx,sAnd,sRead,sChecked,r,Scale]
  · rwa [← e2,← e3]
  · intro i l j
    obtain ⟨h,v',k⟩ := t3 i l
    exact stepScale w g j (sameStep w (t2 i l) v') k

theorem linear : Expected.linear := by
  constructor <;> apply prove <;> intro W r <;>
    simp (disch := decide) [sImp,sRules,sNF,sCalc]
  · exact fun g b d a e => nfSum W ⟨r,110,by decide,rfl⟩ g a b d e
  · exact fun g d a e => nfScale W ⟨r,110,by decide,rfl⟩ g a d e

theorem sizeBasis {h e} (b : Basis w h e) : size w e ≤ h+1 := by
  apply short w b.1
  intro i l
  rw [← vC w b.1,b.2,ite_eq_right ((w.discrete ..).mp l).ne']
  rfl
theorem sizeScale {l t y} (a : Scale w l t y) : size w y ≤ size w t := by
  apply short w a.2.2.1
  intro i j
  rw [← vC w a.2.2.1,scaleEq w a,cOutside w j,mul_zero]
  rfl
theorem nfRule {R : Book w} (u : Coded w R) (g : Good w R) {h l t e y z}
    (k : Has w R h l t) (b : Basis w h e) (a : Scale w l t y) (f : NF w R e z) :
    NF w R y z := by
  obtain ⟨s,d,r,t',rfl⟩ := padded w u g f (sizeBasis w b)
  obtain ⟨p,j⟩ := nfExists w u g a.2.2.1
  have q := padded w u g (m := h) j ((sizeScale w a).trans (validOfHas w g k).2.2.2)
  suffices p = B s d (h+1) from this ▸ j
  refine suffixEq w g (k := 1) (add_comm ..) ?_ t' q
  have m := forced w g k (sameStep w (t' 0 ((ltNext w).mpr (w.nn _)))
    (show 0+h+1 = h+1 by simp))
  rw [← r,zero_add] at m
  refine cExt w a.2.2.1 (changeEq w m).2.1 fun i => ?_
  rw [scaleEq w a,replacement w m,b.2,b.2,ite_eq_left rfl]
  ring

theorem imageChange {R : Book w} (u : Coded w R) (g : Good w R)
    {h l t x a y e X Y E' T'} (b : Basis w h e) (f : Change w x h l t a y)
    (fx : NF w R x X) (fy : NF w R y Y) (fe : NF w R e E') (ft : NF w R t T') (i : N) :
    c w Y i + scalar w a * c w E' i =
      c w X i + scalar w a * (scalar w l * c w T' i) := by
  obtain ⟨e',j,k,d,z,b',p,q,m,n,o⟩ := f
  obtain rfl := cExt w b.1 b'.1 fun i => (b.2 i).trans (b'.2 i).symm
  obtain ⟨J,fj⟩ := nfExists w u g p.2.2.1
  obtain ⟨K,fk⟩ := nfExists w u g q.2.2.1
  obtain ⟨D',fd⟩ := nfExists w u g m.2.2.1
  obtain ⟨Z',fz⟩ := nfExists w u g n.2.2.1
  have eq := (sumEq w (nfSum w u g n fy fj fz) i).symm.trans
    (sumEq w (nfSum w u g o fx fd fz) i)
  rw [scaleEq w (nfScale w u g p fe fj),scaleEq w (nfScale w u g m fk fd),
    scaleEq w (nfScale w u g q ft fk)] at eq
  exact eq

def Move (R : Book w) (x y : N) :=
  ∃ h l t, Has w R h l t ∧ ∃ a, Canon w true a ∧ Change w x h l t a y
def Related (R : Book w) (x y : N) :=
  ∃ n b d, x = B b d 0 ∧ (∀ i, i < n → Move w R (B b d i) (B b d (i+1))) ∧ y = B b d n
theorem moveNF {R : Book w} (u : Coded w R) (g : Good w R) {x y z}
    (a : Move w R x y) (f : NF w R x z) : NF w R y z := by
  obtain ⟨h,l,t,k,j,_,m⟩ := a
  obtain ⟨e,b⟩ := basisExists w h
  obtain ⟨s,q⟩ := calcExists w (p := true) (x := l) (validOfHas w g k).1
    (validOfHas w g k).2.2.1
  obtain ⟨E',fe⟩ := nfExists w u g b.1
  obtain ⟨T',ft⟩ := nfExists w u g (validOfHas w g k).2.2.1
  obtain ⟨Y,fy⟩ := nfExists w u g (changeEq w m).2.1
  have r := nfScale w u g q ft (nfRule w u g k b q fe)
  suffices Y = z from this ▸ fy
  apply cExt w (nfReduced w g fy).1 (nfReduced w g f).1
  intro i
  have eq := imageChange w u g b m f fy fe ft i
  rw [scaleEq w r] at eq
  exact add_right_cancel eq

theorem sMove (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (move n 88 90) ↔ Move w (book w r n) (r 88) (r 90) := by
  simp (disch := omega) [move,witness,sEx,sAnd,sRule,sRat,sChange,bookUpdate,Move]
theorem sRelated (r : Env w) (n x y : Nat) (hn : 99 < n) (hx : 99 < x) (hy : 99 < y) :
    S w r (related n x y) ↔ Related w (book w r n) (r x) (r y) := by
  simp (disch := omega) [related,path,transition,sEx,sAnd,sEq,sRead,sLoop,witness,
    sMove,bookUpdate,update_of_ne,Related]

def pMove (n : Nat) :=
  Formula.ex 81 (.ex 82 (.ex 83 (.conj (rule n 81 82 83)
    (witness 84 (rat 84) (pChange 88 81 82 83 84 90)))))
def pRelated (n : Nat) :=
  Formula.ex 85 (.ex 86 (.ex 87 (.conj (read (v 86) (v 87) zero (v 205))
    (.conj (boundedAll true 89 (v 85)
      (witness 88 (read (v 86) (v 87) (v 89) (v 88))
        (witness 90 (read (v 86) (v 87) (succ (v 89)) (v 90)) (pMove n))))
      (read (v 86) (v 87) (v 85) (v 204))))))
theorem relatedP (n : Nat) (hn : 99 < n) : Pos (pRelated n) := by
  have m : Pos (pMove n) := .ex _ (.ex _ (.ex _ (.both (.basic (ruleD _ _ _ _ hn))
    (.ex _ (.both (ratP _) (changeP ..))))))
  exact .ex _ (.ex _ (.ex _ (.both (.basic (readD ..)) (.both (.loop _ _ (by decide)
    (.ex _ (.both (.basic (readD ..)) (.ex _ (.both (.basic (readD ..)) m)))))
      (.basic (readD ..))))))
theorem sPMove (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (pMove n) ↔ Move w (book w r n) (r 88) (r 90) := by
  simp (disch := omega) [pMove,witness,sEx,sAnd,sRule,sRat,sPChange,bookUpdate,Move]
theorem sPRelated (r : Env w) (n : Nat) (hn : 99 < n) :
    S w r (pRelated n) ↔ Related w (book w r n) (r 205) (r 204) := by
  simp (disch := omega) [pRelated,sEx,sAnd,sRead,sLoop,witness,sPMove,bookUpdate,Related]

theorem selfRelated (R : Book w) (x : N) : Related w R x x := by
  obtain ⟨b,d,_,j⟩ := push w 0 0 0 x
  exact ⟨0,b,d,j.symm,fun i l => ((w.nn i).not_gt l).elim,j.symm⟩
theorem nextRelated {R : Book w} {x y z} (f : Related w R x y) (a : Move w R y z) :
    Related w R x z := by
  obtain ⟨i,b,d,e,t,rfl⟩ := f
  exact ⟨i+1,advanceRecord w (F' := fun _ => Move w R) e t a⟩
theorem bookHigh (r : Env w) (n i : Nat) (x : N) (h : n+6 < i) :
    book w (update r i x) n = book w r n := by
  simp (disch := omega) [book,update_of_ne]
theorem nfRelated (r : Env w) {x y} (f : NF w (book w r 110) x y) :
    Related w (book w r 110) x y := by
  obtain ⟨_,b,d,e,t,rfl⟩ := f
  refine along w (update r 205 x) _ _ _ (relatedP 110 (by decide))
    (fun _ z => Related w (book w r 110) x z) ?_ ?_ ?_
  · intro i z; simp (disch := decide) [sPRelated,bookHigh]
  · rw [← e]; exact selfRelated w _ _
  · intro i l a
    obtain ⟨h,_,j⟩ := t i l
    rcases j with ⟨_,k⟩|⟨m,s,p,q⟩
    · rwa [← k]
    · exact nextRelated w a ⟨h,m,s,p,_,(changeEq w q).2.2.1,q⟩

theorem relatedNF (r : Env w) (n : Nat) (hn : 99 < n) (kn : n < 190)
    (g : Good w (book w r n)) {x y z} (a : Related w (book w r n) x y)
    (f : NF w (book w r n) x z) : NF w (book w r n) y z := by
  obtain ⟨m,b,d,e,t,rfl⟩ := a
  refine along w (update r 205 z) m b d (nfP n 204 205 hn)
    (fun _ y => NF w (book w r n) y z) ?_ ?_ ?_
  · intro i y; simp (disch := omega) [sPNF,bookHigh]
  · rwa [← e]
  · exact fun i l j => moveNF w ⟨r,n,hn,rfl⟩ g (t i l) j

theorem reducedZero (R : Book w) : Reduced w R 0 :=
  ⟨rowZero w,fun _ _ => outside w (by rw [sizeZero]; exact w.nn _)⟩
theorem kernelIff (r : Env w) (g : Good w (book w r 110)) {x y}
    (f : NF w (book w r 110) x y) : y = 0 ↔ Related w (book w r 110) x 0 := by
  constructor
  · rintro rfl; exact nfRelated w r f
  · intro a
    exact (nfFix w (relatedNF w r 110 (by decide) (by decide) g a f) (reducedZero ..)).symm

theorem kernel : Expected.kernel := by
  constructor
  · apply prove
    intro W r
    simp (disch := decide) [sImp,sRules,sNF,sAnd,sRelated,sAll,sIff,emptyRow,sEq,bookUpdate]
    intro g f
    exact ⟨nfRelated W r f,kernelIff W r g f⟩
  · apply prove
    intro W r
    simp (disch := decide) [sImp,sRules,sRule,sBasis,sCalc,sNF]
    exact fun g k b a f => nfRule W ⟨r,110,by decide,rfl⟩ g k b a f

def Extends (R R' : Book w) (h l t : N) :=
  Good w R' ∧ ∀ i j k, Has w R' i j k ↔ Has w R i j k ∨ (i = h ∧ j = l ∧ k = t)
theorem sExtends (r : Env w) (n m h l t : Nat) (hn : 99 < n) (hm : 99 < m)
    (hh : 99 < h) (hl : 99 < l) (ht : 99 < t) :
    S w r (extendsBy n m h l t) ↔ Extends w (book w r n) (book w r m) (r h) (r l) (r t) := by
  simp (disch := omega) [extendsBy,sAnd,sRules,sAll,sIff,sRule,sOr,sameCode,sEq,
    bookUpdate,update_of_ne,Extends]
theorem relatedMono {R R' : Book w} {h l t x y} (e : Extends w R R' h l t)
    (a : Related w R x y) : Related w R' x y := by
  obtain ⟨n,b,d,p,q,j⟩ := a
  refine ⟨n,b,d,p,fun i k => ?_,j⟩
  obtain ⟨u,v',s,o,g⟩ := q i k
  exact ⟨u,v',s,(e.2 ..).mpr (Or.inl o),g⟩

theorem zeroOfReduced {R : Book w} {x h l t} (b : Reduced w R x) (k : Has w R h l t) :
    c w x h = 0 := by
  obtain ⟨i,a,rfl,_⟩ := k
  rw [c,b.2 i a,scalarZero]
theorem replaceReduced {R R' : Book w} {h l t X T' Y}
    (e : Extends w R R' h l t) (a : Reduced w R X) (b : Reduced w R T')
    (j : size w T' ≤ h) (f : Replace w X h l T' Y) : Reduced w R' Y := by
  have d := (changeEq w f).2.1
  refine ⟨d,fun i k => ?_⟩
  have p : Has w R' (R'.left i) (R'.factor i) (R'.rhs i) := ⟨i,k,rfl,rfl,rfl⟩
  rw [← vC w d,replacement w f]
  by_cases q : R'.left i = h
  · simp [q,cOutside w j]; rfl
  have m := ((e.2 ..).mp p).resolve_right fun o => q o.1
  simp [q,zeroOfReduced w a m,zeroOfReduced w b m]
  rfl

theorem fixedNF {R : Book w} (u : Coded w R) (g : Good w R) {x} (a : Reduced w R x) :
    NF w R x x := by
  obtain ⟨y,f⟩ := nfExists w u g a.1
  exact (nfFix w f a).symm ▸ f
theorem lowerReduced {R R' : Book w} {h l t y} (e : Extends w R R' h l t)
    (b : Reduced w R y) (j : size w y ≤ h) : Reduced w R' y := by
  refine ⟨b.1,fun i k => ?_⟩
  have p : Has w R' (R'.left i) (R'.factor i) (R'.rhs i) := ⟨i,k,rfl,rfl,rfl⟩
  rcases (e.2 ..).mp p with m|⟨q,_⟩
  · rw [← vC w b.1,zeroOfReduced w b m]; rfl
  · rw [q]; exact outside w j

theorem transferNF (r : Env w) {h l t x y z}
    (e : Extends w (book w r 110) (book w r 120) h l t)
    (a : NF w (book w r 110) x y) (b : NF w (book w r 120) x z) :
    NF w (book w r 120) y z :=
  relatedNF w r 120 (by decide) (by decide) e.1 (relatedMono w e (nfRelated w r a)) b

theorem underExtension (r : Env w) {h l t x X T' y}
    (g : Good w (book w r 110)) (v' : ValidRule w h l t)
    (e : Extends w (book w r 110) (book w r 120) h l t)
    (a : NF w (book w r 110) x X) (b : NF w (book w r 110) t T')
    (f : Replace w X h l T' y) : NF w (book w r 120) x y := by
  have u : Coded w (book w r 120) := ⟨r,120,by decide,rfl⟩
  have k : Has w (book w r 120) h l t := (e.2 ..).mpr (Or.inr ⟨rfl,rfl,rfl⟩)
  have j := (nfLow w g b v'.2.2.2).2
  have d := nfReduced w g b
  have ft := fixedNF w u e.1 (lowerReduced w e d j)
  have fy := fixedNF w u e.1 (replaceReduced w e (nfReduced w g a) d j f)
  obtain ⟨z,fz⟩ := nfExists w u e.1 a.1
  obtain ⟨s,fs⟩ := nfExists w u e.1 b.1
  have ft' : NF w (book w r 120) t T' := by
    have eq := nfUnique w e.1 (transferNF w r e b fs) ft
    exact eq ▸ fs
  obtain ⟨p,bp⟩ := basisExists w h
  obtain ⟨P',fp⟩ := nfExists w u e.1 bp.1
  obtain ⟨q,m⟩ := calcExists w (p := true) (x := l) v'.1 b.1
  have o := nfScale w u e.1 m ft' (nfRule w u e.1 k bp m fp)
  suffices y = z by rwa [this]
  apply cExt w fy.1 (nfReduced w e.1 fz).1
  intro i
  have eq := imageChange w u e.1 bp f (transferNF w r e a fz) fy fp ft i
  rw [scaleEq w o] at eq
  exact add_right_cancel eq

theorem extensionIff (r : Env w) {h l t x X T' y}
    (g : Good w (book w r 110)) (v' : ValidRule w h l t)
    (e : Extends w (book w r 110) (book w r 120) h l t)
    (a : NF w (book w r 110) x X) (b : NF w (book w r 110) t T') :
    NF w (book w r 120) x y ↔ Replace w X h l T' y := by
  refine ⟨?_,underExtension w r g v' e a b⟩
  intro f
  have j := (nfReduced w g a).1
  obtain ⟨z,k⟩ := changeExists w (h := h) j (can w j h) v'.1 (nfReduced w g b).1
  rw [nfUnique w e.1 f (underExtension w r g v' e a b k)]
  exact k

theorem extension : Expected.extension := by
  apply prove
  intro W r
  simp (disch := decide) [sImp,sRules,sFree,sValidRule,sExtends,sNF,sAll,sIff,
    sReplace,bookUpdate]
  exact fun g _ v' e a b _ => extensionIff W r g v' e a b

theorem exceptional : Expected.exceptional := by
  apply prove
  intro W r
  simp (disch := decide) [sImp,sRules,sFree,sValidRule,sExtends,sNF,sNeg,emptyRow,sEq,sameCode]
  intro g _ v' j a ax b bt e d z f k
  rw [z] at f k
  have p := (extensionIff W r g v' e a b).mp f
  let s := fun i : Nat => if 120 ≤ i then r (i+10) else r i
  have l : book W s 110 = book W r 110 := by simp [book,s]
  have m : book W s 120 = book W r 130 := by simp [book,s]
  have q : NF W (book W r 130) (r 100) 0 ↔ Replace W (r 101) (r 102) (r 108) (r 105) 0 := by
    rw [← m]
    exact extensionIff W s (by rwa [l]) j (by rwa [l,m]) (by rwa [l]) (by rwa [l])
  exact uniqueKill W ax bt p (q.mp k)

/-- Witnesses for the extension hypotheses can be obtained just by
pushing one entry onto each of the three parallel beta records. -/
theorem appendValid {R U' : Book w} {h l t} (g : Good w R) (f : Free w R h)
    (a : ValidRule w h l t) (e : U'.count = R.count+1)
    (p : ∀ i, i < R.count → U'.left i = R.left i)
    (q : ∀ i, i < R.count → U'.factor i = R.factor i)
    (s : ∀ i, i < R.count → U'.rhs i = R.rhs i)
    (x : U'.left R.count = h) (y : U'.factor R.count = l) (z : U'.rhs R.count = t) :
    Extends w R U' h l t := by
  constructor
  · intro i hi
    rw [e] at hi
    rcases below w hi with j|rfl
    · rw [p _ j,q _ j,s _ j]
      exact ⟨(g _ j).1,fun m k => by rw [p _ (k.trans j)]; exact (g _ j).2 m k⟩
    · rw [x,y,z]
      exact ⟨a,fun m k => by rw [p _ k]; exact f m k⟩
  · intro i j k
    unfold Has
    rw [e]
    constructor
    · rintro ⟨m,hm,b,c',d⟩
      rcases below w hm with u|rfl
      · exact Or.inl ⟨m,u,b.trans (p _ u),c'.trans (q _ u),d.trans (s _ u)⟩
      · exact Or.inr ⟨b.trans x,c'.trans y,d.trans z⟩
    · rintro (⟨m,u,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
      · exact ⟨m,(ltNext w).mpr u.le,(p _ u).symm,(q _ u).symm,(s _ u).symm⟩
      · exact ⟨_,(ltNext w).mpr le_rfl,x.symm,y.symm,z.symm⟩

theorem appendRule : Derives RCA0
    (.imp (rules 110) (.imp (freeAt 110 102) (.imp (admissible 102 103 104)
      (.ex 120 (.ex 121 (.ex 122 (.ex 123 (.ex 124 (.ex 125 (.ex 126
        (extendsBy 110 120 102 103 104))))))))))) := by
  apply prove
  intro W r
  simp (disch := decide) [sImp,sRules,sFree,sValidRule,sEx,sExtends,bookHigh]
  intro g f a
  obtain ⟨b,d,p,x⟩ := push W (r 111) (r 112) (r 110) (r 102)
  obtain ⟨u,v',q,y⟩ := push W (r 113) (r 114) (r 110) (r 103)
  obtain ⟨j,k,s,z⟩ := push W (r 115) (r 116) (r 110) (r 104)
  refine ⟨r 110 + 1,b,d,u,v',j,k,?_⟩
  simp [book]
  exact appendValid W (R := book W r 110) g f a rfl p q s x y z

theorem calculationTotal (p : Bool) : Derives RCA0
    (.imp (if p then rat 100 else vec 100) (.imp (vec 101) (.ex 102 (calcRow p 100 101 102)))) := by
  apply prove
  intro W r
  cases p <;> simp (disch := decide) [sImp,sRat,sVec,sEx,sCalc]
  · exact fun a b => calcExists W (x := r 100) (p := false) a b
  · exact fun a b => calcExists W (x := r 100) (p := true) a b

end
end PC2D1.FND05.RMReduction
