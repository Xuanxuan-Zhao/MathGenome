import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01

namespace PC2D1.FND05.RMArithmetic
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs D03 Function
open Arithmetic (zero succ add mul)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local notation "D" => Derives RCA0
variable (w : World)
local notation "N" => w.Num

def L (i : N) := (ontoP w i).choose
def H (i : N) := (ontoP w i).choose_spec.choose
theorem splitP (i : N) : i = P w (L w i) (H w i) := (ontoP w i).choose_spec.choose_spec
@[simp] theorem lp (x y : N) : L w (P w x y) = x := (inject w (splitP w (P w x y)).symm).1
@[simp] theorem hp (x y : N) : H w (P w x y) = y := (inject w (splitP w (P w x y)).symm).2

theorem sPair (r : Env w) (i j k : Nat) (b : Formula) (hi : i ≠ j) (hk : i ≠ k) (hj : j ≠ k) :
    S w r (boundedEx false j (v i) (boundedEx false k (v i)
      (.conj (tri (v j) (v k) (v i)) b))) ↔
    S w (update (update r j (L w (r i))) k (H w (r i))) b := by
  simp [sBound _ _ j i _ hi.symm,sBound _ _ k i _ hk.symm,sAnd,sTri,hi,hk,hj]
  constructor
  · rintro ⟨a,_,c,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := inject w (e.symm.trans (splitP w (r i)))
    exact h
  · intro h
    have u := coord w (L w (r i)) (H w (r i))
    rw [← splitP] at u
    exact ⟨_,u.1,_,u.2,splitP ..,h⟩

theorem sUnpack (r : Env w) (i a : Nat) (b : Formula) (hi : i < a) :
    S w r (unpack i a b) ↔
    S w (update (update (update (update r (a+3) (L w (r i))) (a+2) (H w (r i)))
      a (L w (L w (r i)))) (a+1) (H w (L w (r i)))) b := by
  unfold unpack
  rw [sPair w _ i (a+3) (a+2) _ (by omega) (by omega) (by omega),
    sPair w _ (a+3) a (a+1) _ (by omega) (by omega) (by omega)]
  simp

theorem unpackD {i a : Nat} (hi : i < a) {b} (h : Delta0 b) : Delta0 (unpack i a b) := by
  have d (x y : Nat) (e : x ≠ y) : x ∉ (v y).varFinset := by
    simp [v,FirstOrder.Language.Term.varFinset,e]
  exact .ex false _ _ (d _ _ (by omega)) (.ex false _ _ (d _ _ (by omega))
    (dc (.equal ..) (.ex false _ _ (d _ _ (by omega)) (.ex false _ _ (d _ _ (by omega))
      (dc (.equal ..) h)))))

def digit (q : Bool) (d : N) := if q then d+1 else 1
def valF (q : Bool) (i : N) : F N := ⟨L w (L w i),H w (L w i),digit w q (H w i)⟩
def C (x y : F N) := x.p*y.d + y.n*x.d
def Eqv (x y : F N) := C w x y = C w y x
def Less (x y : F N) := C w x y < C w y x
def evalF (r : Env w) (x : R) : F N := ⟨E w r x.p,E w r x.n,E w r x.d⟩
theorem sEqF (r : Env w) (x y : R) : S w r (eqF x y) ↔ Eqv w (evalF w r x) (evalF w r y) := by
  simp [eqF,cross,sEq,ea,D03.em,Eqv,C,evalF]
theorem sLtF (r : Env w) (x y : R) : S w r (ltF x y) ↔ Less w (evalF w r x) (evalF w r y) := by
  simp [ltF,cross,sLt,ea,D03.em,Less,C,evalF]
theorem evalRaw (r : Env w) (q a) : evalF w r (raw q a) =
    ⟨r a,r (a+1),digit w q (r (a+2))⟩ := by cases q <;> simp [evalF,raw,digit]
theorem pos (x : N) : 0 < x+1 := lt_of_le_of_lt (w.nn _) ((w.discrete ..).mp le_rfl)
theorem den (q i) : 0 < (valF w q i).d := by cases q <;> simp [valF,digit,pos]

theorem cancel {d : N} (h : 0 < d) {a b : N} : a*d = b*d ↔ a = b :=
  (show StrictMono (fun x : N => x*d) from fun _ _ e => mul_lt_mul_of_pos_right e h).injective.eq_iff

theorem transfer {x y z : F N} (hx : 0 < x.d) (hy : 0 < y.d) (e : Eqv w x y) :
    (Eqv w x z ↔ Eqv w y z) ∧ (Less w x z ↔ Less w y z) := by
  have a : C w x z * y.d + y.n*x.d*z.d = C w y z * x.d + x.n*y.d*z.d := by
    calc
      _ = C w x y * z.d + z.n*x.d*y.d := by unfold C; ring
      _ = _ := by rw [show C w x y = C w y x from e]; unfold C; ring
  have b : C w z x * y.d + y.n*x.d*z.d = C w z y * x.d + x.n*y.d*z.d := by unfold C; ring
  constructor
  · unfold Eqv
    rw [← cancel w hy, ← add_left_inj (y.n*x.d*z.d), a,b,add_left_inj,cancel w hx]
  · unfold Less
    rw [← mul_lt_mul_iff_left₀ hy, ← add_lt_add_iff_right (y.n*x.d*z.d),a,b,
      add_lt_add_iff_right,mul_lt_mul_iff_left₀ hx]

def Min (q : Bool) (i : N) (x : F N) := ∀ j, j < i → ¬ Eqv w (valF w q j) x
def Canon (q : Bool) (i : N) := Min w q i (valF w q i)
def Name (q : Bool) (i : N) (x : F N) := Canon w q i ∧ Eqv w (valF w q i) x

theorem minD (q i x) (h : i < 39) : Delta0 (minimal q i x) :=
  dl (by omega) (.neg (unpackD (by decide) (.equal ..)))
theorem domainD (q) : Delta0 (domain q 0) := unpackD (by decide) (minD _ _ _ (by decide))
theorem nameD (q x) : Delta0 (names q 3 x) :=
  unpackD (by decide) (dc (minD _ _ _ (by decide)) (.equal ..))
theorem sMin (r : Env w) (q : Bool) (i : Nat) (hi : i < 39) :
    S w r (minimal q i (raw q 30)) ↔ Min w q (r i) (evalF w r (raw q 30)) := by
  simp [minimal,sLoop _ _ 39 i _ (by omega),sNeg,sUnpack _ _ 39 40 _ (by decide),
    sEqF,evalRaw,Min,valF]
theorem sDomain (r : Env w) (q i) (hi : i < 30) :
    S w r (domain q i) ↔ Canon w q (r i) := by
  simp [domain,sUnpack _ _ i 30 _ hi,sMin _ _ q i (by omega),evalRaw,Canon,valF,
    show i ≠ 30 by omega, show i ≠ 31 by omega, show i ≠ 32 by omega, show i ≠ 33 by omega]

theorem uniqueName (q : Bool) {i j} {x : F N} (hx : 0 < x.d) (hi : Name w q i x) (hj : Name w q j x) :
    j = i := by
  have eq : Eqv w (valF w q i) (valF w q j) := by
    have d : 0 < x.d → Eqv w (valF w q i) (valF w q j) := fun h =>
      (transfer w (den w q i) h hi.2).1.mpr (Eq.symm hj.2)
    exact d hx
  exact le_antisymm (le_of_not_gt fun l => hj.1 _ l eq)
    (le_of_not_gt fun l => hi.1 _ l (Eq.symm eq))

theorem nameTot (q : Bool) (x : F N) (hx : 0 < x.d) (hq : q = false → x.d = 1) :
    Tot w (fun i => Name w q i x) := by
  refine ⟨?_,fun _ h _ k => uniqueName w q hx h k⟩
  obtain ⟨d,hd⟩ : ∃ d, digit w q d = x.d := by
    cases q
    · exact ⟨0,(hq rfl).symm⟩
    · obtain ⟨d,e⟩ := w.diff (w.oneLe hx)
      exact ⟨d,(add_comm d 1).trans e⟩
  let r : Env w := update (update (fun _ => d) 30 x.p) 31 x.n
  let u := P w (P w x.p x.n) d
  have e : valF w q u = x := by simp [u,valF,hd]
  by_contra bad
  have f : Min w q (u+1) x := by
    refine ind w r 3 (.basic (minD q 3 (raw q 30) (by decide))) (fun n => Min w q n x)
      ?_ (fun j h => ((w.nn _).not_gt h).elim) ?_ _
    · intro n
      simp [sMin _ _ q 3 (by decide),evalRaw,r,hd]
    · intro n h i hi he
      rcases below w hi with l|rfl
      · exact h _ l he
      refine bad ⟨_,?_,he⟩
      intro j hj hj'
      exact h j hj ((transfer w (den w q i) hx he).1.mp (Eq.symm hj') |>.symm)
  exact f u ((w.discrete ..).mp le_rfl) (by rw [e]; rfl)

def put (r : Env w) (a : Nat) (i : N) :=
  update (update (update (update r (a+3) (L w i)) (a+2) (H w i))
    a (L w (L w i))) (a+1) (H w (L w i))
theorem sNames (r : Env w) (q x) : S w r (names q 3 x) ↔
    Name w q (r 3) (evalF w (put w r 30 (r 3)) x) := by
  simp [names,sUnpack _ _ 3 30 _ (by decide),sAnd,sMin _ _ q 3 (by decide),evalRaw,
    sEqF,Name,Canon,valF,put]

theorem cmpD (q s) : Delta0 (compareF q s 0 7) := by
  apply unpackD (by decide : 0 < 10)
  apply unpackD (by decide : 7 < 20)
  cases s
  · exact .equal ..
  · exact .cmp true _ _

theorem comparisons (q s) : computed true
    (parallel (compareF q s 0 7) (compareF q s 0 7).neg) := by
  let a := compareF q s 0 7
  have f : 4 ∉ a.fv := by unfold a; cases s <;> cases q <;> decide
  have g : 3 ∉ a.fv := by unfold a; cases s <;> cases q <;> decide
  have h : 9 ∉ a.fv := by unfold a; cases s <;> cases q <;> decide
  have p := parallelP (.basic (cmpD q s)) (.basic (.neg (cmpD q s)))
  refine ⟨p,makeGraph p (parFresh (by decide) f f) (parFresh (by decide) h h) (prove _ ?_)⟩
  intro W r
  simp only [function,inputs,ite_true,sImp,sAll]
  intro _ x y
  apply parTot (q := a.neg) _ _ g g f f
  rw [sNeg,not_not]

theorem domainSet (q) : D (.exSet 0 (.all 0 (.iff (.mem (v 0) 0) (domain q 0)))) := by
  let a := domain q 0
  have h : 0 ∉ a.fs := by unfold a; cases q <;> decide
  have mem : deltaInstance 0 0 a a.neg ∈ RCA0 :=
    Or.inr ⟨0,0,a,a.neg,sd (domainD q),sd (.neg (domainD q)),h,h,rfl⟩
  refine mp (RMLogic.specializeClosure ⟨.premise _ mem⟩) (prove _ ?_)
  intro W r
  simp [sAll,sIff,sNeg]

theorem codeEq (q) : D (.imp (domain q 0) (.imp (domain q 7)
    (.iff (compareF q false 0 7) (.equal (v 0) (v 7))))) := by
  apply prove
  intro W r
  simp [sImp,sDomain _ _ q 0 (by decide),sDomain _ _ q 7 (by decide),sIff,compareF,
    sUnpack _ _ 0 10 _ (by decide),sUnpack _ _ 7 20 _ (by decide),sEqF,evalRaw,sEq]
  intro h k
  change Eqv W (valF W q (r 0)) (valF W q (r 7)) ↔ _
  exact ⟨fun e => uniqueName W q (den W q (r 7)) ⟨k,rfl⟩ ⟨h,e⟩,fun e => by rw [e]; rfl⟩

theorem infiniteCodes (q) : D (.ex 3 (.conj (domain q 3) (lt (v 0) (v 3)))) := by
  apply prove
  intro W r
  simp [sEx,sAnd,sDomain _ _ q 3 (by decide),sLt]
  obtain ⟨i,h,e⟩ := (nameTot W q ⟨r 0+1,0,1⟩ zero_lt_one (fun _ => rfl)).1
  refine ⟨i,h,?_⟩
  simp [Eqv,C] at e
  have b (j : W.Num) : L W j ≤ j := by
    have t := (coord W (L W j) (H W j)).1
    rwa [← splitP] at t
  have m := W.leProd (r 0+1) (den W q i)
  exact lt_of_lt_of_le ((W.discrete ..).mp le_rfl) (m.trans
    ((le_add_of_nonneg_right (W.nn (valF W q i).n)).trans
      (e.ge.trans ((b _).trans (b _)))))

theorem opD (q o) : Delta0 (operation q o) := by
  apply unpackD (by decide : 0 < 10)
  apply unpackD (by decide : 7 < 20)
  cases o <;> try exact nameD .. 
  exact .imp (.neg (dc (.equal ..) (nameD ..))) (.imp
    (.neg (.ex false 8 (v 10) (by decide) (dc (.equal ..) (nameD ..))))
    (.ex false 8 (v 11) (by decide) (dc (.equal ..) (nameD ..))))

theorem invTot (a b d : N) :
    Tot w (fun i => (a = b ∧ Name w true i ⟨0,0,1⟩) ∨
      (∃ t, t ≤ a ∧ a = b + (t+1) ∧ Name w true i ⟨d,0,t+1⟩) ∨
      (∃ t, t ≤ b ∧ b = a + (t+1) ∧ Name w true i ⟨0,d,t+1⟩)) := by
  have strict (x y t : N) (e : x = y + (t+1)) : y < x := by
    rw [e]; exact lt_add_of_pos_right _ (pos w t)
  have diff (x y : N) (h : x < y) : ∃ t, t ≤ y ∧ y = x + (t+1) := by
    obtain ⟨t,e⟩ := w.diff ((w.discrete ..).mpr h)
    have g : y = x + (t+1) := by rw [← e]; ring
    refine ⟨t,?_,g⟩
    rw [g]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (w.nn x))
  rcases lt_trichotomy a b with l|l|l
  · obtain ⟨t,k,e⟩ := diff _ _ l
    have f (u) : a ≠ b + (u+1) := fun h => l.asymm (strict _ _ _ h)
    have g (u) : b = a + (u+1) ↔ u = t := by rw [e]; simp [eq_comm]
    simp only [l.ne,f,g,false_and,exists_false,and_false,false_or,
      and_left_comm (b := _ = t)]
    simpa [k] using nameTot w true ⟨0,d,t+1⟩ (pos w t) (by simp)
  · subst b
    have f (u) : a ≠ a + (u+1) := fun h => (strict _ _ _ h).ne rfl
    simpa [f] using nameTot w true ⟨0,0,1⟩ zero_lt_one (by simp)
  · obtain ⟨t,k,e⟩ := diff _ _ l
    have f (u) : b ≠ a + (u+1) := fun h => l.asymm (strict _ _ _ h)
    have g (u) : a = b + (u+1) ↔ u = t := by rw [e]; simp [eq_comm]
    simp only [Ne.symm l.ne,f,g,false_and,exists_false,and_false,or_false,false_or,
      and_left_comm (b := _ = t)]
    simpa [k] using nameTot w true ⟨d,0,t+1⟩ (pos w t) (by simp)

theorem eDigit (r : Env w) (q : Bool) (x : Tm) : E w r (if q then succ x else one) = digit w q (E w r x) := by cases q <;> simp [digit]

theorem ops (q o) (h : o = Op.inv → q = true) : computed true (operation q o) := by
  refine binaryGraph (.basic (opD q o)) (by cases q <;> cases o <;> decide)
    (by cases q <;> cases o <;> decide) ?_
  intro W r
  have a := den W q (r 0)
  have b := den W q (r 7)
  unfold valF at a b
  cases o <;> simp [operation,sUnpack _ _ 0 10 _ (by decide),sUnpack _ _ 7 20 _ (by decide),
    action,sNames,sOr,sAnd,sEq,sBound _ _ 8 10 _ (by decide),sBound _ _ 8 11 _ (by decide),
    put,evalF,opp,natF,plus,times,raw,ea,D03.em,eDigit] 
  all_goals try
    apply nameTot
    · first | exact zero_lt_one | exact a | exact mul_pos a b
    · intro hh; subst q; simp [digit]
  specialize h rfl
  subst q
  apply invTot

def A (x y : F N) : F N :=
  ⟨x.p*y.d+x.d*y.p,x.n*y.d+x.d*y.n,x.d*y.d⟩
def M (x y : F N) : F N :=
  ⟨x.p*y.p+x.n*y.n,x.n*y.p+x.p*y.n,x.d*y.d⟩
theorem evA (r : Env w) (x y : R) :
    evalF w r (plus x y) = A w (evalF w r x) (evalF w r y) := by
  simp [evalF,plus,A,ea,D03.em]
theorem evM (r : Env w) (x y : R) :
    evalF w r (times x y) = M w (evalF w r x) (evalF w r y) := by
  simp [evalF,times,M,ea,D03.em]

theorem transLess (x y z : F N) (hx : 0 < x.d) (hy : 0 < y.d) (hz : 0 < z.d)
    (a : Less w x y) (b : Less w y z) : Less w x z := by
  apply (mul_lt_mul_iff_left₀ hy).mp
  apply (add_lt_add_iff_right ((y.p+y.n)*x.d*z.d)).mp
  calc
    _ = C w x y*z.d + C w y z*x.d := by unfold C; ring
    _ < C w y x*z.d + C w z y*x.d :=
      add_lt_add (mul_lt_mul_of_pos_right a hz) (mul_lt_mul_of_pos_right b hx)
    _ = _ := by unfold C; ring

theorem addScale (x y z : F N) : C w (A w x z) (A w y z) =
    C w x y*(z.d*z.d) + (z.p+z.n)*x.d*y.d*z.d := by simp only [A,C]; ring
theorem addRules (x y z : F N) (hz : 0 < z.d) :
    (Less w (A w x z) (A w y z) ↔ Less w x y) ∧
    (Eqv w x y → Eqv w (A w x z) (A w y z)) := by
  unfold Less Eqv
  rw [addScale,addScale,show (z.p+z.n)*y.d*x.d*z.d = (z.p+z.n)*x.d*y.d*z.d by ring]
  exact ⟨(add_lt_add_iff_right _).trans (mul_lt_mul_iff_left₀ (mul_pos hz hz)),
    fun e => by rw [e]⟩

theorem mulRule (x y z : F N) (e : Eqv w x y) : Eqv w (M w x z) (M w y z) := by
  unfold Eqv at *
  calc
    _ = C w x y*z.p*z.d + C w y x*z.n*z.d := by simp only [C,M]; ring
    _ = C w y x*z.p*z.d + C w x y*z.n*z.d := by rw [e]
    _ = _ := by simp only [C,M]; ring

theorem posMul (x y : F N) (a : x.n < x.p) (b : y.n < y.p) :
    (M w x y).n < (M w x y).p := by
  obtain ⟨i,h⟩ := w.diff a.le
  have k : 0 < i := (lt_add_iff_pos_right _).mp (h.symm ▸ a : x.n < x.n + i)
  simp only [M,← h]
  calc
    _ = x.n*y.p + x.n*y.n + i*y.n := by ring
    _ < x.n*y.p + x.n*y.n + i*y.p := add_lt_add_right (mul_lt_mul_of_pos_left b k) _
    _ = _ := by ring

theorem lawProof (q : Bool) : ∀ f ∈ laws (raw q 10) (raw q 20) (raw q 30), D f := by
  intro f hf
  apply prove
  intro W r
  suffices ∀ g ∈ laws (raw q 10) (raw q 20) (raw q 30), S W r g from this f hf
  let x := evalF W r (raw q 10)
  let y := evalF W r (raw q 20)
  let z := evalF W r (raw q 30)
  have hd (i) : 0 < (evalF W r (raw q i)).d := by
    cases q <;> simp [evalRaw,digit,pos]
  simp only [laws,List.forall_mem_cons,sEqF,sLtF,sAnd,sImp,
    sIff,sOr,sEq,evA,evM]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,lt_trichotomy _ _,
    transLess W x y z (hd _) (hd _) (hd _),(addRules W x y z (hd _)).1,?_,
    fun e => ⟨(addRules W x y z (hd _)).2 e,mulRule W x y z e,transfer W (hd _) (hd _) e⟩,?_,?_⟩
  · simp only [Eqv,A,C]; ring
  · simp only [Eqv,A,C]; ring
  · simp [Eqv,A,C,Z,natF,evalF]
  · simp [Eqv,A,C,Z,natF,evalF,opp]; ring
  · simp only [Eqv,M,C]; ring
  · simp only [Eqv,M,C]; ring
  · simp [Eqv,M,C,U,natF,evalF]
  · simp only [Eqv,M,A,C]; ring
  · simp [Less,C,Z,U,natF,evalF]
  · simp [Less,C,Z,natF,evalF]
    exact posMul W x y
  · simp [ea,Eqv,M,C,U,natF,evalF]
    intro e; rw [e]; ring
  · simp [ea,Eqv,M,C,U,natF,evalF]
    intro e; rw [e]; ring

theorem arithmetic : Expected.arithmetic := fun q =>
  ⟨domainD q,domainSet q,fun s => ⟨cmpD q s,comparisons q s⟩,ops q,codeEq q,infiniteCodes q,lawProof q⟩

theorem compat : compatible initial advance := by
  unfold compatible omits
  constructor
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i hi; simp at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide

theorem powP : Pos power := historyP (.basic (.equal ..)) (.basic (.equal ..))
def Pow (b n p : N) := Run w (fun y => y = 1) (fun _ x y => y = x*(b+1+1)) n p
theorem sPower (r : Env w) : S w r power ↔ Pow w (r 0) (r 7) (r 3) := by
  have e := sHistory w r compat (r 7) (r 3)
  simpa [Pow,Run,Trace,Init,Step,initial,advance,radix,sEq,D03.em,power] using e

theorem powTot (b n : N) : Tot w (Pow w b n) := by
  let r : Env w := fun _ => b
  have h : Tot w (Init w r initial) := by simp [Tot,Un,Init,initial,sEq]
  have k (i x) : Tot w (Step w r advance i x) := by
    simp [Tot,Un,Step,advance,sEq,radix,D03.em]
  have e := runTot w r (.basic (.equal ..)) (.basic (.equal ..)) compat h k n
  simpa [Tot,Un,Pow,Run,Trace,Init,Step,initial,advance,radix,sEq,D03.em,r] using e

theorem powGraph : computed true power := by
  refine binaryGraph powP (histFresh compat 4 (.inl rfl)) (histFresh compat 9 (.inr rfl)) ?_
  intro W r
  simp only [sPower]
  simpa using powTot W (r 0) (r 7)

theorem powNext {b n p : N} (h : Pow w b n p) : Pow w b (n+1) (p*(b+1+1)) := by
  obtain ⟨u,d,⟨e,f⟩,rfl⟩ := h
  obtain ⟨t,l,g,k⟩ := push w u d (n+1) (entry w u d n*(b+1+1))
  refine ⟨t,l,⟨?_,?_⟩,k.symm⟩
  · rw [g _ (pos w n)]; exact e
  · intro i hi
    rw [g i hi]
    rcases below w hi with a|rfl
    · rw [g (i+1) (add_lt_add_left a _)]
      exact f i a
    · exact k

theorem powBound {b n p : N} (h : Pow w b n p) : n < p := by
  have f : ∃ y, Pow w b n y ∧ n < y := by
    refine ind w (fun _ => b) 7 (.ex 3 (.both powP (.basic (.cmp true (v 7) (v 3)))))
      (fun i => ∃ y, Pow w b i y ∧ i < y) ?_ ?_ ?_ n
    · intro i; change S w _ (.ex 3 (.conj power (lt (v 7) (v 3)))) ↔ _; simp [sEx,sAnd,sPower,sLt]
    · obtain ⟨y,e⟩ := (powTot w b 0).1
      have g := e
      obtain ⟨u,d,⟨a,_⟩,rfl⟩ := g
      exact ⟨_,e,by rw [a]; exact zero_lt_one⟩
    · rintro i ⟨y,e,l⟩
      refine ⟨_,powNext w e,lt_of_le_of_lt ((w.discrete ..).mpr l) ?_⟩
      rw [mul_add,mul_one]
      exact lt_add_of_pos_left _ (mul_pos ((w.nn i).trans_lt l) (pos w b))
  obtain ⟨y,e,g⟩ := f
  rwa [(powTot w b n).2 y e p h]

theorem seriesGraph (s : Bool) : computed true (series s) := by
  have d : Pos (series s) := .ex 8 (.both (.ex 3 (.both powP (.basic (.equal ..))))
    (.basic (nameD ..)))
  refine binaryGraph d (by cases s <;> decide) (by cases s <;> decide) ?_
  intro W r
  obtain ⟨p,hp⟩ := (powTot W (r 0) (r 7)).1
  have h (y) : Pow W (r 0) (r 7) y ↔ y = p :=
    ⟨(powTot W _ _).2 _ hp _,fun e => e.symm ▸ hp⟩
  have k := (W.nn _).trans_lt (powBound W hp)
  cases s <;> simp [series,sEx,sAnd,sPower,sEq,sNames,put,evalF,geom,weight,h] <;>
    exact nameTot W true _ k (by simp)

theorem geometric : Expected.geometric := by
  refine ⟨powGraph,seriesGraph,prove _ ?_,prove _ ?_,prove _ ?_⟩
  · intro W r
    simp only [sImp,sPower,sAnd,sLt,ev,sEq,ez,sEqF,sLtF]
    intro h
    have b := powBound W h
    refine ⟨b,?_,?_,?_⟩
    · intro e
      rw [e] at h
      obtain ⟨t,d,⟨f,_⟩,g⟩ := h
      simp [Eqv,C,evalF,geom,Z,natF,g,f]
    · simp [Less,C,evalF,geom,U,natF]
    · simp [Eqv,C,evalF,geom,weight,radix,plus,ea,D03.em]
      ring
  · intro W r
    simp [sImp,sEx,sAnd,sEq,sPower,radix,D03.em]
    exact powNext W
  · intro W r
    simp [sImp,sEx,sAnd,sEq,sPower,sLt,ltF,cross,raw,D03.em,ea]
    intro h
    obtain ⟨p,hp⟩ := (powTot W 0 ((1+1)*(r 12+1))).1
    refine ⟨_,p,hp,?_⟩
    calc
      _ < p + r 11*p := add_lt_add_left (powBound W hp) _
      _ = (r 11+1)*p := by ring
      _ ≤ r 10*p := mul_le_mul_of_nonneg_right ((W.discrete ..).mpr h) (W.nn _)

end
end PC2D1.FND05.RMArithmetic
