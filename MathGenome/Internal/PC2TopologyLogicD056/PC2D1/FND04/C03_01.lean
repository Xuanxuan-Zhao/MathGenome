import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Graph
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Records

namespace PC2D1.FND04.FiniteRecords
open Arithmetic HilbertSyntax PABase PACollect PAUnits PARecordExist Graph Function
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local instance] PAUnits.modelRing
attribute [local simp] ez es ea eb ev eqn impn alln exn conjn len ltn negn
noncomputable section
variable {N : Model}

def pk (x y : N) := S ((x+y)*(x+y)+x)
def mk (l b d : N) := pk l (pk b d)

theorem up (a : N) : a + 1 = S a := by change A a (S Z) = _; rw [asu,az]
theorem posS (a : N) : R Z (S a) := succD.mpr (botD _)
theorem plus (a b : N) : D a (a+b) := ⟨b,ac _ _⟩
theorem shift {a b c : N} (h : R a b) (k : D b c) : R a c := transD h k

theorem pairBounds (x y : N) : R x (pk x y) ∧ R y (pk x y) := by
  have sq (s : N) : D s (s*s) := by
    by_cases e : s = Z
    · rw [e]; exact botD _
    have k := timesD s (positive e)
    change D (1*s) _ at k
    rwa [one_mul] at k
  exact ⟨succD.mpr ⟨_,rfl⟩,succD.mpr (transD (show D y (x+y) from ⟨x,rfl⟩)
    (transD (sq _) (plus _ _)))⟩

theorem apart (x y a b : N) (h : R (x+y) (a+b)) : R (pk x y) (pk a b) := by
  apply succD.mpr
  let s := x+y
  have lt : R (s*s+x) (S s * S s) := by
    refine ⟨y+s,?_⟩
    change (y+s)+S (s*s+x) = S s * S s
    simp only [← up,s]
    ring
  apply shift lt
  apply transD (timesD _ h)
  rw [bc (a+b) (S s)]
  exact transD (timesD _ h) (plus _ _)

theorem pairInj {x y a b : N} (h : pk x y = pk a b) : x = a ∧ y = b := by
  rcases tri (x+y) (a+b) with l|e|l
  · exact (excl (apart _ _ _ _ l) (h ▸ reflD _)).elim
  · unfold pk at h
    rw [e] at h
    have p : x = a := leftCancel _ _ _ (inj h)
    exact ⟨p,leftCancel _ _ _ (p ▸ e)⟩
  · exact (excl (apart _ _ _ _ l) (h ▸ reflD _)).elim

def Decode (r x y : N) := (∀ a, R a r → ∀ b, R b r → pk a b = r → x = a ∧ y = b) ∧
  ((∀ a, R a r → ∀ b, R b r → pk a b ≠ r) → x = Z ∧ y = Z)

theorem decoded (r : N) : ∃ x y, Decode r x y := by
  by_cases e : ∃ a b, pk a b = r
  · obtain ⟨a,b,rfl⟩ := e
    exact ⟨a,b,fun _ _ _ _ h => pairInj h.symm,fun k =>
      (k a (pairBounds a b).1 b (pairBounds a b).2 rfl).elim⟩
  exact ⟨Z,Z,fun a _ b _ h => (e ⟨a,b,h⟩).elim,fun _ => ⟨rfl,rfl⟩⟩

def fst (r : N) := (decoded r).choose
def snd (r : N) := (decoded r).choose_spec.choose
theorem decodeIff (r x y : N) : Decode r x y ↔ x = fst r ∧ y = snd r := by
  have k : Decode r (fst r) (snd r) := (decoded r).choose_spec.choose_spec
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; exact k⟩
  by_cases e : ∃ a b, pk a b = r
  · obtain ⟨a,b,rfl⟩ := e
    have u := pairBounds a b
    rw [(k.1 a u.1 b u.2 rfl).1,(k.1 a u.1 b u.2 rfl).2]
    exact h.1 a u.1 b u.2 rfl
  have f : ∀ a, R a r → ∀ b, R b r → pk a b ≠ r := fun a _ b _ eq => e ⟨a,b,eq⟩
  rw [(k.2 f).1,(k.2 f).2]
  exact h.2 f

@[simp] theorem fstPk (x y : N) : fst (pk x y) = x :=
  (((decoded (pk x y)).choose_spec.choose_spec).1 x (pairBounds x y).1 y (pairBounds x y).2 rfl).1
@[simp] theorem sndPk (x y : N) : snd (pk x y) = y :=
  (((decoded (pk x y)).choose_spec.choose_spec).1 x (pairBounds x y).1 y (pairBounds x y).2 rfl).2

theorem remExists (b d i : N) : ∃ u, Read b d i u := by
  obtain ⟨q,hq,r,hr,h⟩ := hasDiv _ (modPos i d) b
  exact ⟨r,hr,q,hq,h⟩
def rem (b d i : N) := (remExists b d i).choose
theorem remIff (b d i u : N) : Read b d i u ↔ u = rem b d i :=
  ⟨fun h => sameRead h (remExists b d i).choose_spec,by
    rintro rfl; exact (remExists b d i).choose_spec⟩

def facTerm (flag : Bool) (d i : N) := if flag then ModM i d else S i
def ProdRel (flag : Bool) (d j y : N) := Runs (N := N) (fun u => u = 1)
  (fun i u w => w = u * facTerm flag d i) j y

local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj
local infix:50 " ≐ " => Formula.equal

def rd (b d i y : T) : F :=
  let m := add (succ zero) (mul (add i (succ zero)) d)
  comparison false y b ⋏ boundedEx false 40 b
    ((b ≐ add (mul (v 40) m) y) ⋏ comparison true y m)

theorem rdDelta (b d i y : T) (h : 40 ∉ b.varFinset) : Delta0 (rd b d i y) :=
  both (.cmp false _ _) (.ex false 40 b h (both (.equal _ _) (.cmp true _ _)))

def factor (flag : Bool) (d i : T) : T :=
  if flag then add (succ zero) (mul (add i (succ zero)) d) else succ i

def traceF (flag : Bool) (d j y : T) : F :=
  .ex 30 (.ex 31 (
    Formula.ex 33 (rd (v 30) (v 31) zero (v 33) ⋏ (v 33 ≐ succ zero)) ⋏
    boundedAll true 32 j (.ex 33 (.ex 34 (
      rd (v 30) (v 31) (v 32) (v 33) ⋏ rd (v 30) (v 31) (succ (v 32)) (v 34) ⋏
      (v 34 ≐ mul (v 33) (factor flag d (v 32)))))) ⋏ rd (v 30) (v 31) j y))

theorem tracePos (flag : Bool) (d j y : T) (h : 32 ∉ j.varFinset) :
    Positive (traceF flag d j y) :=
  .ex 30 (.ex 31 (.conj (.ex 33 (.bounded (both (rdDelta _ _ _ _ (by decide)) (.equal _ _))))
    (.conj (.all true 32 j h (.ex 33 (.ex 34 (.bounded
      (both (rdDelta _ _ _ _ (by decide)) (both (rdDelta _ _ _ _ (by decide)) (.equal _ _)))))))
      (.bounded (rdDelta _ _ _ _ (by decide))))))

theorem traceSat (flag : Bool) (d j y : Nat) (hd : d < 30) (hj : j < 30) (hy : y < 30)
    (ρ : Nat → N) : sat ρ (traceF flag (v d) (v j) (v y)) ↔ ProdRel flag (ρ d) (ρ j) (ρ y) := by
  cases flag <;>
    simp (disch := omega) [traceF,rd,factor,boundedAll,boundedEx,comparison,
      ProdRel,Runs,facTerm,Read,PABase.Div,ModM,-and_imp] <;> rfl

def GoodProd (flag : Bool) (d j : N) :=
  ∃ y, ProdRel flag d j y ∧ (∀ z, ProdRel flag d j z → z = y) ∧
    R Z y ∧ ∀ i, R i j → DivBy (facTerm flag d i) y

theorem prodGood (flag : Bool) (d : N) : ∀ j, GoodProd flag d j := by
  let a : F := .ex 1 (traceF flag (v 4) (v 0) (v 1) ⋏
    (Formula.all 2 (traceF flag (v 4) (v 0) (v 2) ⟹ (v 2 ≐ v 1))) ⋏
    Arithmetic.lt zero (v 1) ⋏ Formula.all 3 (Arithmetic.lt (v 3) (v 0) ⟹
      divides (factor flag (v 4) (v 3)) (v 1)))
  refine ind a 0 (fun _ => d) (GoodProd flag d) ?_ ?_ ?_
  · intro j
    simp (disch := decide) [a,traceSat,GoodProd,divides,DivBy,-and_imp]
    cases flag <;> simp [factor,facTerm,ModM] <;> rfl
  · exact ⟨1,runZero.mpr rfl,fun _ h => (runZero (g := fun u : N => u = 1) (h := fun i u w => w = u * facTerm flag d i)).mp h,posS _,fun i h => (excl h (botD i)).elim⟩
  rintro j ⟨y,h,uniq,pos,dvd⟩
  let t := facTerm flag d j
  have pt : R Z t := by cases flag; exact posS _; exact modPos _ _
  refine ⟨y*t,runSucc.mpr ⟨y,h,rfl⟩,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,eq⟩ := runSucc.mp hz
    exact eq.trans (by rw [uniq w hw])
  · have k := timesR pt pos
    rw [zb] at k
    exact k
  · intro i hi
    rcases splitD (succD.mp hi) with l|e
    · rw [mul_comm]
      exact dvdScale _ (dvd i l)
    · subst i; exact ⟨y,rfl⟩

def prodM (flag : Bool) (d j : N) := (prodGood flag d j).choose
theorem prodIff (flag : Bool) (d j y : N) : ProdRel flag d j y ↔ y = prodM flag d j :=
  ⟨(prodGood flag d j).choose_spec.2.1 y,by rintro rfl; exact (prodGood flag d j).choose_spec.1⟩

def strideM (l k : N) := S k * prodM false Z l

theorem big (l k : N) : LargeM l k (strideM l k) := by
  have h := (prodGood false (Z : N) l).choose_spec.2.2
  constructor
  · have s := timesD (S k) h.1
    change D (1*S k) (prodM false Z l * S k) at s
    rwa [one_mul,mul_comm] at s
  · intro t ht le
    obtain ⟨i,rfl⟩ := pred t (fun e => excl ht (e ▸ reflD _))
    exact dvdScale _ (h.2 i le)

def Fits (l b d x e c : N) :=
  (∀ i, R i l → ∀ u, D u b → Read b d i u → Read c e i u) ∧ Read c e l x

theorem fitsSome (l b d x e : N) (he : LargeM (S l) (b+x) e) :
    ∃ c, Fits l b d x e c := by
  let ρ := fun i : Nat => if i = 2 then l else if i = 20 then b else if i = 21 then d else x
  let η := update ρ 23 l
  have eq (i u : N) : Holds extended (params η) i u ↔
      (R i l → Read b d i u) ∧ (i = l → u = x) := by
    simpa [ρ,η] using extendedSat ρ i u
  have hp : ∀ i, R i (S l) → ∃ u, D u (b+x) ∧ Holds extended (params η) i u := by
    intro i hi
    rcases splitD (succD.mp hi) with lt|rfl
    · obtain ⟨u,hu⟩ := remExists b d i
      exact ⟨u,transD hu.1 (plus _ _),(eq i u).mpr ⟨fun _ => hu,
        fun f => (excl lt (f ▸ reflD _)).elim⟩⟩
    exact ⟨x,⟨b,rfl⟩,(eq _ x).mpr ⟨fun lt => (excl lt (reflD _)).elim,fun _ => rfl⟩⟩
  obtain ⟨c,hc⟩ := construct extended η _ _ _ he hp
  refine ⟨c,?_,?_⟩
  · intro i hi u _ hu
    obtain ⟨w,_,hw,r⟩ := hc i (succD.mpr (weakR hi))
    exact sameRead ((eq i w).mp hw |>.1 hi) hu ▸ r
  obtain ⟨w,_,hw,r⟩ := hc l (reflD _)
  exact ((eq l w).mp hw).2 rfl ▸ r

theorem reduced {l b d x e c : N} (ok : Fits l b d x e c) :
    ∃ r, R r (prodM true e (S l)) ∧ Fits l b d x e r := by
  let m := prodM true e (S l)
  have h := (prodGood true e (S l)).choose_spec.2.2
  obtain ⟨q,_,r,_,eq,lt⟩ := hasDiv m h.1 c
  change c = q*m+r at eq
  have save (i u : N) (hi : R i (S l)) (hr : Read c e i u) : Read r e i u := by
    obtain ⟨a,ha⟩ := h.2 i hi
    change m = a * ModM i e at ha
    obtain ⟨_,p,_,ep,hp⟩ := hr
    change c = p * ModM i e + u at ep
    apply toRead hp
    refine ⟨q*a,p,?_⟩
    calc
      _ = q*m+r := by rw [ha]; ring
      _ = _ := by rw [← eq,ep,add_comm]
  exact ⟨r,lt,fun i hi u hu hr => save i u (succD.mpr (weakR hi)) (ok.1 i hi u hu hr),
    save l x (reflD _) ok.2⟩

def fitsF (l b d x e c : T) : F :=
  boundedAll true 21 l (boundedAll false 22 b
    (rd b d (v 21) (v 22) ⟹ rd c e (v 21) (v 22))) ⋏ rd c e l x

theorem fitsDelta (l b d x e c : T) (hl : 21 ∉ l.varFinset) (hb : 22 ∉ b.varFinset)
    (hb' : 40 ∉ b.varFinset) (hc : 40 ∉ c.varFinset) : Delta0 (fitsF l b d x e c) :=
  both (.all true 21 l hl (.all false 22 b hb (.imp (rdDelta _ _ _ _ hb')
    (rdDelta _ _ _ _ hc)))) (rdDelta _ _ _ _ hc)

theorem fitsSat (l b d x e c : Nat) (hl : l < 21) (hb : b < 21) (hd : d < 21)
    (hx : x < 21) (he : e < 21) (hc : c < 21) (ρ : Nat → N) :
    sat ρ (fitsF (v l) (v b) (v d) (v x) (v e) (v c)) ↔ Fits (ρ l) (ρ b) (ρ d) (ρ x) (ρ e) (ρ c) := by
  simp (disch := omega) [fitsF,rd,boundedAll,boundedEx,comparison,Fits,Read,PABase.Div,ModM,-and_imp]
  rfl

def LeastFit (l b d x e c : N) := Fits l b d x e c ∧ ∀ t, R t c → ¬ Fits l b d x e t

theorem search (l b d x e : N) (h : LargeM (S l) (b+x) e) :
    ∃ c, LeastFit l b d x e c ∧ R c (prodM true e (S l)) := by
  obtain ⟨_,ok⟩ := fitsSome _ _ _ _ _ h
  obtain ⟨r,lt,hr⟩ := reduced ok
  let a := fitsF (v 1) (v 2) (v 3) (v 4) (v 5) (v 0)
  obtain ⟨i,hi⟩ := fresh (insert 0 a.fv)
  simp at hi
  let ρ := fun i : Nat => match i with | 1 => l | 2 => b | 3 => d | 4 => x | _ => e
  obtain ⟨c,hc,minc⟩ := minimumWitness a 0 i hi.2 (Ne.symm hi.1) ρ (Fits l b d x e)
    (by intro t; simp (disch := decide) [a,fitsSat,ρ]) r hr
  refine ⟨c,⟨hc,minc⟩,transD (succD.mpr ?_) lt⟩
  exact Classical.byContradiction fun hn => minc r (strict hn) hr

def newD (l b x : N) := strideM (S l) (b+x)
def newB (l b d x : N) := (search l b d x _ (big _ _)).choose
theorem newSpec (l b d x : N) : LeastFit l b d x (newD l b x) (newB l b d x) ∧
    R (newB l b d x) (prodM true (newD l b x) (S l)) :=
  (search l b d x _ (big _ _)).choose_spec

theorem leastEq {l b d x e c t : N} (hc : LeastFit l b d x e c) (ht : LeastFit l b d x e t) :
    c = t := by
  rcases tri c t with h|h|h
  · exact (ht.2 c h hc.1).elim
  · exact h
  exact (hc.2 t h ht.1).elim

open scoped Classical
def getM (l b d i : N) := if R i l then rem b d i else Z
def cutM (l b d n : N) := mk (if D n l then n else l) b d
def pushM (l b d x : N) := mk (S l) (newB l b d x) (newD l b x)
def numerator (r : N) := fst (snd r)
def increment (r : N) := snd (snd r)
def recordOp (f : N → N → N → N → N) (r i : N) :=
  f (fst r) (numerator r) (increment r) i
abbrev naturals : Model := ⟨Nat,standard,inferInstance,⟨standardPA⟩⟩
section
local instance natStr : (lang []).Structure Nat := standard
local instance natPA : Fact (Hilbert.Models PA Nat) := ⟨standardPA⟩

theorem decodeStd (r : Nat) : fst (N := naturals) r = Pack.left r ∧ snd (N := naturals) r = Pack.right r := by
  by_cases e : ∃ a b, Pack.pack a b = r
  · obtain ⟨a,b,rfl⟩ := e
    have h : Pack.pack a b = pk (N := naturals) a b := by
      unfold Pack.pack; rw [pow_two]; rfl
    rw [(Pack.decode a b).1,(Pack.decode a b).2,h,fstPk,sndPk]
    exact ⟨rfl,rfl⟩
  have z := Pack.fallback r fun x y h => e ⟨x,y,h⟩
  rw [z.1,z.2]
  apply ((decoded (N := naturals) r).choose_spec.choose_spec).2
  intro a _ b _ h
  apply e
  exact ⟨a,b,by unfold Pack.pack; rw [pow_two]; exact h⟩

theorem readStd (b d i u : Nat) : Read (M := naturals) b d i u ↔ u = Records.beta b d i := by
  have hr : Read (M := naturals) b d i (Records.beta b d i) := by
    let m := Records.modulus d i
    refine ⟨⟨b/m*m,?_⟩,b/m,⟨b-b/m,?_⟩,?_,?_⟩
    · exact Nat.div_add_mod' b m
    · exact Nat.sub_add_cancel (Nat.div_le_self b m)
    · exact (Nat.div_add_mod' b m).symm
    · have h := Nat.mod_lt b (show 0 < m by simp [m,Records.modulus])
      exact ⟨m-(b%m+1),Nat.sub_add_cancel h⟩
  exact ⟨fun h => sameRead (M := naturals) h hr,by rintro rfl; exact hr⟩

theorem orderStd (a b : Nat) : D (M := naturals) a b ↔ a ≤ b := by
  constructor
  · rintro ⟨c,h⟩
    change (c : Nat)+a = b at h
    exact h ▸ Nat.le_add_left a c
  exact fun h => ⟨b-a,Nat.sub_add_cancel h⟩

theorem strictStd (a b : Nat) : R (M := naturals) a b ↔ a < b := orderStd (a+1) b
theorem factorialStd (n : Nat) : prodM (N := naturals) false Z n = n.factorial := by
  symm
  apply (prodIff (N := naturals) false Z n n.factorial).mp
  induction n with
  | zero => exact runZero.mpr rfl
  | succ n ih =>
    rw [Nat.factorial_succ,mul_comm]
    exact runSucc.mpr ⟨_,ih,rfl⟩

theorem newDStd (l b x : Nat) : newD (N := naturals) l b x = Records.stride (l+1) (b+x) := by
  unfold newD strideM
  change (b+x+1) * (prodM (N := naturals) false Z (l+1) : Nat) = _
  rw [factorialStd]
  rfl

theorem pushStd (r x : Nat) :
    recordOp (N := naturals) pushM r x = Records.extend r x := by
  let l := Records.length r
  let b := Records.num r
  let d := Records.step r
  let e := Records.stride (l+1) (b+x)
  let f := Records.desired r x
  have hf : ∀ i < l+1, f i ≤ b+x := by
    intro i _
    by_cases k : i < l
    · have eq : f i = b % Records.modulus d i := by
        simp [f,Records.desired,Records.read,show i < Records.length r from k]
        <;> rfl
      rw [eq]; exact le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _)
    simp [f,Records.desired,show ¬ i < Records.length r from k]
  let c := Records.solve (l+1) e f
  have sol : (∀ i < l+1, Records.beta c e i = f i) ∧
      ∀ t, (∀ i < l+1, Records.beta t e i = f i) → c ≤ t :=
    (Records.solution (l+1) (b+x) f hf).2
  have spec : LeastFit (N := naturals) l b d x e c := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i hi u _ hu
      have lt : (i : Nat) < l := (strictStd i l).mp hi
      apply (readStd c e i u).mpr
      rw [(readStd b d i u).mp hu, sol.1 i (Nat.lt_succ_of_lt lt)]
      exact (show f i = Records.beta b d i by
        simp [f,Records.desired,Records.read,show (i : Nat) < Records.length r from lt,b,d]).symm
    · apply (readStd c e l x).mpr
      rw [sol.1 l (by omega)]
      simp [f,Records.desired,l]
    · rintro t lt ⟨ok,last⟩
      apply Nat.not_le_of_gt ((strictStd t c).mp lt)
      apply sol.2
      intro i hi
      by_cases h : i < l
      · have r0 := ok i ((strictStd i l).mpr h) (Records.beta b d i)
          ((orderStd _ _).mpr (Nat.mod_le b (Records.modulus d i))) ((readStd b d i _).mpr rfl)
        rw [← (readStd t e i _).mp r0]
        simp [f,Records.desired,Records.read,show i < Records.length r from h,b,d]
      have : i = l := by omega
      subst i
      rw [← (readStd t e l x).mp last]
      simp [f,Records.desired,l]
  have k := (newSpec (N := naturals) l b d x).1
  rw [newDStd] at k
  have eq := leastEq k spec
  unfold recordOp numerator increment pushM
  rw [(decodeStd r).1,(decodeStd r).2,(decodeStd _).1,(decodeStd _).2]
  change mk (N := naturals) (S (M := naturals) l) (newB l b d x) (newD l b x) = Records.mk (l+1) c e
  rw [eq,newDStd]
  simp only [Records.mk,Pack.pack,pow_two]
  rfl

end
def decF (r x y : T) : F :=
  let a := v 23
  let b := v 24
  let test := pair a b ≐ r
  boundedAll true 23 r (boundedAll true 24 r (test ⟹ (x ≐ a) ⋏ (y ≐ b))) ⋏
    (boundedAll true 23 r (boundedAll true 24 r test.neg) ⟹ (x ≐ zero) ⋏ (y ≐ zero))

theorem decDelta (r x y : T) (h : 23 ∉ r.varFinset) (k : 24 ∉ r.varFinset) :
    Delta0 (decF r x y) :=
  both (.all true _ _ h (.all true _ _ k (.imp (.equal _ _) (both (.equal _ _) (.equal _ _)))))
    (.imp (.all true _ _ h (.all true _ _ k (.neg (.equal _ _)))) (both (.equal _ _) (.equal _ _)))

theorem decSat (r x y : Nat) (hr : r < 23) (hx : x < 23) (hy : y < 23) (ρ : Nat → N) :
    sat ρ (decF (v r) (v x) (v y)) ↔ ρ x = fst (ρ r) ∧ ρ y = snd (ρ r) := by
  rw [← decodeIff]
  simp (disch := omega) [decF,pair,boundedAll,comparison,Decode,pk,-and_imp]
  <;> rfl

def fieldsF (a : F) : F := .ex 3 (.ex 4 (.ex 5 (.ex 6 (
  decF (v 1) (v 3) (v 4) ⋏ decF (v 4) (v 5) (v 6) ⋏ a))))

theorem fieldsPos {a : F} (h : Positive a) : Positive (fieldsF a) :=
  .ex 3 (.ex 4 (.ex 5 (.ex 6 (.conj (.bounded (decDelta _ _ _ (by decide) (by decide)))
    (.conj (.bounded (decDelta _ _ _ (by decide) (by decide))) h)))))

def fill (ρ : Nat → N) := update (update (update (update ρ 3 (fst (ρ 1))) 4 (snd (ρ 1)))
    5 (numerator (ρ 1))) 6 (increment (ρ 1))
theorem fieldsSat (a : F) (ρ : Nat → N) : sat ρ (fieldsF a) ↔ sat (fill ρ) a := by
  simp (disch := decide) [fieldsF,decSat,fill,numerator,increment,and_assoc]

def getF : F :=
  (comparison true (v 2) (v 3) ⟹ rd (v 5) (v 6) (v 2) (v 0)) ⋏
  (comparison false (v 3) (v 2) ⟹ (v 0 ≐ zero))
def cutF : F :=
  (comparison false (v 2) (v 3) ⟹ (v 0 ≐ code (v 2) (v 5) (v 6))) ⋏
  (comparison false (v 3) (v 2) ⟹ (v 0 ≐ code (v 3) (v 5) (v 6)))

theorem getSat (ρ : Nat → N) : sat ρ getF ↔ ρ 0 = getM (ρ 3) (ρ 5) (ρ 6) (ρ 2) := by
  have k : sat ρ (rd (v 5) (v 6) (v 2) (v 0)) ↔ Read (ρ 5) (ρ 6) (ρ 2) (ρ 0) := by
    simp [rd,boundedEx,comparison,Read,PABase.Div,ModM]; intro; rfl
  simp only [getF,conjn,impn,k,remIff,comparison,ite_true,Bool.false_eq_true,ite_false,
    ltn,len,ev,eqn,ez,getM]
  split
  · rename_i h; simp [h,excl h]
  · rename_i h
    have p : D (ρ 3) (ρ 2) := Classical.byContradiction fun e => h (strict e)
    simp [h,p]

@[simp] theorem pairSat (ρ : Nat → N) (x y : T) :
    (pair x y).realize ρ = pk (x.realize ρ) (y.realize ρ) := by simp only [pair,es,ea,eb]; rfl
@[simp] theorem codeSat (ρ : Nat → N) (l b d : T) :
    (code l b d).realize ρ = mk (l.realize ρ) (b.realize ρ) (d.realize ρ) := by simp only [code,pairSat]; rfl

theorem cutSat (ρ : Nat → N) : sat ρ cutF ↔ ρ 0 = cutM (ρ 3) (ρ 5) (ρ 6) (ρ 2) := by
  simp [cutF,comparison,cutM]
  split
  · rename_i h
    by_cases e : D (ρ 3) (ρ 2)
    · rw [anti h e]; simp [reflD]
    simp [h,e]
  · rename_i h; simp [h,(totalD _ _).resolve_left h]

def checkF : F :=
  comparison true (v 10) (v 11) ⋏
  fitsF (v 3) (v 5) (v 6) (v 2) (v 9) (v 10) ⋏
  boundedAll true 12 (v 10) (fitsF (v 3) (v 5) (v 6) (v 2) (v 9) (v 12)).neg

theorem checkDelta : Delta0 checkF :=
  both (.cmp true _ _) (both (fitsDelta _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide))
    (.all true 12 _ (by decide) (.neg (fitsDelta _ _ _ _ _ _ (by decide) (by decide)
      (by decide) (by decide)))))

theorem checkSat (ρ : Nat → N) : sat ρ checkF ↔ R (ρ 10) (ρ 11) ∧
    LeastFit (ρ 3) (ρ 5) (ρ 6) (ρ 2) (ρ 9) (ρ 10) := by
  simp (disch := decide) [checkF,comparison,boundedAll,fitsSat,LeastFit]

def pushF : F := .ex 7 (.ex 8 (.ex 9 (.ex 10 (.ex 11 (
  (v 7 ≐ succ (v 3)) ⋏ traceF false (v 3) (v 7) (v 8) ⋏
  (v 9 ≐ mul (succ (add (v 5) (v 2))) (v 8)) ⋏
  traceF true (v 9) (v 7) (v 11) ⋏ checkF ⋏ (v 0 ≐ code (v 7) (v 10) (v 9)))))))

theorem pushPos : Positive pushF :=
  .ex 7 (.ex 8 (.ex 9 (.ex 10 (.ex 11 (
    .conj (.bounded (.equal _ _)) (.conj (tracePos _ _ _ _ (by decide))
    (.conj (.bounded (.equal _ _)) (.conj (tracePos _ _ _ _ (by decide))
      (.bounded (both checkDelta (.equal _ _)))))))))))

theorem prodParam (d j : N) : prodM false d j = prodM false Z j := by
  apply (prodIff _ _ _ _).mp
  exact (prodGood false d j).choose_spec.1

theorem pushSat (ρ : Nat → N) : sat ρ pushF ↔ ρ 0 = pushM (ρ 3) (ρ 5) (ρ 6) (ρ 2) := by
  simp (disch := decide) [pushF,traceSat,prodIff,checkSat,and_assoc]
  rw [prodParam]
  let l := ρ 3
  let b := ρ 5
  let d := ρ 6
  let x := ρ 2
  let e := newD l b x
  change (∃ c, R c (prodM true e (S l)) ∧ LeastFit l b d x e c ∧
    ρ 0 = mk (S l) c e) ↔ _
  have h := newSpec l b d x
  constructor
  · rintro ⟨c,_,hc,eq⟩
    rw [leastEq hc h.1] at eq
    exact eq
  exact fun eq => ⟨_,h.2,h.1,eq⟩

abbrev UnaryFn := (M : Model) → M → M
abbrev BinaryFn := (M : Model) → M → M → M
def U (f : UnaryFn) (a : F) := ∀ (M : Model) (ρ : Nat → M) x y,
  sat ρ (at1 a x y) ↔ y.realize ρ = f M (x.realize ρ)
def V (f : BinaryFn) (a : F) := ∀ (M : Model) (ρ : Nat → M) x z y,
  sat ρ (at2 a x z y) ↔ y.realize ρ = f M (x.realize ρ) (z.realize ρ)

theorem unaryGraph (f : UnaryFn) (g : Nat → Nat) (k : ∀ r, f naturals r = g r)
    (p : Rep fun M ρ => ρ 0 = f M (ρ 1)) : ∃ a, unary a g ∧ U f a := by
  obtain ⟨a,ha,hv,e⟩ := normalRep (s := Finset.range 2) (by
    intro M ρ i hi u
    simp only [Finset.mem_range] at hi
    simp (disch := omega)) p
  have h : U f a := by
    intro M ρ x y
    rw [at1,subSat,e M]
    rfl
  refine ⟨a,⟨ha,fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp (hv hi)),?_,?_⟩,h⟩
  · intro ρ
    exact (e naturals ρ).trans (by rw [k])
  apply validOf
  intro M ρ
  unfold U at h; simp [e M,h M]

theorem binaryGraph (f : BinaryFn) (g : Nat → Nat → Nat) (k : ∀ r x, f naturals r x = g r x)
    (p : Rep fun M ρ => ρ 0 = f M (ρ 1) (ρ 2)) : ∃ a, binary a g ∧ V f a := by
  obtain ⟨a,ha,hv,e⟩ := normalRep (s := Finset.range 3) (by
    intro M ρ i hi u
    simp only [Finset.mem_range] at hi
    simp (disch := omega)) p
  have h : V f a := by
    intro M ρ x z y
    rw [at2,subSat,e M]
    rfl
  refine ⟨a,⟨ha,fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp (hv hi)),?_,?_⟩,h⟩
  · intro ρ
    exact (e naturals ρ).trans (by rw [k])
  apply validOf
  intro M ρ
  unfold V at h; simp [e M,h M]

theorem getStd (r i : Nat) : recordOp (N := naturals) getM r i = Records.read r i := by
  unfold recordOp numerator increment getM
  rw [(decodeStd r).1,(decodeStd r).2,(decodeStd _).1,(decodeStd _).2]
  split
  · rename_i h
    have k : i < Records.length r := (strictStd _ _).mp h
    rw [Records.read,ite_eq_left k]
    exact (readStd (Records.num r) (Records.step r) i _).mp
      (remExists (N := naturals) (Records.num r) (Records.step r) i).choose_spec
  rename_i h
  have k : ¬ i < Records.length r := mt (strictStd _ _).mpr h
  rw [Records.read,ite_eq_right k]
  rfl

theorem cutStd (r n : Nat) : recordOp (N := naturals) cutM r n = Records.restrict r n := by
  unfold recordOp numerator increment cutM
  rw [(decodeStd r).1,(decodeStd r).2,(decodeStd _).1,(decodeStd _).2]
  simp only [Records.restrict,Records.mk,Pack.pack,pow_two]
  split
  · rename_i h
    rw [min_eq_left (show n ≤ Records.length r from (orderStd _ _).mp h)]
    rfl
  rename_i h
  rw [min_eq_right (show Records.length r ≤ n from le_of_not_ge (mt (orderStd _ _).mpr h))]
  rfl

theorem cutLaw (l b d n i : N) :
    (D n l → n = fst (cutM l b d n)) ∧ (D l n → l = fst (cutM l b d n)) ∧
    (R i n → getM l b d i = recordOp getM (cutM l b d n) i) := by
  simp only [cutM,recordOp,numerator,increment,mk,fstPk,sndPk]
  split
  · rename_i h
    refine ⟨fun _ => rfl,fun k => anti k h,fun hi => ?_⟩
    simp [getM,hi,shift hi h]
  · rename_i h
    exact ⟨fun k => (h k).elim,fun _ => rfl,fun _ => rfl⟩

theorem pushLaw (l b d x i : N) :
    S l = fst (pushM l b d x) ∧ x = recordOp getM (pushM l b d x) l ∧
    (R i l → getM l b d i = recordOp getM (pushM l b d x) i) := by
  have h := (newSpec l b d x).1.1
  simp only [pushM,recordOp,numerator,increment,mk,fstPk,sndPk]
  refine ⟨trivial,?_,fun hi => ?_⟩
  · rw [getM,ite_eq_left (show R l (S l) from reflD _)]
    exact (remIff _ _ _ _).mp h.2
  · have r := (remExists b d i).choose_spec
    rw [getM,ite_eq_left hi,getM,ite_eq_left (show R i (S l) from succD.mpr (weakR hi))]
    exact (remIff _ _ _ _).mp (h.1 i hi _ r.1 r)

theorem laws {a b c d e f g : F}
    (ha : U (@fst) a) (hb : U (@snd) b) (hc : U (@numerator) c) (hd : U (@increment) d)
    (he : V (fun _ => recordOp getM) e) (hf : V (fun _ => recordOp cutM) f)
    (hg : V (fun _ => recordOp pushM) g) : Laws a b a c d e f g := by
  unfold U at ha hb hc hd
  unfold V at he hf hg
  constructor
  · intro x y
    apply validOf
    intro M ρ
    simp [ha M,hb M]
  · intro l b d
    apply validOf
    intro M ρ
    simp [ha M,hc M,hd M,mk,numerator,increment]
  · apply validOf
    intro M ρ
    simp [ha M,mk]
  · intro l b d i u
    apply validOf
    intro M ρ
    simp only [impn,ltn,readSat,he M,codeSat,recordOp,mk,numerator,increment,fstPk,sndPk]
    intro hi hu
    rw [getM,ite_eq_left hi]
    exact (remIff _ _ _ _).mp hu
  · intro r l i
    apply validOf
    intro M ρ
    simp only [impn,ha M,len,he M,ez,recordOp]
    intro eq h
    rw [eq] at h
    rw [getM,ite_eq_right (fun k => excl k h)]
  · intro r l n t i u
    apply validOf
    intro M ρ
    simp only [impn,conjn,ha M,hf M,he M,len,ltn]
    intro el et
    rw [el,et]
    obtain ⟨k,p,q⟩ := cutLaw (fst (r.realize ρ)) (numerator (r.realize ρ))
      (increment (r.realize ρ)) (n.realize ρ) (i.realize ρ)
    exact ⟨k,p,fun hi hu => hu.trans (q hi)⟩
  · intro r l x t i u
    apply validOf
    intro M ρ
    simp only [impn,conjn,ha M,hg M,he M,ltn,es]
    intro el et
    rw [el,et]
    obtain ⟨k,p,q⟩ := pushLaw (fst (r.realize ρ)) (numerator (r.realize ρ))
      (increment (r.realize ρ)) (x.realize ρ) (i.realize ρ)
    exact ⟨k,p,fun hi hu => hu.trans (q hi)⟩

theorem representation : expected := by
  obtain ⟨a,ua,ha⟩ := unaryGraph (@fst) Pack.left (fun r => (decodeStd r).1)
    ⟨_,fieldsPos (.bounded (.equal (v 0) (v 3))),fun M ρ => by simp [fieldsSat,fill]⟩
  obtain ⟨b,ub,hb⟩ := unaryGraph (@snd) Pack.right (fun r => (decodeStd r).2)
    ⟨_,fieldsPos (.bounded (.equal (v 0) (v 4))),fun M ρ => by simp [fieldsSat,fill]⟩
  obtain ⟨c,uc,hc⟩ := unaryGraph (@numerator) Records.num
    (fun r => by unfold numerator; rw [(decodeStd r).2]; exact (decodeStd _).1)
    ⟨_,fieldsPos (.bounded (.equal (v 0) (v 5))),fun M ρ => by simp [fieldsSat,fill]⟩
  obtain ⟨d,ud,hd⟩ := unaryGraph (@increment) Records.step
    (fun r => by unfold increment; rw [(decodeStd r).2]; exact (decodeStd _).2)
    ⟨_,fieldsPos (.bounded (.equal (v 0) (v 6))),fun M ρ => by simp [fieldsSat,fill]⟩
  have getPos : Positive getF := .bounded (both
    (.imp (.cmp true _ _) (rdDelta _ _ _ _ (by decide))) (.imp (.cmp false _ _) (.equal _ _)))
  have cutPos : Positive cutF := .bounded (both
    (.imp (.cmp false _ _) (.equal _ _)) (.imp (.cmp false _ _) (.equal _ _)))
  obtain ⟨e,ve,he⟩ := binaryGraph (fun _ => recordOp getM) Records.read getStd
    ⟨_,fieldsPos getPos,fun M ρ => by simp [fieldsSat,getSat,fill,recordOp]⟩
  obtain ⟨f,vf,hf⟩ := binaryGraph (fun _ => recordOp cutM) Records.restrict cutStd
    ⟨_,fieldsPos cutPos,fun M ρ => by simp [fieldsSat,cutSat,fill,recordOp]⟩
  obtain ⟨g,vg,hg⟩ := binaryGraph (fun _ => recordOp pushM) Records.extend pushStd
    ⟨_,fieldsPos pushPos,fun M ρ => by simp [fieldsSat,pushSat,fill,recordOp]⟩
  exact ⟨Graph.representation,Pack.packPR,Pack.decodePR,Records.operationsPR,
    Records.represent,Records.solution,Records.access,Records.initial,Records.outside,
    Records.restriction,Records.extension,a,b,a,c,d,e,f,g,ua,ub,ua,uc,ud,ve,vf,vg,
    laws ha hb hc hd he hf hg⟩

end
end PC2D1.FND04.FiniteRecords
