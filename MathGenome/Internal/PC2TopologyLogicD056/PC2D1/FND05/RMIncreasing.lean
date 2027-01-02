import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMIncreasing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMReals
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProjection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMAcaBridge

namespace PC2D1.FND05.RMIncreasing
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMProjection D03 RMArithmetic RMReals
open Arithmetic (zero succ mul)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
theorem lowerCut : Expected.lowerCut :=
  ⟨.premise _ (Or.inr ⟨5,1,cut 0,by repeat' constructor,by decide,rfl⟩)⟩

variable (w : World)
local notation "N" => w.Num
def Below (x : Nat) (z : F N) := ∃ i j, edge w x i j ∧ Less w z (valF w true j)
def Rising (x : Nat) := ∀ i j m n, i ≤ m → edge w x i j → edge w x m n →
  ¬ Less w (valF w true n) (valF w true j)

theorem sCut (r : Env w) (x) :
    S w r (cut x) ↔ Below w x (valF w true (r 5)) := by
  simp [cut,sUnpack _ _ 5 10 _ (by decide),sUnpack _ _ 7 20 _ (by decide),
    sEx,sAnd,graphAt,pairMem,sMem,ep,sLtF,evalRaw,valF,Below,edge]

theorem sIncreasing (r : Env w) (x) :
    S w r (increasing x) ↔ RMReals.Full w x ∧ Rising w x := by
  unfold increasing
  rw [sAnd]
  apply and_congr
  · simp [function,inputs,sAll,sTotal _ _ 3 _ (by decide)
      (show 4 ∉ (graphAt x (v 0) (v 3)).fv by change 4 ∉ (graphAt 0 (v 0) (v 3)).fv; decide),sG,RMReals.Full]
  · simp [sAll,sImp,sLe,graphAt,pairMem,sMem,ep,sNeg,compareF,
      sUnpack _ _ 7 10 _ (by decide),sUnpack _ _ 5 20 _ (by decide),
      sLtF,evalRaw,valF,Rising,edge]

theorem sBounded (r : Env w) (x) :
    S w r (bounded x) ↔ ¬ Below w x (evalF w r (raw true 30)) := by
  simp [bounded,sAll,sImp,graphAt,pairMem,sMem,ep,sNeg,
    sUnpack _ _ 7 20 _ (by decide),sLtF,evalRaw,valF,Below,edge]

theorem gEdge (x i j) : G w x i j ↔ edge w x i j := by
  simp [G,graphAt,pairMem,sMem,ep,edge]

theorem weakenLeft {a b c : F N} (ha : 0 < a.d) (hb : 0 < b.d) (hc : 0 < c.d)
    (h : ¬ Less w b a) (k : Less w b c) : Less w a c := by
  rcases (le_of_not_gt h : C w a b ≤ C w b a).eq_or_lt with e|l
  · exact (transfer w ha hb e).2.mpr k
  exact transLess w a b c ha hb hc l k

theorem weakenRight {a b c : F N} (ha : 0 < a.d) (hb : 0 < b.d) (hc : 0 < c.d)
    (h : Less w a b) (k : ¬ Less w c b) : Less w a c := by
  by_contra bad
  have t := weakenLeft w hc ha hb bad h
  exact k t

def grid (m p k : N) : F N := ⟨k,m*p,p⟩

theorem gridMono (m : N) {p k l : N} (hp : 0 < p) (e : k ≤ l) :
    ¬ Less w (grid w m p l) (grid w m p k) :=
  not_lt_of_ge (add_le_add_left (mul_le_mul_of_nonneg_right e hp.le) _)

theorem gridStart (x : Nat) (i j : N) (g : edge w x i j) {p : N} (hp : 0 < p) :
    Below w x (grid w ((valF w true j).n+1) p 0) := by
  let a := valF w true j
  refine ⟨i,j,g,?_⟩
  change 0*a.d+a.n*p < a.p*p+(a.n+1)*p*a.d
  rw [zero_mul,zero_add]
  calc
    a.n*p < (a.n+1)*p := mul_lt_mul_of_pos_right ((w.discrete ..).mp le_rfl) hp
    _ ≤ (a.n+1)*p*a.d := le_mul_of_one_le_right (w.nn _) (w.oneLe (den w true j))
    _ ≤ _ := le_add_of_nonneg_left (w.nn _)

theorem gridEnd (x : Nat) (m : N) {z : F N} (hz : 0 < z.d) (h : ¬ Below w x z)
    {p : N} (hp : 0 < p) : ¬ Below w x (grid w m p (z.p*p+m*p)) := by
  rintro ⟨i,j,g,l⟩
  refine h ⟨i,j,g,weakenLeft w hz hp (den w true j) ?_ l⟩
  apply not_lt_of_ge
  change z.p*p + m*p*z.d ≤ (z.p*p+m*p)*z.d + z.n*p
  rw [add_mul]
  exact le_trans (add_le_add_left (le_mul_of_one_le_right (w.nn _) (w.oneLe hz)) _)
    (le_add_of_nonneg_right (w.nn _))


def Boundary (x : Nat) (m p k : N) :=
  Below w x (grid w m p k) ∧ ¬ Below w x (grid w m p (k+1))

theorem boundaryUnique (x : Nat) (m : N) {p : N} (hp : 0 < p) :
    Un w (Boundary w x m p) := by
  have oneWay (i j) (a : Boundary w x m p i) (b : Boundary w x m p j) : j ≤ i := by
    by_contra! h
    obtain ⟨u,v,g,t⟩ := b.1
    exact a.2 ⟨u,v,g,weakenLeft w hp hp (den w true v)
      (gridMono w m hp ((w.discrete ..).mpr h)) t⟩
  exact fun i a j b => le_antisymm (oneWay i j a b) (oneWay j i b a)

def checkGrid (u : Nat) (k : Tm) := Formula.ex 41 (.ex 42 (.conj
  (tri k (mul (v 40) (succ (v 8))) (v 41)) (.conj
  (tri (v 41) (v 8) (v 42)) (.mem (v 42) u))))

def CutSet (x u : Nat) := ∀ j, belongs w u j ↔ Below w x (valF w true j)

theorem sCheck (r : Env w) {x u} (hu : CutSet w x u) (k : Tm)
    (h : ∀ a b, E w (update (update r 41 a) 42 b) k = E w r k) :
    S w r (checkGrid u k) ↔ Below w x (grid w (r 40) (r 8+1) (E w r k)) := by
  unfold CutSet at hu
  simp [checkGrid,sEx,sAnd,sTri,sMem,hu,h,D03.em,es,valF,digit,grid]

variable (W : RMProjection.Full ACA0)
local notation "V" => W.toWorld
theorem ca : Closed V Formula.IsArithmetic :=
  ofScheme W Set.subset_union_right

theorem boundaryExists {x u} (hu : CutSet V x u) (m d : W.Num)
    (a : Below V x (grid V m (d+1) 0))
    (b : ∃ l, ¬ Below V x (grid V m (d+1) l)) :
    ∃ k, Boundary V x m (d+1) k := by
  let r : Env V := update (fun _ => m) 8 d
  obtain ⟨j,hj⟩ := ca W (checkGrid u (v 9)) (by repeat' constructor) 9 r
  let T := fun k => Below V x (grid V m (d+1) k)
  have e (k) : belongs V j k ↔ T k := by
    exact (hj k).trans (by simpa [r,T] using sCheck V (update r 9 k) hu (v 9) (by intros; simp))
  by_contra bad
  obtain ⟨l,hl⟩ := b
  apply hl
  exact inductionS V r 9 _ (sd (.mem (v 9) j)) T (by intro k; simp [sMem,e])
    a (fun k hk => by by_contra h; exact bad ⟨k,hk,h⟩) l

def graphFormula (u : Nat) := Formula.ex 0 (.ex 7 (.ex 3 (.ex 8 (.ex 9 (.ex 10 (.ex 11
  (.conj (.equal (v 0) zero) (.conj power (.conj (.equal (v 3) (succ (v 8)))
  (.conj (checkGrid u (v 9)) (.conj (checkGrid u (succ (v 9))).neg
  (.conj (tri (v 9) (mul (v 40) (v 3)) (v 10)) (.conj (tri (v 10) (v 8) (v 11))
  (.equal (v 12) (pair (v 7) (v 11))))))))))))))))

def Output (x : Nat) (m i j : N) := ∃ d k, Pow w 0 i (d+1) ∧ Boundary w x m (d+1) k ∧
  j = P w (P w k (m*(d+1))) d

theorem sGraph (r : Env w) {x u} (hu : CutSet w x u) :
    S w r (graphFormula u) ↔ ∃ i j, Output w x (r 40) i j ∧ r 12 = pairN w i j := by
  simp [graphFormula,sEx,sAnd,sEq,sPower,sNeg,sTri,D03.em,es,ep,
    sCheck w _ hu (v 9) (by intros; simp),sCheck w _ hu (succ (v 9)) (by intros; simp [es]),
    Output,Boundary]

  constructor
  · rintro ⟨i,d,h,k,a,b,e⟩
    exact ⟨i,d,k,⟨h,a,b⟩,e⟩
  · rintro ⟨i,d,k,⟨h,a,b⟩,e⟩
    exact ⟨i,d,h,k,a,b,e⟩

theorem graphSet (x : Nat) (m : W.Num) :
    ∃ y, ∀ i j, G V y i j ↔ Output V x m i j := by
  let r : Env V := fun _ => m
  obtain ⟨u,h⟩ := ca W (cut x) (by repeat' constructor) 5 r
  have hu : CutSet V x u := fun j => by simp [h,sCut]
  obtain ⟨y,hy⟩ := ca W (graphFormula u) (by repeat' constructor) 12 r
  refine ⟨y,fun i j => ?_⟩
  simp only [gEdge,edge,hy,sGraph V _ hu,update_self,update_of_ne (show 40 ≠ 12 by decide)]
  constructor
  · rintro ⟨a,b,g,e⟩
    obtain ⟨rfl,rfl⟩ := pInj V e
    exact g
  exact fun g => ⟨_,_,g,rfl⟩

theorem outputTotal {x : Nat} {m : N}
    (a : ∀ d : N, ∃ k, Boundary w x m (d+1) k) (i : N) :
    Tot w (Output w x m i) := by
  constructor
  · obtain ⟨p,hp⟩ := (powTot w 0 i).1
    obtain ⟨d,e⟩ := w.diff (w.oneLe ((w.nn i).trans_lt (powBound w hp)))
    rw [add_comm] at e
    subst p
    obtain ⟨k,t⟩ := a d
    exact ⟨_,d,k,hp,t,rfl⟩
  · rintro _ ⟨d,k,h,t,rfl⟩ _ ⟨e,l,g,s,rfl⟩
    have eq := add_right_cancel ((powTot w 0 i).2 _ h _ g)
    subst e
    have eq := boundaryUnique w x m (pos w d) _ t _ s
    subst l
    rfl

theorem sameUpper (m p k : N) :
    Eqv w (U' w (grid w m p k) p) (grid w m p (k+1)) := by
  simp only [Eqv,C,U',grid,A]
  ring

theorem enclosure {x y : Nat} {m : N}
    (g : ∀ i j, G w y i j ↔ Output w x m i j)
    {q p} (hit : Hit w y q p) :
    Below w x (B w q p) ∧ ¬ Below w x (U' w q p) := by
  have hp := (valid w hit).2
  obtain ⟨i,a,b,c,h,t,rfl⟩ := hit
  obtain ⟨d,k,s,⟨lo,hi⟩,e⟩ := (g i _).mp h
  obtain ⟨e,rfl⟩ := inject w e
  obtain ⟨rfl,rfl⟩ := inject w e
  have eq := (powTot w 0 i).2 _ s _ t
  subst p
  let z := grid w m (c+1) a
  have hz : 0 < z.d := hp
  constructor
  · obtain ⟨u,v,f,l⟩ := lo
    refine ⟨u,v,f,transLess w (B w z (c+1)) z _ (mul_pos hz hp) hz (den w true v) ?_ l⟩
    calc
      C w (B w z (c+1)) z = C w z z*(c+1) := by simp only [C,A,B]; ring
      _ < C w z z*(c+1)+z.d*z.d := lt_add_of_pos_right _ (mul_pos hz hz)
      _ = _ := by simp only [C,A,B]; ring
  · rintro ⟨u,v,f,l⟩
    exact hi ⟨u,v,f,(transfer w (mul_pos hz hp) hp (sameUpper w m _ a)).2.mp l⟩


theorem selfAgree {x y : Nat} {m : N}
    (g : ∀ i j, G w y i j ↔ Output w x m i j) : Agree w y y := by
  suffices h : ¬ Sep w y y from ⟨h,h⟩
  rintro ⟨q,p,a,t,s,b,l⟩
  obtain ⟨i,j,e,f⟩ := (enclosure w g b).1
  exact (enclosure w g a).2 ⟨i,j,e,transLess w _ _ _ (up w a) (down w b) (den w true j) l f⟩

def Tail (x : Nat) (R : F N → Prop) :=
  ∃ a, ∀ i j, a ≤ i → edge w x i j → R (valF w true j)

theorem sLeft (r : Env w) (x) : S w r (eventuallySide x true) ↔
    Tail w x (fun q => Less w q (evalF w r (raw true 30))) := by
  simp [eventuallySide,sEx,sAll,sImp,sLe,graphAt,pairMem,sMem,ep,
    sUnpack _ _ 7 20 _ (by decide),sLtF,evalRaw,valF,Tail,edge]

theorem sRight (r : Env w) (x) : S w r (eventuallySide x false) ↔
    Tail w x (Less w (evalF w r (raw true 30))) := by
  simp [eventuallySide,sEx,sAll,sImp,sLe,graphAt,pairMem,sMem,ep,
    sUnpack _ _ 7 20 _ (by decide),sLtF,evalRaw,valF,Tail,edge]

theorem limit (r : Env w) {x y : Nat} {m : N} (h : Rising w x)
    (g : ∀ i j, G w y i j ↔ Output w x m i j) : S w r (converges x y) := by
  simp only [converges,sAll,sAnd,sImp,sGapL,sGapR,sLeft,sRight]
  intro a b c
  let z := evalF w (update (update (update r 30 a) 31 b) 32 c) (raw true 30)
  have hz : 0 < z.d := by simp [z,evalRaw,digit,pos]
  constructor
  · rintro ⟨q,p,t,l⟩
    refine ⟨0,fun i j _ e => weakenLeft w (den w true j) (up w t) hz ?_ l⟩
    exact fun f => (enclosure w g t).2 ⟨i,j,e,f⟩
  · rintro ⟨q,p,t,l⟩
    obtain ⟨i,j,e,f⟩ := (enclosure w g t).1
    exact ⟨i,fun u v k d => weakenRight w hz (den w true j) (den w true v)
      (transLess w _ _ _ hz (down w t) (den w true j) l f) (h i j u v k e d)⟩

open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
private theorem allSub (i : Nat) (a : Formula) (τ : Nat → Nat) :
    (Formula.all i a).subst v τ = .all i (a.subst v τ) := by
  have fix : Formula.binder i ((a.fv.erase i).biUnion fun j => (v j).varFinset) = i := by
    simp [Formula.binder,v,FirstOrder.Language.Term.varFinset]
  rw [Formula.subst,fix,show update v i (.var i) = v from update_eq_self i v]

private theorem arithmeticSub (a : Arithmetic.Fm []) (τ : Nat → Nat) :
    (ofArithmetic a).subst v τ = ofArithmetic a := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | equal s t => rw [ofArithmetic,Formula.subst,show s.subst v = s from tid _,show t.subst v = t from tid _]
  | neg a h => rw [ofArithmetic,Formula.subst,h]
  | imp a b h k => rw [ofArithmetic,Formula.subst,h,k]
  | all i a h => rw [ofArithmetic,allSub,h]

private theorem subNeg (a : Formula) (τ : Nat → Nat) :
    a.neg.subst v τ = .neg (a.subst v τ) := by rw [Formula.subst]
private theorem subImp (a b : Formula) (τ : Nat → Nat) :
    (a.imp b).subst v τ = .imp (a.subst v τ) (b.subst v τ) := by rw [Formula.subst]
private theorem subEq (a b : Tm) (τ : Nat → Nat) :
    (Formula.equal a b).subst v τ = .equal a b := by
  rw [Formula.subst,show a.subst v = a from tid _,show b.subst v = b from tid _]
private theorem subMem (a : Tm) (i : Nat) (τ : Nat → Nat) :
    (Formula.mem a i).subst v τ = .mem a (τ i) := by
  rw [Formula.subst,show a.subst v = a from tid _]

private theorem renameLimit (y : Nat) :
    (Formula.conj (fast 1) (converges 0 1)).instSet 1 y =
      .conj (fast y) (converges 0 y) := by
  change (Formula.conj _ _).subst v (update id 1 y) = _

  simp only [fast,converges,agree,separated,RMReals.gap,eventuallySide,sample,entryAt,dyadic,
    function,inputs,total,unique,graphAt,pairMem,unpack,tri,ltF,lt,le,comparison,
    power,history,initial,advance,RMRecords.read,RMRecords.residue,RMRecords.division,boundedAll,boundedEx,
    Formula.ex,Formula.conj,Bool.false_eq_true,ite_false,ite_true,allSub,arithmeticSub,
    subNeg,subImp,subEq,subMem,
    update_self,update_of_ne (show 0 ≠ 1 by decide),id_eq]


theorem monotoneLimit : Expected.monotoneLimit := by
  unfold Expected.monotoneLimit principle
  apply viaFull Set.subset_union_left
  intro U r
  let Ω := U.toWorld
  rw [sImp,sIncreasing,sImp,sBounded,sExistsSet U]
  rintro ⟨full,rise⟩ bound
  obtain ⟨j,hj⟩ := (full 0).1
  let m := (valF Ω true j).n+1
  obtain ⟨u,h⟩ := ca U (cut 0) (by repeat' constructor) 5 r
  have hu : CutSet Ω 0 u := fun k => by simp [Ω,h,sCut]
  have hz : 0 < (evalF Ω r (raw true 30)).d := by simp [evalRaw,digit,pos]
  have a (d : U.Num) : ∃ k, Boundary Ω 0 m (d+1) k :=
    boundaryExists U hu m d (gridStart Ω 0 _ _ ((gEdge Ω ..).mp hj) (pos Ω d))
      ⟨_,gridEnd Ω 0 m hz bound (pos Ω d)⟩
  obtain ⟨y,g⟩ := graphSet U 0 m
  refine ⟨y,?_⟩
  rw [renameLimit,sAnd,sFast]
  refine ⟨⟨?_,selfAgree Ω g⟩,limit Ω r rise g⟩
  intro i
  change Tot U.toWorld (fun j => G U.toWorld y i j)
  simp only [g]
  exact outputTotal Ω a i
end
end PC2D1.FND05.RMIncreasing
