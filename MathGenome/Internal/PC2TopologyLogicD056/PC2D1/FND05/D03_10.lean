import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_10
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRamseyUpper
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRamseyReverse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSingletonRamsey
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05
import Batteries.Tactic.OpenPrivate

open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
private theorem idSub (a : PC2D1.FND04.TwoSort.Formula) : a.subst FirstOrder.Language.Term.var id = a := unchanged a
namespace PC2D1.FND05.D03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMProjection Function Ramsey
open private largeClass from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSingletonRamsey
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => World.Num w
local notation "P" => pairN w

theorem allArities (ca : Closed w Formula.IsArithmetic) (k : Nat) :
    ∀ r : Nat, ∀ c, Colors w (r+1) k c → ∃ j, Hom w (r+1) k c j := by
  intro r
  induction r with
  | succ r ih => exact upper w ca (by omega) ih
  | zero =>
    intro c hc
    obtain ⟨d,hd,u⟩ := largeClass w (fun x i => edge w c (P 0 x) i) k (by
      intro x
      obtain ⟨i,l,e,_⟩ := hc (P 0 x) ⟨x,0,rfl,by simp,trivial,rfl⟩
      exact ⟨i,l,e⟩)
    obtain ⟨j,hj⟩ := ca (graphAt c (pair Arithmetic.zero (v 0)) (v 1)) trivial 0 (fun _ => d)
    simp [graphAt,pairMem,sMem,ep] at hj
    refine ⟨j,fun b => ?_,d,hd,?_⟩
    · obtain ⟨x,l,e⟩ := u b
      exact ⟨x,l,(hj x).mpr e⟩
    · rintro t ⟨x,a,rfl,_,h,ha⟩
      change a = 0 at ha
      subst a
      exact (hj x).mp h

/-- Move n entries from a right-associated suffix onto a left-associated prefix. -/
def TupleJoin : Nat → N → N → N → Prop
  | 0,t,p,s => t = p ∧ s = 0
  | n+1,t,p,s => ∃ x z, s = P x z ∧ TupleJoin n t (P p x) z

theorem joinCode (ca : Closed w Formula.IsArithmetic) (n : Nat) :
    ∃ j, ∀ t p s, edge w j t (P p s) ↔ TupleJoin w n t p s := by
  induction n with
  | zero =>
    obtain ⟨j,h⟩ := code w ca (fun t u => u = P t 0)
      (.equal (v 1) (pair (v 0) Arithmetic.zero)) trivial (by intro ρ; simp [sEq,ep])
    refine ⟨j,fun t p s => (h ..).trans ?_⟩
    exact ⟨fun e => ⟨(pInj w e).1.symm,(pInj w e).2⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    let a := Formula.ex 2 (.ex 3 (.ex 4 (.conj
      (.equal (v 1) (pair (v 2) (pair (v 3) (v 4))))
      (graphAt i (v 0) (pair (pair (v 2) (v 3)) (v 4))))))
    obtain ⟨j,h⟩ := code w ca (fun t u => ∃ p x z, u = P p (P x z) ∧
      edge w i t (P (P p x) z)) a ⟨trivial,trivial⟩
      (by intro ρ; simp [a,sEx,sAnd,sEq,ep,graphAt,pairMem,sMem,edge])
    refine ⟨j,fun t p s => (h ..).trans ?_⟩
    simp only [hi,TupleJoin]
    constructor
    · rintro ⟨q,x,z,e,g⟩
      obtain ⟨rfl,rfl⟩ := pInj w e
      exact ⟨x,z,rfl,g⟩
    · rintro ⟨x,z,rfl,g⟩
      exact ⟨p,x,z,rfl,g⟩

theorem joinUnique {n : Nat} {t p s q u : N}
    (a : TupleJoin w n t p s) (b : TupleJoin w n t q u) : p = q ∧ s = u := by
  induction n generalizing p s q u with
  | zero => exact ⟨a.1.symm.trans b.1,a.2.trans b.2.symm⟩
  | succ n ih =>
    obtain ⟨x,z,rfl,h⟩ := a
    obtain ⟨y,v',rfl,g⟩ := b
    obtain ⟨e,rfl⟩ := ih h g
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact ⟨rfl,rfl⟩

def Chain (H : N → Prop) : Nat → N → N → Prop
  | 0,_,s => s = 0
  | n+1,x,s => ∃ y z, s = P y z ∧ x < y ∧ H y ∧ Chain H n y z

theorem splitTuple (H : N → Prop) (n m : Nat) (t : N) :
    Tu w H (m+1+n) t none ↔ ∃ x p s, TupleJoin w n t (P p x) s ∧
      H x ∧ Tu w H m p (some x) ∧ Chain w H n x s := by
  induction n generalizing m with
  | zero => simp [Tu,TupleJoin,Chain]
  | succ n ih =>
    rw [show m+1+(n+1) = (m+1)+1+n by omega,ih]
    constructor
    · rintro ⟨y,q,z,g,hy,⟨x,p,rfl,l,hx,hp⟩,hz⟩
      exact ⟨x,p,P y z,⟨y,z,rfl,g⟩,hx,hp,y,z,rfl,l y rfl,hy,hz⟩
    · rintro ⟨x,p,s,⟨y,z,rfl,g⟩,hx,hp,u,v',e,l,hu,hv⟩
      obtain ⟨rfl,rfl⟩ := pInj w e
      exact ⟨_,_,_,g,hu,⟨x,p,rfl,by simpa using l,hx,hp⟩,hv⟩

theorem tupleJoinExists {H : N → Prop} {n : Nat} {x s : N}
    (h : Chain w H n x s) (p : N) : ∃ t, TupleJoin w n t p s := by
  induction n generalizing x p s with
  | zero => exact ⟨p,rfl,h⟩
  | succ n ih =>
    obtain ⟨y,z,rfl,_,_,hz⟩ := h
    obtain ⟨t,ht⟩ := ih hz (P p y)
    exact ⟨t,y,z,rfl,ht⟩

def triple (a b c : N) := P (P (P 0 a) b) c

theorem uniqueTriple {n : Nat} {t a b c s x y z u : N}
    (h : TupleJoin w n t (triple w a b c) s)
    (g : TupleJoin w n t (triple w x y z) u) :
    a = x ∧ b = y ∧ c = z ∧ s = u := by
  obtain ⟨e,rfl⟩ := joinUnique w h g
  obtain ⟨e1,rfl⟩ := pInj w e
  obtain ⟨e2,rfl⟩ := pInj w e1
  obtain ⟨_,rfl⟩ := pInj w e2
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem recode (ca : Closed w Formula.IsArithmetic) (n : Nat) :
    Coded w (fun t d => ∃ a b c s, TupleJoin w n t (triple w a b c) s ∧
      edge w 1 (P a (P b (P c s))) d) := by
  obtain ⟨j,hj⟩ := joinCode w ca n
  let f := Formula.ex 2 (.ex 3 (.ex 4 (.ex 5 (.conj
    (graphAt j (v 0) (pair (pair (pair (pair Arithmetic.zero (v 2)) (v 3)) (v 4)) (v 5)))
    (graphAt 1 (pair (v 2) (pair (v 3) (pair (v 4) (v 5)))) (v 1))))))
  apply code w ca _ f ⟨trivial,trivial⟩
  intro ρ
  simp only [← hj,triple,edge]
  simp [f,sEx,sAnd,graphAt,pairMem,sMem,ep]

theorem tailSat (τ : Nat → Nat) (b : Bool) (n i : Nat) (ρ : Env w) :
    S w ρ ((RamseyReverse.tail b n i).subst v τ) ↔
      Chain w (if b then belongs w (τ 2) else Any w) n (ρ i) (ρ (i+1)) := by
  induction n generalizing i ρ with
  | zero => simp [RamseyReverse.tail,subEq,sEq,Chain]
  | succ n ih =>
    cases b <;>
      simp only [RamseyReverse.tail,Formula.ex,Formula.conj,ite_true,Bool.false_eq_true,
        ite_false,subAll,subImp,subNeg,subEq,subMem,subLt,Chain] <;>
      simp [ih,sAll,sNeg,sImp,sEq,sMem,sLt,ep,Any,not_forall,Classical.not_imp]

theorem numEq (k : Nat) : RamseyReverse.num k = Arithmetic.numeral k := by
  induction k <;> simp_all [RamseyReverse.num,Arithmetic.numeral]

theorem rightColor (n k : Nat) (ρ : Env w) (h : S w ρ (RamseyReverse.coloring n k)) :
    ∀ a b c s : N, a < b → b < c → Chain w (Any w) n c s →
      ∃ d, d < ((k+2 : Nat) : N) ∧ edge w 1 (P a (P b (P c s))) d ∧
        ∀ e, edge w 1 (P a (P b (P c s))) e → e = d := by
  have th (r : Env w) := tailSat w id false n 3 r
  simp only [show (RamseyReverse.tail false n 3).subst v id = RamseyReverse.tail false n 3 from idSub _,
    Bool.false_eq_true,ite_false] at th
  simpa [RamseyReverse.coloring,RamseyReverse.onTuples,RamseyReverse.tuple,
    sAll,sImp,sAnd,sEx,sEq,sLt,numEq,numEval,graphAt,pairMem,sMem,ep,edge,th] using h

theorem rightHom (n k j g : Nat) (ρ : Env w) (h : Hom w (3+n) (k+2) g j)
    (hg : ∀ t d, edge w g t d ↔ ∃ a b c s, TupleJoin w n t (triple w a b c) s ∧
      edge w 1 (P a (P b (P c s))) d) :
    S w ρ ((RamseyReverse.solution n).instSet 2 j) := by
  obtain ⟨ub,d,_,hd⟩ := h
  change S w ρ ((RamseyReverse.solution n).subst v (update id 2 j))
  simp only [RamseyReverse.solution,RamseyReverse.onTuples,RamseyReverse.tuple,
    Formula.conj,Formula.ex,subAll,subImp,subNeg,subMem,subLt,graphAt,pairMem,ite_true]
  simp [sImp,sAll,sNeg,sMem,ep,sLt,tailSat,not_forall,Classical.not_imp]
  refine ⟨ub,d,?_⟩
  intro a b ab c bc ha hb hc s hs
  obtain ⟨t,ht⟩ := tupleJoinExists w hs (triple w a b c)
  have tu : Tu w (belongs w j) (3+n) t none := by
    apply (splitTuple w _ n 2 t).mpr
    exact ⟨c,P (P 0 a) b,s,ht,hc,⟨b,P 0 a,rfl,by simpa using bc,hb,
      a,0,rfl,by simpa using ab,ha,rfl⟩,hs⟩
  obtain ⟨x,y,z,u,e,f⟩ := (hg ..).mp (hd t tu)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := uniqueTriple w ht e
  exact f

theorem rtUpper (n k : Nat) : Derives ACA0 (RamseyReverse.ramsey n k) := by
  suffices h : Derives ACA0 (.imp (RamseyReverse.coloring n k)
      (.exSet 2 (RamseyReverse.solution n))) from ⟨.genSet 1 h.some⟩
  apply fullComplete Set.subset_union_left
  intro W
  let V := W.toWorld
  rw [← V.satId,← congSat V _ (rep V ∘ (V.val ∘ v)) v (by simp)]
  apply (sImp V (V.val ∘ v) _ _).mpr
  intro h
  have ca := ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right
  obtain ⟨g,hg⟩ := recode V ca n
  have cg : Colors V (3+n) (k+2) g := by
    intro t ht
    obtain ⟨c,p,s,e,_,⟨b,q,rfl,bc,_,a,u,rfl,ab,_,hu⟩,hs⟩ :=
      (splitTuple V _ n 2 t).mp ht
    change u = 0 at hu
    subst u
    obtain ⟨d,l,f,z⟩ := rightColor V n k _ h a b c s (ab b rfl) (bc c rfl) hs
    refine ⟨d,l,(hg ..).mpr ⟨a,b,c,s,e,f⟩,?_⟩
    intro i hi
    obtain ⟨x,y,z',u,e',f'⟩ := (hg ..).mp hi
    obtain ⟨rfl,rfl,rfl,rfl⟩ := uniqueTriple V e e'
    exact z i f'
  obtain ⟨j,hj⟩ := allArities V ca (k+2) (2+n) g (by
    rw [show 2+n+1 = 3+n by omega]; exact cg)
  rw [show 2+n+1 = 3+n by omega] at hj
  exact (sExistsSet W _ _ _).mpr ⟨j,rightHom V n k j g _ hj hg⟩

theorem rangeBridge {T : Theory} (base : RCA0 ⊆ T)
    (d : Derives T RamseyReverse.ranges) : provesScheme T ranges := by
  have b : Derives T (.imp RamseyReverse.injection (.exSet 3 RamseyReverse.rangeBody)) := by
    apply RMLogic.instantiateSet 0 0 d
    simp [Formula.instSet,updateId,idSub,Formula.Alpha]
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull base
  intro W r
  have h : S W.toWorld r _ := W.valid (RMLogic.parameters _ _ b)
  rw [sImp] at h ⊢
  intro hi
  have i : S W.toWorld r RamseyReverse.injection := by
    simpa [RamseyReverse.injection,injection,functionOn,graphAt,pairMem,sAnd,sAll,
      sEx,sEq,sImp,sMem,ep,show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from
      fun _ => rfl] using hi
  have u := (sCollect W r 0 3 RamseyReverse.hit (by decide)).mp (h i)
  apply (sCollect W r 1 1 (.ex 0 (graphAt 0 (v 0) (v 1))) (by decide)).mpr
  apply moveHas W.toWorld u
  intro y
  simp [RamseyReverse.hit,sEx,graphAt,pairMem,sMem,ep]

theorem fixedRamsey : Expected.fixedRamsey := by
  refine ⟨?_,RMSingletonRamsey.singleton⟩
  intro n k
  constructor
  · intro s hs
    have e : s = close (RamseyReverse.ramsey n k) := hs
    rw [e]
    exact closeD (rtUpper n k)
  · let T : Theory := RCA0 ∪ {close (RamseyReverse.ramsey n k)}
    have base : RCA0 ⊆ T := Set.subset_union_left
    have rt : Derives T (RamseyReverse.ramsey n k) :=
      RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
    have rev := RMLogic.weaken base (RamseyReverse.reverse n k)
    have ran : Derives T RamseyReverse.ranges := ⟨.mp rev.some rt.some⟩
    exact RMLogic.transfer base (rangeBridge base ran) rangesAndJumps.1.2

end
end PC2D1.FND05.D03
