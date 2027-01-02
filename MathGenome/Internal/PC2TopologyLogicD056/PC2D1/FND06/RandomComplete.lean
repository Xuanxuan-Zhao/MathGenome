import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomComplete
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomChain
import Batteries.Tactic.OpenPrivate

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open private choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open Arithmetic CoverProof
namespace PC2D1.FND06.BorelForcing

variable {W : Set ZFSet.{u}} {o a : W} {B : Data W} {I : Ideal}

private theorem inclusion (pres : Presentation (rel W) o a I B)
    {b p d q} (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d q)
    (sub : incl (rel W) b d) : graphValue (rel W) B.T p q := by
  obtain ⟨po,_,_,_,_,_,_,_,ran,_,le,_⟩ := id pres
  obtain ⟨f,hf,_⟩ := (le _ _ _ _ bp bp).mp (po.1.1.2.2.1 _ (ran _ _ bp).1)
  exact (le _ _ _ _ bp dq).mpr ⟨f,hf,fun x xb xd => (xd (sub x xb)).elim⟩

private theorem differenceZero (pres : Presentation (rel W) o a I B)
    {b p d q e s} (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d q)
    (es : graphValue (rel W) B.Q e s)
    (diff : ∀ x, rel W x e ↔ rel W x b ∧ ¬ rel W x d) :
    s = B.zero ↔ graphValue (rel W) B.T p q := by
  obtain ⟨_,_,_,_,_,_,_,_,ran,_,le,zero⟩ := id pres
  obtain ⟨c,hc⟩ := (ran _ _ es).2
  rw [zero c s ⟨e,hc,es⟩,le _ _ _ _ bp dq]
  constructor
  · rintro ⟨f,hf,k⟩
    refine ⟨f,hf,?_⟩
    intro x xb xd
    exact (hc.2 x).mp ((diff x).mpr ⟨xb,xd⟩) |>.elim (k x)
  rintro ⟨f,hf,k⟩
  refine ⟨f,hf,?_⟩
  intro x hx hxc
  exact (diff x).mp ((hc.2 x).mpr ⟨hx,hxc⟩) |>.elim (k x)

variable [Nonempty W]

/-- If t refines both disjoint sets, removing the first from t gives
a zero class which still lies above t by the second comparison. -/
private theorem disjointClasses (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B)
    {b p d q} (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d q)
    (disj : ∀ x, rel W x b → ¬ rel W x d)
    (t) (ht : rel W t B.P) (tp : graphValue (rel W) B.T t p)
    (tq : graphValue (rel W) B.T t q) : False := by
  obtain ⟨po,z,low,pos,_,_,_,_,_,onto,le,_⟩ := id pres
  obtain ⟨tb,ne⟩ := (pos t).mp ht
  obtain ⟨u,ut⟩ := onto t tb
  obtain ⟨e,s,es,m⟩ := Quotient.difference h ho pres ut bp
  have eq := (differenceZero pres ut bp es m).mpr tp
  subst s
  apply ne
  refine po.1.2 t B.zero tb z ((le _ _ _ _ ut es).mpr ?_) (low t tb)
  obtain ⟨f,hf,k⟩ := (le _ _ _ _ ut dq).mp tq
  exact ⟨f,hf,fun x xu xe => k x xu fun xd =>
    xe ((m x).mpr ⟨xu,fun xb => disj x xb xd⟩)⟩

private theorem separateClasses (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B)
    (p q : W) (hp : rel W p B.B) (hq : rel W q B.B)
    (bad : ¬ graphValue (rel W) B.T p q) :
    ∃ s, rel W s B.P ∧ graphValue (rel W) B.T s p ∧
      ∀ t, rel W t B.P → graphValue (rel W) B.T t s → ¬ graphValue (rel W) B.T t q := by
  obtain ⟨_,_,_,pos,_,_,_,_,ran,onto,_⟩ := id pres
  obtain ⟨b,bp⟩ := onto p hp
  obtain ⟨d,dq⟩ := onto q hq
  obtain ⟨e,s,es,m⟩ := Quotient.difference h ho pres bp dq
  exact ⟨s,(pos s).mpr ⟨(ran _ _ es).1,mt (differenceZero pres bp dq es m).mp bad⟩,
    inclusion pres es bp (fun x xe => ((m x).mp xe).1),
    disjointClasses h ho pres es dq (fun x xe => ((m x).mp xe).2)⟩

private theorem predenseOfJoin (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B) {A j} (sub : incl (rel W) A B.B)
    (hj : Join (rel W) B A j) : PredenseJoin (rel W) B A j := by
  refine ⟨hj,?_⟩
  intro r hr rj
  obtain ⟨po,_,_,pos,_,_,_,_,ran,onto,_⟩ := id pres
  have rb := ((pos r).mp hr).1
  obtain ⟨b,br⟩ := onto r rb
  obtain ⟨d,q,dq,comp⟩ := Quotient.complementClass h ho pres b r br
  have qb := (ran _ _ dq).1
  by_contra no
  apply disjointClasses h ho pres br dq (fun x xb xd => ((comp x).mp xd).2 xb)
    r hr (po.1.1.2.2.1 r rb)
  apply po.1.1.2.2.2 r j q rb hj.1 qb rj
  apply hj.2.2 q qb
  intro p hp
  obtain ⟨u,up⟩ := onto p (sub p hp)
  obtain ⟨e,s,es,m⟩ := Quotient.difference h ho pres up dq
  by_contra bad
  have hs := (pos s).mpr ⟨(ran _ _ es).1,mt (differenceZero pres up dq es m).mp bad⟩
  refine no ⟨p,hp,s,hs,inclusion pres es br ?_,
    inclusion pres es up (fun x xe => ((m x).mp xe).1)⟩
  obtain ⟨_,_,real⟩ := (ran _ _ up).2
  intro x xe
  obtain ⟨xu,xd⟩ := (m x).mp xe
  by_contra xb
  exact xd ((comp x).mpr ⟨((real x).mp xu).1,xb⟩)

open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
local notation "v0" => none
local notation "v1" => some none

/-- Choose representatives in the ground. The inverse of the choice graph
injects its range into the given family, even if that family is empty. -/
private theorem countableClassJoin (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a I B)
    (K) (sub : incl (rel W) K B.P) (count : Core.Forcing.atMostCountable (rel W) K) :
    ∃ j, PredenseJoin (rel W) B K j := by
  have Z := (groundZF W h).2
  obtain ⟨_,_,_,pos,_,_,_,dom,ran,onto,_⟩ := id pres
  have kb : incl (rel W) K B.B := fun p hp => ((pos p).mp (sub p hp)).1
  obtain ⟨S,hS⟩ := Quotient.borelSets Z o a
  obtain ⟨f,hf,spec⟩ := uniform Z (choiceGround h) K S
    (fun p b => graphValue (rel W) B.Q b p) (n := 1)
    (Core.eval (some (some 0)) v0 v1) ![B.Q] (by
      intro p b
      simp only [instanceRel,sat_eval,Option.elim]
      rfl) (by
      intro p hp
      obtain ⟨b,bp⟩ := onto p (kb p hp)
      exact ⟨b,(hS b).mpr (ran b p bp).2,bp⟩)
  obtain ⟨F,m⟩ := cut Z S (fun b => ∃ p, rel W p K ∧ graphValue (rel W) f p b)
    (k := 2) (Core.bex (some 0) (Core.eval (some (some 1)) v0 v1)) ![K,f] (by
      intro b
      simp only [sat_bex,sat_eval,Option.elim]
      rfl)
  have rep (b) (hb : rel W b F) : ∃ p, graphValue (rel W) B.Q b p := by
    obtain ⟨_,p,_,v⟩ := (m b).mp hb
    exact ⟨p,(spec p b v).2⟩
  obtain ⟨g,hg,inv⟩ := uniform Z (choiceGround h) F K
    (fun b p => graphValue (rel W) f p b) (n := 1)
    (Core.eval (some (some 0)) v0 v1) ![f] (by
      intro b p
      simp only [instanceRel,sat_eval,Option.elim]
      rfl) (fun b hb => ((m b).mp hb).2)
  have inj : injectsInto (rel W) F K := by
    refine ⟨g,hg,fun b p v => (inv b p v).1,?_⟩
    intro b d p v w
    exact (hf.1.2 p (inv b p v).1).unique (inv b p v).2 (inv d p w).2
  obtain ⟨w,hw,i⟩ := count
  obtain ⟨A,b,j,img,_,_,hj⟩ := Quotient.countableJoins h ho ha pres F
    ⟨w,hw,injectionTrans Z inj i⟩ rep
  have eq : A = K := by
    apply extSet Z
    intro p
    rw [img]
    constructor
    · rintro ⟨d,hd,dp⟩
      obtain ⟨ds,q,hq,v⟩ := (m d).mp hd
      have e := ((dom d).mp ((hS d).mp ds)).unique (spec q d v).2 dp
      exact e ▸ hq
    intro hp
    obtain ⟨d,v⟩ := (hf.1.1 p).mp hp
    exact ⟨d,(m d).mpr ⟨(spec p d v).1,p,hp,v⟩,(spec p d v).2⟩
  subst A
  exact ⟨j,predenseOfJoin h ho pres kb hj⟩

theorem randomComplete : Expected.randomComplete.{u} := by
  intro W o a B h ho ha pres
  let : Nonempty W := ⟨o⟩
  exact ⟨Quotient.complementClass h ho pres,
    arbitraryJoin h pres (randomChain h ho ha pres).1 (separateClasses h ho pres)
      (countableClassJoin h ho ha pres),
    Quotient.countableJoins h ho ha pres⟩

end PC2D1.FND06.BorelForcing
