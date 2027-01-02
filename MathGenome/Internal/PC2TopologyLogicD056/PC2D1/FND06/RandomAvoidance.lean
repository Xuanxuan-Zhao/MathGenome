import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomComplete
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomAvoidance
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomComplete
universe u
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open private selectDense choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open private cut closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private two extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
namespace PC2D1.FND06.BorelForcing
open PC2D1.FND06.BorelForcing.Quotient ClosedCode Arithmetic GroundCodes.Category GroundCodes.Coin
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
open private universeZFC zfc nullTrans from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra

namespace Avoidance
variable {W : Set ZFSet.{u}} [Nonempty W] {o a F f L r : W} {B : Data W}
  {c d : Code W} {x : ZFSet.{u}}

def Fires (o : W) (c : Code W) (x : ZFSet.{u}) (v : W → Prop) (i : W) :=
  (∃ j, rel W j c.nodes ∧ graphValue (rel W) c.edges j i ∧ v j) ∨
  ∃ j, rel W j o ∧ graphValue (rel W) c.indices i j ∧
    ∃ k, rel W k o ∧ graphValue (rel W) c.digits i k ∧ graphValue Vmem x j.val k.val

def Rule (o : W) (c : Code W) (x : ZFSet.{u}) (v : W → Prop) :=
  ∀ i, rel W i c.nodes → (v i ↔ (Fires o c x v i ↔ ¬ rel W i c.neg))

theorem evaluate (h : ground W) (ho : leastInductive (rel W) o)
    (hc : Valid (rel W) o c) (x : ZFSet.{u}) :
    ∃ v, Rule o c x v ∧ (Holds Vmem o.val (liftCode c) x ↔ v c.root) := by
  obtain ⟨tr,Z⟩ := groundZF W h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) tr ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have vc := (interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,tr,zfc h⟩ o ho c).1.mp hc
  obtain ⟨g,hg,uniq⟩ := GroundCodes.recursion _ universeZFC _ hw _ vc x
  have t := (checksIff V _ _ _ _).mp hg
  let v := fun i : W => graphValue Vmem g i.val o.val
  refine ⟨v,?_,fun ⟨y,m,b⟩ => by rw [uniq y m] at b; exact b,fun b => ⟨g,hg,b⟩⟩
  intro i hi
  have eq : Trigger Vmem o.val (liftCode c) x g i.val ↔ Fires o c x v i := by
    apply or_congr
    · constructor
      · rintro ⟨z,hz,e,w⟩
        let j : W := ⟨z,tr _ _ hz c.nodes.property⟩
        exact ⟨j,hz,(valueIff tr c.edges j i).mpr e,w⟩
      rintro ⟨j,m,e,w⟩
      exact ⟨j.val,m,(valueIff tr c.edges j i).mp e,w⟩
    constructor
    · rintro ⟨z,hz,e,y,hy,b,w⟩
      let j : W := ⟨z,tr _ _ hz o.property⟩
      let k : W := ⟨y,tr _ _ hy o.property⟩
      exact ⟨j,hz,(valueIff tr c.indices i j).mpr e,k,hy,(valueIff tr c.digits i k).mpr b,w⟩
    rintro ⟨j,m,e,k,n,b,w⟩
    exact ⟨j.val,m,(valueIff tr c.indices i j).mp e,k.val,n,(valueIff tr c.digits i k).mp b,w⟩
  rw [← eq]
  rcases t.2 i.val hi with ⟨w,e⟩|⟨w,e⟩
  · exact iff_of_true e w
  refine iff_of_false (fun u => ?_) w
  have m := vc.2.1 _ vc.1
  exact ((omegaOrder _ V _ hw).2 _ m).2.1 ((t.1.1.2 i.val hi).unique e u |>.symm ▸ m)

theorem minimal (h : ground W) (ho : leastInductive (rel W) o)
    (hc : Valid (rel W) o c) (P : W → Prop) (i : W) (hi : rel W i c.nodes) (pi : P i) :
    ∃ j, rel W j c.nodes ∧ P j ∧ ∀ k, rel W k c.nodes → P k → ¬ graphValue (rel W) c.edges k j := by
  have tr := (groundZF W h).1
  have vc := (interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,tr,zfc h⟩ o ho c).1.mp hc
  let A := ZFSet.sep (fun z => ∃ j : W, j.val = z ∧ P j) c.nodes.val
  obtain ⟨z,hz,m⟩ := vc.2.2 A (fun _ e => (ZFSet.mem_sep.mp e).1)
    ⟨i.val,ZFSet.mem_sep.mpr ⟨hi,i,rfl,pi⟩⟩
  obtain ⟨n,j,rfl,p⟩ := ZFSet.mem_sep.mp hz
  exact ⟨j,n,p,fun k nk pk e => m k.val (ZFSet.mem_sep.mpr ⟨nk,k,rfl,pk⟩)
    ((valueIff tr c.edges k j).mp e)⟩

theorem norCode (h : ground W) (ho : leastInductive (rel W) o)
    (fam : Family W o a F f) (num : Numbering W o F L r) (s : SumCode W o L f r d) :
    ∃ e, Valid (rel W) o e ∧ ∀ x, Holds Vmem o.val (liftCode e) x ↔
      ¬ ∃ b c, Selected W f b c ∧ Holds Vmem o.val (liftCode c) x := by
  have Z := (groundZF W h).2
  obtain ⟨N,hN⟩ := cut Z o (fun i => rel W i d.neg ∨ i = r) (k := 2)
    (Core.mem none (some 0) ⊔ Core.eq none (some 1)) ![d.neg,r] (by
      intro i
      simp only [sat_or,memClause,sat_eq,Option.elim]
      rfl)
  let e := {d with neg := N}
  have he : Valid (rel W) o e := sumValid (d := d) Z fam num s
  refine ⟨e,he,?_⟩
  intro x
  obtain ⟨v,hv,ev⟩ := evaluate h ho he x
  have agree {b : W} {c : Code W} (sel : Selected W f b c) {u} (hu : Rule o c x u)
      (i q) (ic : rel W i c.nodes) (l : Label W L b i q) : u i ↔ v q := by
    have hc := (fam.denotes Z sel).1
    by_contra fail
    obtain ⟨j,jc,⟨t,lab,no⟩,m⟩ := minimal h ho hc
      (fun j => ∃ t, Label W L b j t ∧ ¬ (u j ↔ v t)) i ic ⟨q,l,fail⟩
    have g : Gate W L f t b j c := ⟨lab,sel,jc⟩
    obtain ⟨hb,_,ht,ne⟩ := num.bounds lab
    have prev (k w) (gate : Gate W L f w b k c) (edge : graphValue (rel W) c.edges k j) :
        u k ↔ v w := by
      by_contra bad
      exact m k gate.2.2 ⟨w,gate.1,bad⟩ edge
    apply no
    have neg : rel W t e.neg ↔ rel W j c.neg := by
      change rel W t N ↔ _
      rw [hN,and_iff_right ht,or_iff_left ne]
      exact (s.neg t).trans ((and_iff_right ht).trans (entryAt Z fam num g .neg t))
    rw [hu j jc,hv t (show rel W t d.nodes by rwa [s.nodes]),neg]
    refine iff_congr ?_ Iff.rfl
    apply or_congr
    · constructor
      · rintro ⟨k,kc,edge,ku⟩
        obtain ⟨w,wl⟩ := num.existsLabel b k hb (hc.2.1 k kc)
        have hw := (num.bounds wl).2.2.1
        have gate : Gate W L f w b k c := ⟨wl,sel,kc⟩
        exact ⟨w,show rel W w d.nodes by rwa [s.nodes],(s.edge w t).mpr
          ⟨hw,ht,b,k,c,gate,.inr ⟨j,lab,jc,edge⟩⟩,(prev k w gate edge).mp ku⟩
      rintro ⟨w,_,edge,wv⟩
      obtain ⟨k,gate,ed⟩ := incoming Z fam num s g edge
      exact ⟨k,gate.2.2,ed,(prev k w gate ed).mpr wv⟩
    have idx (k) (hk : rel W k o) : graphValue (rel W) d.indices t k ↔
        graphValue (rel W) c.indices j k :=
      (s.index t k).trans ((and_iff_right ht).trans
        ((and_iff_right hk).trans (entryAt Z fam num g .index k)))
    have bit (k) (hk : rel W k o) : graphValue (rel W) d.digits t k ↔
        graphValue (rel W) c.digits j k :=
      (s.bit t k).trans ((and_iff_right ht).trans
        ((and_iff_right hk).trans (entryAt Z fam num g .bit k)))
    exact exists_congr fun k => and_congr_right fun hk =>
      and_congr (idx k hk).symm (exists_congr fun y => and_congr_right fun hy =>
        and_congr_left' (bit y hy).symm)
  have root : e.root = r := s.root
  have neg : rel W r e.neg := (hN r).mpr ⟨num.root,.inr rfl⟩
  rw [ev,root,hv r (show rel W r d.nodes by rw [s.nodes]; exact num.root),
    iff_false_intro (not_not.mpr neg),iff_false]
  apply not_congr
  constructor
  · rintro (⟨q,_,edge,y⟩|⟨j,_,m,_⟩)
    · obtain ⟨_,_,b,i,c,g,test⟩ := (s.edge q r).mp edge
      rcases test with ⟨rfl,_⟩|⟨j,l,_⟩
      · obtain ⟨u,hu,t⟩ := evaluate h ho (fam.denotes Z g.2.1).1 x
        exact ⟨b,c,g.2.1,t.mpr ((agree g.2.1 hu _ _ g.2.2 g.1).mpr y)⟩
      exact ((num.bounds l).2.2.2 rfl).elim
    exact (noEntry num .index j (((s.index r j).mp m).2.2)).elim
  rintro ⟨b,c,sel,y⟩
  have hc := (fam.denotes Z sel).1
  obtain ⟨u,hu,t⟩ := evaluate h ho hc x
  have hb := (fam.graph.1.1 b).mpr (by obtain ⟨z,m,_⟩ := sel; exact ⟨z,m⟩)
  obtain ⟨q,l⟩ := num.existsLabel b c.root hb (hc.2.1 _ hc.1)
  have hq := (num.bounds l).2.2.1
  exact .inl ⟨q,show rel W q d.nodes by rwa [s.nodes],(s.edge q r).mpr
    ⟨hq,num.root,b,c.root,c,⟨l,sel,hc.1⟩,.inl ⟨rfl,rfl⟩⟩,
    (agree sel hu _ _ hc.1 l).mp (t.mp y)⟩

def Seen (o a b : W) (x : ZFSet.{u}) :=
  ∃ c, Denotes (rel W) o a c b ∧ Holds Vmem o.val (liftCode c) x

theorem seenIff (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : finiteSeq Vmem a.val o.val x) {b : W} (hc : Denotes (rel W) o a c b) :
    Seen o a b x ↔ Holds Vmem o.val (liftCode c) x := by
  refine ⟨?_,fun t => ⟨c,hc,t⟩⟩
  rintro ⟨d,hd,t⟩
  exact (GroundCodes.inclusion _ universeZFC W
    ⟨⟨o.val,o.property⟩,(groundZF W h).1,zfc h⟩ o a ho (.inr ha) d c hd.1 hc.1).mp
    (fun y hy m => ((hc.2 y).mp ((hd.2 y).mpr ⟨hy,m⟩)).2) x hx t

theorem outside (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : finiteSeq Vmem a.val o.val x)
    (count : Core.Forcing.atMostCountable (rel W) F)
    (borel : ∀ b, rel W b F → ∃ c, Denotes (rel W) o a c b) :
    ∃ b c, Denotes (rel W) o a c b ∧
      (∀ y, rel W y b ↔ finiteSeq (rel W) a o y ∧ ¬ ∃ t, rel W t F ∧ rel W y t) ∧
      (Seen o a b x ↔ ¬ ∃ t, rel W t F ∧ Seen o a t x) := by
  obtain ⟨tr,Z⟩ := groundZF W h
  obtain ⟨f,g,t⟩ := chooseCodes h o a F borel
  have fam : Family W o a F f := ⟨g,t⟩
  obtain ⟨L,r,num⟩ := numbering h ho count
  obtain ⟨d,s⟩ := sumCode Z o L f r
  obtain ⟨e,he,v⟩ := norCode h ho fam num s
  obtain ⟨b,hb⟩ := denotation Z a he
  have mem {u c} (k : Selected W f u c) : rel W u F := by
    obtain ⟨z,m,_⟩ := k
    exact (g.1.1 u).mpr ⟨z,m⟩
  have abs := interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,tr,zfc h⟩ o ho
  refine ⟨b,e,hb,?_,?_⟩
  · intro y
    rw [hb.2,(abs e).2 he y,v]
    refine and_congr_right fun hy => not_congr ?_
    constructor
    · rintro ⟨u,c,k,w⟩
      have m := fam.denotes Z k
      exact ⟨u,mem k,(m.2 y).mpr ⟨hy,((abs c).2 m.1 y).mpr w⟩⟩
    rintro ⟨u,mu,yu⟩
    obtain ⟨c,k,m⟩ := fam.get mu
    exact ⟨u,c,k,((abs c).2 m.1 y).mp ((m.2 y).mp yu).2⟩
  rw [seenIff h ho ha hx hb,v]
  apply not_congr
  constructor
  · rintro ⟨u,c,k,w⟩
    exact ⟨u,mem k,c,fam.denotes Z k,w⟩
  rintro ⟨u,mu,yu⟩
  obtain ⟨c,k,m⟩ := fam.get mu
  exact ⟨u,c,k,(seenIff h ho ha hx m).mp yu⟩

variable {b d' p q : W}

theorem pairNor (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : finiteSeq Vmem a.val o.val x) (pres : Presentation (rel W) o a .null B)
    (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d' q) :
    ∃ e r, graphValue (rel W) B.Q e r ∧
      (∀ y, rel W y e ↔ finiteSeq (rel W) a o y ∧ ¬ (rel W y b ∨ rel W y d')) ∧
      (Seen o a e x ↔ ¬ (Seen o a b x ∨ Seen o a d' x)) := by
  have Z := (groundZF W h).2
  obtain ⟨F,hF⟩ := two Z b d'
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := pres
  obtain ⟨e,c,k,u,v⟩ := outside h ho ha hx (pairCount Z ho hF) (by
    intro t ht
    rcases (hF t).mp ht with rfl|rfl
    · exact (ran _ _ bp).2
    exact (ran _ _ dq).2)
  obtain ⟨r,w,_⟩ := (dom e).mp ⟨c,k⟩
  unfold twoSet at hF
  simp only [hF,or_and_right,exists_or,exists_eq_left] at u v
  exact ⟨e,r,w,u,v⟩

theorem reps (h : ground W) (pres : Presentation (rel W) o a .null B)
    {K : W} (sub : incl (rel W) K B.P) (cnt : Core.Forcing.atMostCountable (rel W) K) :
    ∃ F, Core.Forcing.atMostCountable (rel W) F ∧
      (∀ b, rel W b F → ∃ p, rel W p K ∧ graphValue (rel W) B.Q b p) ∧
      ∀ p, rel W p K → ∃ b, rel W b F ∧ graphValue (rel W) B.Q b p := by
  have Z := (groundZF W h).2
  obtain ⟨_,_,_,pos,_,_,_,_,ran,onto,_⟩ := pres
  obtain ⟨A,hA⟩ := borelSets Z o a
  obtain ⟨g,hg,vg⟩ := uniform Z (choiceGround h) K A
    (fun p b => graphValue (rel W) B.Q b p) (n := 1)
    (Core.eval (some (some 0)) none (some none)) ![B.Q] (by
      intro p b
      simp only [instanceRel,sat_eval,Option.elim]
      rfl) (by
      intro p hp
      obtain ⟨b,v⟩ := onto p ((pos p).mp (sub p hp)).1
      exact ⟨b,(hA b).mpr (ran _ _ v).2,v⟩)
  obtain ⟨F,hF,_⟩ := existsRange _ Z g
  have back (b) (hb : rel W b F) : ∃ p, rel W p K ∧ graphValue (rel W) g p b := by
    obtain ⟨p,v⟩ := (hF b).mp hb
    exact ⟨p,(hg.1.1 p).mpr ⟨b,v⟩,v⟩
  obtain ⟨j,hj,vj⟩ := uniform Z (choiceGround h) F K
    (fun b p => graphValue (rel W) g p b) (n := 1)
    (Core.eval (some (some 0)) none (some none)) ![g] (by
      intro b p
      simp only [instanceRel,sat_eval,Option.elim]
      rfl) back
  obtain ⟨w,hw,inj⟩ := cnt
  refine ⟨F,⟨w,hw,injectionTrans Z ⟨j,hj,fun b p v => (vj b p v).1,?_⟩ inj⟩,?_,?_⟩
  · intro b d p u v
    exact (hg.1.2 p (vj b p u).1).unique (vj b p u).2 (vj d p v).2
  · intro b hb
    obtain ⟨p,hp,v⟩ := back b hb
    exact ⟨p,hp,(vg p b v).2⟩
  intro p hp
  obtain ⟨b,v⟩ := (hg.1.1 p).mp hp
  exact ⟨b,(hF b).mpr ⟨p,v⟩,(vg p b v).2⟩

theorem negSeen (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : finiteSeq Vmem a.val o.val x) (pres : Presentation (rel W) o a .null B)
    (comp : Complete (rel W) o a B) (bp : graphValue (rel W) B.Q b p) :
    ∃ e r, graphValue (rel W) B.Q e r ∧
      (∀ y, rel W y e ↔ finiteSeq (rel W) a o y ∧ ¬ rel W y b) ∧
      (Seen o a e x ↔ ¬ Seen o a b x) := by
  obtain ⟨e,r,g,k⟩ := comp.1 b p bp
  obtain ⟨t,_,_,u,v⟩ := pairNor h ho ha hx pres bp bp
  simp only [or_self] at u v
  have eq : e = t := extSet (groundZF W h).2 fun y => (k y).trans (u y).symm
  exact ⟨e,r,g,k,eq.symm ▸ v⟩

theorem seenUp (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : Avoids .null W o a x) (pres : Presentation (rel W) o a .null B)
    (comp : Complete (rel W) o a B)
    (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d' q)
    (pq : graphValue (rel W) B.T p q) (m : Seen o a b x) : Seen o a d' x := by
  by_contra no
  obtain ⟨t,_,g,k,v⟩ := negSeen h ho ha hx.1 pres comp bp
  obtain ⟨e,_,_,u,w⟩ := pairNor h ho ha hx.1 pres g dq
  obtain ⟨c,hc,y⟩ := w.mpr (not_or.mpr ⟨fun z => v.mp z m,no⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,le,_⟩ := pres
  obtain ⟨f,hf,l⟩ := (le _ _ _ _ bp dq).mp pq
  refine hx.2 c hc.1 ⟨f,hf,?_⟩ y
  intro z hz zc
  have n := ((u z).mp ((hc.2 z).mpr ⟨hz,zc⟩)).2
  exact l z (by by_contra bad; exact n (.inl ((k z).mpr ⟨hz,bad⟩))) (fun a => n (.inr a))

omit [Nonempty W] in
theorem seenPositive (hx : Avoids .null W o a x)
    (pres : Presentation (rel W) o a .null B)
    (bp : graphValue (rel W) B.Q b p) (m : Seen o a b x) : rel W p B.P := by
  obtain ⟨_,_,_,pos,_,_,_,_,ran,_,_,zero⟩ := pres
  obtain ⟨c,k,v⟩ := m
  exact (pos p).mpr ⟨(ran _ _ bp).1,fun eq => hx.2 c k.1
    ((zero c p ⟨b,k,bp⟩).mp eq) v⟩

theorem disjoint (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .null B)
    (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d' q)
    (hp : rel W p B.P) (hq : rel W q B.P)
    (sep : ∀ y, rel W y b → ¬ rel W y d') :
    ¬ Core.Forcing.compatible (rel W) B.P B.R p q := by
  rintro ⟨r,hr,rp,rq⟩
  obtain ⟨_,_,_,pos,ord,_,_,_,ran,onto,le,zero⟩ := pres
  obtain ⟨e,er⟩ := onto r ((pos r).mp hr).1
  obtain ⟨c,hc⟩ := (ran _ _ er).2
  obtain ⟨f,hf,u⟩ := (le _ _ _ _ er bp).mp ((ord r p hr hp).mp rp)
  obtain ⟨g,hg,v⟩ := (le _ _ _ _ er dq).mp ((ord r q hr hq).mp rq)
  obtain ⟨t,ht⟩ := cut (groundZF W h).2 e (fun y => rel W y b) (k := 1)
    (Core.mem none (some 0)) ![b] (by intro y; simp only [memClause,Option.elim]; rfl)
  obtain ⟨z,_,empty⟩ := ho.1.1
  obtain ⟨l,hl,w⟩ := nullTrans h ho ha e t z (fun y m => ((hc.2 y).mp m).1)
    ⟨f,hf,fun y m n => u y m (fun a => n ((ht y).mpr ⟨m,a⟩))⟩
    ⟨g,hg,fun y m _ => v y ((ht y).mp m).1 (sep y ((ht y).mp m).2)⟩
  exact ((pos r).mp hr).2 ((zero c r ⟨e,hc,er⟩).mpr
    ⟨l,hl,fun y hy cy => w y ((hc.2 y).mpr ⟨hy,cy⟩) (empty y)⟩)

def Chosen (o a : W) (B : Data W) (x : ZFSet.{u}) (p : W) :=
  ∃ b, graphValue (rel W) B.Q b p ∧ Seen o a b x

theorem meet (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : Avoids .null W o a x) (pres : Presentation (rel W) o a .null B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R)
    {D : W} (denseD : Core.Forcing.dense (rel W) B.P B.R D) :
    ∃ p, rel W p D ∧ Chosen o a B x p := by
  obtain ⟨_,_,_,_,_,fp,_,dom,ran,_⟩ := id pres
  obtain ⟨K,sub,ant,pre⟩ := selectDense (groundZF W h).2 (choiceGround h) fp.1.1
    (D := D) (p := B.one) ⟨denseD.1,fp.2.1,fun p hp _ => denseD.2 p hp⟩
  obtain ⟨F,count,back,all⟩ := reps h pres ant.1 (cc _ ant)
  obtain ⟨b,c,hc,k,v⟩ := outside h ho ha hx.1 count (by
    intro t ht
    obtain ⟨p,_,g⟩ := back t ht
    exact (ran _ _ g).2)
  by_contra no
  have m : Seen o a b x := v.mpr (by
    rintro ⟨t,ht,y⟩
    obtain ⟨p,hp,g⟩ := back t ht
    exact no ⟨p,sub p hp,t,g,y⟩)
  obtain ⟨p,bp,_⟩ := (dom b).mp ⟨c,hc⟩
  have hp := seenPositive hx pres bp m
  obtain ⟨q,hq,compat⟩ := pre.2.2 p hp (fp.2.2 p hp)
  obtain ⟨t,ht,g⟩ := all q hq
  exact disjoint h ho ha pres bp g hp (ant.1 q hq)
    (fun y yb yt => ((k y).mp yb).2 ⟨t,ht,yt⟩) compat

theorem directed (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : Avoids .null W o a x) (pres : Presentation (rel W) o a .null B)
    (comp : Complete (rel W) o a B)
    (hp : Chosen o a B x p) (hq : Chosen o a B x q) :
    ∃ r, Chosen o a B x r ∧ graphValue (rel W) B.R r p ∧ graphValue (rel W) B.R r q := by
  obtain ⟨b,bp,m⟩ := hp
  obtain ⟨d,dq,n⟩ := hq
  obtain ⟨t,_,g,k,v⟩ := negSeen h ho ha hx.1 pres comp bp
  obtain ⟨u,_,j,l,w⟩ := negSeen h ho ha hx.1 pres comp dq
  obtain ⟨e,r,er,y,z⟩ := pairNor h ho ha hx.1 pres g j
  have s := z.mpr (not_or.mpr ⟨fun a => v.mp a m,fun a => w.mp a n⟩)
  have hr := seenPositive hx pres er s
  have hp := seenPositive hx pres bp m
  have hq := seenPositive hx pres dq n
  obtain ⟨po,_,_,pos,ord,_,_,_,_,_,le,_⟩ := pres
  obtain ⟨f,hf,_⟩ := (le _ _ _ _ er er).mp (po.1.1.2.2.1 r ((pos r).mp hr).1)
  refine ⟨r,⟨e,er,s⟩,(ord r p hr hp).mpr ((le _ _ _ _ er bp).mpr ⟨f,hf,?_⟩),
    (ord r q hr hq).mpr ((le _ _ _ _ er dq).mpr ⟨f,hf,?_⟩)⟩
  · intro i hi no
    obtain ⟨a,b⟩ := (y i).mp hi
    exact (b (.inl ((k i).mpr ⟨a,no⟩))).elim
  intro i hi no
  obtain ⟨a,b⟩ := (y i).mp hi
  exact (b (.inr ((l i).mpr ⟨a,no⟩))).elim

theorem construct (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (hx : Avoids .null W o a x) (pres : Presentation (rel W) o a .null B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R) (cyl : Cylinders (rel W) o a .null B)
    (comp : Complete (rel W) o a B) :
    ∃ G, generic W B.P.val B.R.val G ∧ Reads W o a B G x := by
  obtain ⟨tr,Z⟩ := groundZF W h
  obtain ⟨po,_,_,pos,ord,fp,_,_,ran,onto,_⟩ := id pres
  let G := ZFSet.sep (fun z => ∃ p : W, p.val = z ∧ Chosen o a B x p) B.P.val
  have sub : ∀ z, z ∈ G → z ∈ B.P.val := fun _ m => (ZFSet.mem_sep.mp m).1
  have mem (p : W) : p.val ∈ G ↔ Chosen o a B x p := by
    constructor
    · intro m
      obtain ⟨_,q,e,k⟩ := ZFSet.mem_sep.mp m
      exact Subtype.ext e ▸ k
    intro k
    obtain ⟨b,g,t⟩ := k
    exact ZFSet.mem_sep.mpr ⟨seenPositive hx pres g t,p,rfl,b,g,t⟩
  have test {b p} (g : graphValue (rel W) B.Q b p) : p.val ∈ G ↔ Seen o a b x := by
    rw [mem]
    refine ⟨?_,fun m => ⟨b,g,m⟩⟩
    rintro ⟨d,v,m⟩
    exact seenUp h ho ha hx pres comp v g (po.1.1.2.2.1 p (ran _ _ g).1) m
  refine ⟨G,⟨⟨sub,?_,?_,?_⟩,?_⟩,?_,?_⟩
  · obtain ⟨p,_,k⟩ := meet h ho ha hx pres cc (D := B.P)
      ⟨fun _ e => e,fun q m => ⟨q,m,fp.1.1.2.2.1 q m⟩⟩
    exact ⟨p.val,(mem p).mpr k⟩
  · intro z hz y hy zy
    let p : W := ⟨z,tr _ _ (sub z hz) B.P.property⟩
    let q : W := ⟨y,tr _ _ hy B.P.property⟩
    obtain ⟨b,g,m⟩ := (mem p).mp hz
    obtain ⟨d,v⟩ := onto q ((pos q).mp hy).1
    exact (test v).mpr (seenUp h ho ha hx pres comp g v
      ((ord p q (sub z hz) hy).mp ((valueIff tr B.R p q).mpr zy)) m)
  · intro z hz y hy
    let p : W := ⟨z,tr _ _ (sub z hz) B.P.property⟩
    let q : W := ⟨y,tr _ _ (sub y hy) B.P.property⟩
    obtain ⟨r,m,rp,rq⟩ := directed h ho ha hx pres comp ((mem p).mp hz) ((mem q).mp hy)
    exact ⟨r.val,(mem r).mpr m,(valueIff tr B.R r p).mp rp,(valueIff tr B.R r q).mp rq⟩
  · intro D m e
    let A : W := ⟨D,m⟩
    have denseA : Core.Forcing.dense (rel W) B.P B.R A := by
      refine ⟨fun p hp => e.1 p.val hp,?_⟩
      intro p hp
      obtain ⟨r,hr,rp⟩ := e.2 p.val hp
      let q : W := ⟨r,tr _ _ hr m⟩
      exact ⟨q,hr,(valueIff tr B.R q p).mpr rp⟩
    obtain ⟨p,hp,k⟩ := meet h ho ha hx pres cc denseA
    exact ⟨p.val,(mem p).mpr k,hp⟩
  · rintro c p ⟨b,hc,g⟩
    exact (test g).trans (seenIff h ho ha hx.1 hc)
  intro s p cp
  have positive := cylinderPositive Z pres cyl cp
  obtain ⟨hs,b,g,k⟩ := cp
  obtain ⟨z,hz,i,hi,ia⟩ := id ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hi) ia
  obtain ⟨c,hc,u,v⟩ := GroundCodes.cylinders _ universeZFC W
    ⟨⟨o.val,o.property⟩,tr,zfc h⟩ o a s ho ((omegaOrder _ Z o ho).1 a ao) hs
  have den : Denotes (rel W) o a c b :=
    ⟨hc,fun y => (k y).trans (and_congr_right fun hy => (u y hy).symm)⟩
  refine ⟨fun m _ e => (v x hx.1).mp ((seenIff h ho ha hx.1 den).mp ((test g).mp m)) _ e,?_⟩
  intro sx
  exact ZFSet.mem_sep.mpr ⟨positive,p,rfl,b,g,c,den,(v x hx.1).mpr (fun _ e => sx e)⟩

end Avoidance

theorem randomAvoidance_conditional :
    Expected.randomChain.{u} → Expected.randomComplete.{u} → Expected.randomAvoidance.{u} := by
  intro chain complete W o a B h ho ha pres x hx
  let _ : Nonempty W := ⟨o⟩
  obtain ⟨cc,cyl⟩ := chain h ho ha pres
  exact Avoidance.construct h ho ha hx pres cc cyl (complete h ho ha pres)

end PC2D1.FND06.BorelForcing

universe v8_closure_f12bf633487ff4ea_u0
theorem _root_.«PC2D1».«FND06».«BorelForcing».«randomAvoidance» : _root_.«PC2D1».«FND06».«BorelForcing».«Expected».«randomAvoidance».{v8_closure_f12bf633487ff4ea_u0} :=
  @_root_.«PC2D1».«FND06».«BorelForcing».«randomAvoidance_conditional».{v8_closure_f12bf633487ff4ea_u0} (@_root_.«PC2D1».«FND06».«BorelForcing».«randomChain».{v8_closure_f12bf633487ff4ea_u0}) (@_root_.«PC2D1».«FND06».«BorelForcing».«randomComplete».{v8_closure_f12bf633487ff4ea_u0})
