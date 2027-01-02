import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomComplete
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RandomReading
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomChain
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RandomComplete
universe u
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open private internalGeneric from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
open private cut valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open PC2D1.FND06.GroundCodes.Category PC2D1.FND06.GroundCodes.Coin Arithmetic Core.Truth JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid
open private comparablePrefixes pointSpace truthSets digitCut Digit digitPrefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
namespace PC2D1.FND06.BorelForcing
open PC2D1.FND06.BorelForcing.Quotient
open private zfc universeZFC nullTrans from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
namespace Reading

variable {W : Set ZFSet.{u}} {o a : W} {B : Data W} {G : ZFSet.{u}}

structure Context (W : Set ZFSet.{u}) (o a : W) (B : Data W) (G : ZFSet.{u}) : Prop where
  h : ground W
  ho : leastInductive (rel W) o
  ha : Two (rel W) a
  pres : Presentation (rel W) o a .null B
  cyl : Cylinders (rel W) o a .null B
  comp : Complete (rel W) o a B
  gen : generic W B.P.val B.R.val G

variable [Nonempty W] (C : Context W o a B G)
local notation "E" => rel W
local notation "Real" => finiteSeq (rel W) a o

def Event (_ : Context W o a B G) (P : W → Prop) (t : Prop) :=
  ∃ b p, graphValue E B.Q b p ∧ (∀ y, E y b ↔ Real y ∧ P y) ∧ (p.val ∈ G ↔ t)

include C

theorem overlap {b p d q} (bp : graphValue E B.Q b p) (dq : graphValue E B.Q d q)
    (pg : p.val ∈ G) (qg : q.val ∈ G) : ∃ y, E y b ∧ E y d := by
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing C.h C.pres) C.gen
  obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 p pg q qg
  obtain ⟨_,_,_,pos,ord,_,_,_,ran,sur,le,zero⟩ := C.pres
  have hr := gen.1.1 r rg
  obtain ⟨rb,ne⟩ := (pos r).mp hr
  obtain ⟨e,er⟩ := sur r rb
  obtain ⟨c,hc⟩ := (ran e r er).2
  obtain ⟨f,hf,t⟩ := (le e b r p er bp).mp ((ord r p hr (gen.1.1 p pg)).mp rp)
  obtain ⟨g,hg,s⟩ := (le e d r q er dq).mp ((ord r q hr (gen.1.1 q qg)).mp rq)
  obtain ⟨z,hz,empty⟩ := C.ho.1.1
  obtain ⟨u,k,uk,m⟩ := difference C.h C.ho C.pres er bp
  by_contra no
  have v := nullTrans C.h C.ho C.ha e u z (fun y hy => ((hc.2 y).mp hy).1)
    ⟨g,hg,fun y ye yu => s y ye fun yd => yu ((m y).mpr ⟨ye,fun yb => no ⟨y,yb,yd⟩⟩)⟩
    ⟨f,hf,fun y yu _ => t y ((m y).mp yu).1 ((m y).mp yu).2⟩
  obtain ⟨l,hl,w⟩ := v
  exact ne ((zero c r ⟨e,hc,er⟩).mpr ⟨l,hl,fun y hy h => w y ((hc.2 y).mpr ⟨hy,h⟩) (empty y)⟩)

theorem full {b p} (bp : graphValue E B.Q b p) (all : ∀ y, Real y → E y b) : p.val ∈ G := by
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing C.h C.pres) C.gen
  obtain ⟨q,qg⟩ := gen.1.2.1
  obtain ⟨po,_,low,pos,ord,_,_,_,ran,sur,le,_⟩ := C.pres
  have hq := gen.1.1 q qg
  obtain ⟨qb,ne⟩ := (pos q).mp hq
  obtain ⟨e,eq⟩ := sur q qb
  obtain ⟨_,_,r⟩ := (ran e q eq).2
  obtain ⟨f,hf,_⟩ := (le e e q q eq eq).mp (po.1.1.2.2.1 q qb)
  have qp := (le e b q p eq bp).mpr
    ⟨f,hf,fun y ye n => False.elim (n (all y ((r y).mp ye).1))⟩
  have pb := (ran b p bp).1
  have hp := (pos p).mpr ⟨pb,fun e => ne ((po.1.2 q p qb pb qp (e.symm ▸ low q qb)).trans e)⟩
  exact gen.1.2.2.1 q qg p hp ((ord q p hq hp).mpr qp)

theorem union {F : W} (cnt : Core.Forcing.atMostCountable E F)
    (all : ∀ b, E b F → ∃ p, graphValue E B.Q b p) :
    Event C (fun y => ∃ b, E b F ∧ E y b)
      (∃ b, E b F ∧ ∃ p, graphValue E B.Q b p ∧ p.val ∈ G) := by
  obtain ⟨A,b,j,m,n,v,k⟩ := C.comp.2.2 F cnt all
  obtain ⟨_,_,_,_,_,_,_,_,ran,_⟩ := C.pres
  obtain ⟨_,_,r⟩ := (ran b j v).2
  refine ⟨b,j,v,fun y => ⟨fun t => ⟨((r y).mp t).1,(n y).mp t⟩,fun t => (n y).mpr t.2⟩,?_⟩
  rw [genericJoin (presentationForcing C.h C.pres) C.pres C.comp.2.1 C.gen A j
    (by intro p hp; obtain ⟨d,_,u⟩ := (m p).mp hp; exact (ran d p u).1) k]
  constructor
  · rintro ⟨p,hp,pg⟩
    obtain ⟨d,hd,u⟩ := (m p).mp hp
    exact ⟨d,hd,p,u,pg⟩
  rintro ⟨d,hd,p,u,pg⟩
  exact ⟨p,(m p).mpr ⟨d,hd,u⟩,pg⟩


variable {P Q : W → Prop} {t u' : Prop}

theorem transfer (v : Event C P t) {b p} (bp : graphValue E B.Q b p)
    (m : ∀ y, E y b ↔ Real y ∧ P y) : p.val ∈ G ↔ t := by
  obtain ⟨d,q,dq,n,r⟩ := v
  have e : b = d := extSet (groundZF W C.h).2 fun y => (m y).trans (n y).symm
  subst d
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := C.pres
  rwa [((dom b).mp (ran b p bp).2).unique bp dq]

omit [Nonempty W] in
theorem changeEvent (v : Event C P t) (e : ∀ y, Real y → (P y ↔ Q y)) (s : t ↔ u') :
    Event C Q u' := by
  obtain ⟨b,p,bp,m,r⟩ := v
  exact ⟨b,p,bp,fun y => (m y).trans (and_congr_right (e y)),r.trans s⟩

theorem orEvent (v : Event C P t) (w : Event C Q u') :
    Event C (fun y => P y ∨ Q y) (t ∨ u') := by
  obtain ⟨b,p,bp,m,r⟩ := v
  obtain ⟨d,q,dq,n,s⟩ := w
  obtain ⟨F,hF⟩ := two (groundZF W C.h).2 b d
  apply changeEvent C (union C (pairCount (groundZF W C.h).2 C.ho hF) (by
    intro z hz
    rcases (hF z).mp hz with rfl|rfl
    · exact ⟨p,bp⟩
    exact ⟨q,dq⟩))
  · intro y hy
    unfold twoSet at hF
    simp only [hF,or_and_right,exists_or,exists_eq_left,m,n,hy,true_and]
  unfold twoSet at hF
  simp only [hF,or_and_right,exists_or,exists_eq_left]
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := C.pres
  have eq {z i} (zi : graphValue E B.Q z i) :
      (∃ j, graphValue E B.Q z j ∧ j.val ∈ G) ↔ i.val ∈ G :=
    ⟨fun ⟨j,hj,g⟩ => ((dom z).mp (ran z i zi).2).unique hj zi ▸ g,fun g => ⟨i,zi,g⟩⟩
  exact or_congr ((eq bp).trans r) ((eq dq).trans s)

theorem notEvent (v : Event C P t) : Event C (fun y => ¬ P y) (¬ t) := by
  obtain ⟨b,p,bp,m,r⟩ := v
  obtain ⟨d,q,dq,n⟩ := C.comp.1 b p bp
  have k (y) : E y d ↔ Real y ∧ ¬ P y := by
    rw [n,m]
    by_cases h : Real y <;> simp [h]
  refine ⟨d,q,dq,k,?_,?_⟩
  · intro g ht
    obtain ⟨y,yb,yd⟩ := overlap C bp dq (r.mpr ht) g
    exact ((n y).mp yd).2 yb
  intro nt
  obtain ⟨e,i,ei,l,z⟩ := orEvent C (P := P) (Q := fun y => ¬ P y)
    ⟨b,p,bp,m,r⟩ (u' := q.val ∈ G) ⟨d,q,dq,k,Iff.rfl⟩
  exact (z.mp (full C ei fun y hy => (l y).mpr ⟨hy,Classical.em _⟩)).resolve_left nt

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" i:max => some (some i)
local notation "↑₃" i:max => some (some (some i))

/-- Take an internally countable family whose representatives are tabulated by L. -/
theorem family {S L : W} (cnt : injectsInto E S o)
    (unique : ∀ i, E i S → ∃! b, graphValue E L i b)
    (R : W → W → Prop) (T : W → Prop)
    (events : ∀ i, E i S → Event C (R i) (T i))
    (table : ∀ i, E i S → ∀ b, graphValue E L i b → ∀ y, E y b ↔ Real y ∧ R i y) :
    Event C (fun y => ∃ i, E i S ∧ R i y) (∃ i, E i S ∧ T i) := by
  have Z := (groundZF W C.h).2
  obtain ⟨A,hA⟩ := borelSets Z o a
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := C.pres
  obtain ⟨F,hF⟩ := cut Z A (fun b => ∃ i, E i S ∧ graphValue E L i b) (k := 2)
    (Core.bex (some 0) (Core.eval (↑₂ 1) v0 v1)) ![S,L] (by
      intro b
      simp only [sat_bex,sat_eval,Option.elim]
      rfl)
  have mem i (hi : E i S) b (v : graphValue E L i b) : E b F := by
    obtain ⟨d,p,dp,m,_⟩ := events i hi
    have e : b = d := extSet Z fun y => (table i hi b v y).trans (m y).symm
    exact (hF b).mpr ⟨(hA b).mpr (e.symm ▸ (ran d p dp).2),i,hi,v⟩
  obtain ⟨f,hf,s⟩ := uniform Z (choiceGround C.h) F S (fun b i => graphValue E L i b)
    (n := 1) (Core.eval (↑₂ 0) v0 v1) ![L] (by
      intro b i
      simp only [instanceRel,sat_eval,Option.elim]
      rfl) (fun b hb => ((hF b).mp hb).2)
  have inj : injectsInto E F S := ⟨f,hf,fun b i v => (s b i v).1,
    fun b d i v w => (unique i (s b i v).1).unique (s b i v).2 (s d i w).2⟩
  apply changeEvent C (union C ⟨o,C.ho,injectionTrans Z inj cnt⟩
    (fun b hb => ((dom b).mp ((hA b).mp ((hF b).mp hb).1)).exists))
  · intro y hy
    constructor
    · rintro ⟨b,hb,m⟩
      obtain ⟨i,hi,v⟩ := ((hF b).mp hb).2
      exact ⟨i,hi,((table i hi b v y).mp m).2⟩
    rintro ⟨i,hi,m⟩
    obtain ⟨b,v,_⟩ := unique i hi
    exact ⟨b,mem i hi b v,(table i hi b v y).mpr ⟨hy,m⟩⟩
  constructor
  · rintro ⟨b,hb,p,bp,g⟩
    obtain ⟨i,hi,v⟩ := ((hF b).mp hb).2
    exact ⟨i,hi,(transfer C (events i hi) bp (table i hi b v)).mp g⟩
  rintro ⟨i,hi,t⟩
  obtain ⟨b,v,_⟩ := unique i hi
  have hb := mem i hi b v
  obtain ⟨p,bp,_⟩ := (dom b).mp ((hA b).mp ((hF b).mp hb).1)
  exact ⟨b,hb,p,bp,(transfer C (events i hi) bp (table i hi b v)).mpr t⟩


def Chosen (_ : Context W o a B G) (s : W) :=
  ∃ p, Cylinder E o a B s p ∧ p.val ∈ G

theorem openEvent {U : W} (tab : OpenTable E o a U) :
    Event C (Inside E U) (∃ s, E s U ∧ Chosen C s) := by
  have Z := (groundZF W C.h).2
  obtain ⟨S,hs,inj⟩ := binaryWords C.h C.ho C.ha
  have cnt := injectionTrans Z (inclusionInjection Z (a := U)
    (fun s m => (hs s).mpr (tab s m))) inj
  obtain ⟨X,hX⟩ := pointSpace Z o a
  let test := fun s b => ∀ y, E y b ↔ E y X ∧ incl E s y
  obtain ⟨L,hL,t⟩ := graphOf Z U test (k := 1)
    (Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ Core.ball v2 (Core.mem v0 v1))))
    ![X] (by
      intro s b
      simp only [instanceRel,sat_all,sat_iff,memClause,sat_inf,Core.ball,sat_imp,Option.elim]
      rfl) (by
        intro s m
        obtain ⟨_,_,_,b,_,v⟩ := C.cyl.1 s (tab s m)
        have k : test s b := fun y => (v y).trans (and_congr_left' (hX y).symm)
        exact ⟨b,k,fun d hd => extSet Z fun y => (hd y).trans (k y).symm⟩)
  refine family C cnt (L := L) hL.1.2 (fun s y => incl E s y) (Chosen C) ?_ ?_
  · intro s m
    obtain ⟨p,_,c⟩ := C.cyl.1 s (tab s m)
    obtain ⟨_,b,bp,k⟩ := c
    exact ⟨b,p,bp,k,fun g => ⟨p,⟨tab s m,b,bp,k⟩,g⟩,
      fun ⟨q,cq,g⟩ => cylinderUnique Z C.pres cq ⟨tab s m,b,bp,k⟩ ▸ g⟩
  intro s _ b v y
  exact (((t s b).mp v).2 y).trans (and_congr_left' (hX y))

theorem longWord (i : W) (hi : E i o) :
    ∃ s, Chosen C s ∧ ∃ b, graphValue E s i b := by
  have Z := (groundZF W C.h).2
  obtain ⟨S,hs,_⟩ := binaryWords C.h C.ho C.ha
  obtain ⟨U,hU⟩ := cut Z S (fun s => ∃ b, graphValue E s i b) (k := 1)
    (Core.exist (Core.eval v1 (↑₂ 0) v0)) ![i] (by
      intro s
      simp only [sat_ex,sat_eval,Option.elim]
      rfl)
  obtain ⟨d,p,dp,k,t⟩ := openEvent C (U := U) fun s m => (hs s).mp ((hU s).mp m).1
  have pg := full C dp (by
    intro y hy
    obtain ⟨s,w,l,v⟩ := Search.tailExists Z C.ho hy hi
    exact (k y).mpr ⟨hy,s,(hU s).mpr ⟨(hs s).mpr w,v⟩,l⟩)
  obtain ⟨s,m,c⟩ := t.mp pg
  exact ⟨s,c,((hU s).mp m).2⟩

theorem realExists :
    ∃ x, finiteSeq Vmem a.val o.val x ∧
      ∀ s p, Cylinder E o a B s p → (p.val ∈ G ↔ s.val ⊆ x) := by
  obtain ⟨d,Z⟩ := groundZF W C.h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d C.ho (fun n hn => ((omegaOrder _ Z o C.ho).2 n hn).2.2.1)
  obtain ⟨S,hs,_⟩ := binaryWords C.h C.ho C.ha
  let A := ZFSet.sep (fun z => ∃ s : W, s.val = z ∧ Chosen C s) S.val
  have mem {s : W} (m : Chosen C s) : s.val ∈ A :=
    ZFSet.mem_sep.mpr ⟨(hs s).mpr m.choose_spec.1.1,s,rfl,m⟩
  have words : ∀ z ∈ A, Word Vmem o.val a.val z := by
    intro z hz
    obtain ⟨_,s,rfl,p,c,_⟩ := ZFSet.mem_sep.mp hz
    exact (wordIff d o a s).mp c.1
  have linear : ∀ z ∈ A, ∀ w ∈ A, incl Vmem z w ∨ incl Vmem w z := by
    intro z hz w hw'
    obtain ⟨_,s,rfl,p,⟨ws,b,bp,m⟩,pg⟩ := ZFSet.mem_sep.mp hz
    obtain ⟨_,t,rfl,q,⟨wt,e,eq,n⟩,qg⟩ := ZFSet.mem_sep.mp hw'
    obtain ⟨y,yb,ye⟩ := overlap C bp eq pg qg
    obtain ⟨hy,sy⟩ := (m y).mp yb
    exact (comparablePrefixes Z C.ho ws wt hy sy ((n y).mp ye).2).imp
      (inclIff d s t).mp (inclIff d t s).mp
  have total : ∀ z ∈ o.val, ∃ s ∈ A, ∃ b, graphValue Vmem s z b := by
    intro z hz
    let i : W := ⟨z,d _ _ hz o.property⟩
    obtain ⟨s,m,b,v⟩ := longWord C i hz
    exact ⟨s.val,mem m,b.val,(valueIff d s i b).mp v⟩
  obtain ⟨x,hx,sub⟩ := wordUnion V hw words linear total
  refine ⟨x,hx,?_⟩
  intro s p c
  refine ⟨fun g {_} h => sub s.val (mem ⟨p,c,g⟩) _ h,?_⟩
  intro sx
  obtain ⟨n,hn,sn⟩ := c.1
  obtain ⟨t,⟨q,u,g⟩,b,v⟩ := longWord C n hn
  have st := Search.prefixInside V hw hx (y := t.val)
    ⟨(wordIff d o a t).mp u.1,sub _ (mem ⟨q,u,g⟩),b.val,(valueIff d t n b).mp v⟩
    ((finiteIff d a n s).mp sn) (fun _ h => sx h)
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing C.h C.pres) C.gen
  exact gen.1.2.2.1 q g p (cylinderPositive Z C.pres C.cyl c)
    ((C.cyl.2.1 t s q p u c).mpr ((inclIff d s t).mpr st))


variable {x : ZFSet.{u}}

def CylinderRead (_ : Context W o a B G) (x : ZFSet.{u}) :=
  ∀ s p, Cylinder E o a B s p → (p.val ∈ G ↔ s.val ⊆ x)

theorem digitEvent (hx : finiteSeq Vmem a.val o.val x) (read : CylinderRead C x)
    (c : Code W) (i : W) :
    Event C (Digit E o c i) (Digit Vmem o.val (liftCode c) i.val x) := by
  obtain ⟨d,Z⟩ := groundZF W C.h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d C.ho (fun n hn => ((omegaOrder _ Z o C.ho).2 n hn).2.2.1)
  obtain ⟨S,hs,_⟩ := binaryWords C.h C.ho C.ha
  obtain ⟨U,hU⟩ := digitCut Z o c i S
  apply changeEvent C (openEvent C (U := U) fun s m => (hs s).mp ((hU s).mp m).1)
  · intro y hy
    constructor
    · rintro ⟨s,m,l⟩
      obtain ⟨_,j,hj,e,k,hk,b,v⟩ := (hU s).mp m
      exact ⟨j,hj,e,k,hk,b,valSub l v⟩
    rintro ⟨j,hj,e,k,hk,b,v⟩
    obtain ⟨s,w,l,r⟩ := digitPrefix Z C.ho hy hj v
    exact ⟨s,(hU s).mpr ⟨(hs s).mpr w,j,hj,e,k,hk,b,r⟩,l⟩
  constructor
  · rintro ⟨s,m,p,u,g⟩
    obtain ⟨_,j,hj,e,k,hk,b,v⟩ := (hU s).mp m
    have sub : incl Vmem s.val x := fun _ h => (read s p u).mp g h
    exact ⟨j.val,hj,(valueIff d c.indices i j).mp e,k.val,hk,
      (valueIff d c.digits i k).mp b,valSub sub ((valueIff d s j k).mp v)⟩
  rintro ⟨j,hj,e,k,hk,b,v⟩
  let J : W := ⟨j,d _ _ hj o.property⟩
  let K : W := ⟨k,d _ _ hk o.property⟩
  obtain ⟨s,w,l,r⟩ := digitPrefix V hw hx hj v
  let t : W := ⟨s,wordMem V d Z C.ho (a := a) w⟩
  have wt := (wordIff d o a t).mpr w
  obtain ⟨p,_,u⟩ := C.cyl.1 t wt
  exact ⟨t,(hU t).mpr ⟨(hs t).mpr wt,J,hj,(valueIff d c.indices i J).mpr e,
    K,hk,(valueIff d c.digits i K).mpr b,(valueIff d t J K).mpr r⟩,
    p,u,(read t p u).mpr (fun {_} m => l _ m)⟩

omit C [Nonempty W] in
theorem truthRule {M : Type u} [Nonempty M] {F : M → M → Prop}
    (H : SetTheory.models F Core.ZFC) {w : M} (hw : leastInductive F w)
    {c : Code M} (hc : Valid F w c) {i : M} (hi : F i c.nodes) (y : M) :
    TrueAt F w c i y ↔
      (((∃ j, F j c.nodes ∧ graphValue F c.edges j i ∧ TrueAt F w c j y) ∨
        Digit F w c i y) ↔ ¬ F i c.neg) := by
  have Z : modelsZF F := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨f,hf,uniq⟩ := GroundCodes.recursion F H w hw c hc y
  have val (j) : TrueAt F w c j y ↔ graphValue F f j w :=
    ⟨fun ⟨b,hb,v⟩ => (uniq b hb) ▸ v,fun v => ⟨f,hf,v⟩⟩
  simp only [val]
  change graphValue F f i w ↔ (Trigger F w c y f i ↔ ¬ F i c.neg)
  rcases ((checksIff Z w c y f).mp hf).2 i hi with ⟨h,v⟩|⟨h,v⟩
  · exact iff_of_true v h
  have m := hc.2.1 _ hc.1
  exact iff_of_false (fun u => ((omegaOrder F Z w hw).2 _ m).2.1
    ((hf.1.1.2 i hi).unique v u |>.symm ▸ m)) h

theorem childEvent {c : Code W} (hc : Valid E o c) (i : W)
    (ih : ∀ j : W, E j c.nodes → graphValue E c.edges j i →
      Event C (TrueAt E o c j) (TrueAt Vmem o.val (liftCode c) j.val x)) :
    Event C (fun y => ∃ j, E j c.nodes ∧ graphValue E c.edges j i ∧ TrueAt E o c j y)
      (∃ j, Vmem j c.nodes.val ∧ graphValue Vmem c.edges.val j i.val ∧
        TrueAt Vmem o.val (liftCode c) j x) := by
  obtain ⟨d,Z⟩ := groundZF W C.h
  obtain ⟨S,hs⟩ := cut Z c.nodes (fun j => graphValue E c.edges j i) (k := 2)
    (Core.eval (some 0) v0 (some 1)) ![c.edges,i] (by
      intro j
      simp only [sat_eval,Option.elim]
      rfl)
  obtain ⟨X,hX⟩ := pointSpace Z o a
  obtain ⟨L,hL,m⟩ := truthSets Z o X c
  have cnt := inclusionInjection Z (a := S) (b := o)
    (fun j hj => hc.2.1 j ((hs j).mp hj).1)
  have e := family C cnt (L := L) (fun j hj => hL.1.2 j ((hs j).mp hj).1)
    (TrueAt E o c) (fun j => TrueAt Vmem o.val (liftCode c) j.val x)
    (fun j hj => ih j ((hs j).mp hj).1 ((hs j).mp hj).2)
    (fun j _ b v y => (m j b v y).trans (and_congr_left' (hX y)))
  apply changeEvent C e
  · intro y _
    simp only [hs,and_assoc]
  constructor
  · rintro ⟨j,hj,t⟩
    obtain ⟨n,v⟩ := (hs j).mp hj
    exact ⟨j.val,n,(valueIff d c.edges j i).mp v,t⟩
  rintro ⟨j,hj,v,t⟩
  let J : W := ⟨j,d _ _ hj c.nodes.property⟩
  exact ⟨J,(hs J).mpr ⟨hj,(valueIff d c.edges J i).mpr v⟩,t⟩


/-- A least counterexample is taken in the ambient universe, since the predicate
of agreement depends on the generic filter. -/
theorem codeEvent (hx : finiteSeq Vmem a.val o.val x) (read : CylinderRead C x)
    {c : Code W} (hc : Valid E o c) :
    Event C (Holds E o c) (Holds Vmem o.val (liftCode c) x) := by
  obtain ⟨d,Z⟩ := groundZF W C.h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d C.ho (fun n hn => ((omegaOrder _ Z o C.ho).2 n hn).2.2.1)
  have hv := (interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,d,zfc C.h⟩ o C.ho c).1.mp hc
  let good (i : W) := Event C (TrueAt E o c i) (TrueAt Vmem o.val (liftCode c) i.val x)
  change good c.root
  by_contra bad
  let A := ZFSet.sep (fun z => ∃ i : W, i.val = z ∧ ¬ good i) c.nodes.val
  have mem (i : W) (hi : E i c.nodes) (n : ¬ good i) : i.val ∈ A :=
    ZFSet.mem_sep.mpr ⟨hi,i,rfl,n⟩
  obtain ⟨z,hz,minimal⟩ := hv.2.2 A (fun _ m => (ZFSet.mem_sep.mp m).1)
    ⟨c.root.val,mem c.root hc.1 bad⟩
  obtain ⟨hi,i,rfl,fail⟩ := ZFSet.mem_sep.mp hz
  apply fail
  have children := childEvent C (x := x) hc i (fun j hj edge => by
    by_contra no
    exact minimal j.val (mem j hj no) ((valueIff d c.edges j i).mp edge))
  have hits := orEvent C children (digitEvent C hx read c i)
  have groundRule := truthRule (zfc C.h) C.ho hc (i := i) hi
  have outerRule := truthRule universeZFC hw hv (i := i.val) hi x
  by_cases sign : E i c.neg
  · have sg : Vmem i.val (liftCode c).neg := sign
    apply changeEvent C (notEvent C hits)
    · intro y _
      simpa only [sign,not_true,iff_false] using (groundRule y).symm
    simp only [sg,not_true,iff_false] at outerRule
    exact outerRule.symm
  have sg : ¬ Vmem i.val (liftCode c).neg := sign
  apply changeEvent C hits
  · intro y _
    simpa only [sign,not_false_eq_true,iff_true] using (groundRule y).symm
  simp only [sg,not_false_eq_true,iff_true] at outerRule
  exact outerRule.symm

end Reading

theorem randomReading : Expected.randomReading.{u} := by
  intro W o a B h ho ha pres G gen
  let : Nonempty W := ⟨o⟩
  have C : Reading.Context W o a B G :=
    ⟨h,ho,ha,pres,(randomChain h ho ha pres).2,randomComplete h ho ha pres,gen⟩
  obtain ⟨x,hx,r⟩ := Reading.realExists C
  refine ⟨x,hx,?_,r⟩
  rintro c p ⟨b,hb,bp⟩
  exact Reading.transfer C (Reading.codeEvent C hx r hb.1) bp hb.2

end PC2D1.FND06.BorelForcing
