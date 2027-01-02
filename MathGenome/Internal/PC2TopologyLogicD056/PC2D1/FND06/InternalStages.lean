import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageFounded
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageInvariant
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.StageElementarity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalEvaluation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.StageElementarity
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.StageFounded
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.StageInvariant
/-!
# Internal stages of a marked nice tree

The induction on the indices of the code takes place in the ambient model.
To express its invariant by one formula, we record cofinality and preservation
of finitely many tests on graphs. The argument in `Cofinal` recovers each
instance of elementarity from these data. This gives ZFC at the earlier
nodes before the evaluation laws are used to present a new ultrapower.

For agreement below the support we copy the membership diagrams of small
enumerations in the supplier. Collapse and induction on ranks both use
Foundation in the ambient model.
-/

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalStages
open InternalIteration InternalEvaluation Reflection ExtenderTruth.Codes ExtenderTruth.Ambient
open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o t i j b p q a k r g : M}

/-- Two internal enumerations of pairs cannot move a code downward. -/
private theorem noDrop (H : modelsZF E) (hp : Coding E p a) (hq : Coding E q a)
    {x y z w : M} (hx : E x a) (hy : E y a) (hz : Pair E p x y z)
    (hw : Pair E q x y w) : ¬ E w z := by
  intro lt
  let Bad := fun z => ∃ x y w, E x a ∧ E y a ∧ Pair E p x y z ∧ Pair E q x y w ∧ E w z
  have d : D E (fun s : Unit → M => Bad (s ())) := by
    unfold Bad
    apply D.ex
    apply D.ex
    apply D.ex
    apply D.and
    · apply memC
    apply D.and
    · apply memC
    apply D.and
    · apply joinD
    apply D.and
    · apply joinD
    apply D.mem
  obtain ⟨u,_,⟨l,m,v,hl,hm,hu,hv,lt'⟩,mn⟩ := minimal H a Bad d
    ⟨z,hp.2.2.2.1 _ _ _ hx hy hz,x,y,w,hx,hy,hz,hw,lt⟩
  have va := hq.2.2.2.1 _ _ _ hl hm hv
  obtain ⟨c,e,hc,he,vc⟩ := hp.2.2.1 _ va
  obtain ⟨f,hf,_⟩ := hq.2.1 _ _ hc he
  have before := (hp.2.2.2.2 _ _ _ _ _ _ hc he hl hm vc hu).2.mp lt'
  exact mn v lt' va ⟨c,e,f,hc,he,vc,hf,(hq.2.2.2.2 _ _ _ _ _ _ hc he hl hm hf hv).2.mpr before⟩

theorem changePair (H : modelsZF E) (hp : Coding E p a) (hq : Coding E q a)
    {x y z : M} (hx : E x a) (hy : E y a) (hz : Pair E p x y z) : Pair E q x y z := by
  obtain ⟨w,hw,_⟩ := hq.2.1 _ _ hx hy
  rcases hp.1.2.2.2.1 _ (hp.2.2.2.1 _ _ _ hx hy hz) _ (hq.2.2.2.1 _ _ _ hx hy hw)
    with eq | l | l
  · exact eq.symm ▸ hw
  · exact (noDrop H hq hp hx hy hw hz l).elim
  · exact (noDrop H hp hq hx hy hz hw l).elim

theorem changeFold (H : modelsZF E) (hp : Coding E p a) (hq : Coding E q a)
    {f c n : M} (hf : Into E f n a) (hc : Fold E p a f n c) : Fold E q a f n c := by
  refine ⟨hc.1,?_⟩
  intro m hm
  obtain ⟨x,y,hx,hy,z,s⟩ := hc.2 m hm
  refine ⟨x,y,hx,hy,z,?_⟩
  intro l hl
  obtain ⟨u,hu,pair⟩ := s l hl
  exact ⟨u,hu,changePair H hp hq (hc.1.2 _ _ hu) (hf.2 _ _ hx) pair⟩

/-- Closure of the supplier suffices even when A is initially only in V.
A successful image test puts each entry of A in the supplier. -/
theorem ambientComplete (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    {S P : Set M} (tr : Core.transitiveClass E S) (cl : Closed E S)
    (legal : Legal E S P o k r g) (pk : Coding E p k) (pr : Coding E p r) :
    Complete E (fun _ => True) o p k r g := by
  have H : modelsZF E := fun φ h => Z φ (.inr h)
  obtain ⟨_,sr,_,_,_,_,_,q,_,qk,qr,pres,complete,_⟩ := legal
  obtain ⟨d,dom,gd⟩ := pres.1
  rintro A _ ga sub ⟨f,c,_,_,hf,hc,ok⟩
  have len := D01_09b1.Internal.omegaLength Z ho
  have sa : A ∈ S := by
    apply cl o len A ga
    intro m X v
    have hm := (ga.1.1 m).mpr ⟨X,v⟩
    obtain ⟨U,_,vu,_,Y,vy,_⟩ := ok m hm
    obtain rfl := (ga.1.2 _ hm).unique vu v
    exact ((dom _).mp ((gd.1.1 _).mpr ⟨Y,vy⟩)).1
  have sf := cl o len f hf.1 fun _ _ v => tr _ _ (hf.2 _ _ v) sr
  have sc := cl o len c hc.1.1 fun _ _ v => tr _ _ (hc.1.2 _ _ v) sr
  obtain ⟨u,v,_,_,hu,hv,tests⟩ := complete A sa ga sub
    ⟨f,c,sf,sc,hf,changeFold H pr qr hf hc,ok⟩
  exact ⟨u,v,trivial,trivial,hu,changeFold H qk pk hu hv,tests⟩

/-- Use the very calculation naming the upper element. Its collapse
already has a representative of every member, before truncation. -/
theorem predecessors (H : modelsZF E) {f a x : M} (n : QuotientName E o t i f a x) :
    ∃ A, (∀ z, E z A → ∃ h c y, kuratowski E h c z ∧
      QuotientName E o t i h c y ∧ E y x) ∧
      ∀ y, E y x → ∃ h c z, E z A ∧ kuratowski E h c z ∧ QuotientName E o t i h c y := by
  obtain ⟨l,v,D',U,C,succ,node,computation,val,name⟩ := n
  have il := (succ i).mpr (.inr rfl)
  obtain ⟨_,_,C',_,_,val',step⟩ := computation.2.2.2.2 _ il
  obtain rfl := (computation.2.2.1.1.2 i il).unique val val'
  rcases step with ⟨_,_,empty⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,collapse,_⟩
  · obtain ⟨_,_,z,hz,_⟩ := name
    exact (empty z hz).elim
  obtain ⟨_,d,_,_,dom,gc,down⟩ := collapse
  let P := fun z => ∃ y, graphValue E C z y ∧ E y x
  have defP : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.ex
    apply D.and
    · apply graphC
    · apply memC
  obtain ⟨m,φ,w,real⟩ := one (P := P) defP
  obtain ⟨A,hA⟩ := (separationSemantics E φ).mp (H _ (.inl (.inr ⟨m,φ,rfl⟩))) d w
  have spec (z) : E z A ↔ E z d ∧ P z := (hA z).trans (and_congr_right fun _ => real z)
  refine ⟨A,?_,?_⟩
  · intro z hz
    obtain ⟨hd,y,vy,lt⟩ := (spec z).mp hz
    obtain ⟨h,c,_,pair⟩ := (dom z).mp hd
    exact ⟨h,c,y,pair,⟨l,v,D',U,C,succ,node,computation,val,z,pair,vy⟩,lt⟩
  · intro y hy
    obtain ⟨h,c,z,pair,vy⟩ := (down f a x name).2 y hy
    exact ⟨h,c,z,(spec z).mpr ⟨(gc.1.1 z).mpr ⟨y,vy⟩,y,vy,hy⟩,pair,
      l,v,D',U,C,succ,node,computation,val,z,pair,vy⟩

theorem setLikeOfRealizes (H : modelsZF E) (step : Realizes E o t i j b k r g)
    (pk : Coding E p k) (pr : Coding E p r) :
    SetLike E (Domain E o t b) p k r g := by
  intro f a valid
  obtain ⟨x,n,_⟩ := step.names _ _ valid
  obtain ⟨A,ha,cover⟩ := predecessors H n
  refine ⟨A,?_,?_⟩
  · intro z hz
    obtain ⟨h,c,y,pair,ny,lt⟩ := ha z hz
    exact ⟨h,c,step.legalNames _ _ _ ny,pair,(step.tests p pk pr _ _ _ _ _ _ ny n).2.mp lt⟩
  · intro h c vh atom
    obtain ⟨y,ny,_⟩ := step.names _ _ vh
    obtain ⟨l,d,z,hz,pair,nl⟩ := cover y ((step.tests p pk pr _ _ _ _ _ _ ny n).2.mpr atom)
    exact ⟨l,d,z,hz,pair,(step.tests p pk pr _ _ _ _ _ _ ny nl).1.mp rfl⟩

section
variable {S : Set M}
omit [Nonempty M]
private theorem twoAbs (tr : Core.transitiveClass E S) (x y z : S) :
    twoSet (fun a b : S => E a.val b.val) x y z ↔ twoSet E x.val y.val z.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,tr _ _ ht z.property⟩).mp ht).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

theorem pairAbs (tr : Core.transitiveClass E S) (x y z : S) :
    kuratowski (fun a b : S => E a.val b.val) x y z ↔ kuratowski E x.val y.val z.val := by
  constructor
  · rintro ⟨s,h,p,hp,hz⟩
    exact ⟨_,(twoAbs tr _ _ _).mp h,_,(twoAbs tr _ _ _).mp hp,(twoAbs tr _ _ _).mp hz⟩
  · rintro ⟨s,h,p,hp,hz⟩
    let a : S := ⟨s,tr _ _ ((hz s).mpr (.inl rfl)) z.property⟩
    let b : S := ⟨p,tr _ _ ((hz p).mpr (.inr rfl)) z.property⟩
    exact ⟨a,(twoAbs tr _ _ _).mpr h,b,(twoAbs tr _ _ _).mpr hp,(twoAbs tr _ _ _).mpr hz⟩

theorem valueAbs (tr : Core.transitiveClass E S) (f x y : S) :
    graphValue (fun a b : S => E a.val b.val) f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨z,h,pair⟩
    exact ⟨_,h,(pairAbs tr _ _ _).mp pair⟩
  · rintro ⟨z,h,pair⟩
    exact ⟨⟨z,tr _ _ h f.property⟩,h,(pairAbs tr _ _ _).mpr pair⟩

theorem valueInside (tr : Core.transitiveClass E S) {f x y : M} (hf : f ∈ S)
    (h : graphValue E f x y) : y ∈ S := by
  obtain ⟨_,hz,_,_,p,hp,pz⟩ := h
  exact tr _ p ((hp y).mpr (.inr rfl)) (tr _ _ ((pz p).mpr (.inr rfl)) (tr _ _ hz hf))

theorem graphInside (tr : Core.transitiveClass E S) (f d : S) (h : graphOn E f.val d.val) :
    graphOn (fun a b : S => E a.val b.val) f d := by
  have total (x : S) (hx : E x.val d.val) :
      ∃! y, graphValue (fun a b : S => E a.val b.val) f x y := by
    obtain ⟨y,hy,uniq⟩ := h.1.2 _ hx
    exact ⟨⟨y,valueInside tr f.property hy⟩,(valueAbs tr _ _ _).mpr hy,
      fun z hz => Subtype.ext (uniq _ ((valueAbs tr _ _ _).mp hz))⟩
  refine ⟨⟨fun x => ⟨fun hx => (total x hx).exists,?_⟩,total⟩,?_⟩
  · rintro ⟨y,hy⟩
    exact (h.1.1 _).mpr ⟨_,(valueAbs tr _ _ _).mp hy⟩
  · intro z hz
    obtain ⟨x,hx,y,hy⟩ := h.2 _ hz
    exact ⟨⟨x,tr _ _ hx d.property⟩,hx,⟨y,valueInside tr f.property ⟨_,hz,hy⟩⟩,
      (pairAbs tr _ _ _).mpr hy⟩
end

open private inductionOnNodes from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
open ExtenderTruth
open D01_09b1.Internal (seed seedFacts)

/-- Induct on the actual support using a diagonal of the uniform name formula.
No external well-order of the seed indices is required. -/
theorem identitySeeds (H : modelsZF E) {δ : TupleForm 4} {φ μ : TupleForm 6}
    (uniform : InternalEvaluation.Uniform E δ φ μ)
    (step : Realizes E o t i j b k r g) (pres : Presentation E o t i j b k r g)
    (succ : Next E i j) (ord : isOrdSet E r)
    (ts : Core.transitiveClass E (Domain E o t i))
    (tp : Core.transitiveClass E (Domain E o t b))
    (I : M) (hi : Domain E o t b I) (gi : graphOn E I k)
    (idI : ∀ x, E x k → graphValue E I x x) :
    ∀ a, E a r → QuotientName E o t i I a a := by
  let S : Set M := Domain E o t i
  let P : Set M := Domain E o t b
  let T : Set M := Domain E o t j
  obtain ⟨s,u,w,A,_,_,cut,supp,_,coord,names,_⟩ := pres
  have ij := (succ i).mpr (.inr rfl)
  have ev := step.extended.1
  have tt : Core.transitiveClass E T :=
    fun x y h hy => ev.trans j (.inr rfl) y hy x h
  have fi : graphOn A.B.s (⟨I,hi⟩ : P) A.B.cut := by
    rw [A.parent]
    apply graphInside tp
    rw [cut]
    exact gi
  let F : Fn A.B := ⟨⟨I,hi⟩,fi⟩
  have fid (l : A.B.K) : value F l = ground l := by
    have v := (congrArg (fun R => graphValue R F.val (ground l) (value F l)) A.parent).mp (readVal F l)
    have hk := (congrArg (fun R => R (ground l) A.B.cut) A.parent).mp (A.B.identify l).property
    change E (ground l).val A.B.cut.val at hk
    rw [cut] at hk
    exact Subtype.ext ((gi.1.2 _ hk).unique ((valueAbs tp _ _ _).mp v) (idI _ hk))
  have lower := (seedFacts A F fid).2.1
  have seedName (c : A.B.Lg) :
      QuotientName E o t i I c.val.val (seed A F c).val := names F c
  have liftSeed (x) (hx : E x r) : ∃ l : A.B.Lg, l.val.val = x := by
    rw [← supp] at hx
    let z : S := ⟨x,ts _ _ hx A.B.support.property⟩
    have hz : A.B.r z A.B.support := by rw [A.supply]; exact hx
    exact ⟨⟨z,hz⟩,rfl⟩
  have d : D E (fun v : Unit → M => QuotientName E o t i I (v ()) (v ())) := by
    refine ⟨Fin 6,inferInstance,φ,![.inr o,.inr t,.inr i,.inr I,.inl (),.inl ()],?_⟩
    intro v
    refine Iff.trans ?_ (uniform.2.1 o t i I (v ()) (v ()))
    apply iff_of_eq
    congr 1
    funext l
    fin_cases l <;> rfl
  refine inductionOnNodes H r ord.1 (fun x => QuotientName E o t i I x x) d ?_
  intro x hx ih
  obtain ⟨l,hl⟩ := liftSeed x hx
  subst x
  have fixed (c : A.B.Lg) (hc : E c.val.val l.val.val) : (seed A F c).val = c.val.val :=
    ev.functional i ij _ _ _ _ (seedName c) (ih _ hc)
  have eq : (seed A F l).val = l.val.val := by
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro y
    constructor
    · intro hy
      let z : T := ⟨y,tt _ _ hy (seed A F l).property⟩
      obtain ⟨c,hc,e⟩ := (lower l z).mp hy
      have yz : y = (seed A F c).val := congrArg Subtype.val e
      rw [yz,fixed c hc]
      exact hc
    · intro hy
      obtain ⟨c,eq⟩ := liftSeed y (ord.1 _ hx _ hy)
      subst y
      have h := (lower l (seed A F c)).mpr ⟨c,hy,rfl⟩
      change E (seed A F c).val (seed A F l).val at h
      rwa [fixed c hy] at h
  exact eq ▸ seedName l

/-- Pairing prevents an ordinal above omega from having a last element. -/
theorem codingLimit (H : modelsZF E) (ho : Omega.leastInductive E o)
    (h : Coding E p r) (hr : E o r) (x : M) (hx : E x r) : ∃ y, E y r ∧ E x y := by
  obtain ⟨z,hz,empty⟩ := ho.1.1
  have zr := h.1.1 _ hr _ hz
  have low (a) (ha : E a r) : PreExtender.Maximum E a z a := by
    refine .inl ⟨rfl,?_⟩
    rcases h.1.2.2.2.1 z zr a ha with e|l|l
    · exact .inl e
    · exact .inr l
    · exact (empty _ l).elim
  obtain ⟨y,hy,_⟩ := h.2.1 _ _ hx zr
  have yr := h.2.2.2.1 _ _ _ hx zr hy
  rcases h.1.2.2.2.1 _ hx _ yr with eq|lt|lt
  · obtain ⟨w,hw,_⟩ := h.2.1 _ _ hx hr
    refine ⟨w,h.2.2.2.1 _ _ _ hx hr hw,?_⟩
    rw [eq]
    apply (h.2.2.2.2 _ _ _ _ _ _ hx zr hx hr hy hw).2.mpr
    rcases h.1.2.2.2.1 _ hr _ hx with e|l|l
    · exact ⟨x,x,low _ hx,.inl ⟨rfl,.inl e⟩,.inr ⟨rfl,.inr ⟨rfl,hz⟩⟩⟩
    · exact ⟨x,x,low _ hx,.inl ⟨rfl,.inr l⟩,.inr ⟨rfl,.inr ⟨rfl,hz⟩⟩⟩
    · exact ⟨x,o,low _ hx,.inr ⟨rfl,l⟩,.inl l⟩
  · exact ⟨y,yr,lt⟩
  · let Bad := fun a => ∃ b, Pair E p a z b ∧ E b a
    have d : D E (fun v : Unit → M => Bad (v ())) := by
      unfold Bad
      apply D.ex
      apply D.and
      · exact (joinD E p (0 : Fin 3) 1 2).sub ![.inl (some ()),.inr z,.inl none]
      · apply D.mem
    obtain ⟨a,ha,⟨b,hb,l⟩,mn⟩ := minimal H r Bad d ⟨x,hx,y,hy,lt⟩
    have br := h.1.1 _ ha _ l
    obtain ⟨c,hc,_⟩ := h.2.1 _ _ br zr
    exact (mn b l br ⟨c,hc,(h.2.2.2.2 _ _ _ _ _ _ br zr ha zr hc hb).2.mpr
      ⟨b,a,low _ br,low _ ha,.inl l⟩⟩).elim

variable {d : M}

omit [Nonempty M] in
theorem activeData (nice : Nice E o t d) (hi : E i d) (act : Active E t i b k r g) :
    Le E b i ∧ Legal E (Domain E o t i) (Domain E o t b) o k r g ∧ Mark E t i b k ∧
      ∀ m c l s h, E m i → Active E t m c l s h → E s r := by
  obtain ⟨x,y,z,v,xy,yz,rg⟩ := act
  rcases nice.2.2 i hi with ⟨w,vw,empty⟩ | ⟨c,l,s,h,⟨w,u,a,vw,wu,ua,sh⟩,facts⟩
  · obtain rfl := (nice.2.1.1.2 i hi).unique v vw
    obtain ⟨m,_,_,_,hm⟩ := xy
    exact (empty m ((hm m).mpr (.inl rfl))).elim
  · obtain rfl := (nice.2.1.1.2 i hi).unique v vw
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique xy wu
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique yz ua
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique rg sh
    exact facts

theorem onInterval (H : modelsZF E) (ho : Omega.leastInductive E o) (hi : E i o)
    (bi : Le E b i) (P : M → Prop) (dp : D E (fun s : Unit → M => P (s ())))
    (step : ∀ m n, Le E b m → E m i → Next E m n → (P m ↔ P n)) : P i ↔ P b := by
  rcases bi with bi | rfl
  case inr => exact Iff.rfl
  let Bad := fun n => E b n ∧ ¬ (P n ↔ P b)
  have db : D E (fun v : Unit → M => Bad (v ())) := by
    have p := dp.sub (β := Unit) (fun _ => .inr b)
    exact ((D.mem E true false).sub (fun z => if z then .inr b else .inl ()) |>.and (iffD dp p).neg)
  obtain ⟨s,hs,is'⟩ := ho.1.2 _ hi
  by_contra fail
  obtain ⟨n,hn,⟨bn,bad⟩,mn⟩ := minimal H s Bad db ⟨i,(is' i).mpr (.inr rfl),bi,fail⟩
  obtain ⟨tr,facts⟩ := omegaOrder E H o ho
  rcases (facts n (tr _ hs _ hn)).2.2.1 with z|⟨m,_,succ⟩
  · exact z b bn
  have mIn := (succ m).mpr (.inr rfl)
  have mi : E m i := by
    rcases (is' n).mp hn with ni|rfl
    · exact (facts i hi).1 n ni m mIn
    · exact mIn
  have bm := (succ b).mp bn
  apply bad
  apply (step m n bm mi succ).symm.trans
  rcases bm with bm|rfl
  · exact Classical.byContradiction fun ne => mn m mIn ((is' m).mpr (.inl mi)) ⟨bm,ne⟩
  · exact Iff.rfl

theorem supportLimit (H : modelsZF E) (ho : Omega.leastInductive E o)
    {S P : Set M} (leg : Legal E S P o k r g) :
    isOrdSet E r ∧ ∀ x, E x r → ∃ y, E y r ∧ E x y := by
  obtain ⟨_,_,_,_,_,_,ina,_,_,_,cr,_⟩ := leg
  exact ⟨ina.1,codingLimit H ho cr ina.2.1⟩

/-- Fix one ambient set at a time. Induction on its domain predicate
avoids quantifying over ranks or classes inside the invariant. -/
theorem markedAgreement (H : modelsZF E) {δ : TupleForm 4} {φ μ : TupleForm 6}
    (uniform : InternalEvaluation.Uniform E δ φ μ)
    (nice : Nice E o t d) (td : transSet E d) (hi : E i d) (io : E i o) (act : Active E t i b k r g)
    (pad : ∀ m n, E m i → Next E m n → Pad E t m →
      ∀ x, Domain E o t n x ↔ Domain E o t m x)
    (agree : ∀ m n c l s h, E m i → Next E m n → Active E t m c l s h →
      AgreeBelow E (Domain E o t m) (Domain E o t n) s) :
    ∃ l, isOrdSet E l ∧ E k l ∧ (∀ x, E x l → ∃ y, E y l ∧ E x y) ∧
      AgreeBelow E (Domain E o t i) (Domain E o t b) l := by
  obtain ⟨bi,leg,mark,_⟩ := activeData nice hi act
  rcases bi with bi|rfl
  case inr =>
    obtain ⟨ord,lim⟩ := supportLimit H nice.1 leg
    exact ⟨r,ord,leg.2.2.2.2.1,lim,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨j,c,l,s,h,_,ji,first,ks,pads⟩ := mark bi
  obtain ⟨tr,facts⟩ := omegaOrder E H o nice.1
  have earlier (m) (mi : E m i) : E m d := td _ hi _ mi
  obtain ⟨ord,lim⟩ := supportLimit H nice.1 (activeData nice (earlier j ji) first).2.1
  refine ⟨s,ord,ks,lim,?_⟩
  intro R rank dr x α rx lt
  have dx : D E (fun v : Unit → M => Domain E o t (v ()) x) := by
    refine ⟨Fin 4,inferInstance,δ,![.inr o,.inr t,.inl (),.inr x],?_⟩
    intro v
    refine Iff.trans ?_ (uniform.1 o t (v ()) x)
    apply iff_of_eq
    congr 1
    funext z
    fin_cases z <;> rfl
  apply onInterval H nice.1 io (.inl bi) (fun m => Domain E o t m x) dx
  intro m n bm mi succ
  rcases (facts j (tr _ io _ ji)).2.2.2.1 m (tr _ io _ mi) with mj|rfl|jm
  · exact (pad m n mi succ (pads m bm mj) x).symm
  · exact agree m n c l s h mi succ first R rank dr x α rx lt
  · rcases nice.2.2 m (earlier m mi) with p|⟨u,v,w,f,a,_,lg,_,inc⟩
    · exact (pad m n mi succ p x).symm
    · have sw := inc j c l s h jm first
      exact agree m n u v w f mi succ a R rank dr x α rx (lg.2.2.2.2.2.2.1.1.1 _ sw _ lt)

section
variable {δ : TupleForm 4} {φ μ : TupleForm 6} (uni : InternalEvaluation.Uniform E δ φ μ)
    {α : Type}
include uni

theorem domainD (o t : M) (i x : α) : D E (fun s => Domain E o t (s i) (s x)) := by
  refine ⟨Fin 4,inferInstance,δ,![.inr o,.inr t,.inl i,.inl x],?_⟩
  intro v
  refine Iff.trans ?_ (uni.1 o t (v i) (v x))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

theorem nameD (o t : M) (i f a x : α) :
    D E (fun s => QuotientName E o t (s i) (s f) (s a) (s x)) := by
  refine ⟨Fin 6,inferInstance,φ,![.inr o,.inr t,.inl i,.inl f,.inl a,.inl x],?_⟩
  intro v
  refine Iff.trans ?_ (uni.2.1 o t (v i) (v f) (v a) (v x))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

theorem mapD (o t : M) (i j x y : α) :
    D E (fun s => Map E o t (s i) (s j) (s x) (s y)) := by
  refine ⟨Fin 6,inferInstance,μ,![.inr o,.inr t,.inl i,.inl j,.inl x,.inl y],?_⟩
  intro v
  refine Iff.trans ?_ (uni.2.2 o t (v i) (v j) (v x) (v y))
  apply iff_of_eq
  congr 1
  funext z
  fin_cases z <;> rfl

theorem queryD (o t d : M) : Def₂ E (Query E o t d) := by
  intro β x y
  have eqc := @FiniteClosure.Local.eqC (S := (⟨M,inferInstance,E⟩ : Iteration.Stage))
  unfold Query InternalIteration.Zero Next Le
  repeat' first | apply domainD uni | apply nameD uni | apply mapD uni | apply pairD |
    apply D.mem | apply memC | apply eqD | apply eqc | apply D.ex | apply D.and |
    apply D.all | apply D.neg | apply iffD | apply orD
end

omit [Nonempty M] in
theorem queryMono {z y h l : M} (sub : setIncl E h l) (le : Le E h l)
    (q : Query E o t h z y) : Query E o t l z y := by
  have liftLe (x) : Le E x h → Le E x l := by
    rintro (xh|rfl)
    · exact .inl (sub x xh)
    · exact le
  obtain ⟨a,b,c,u,ha,hb,hc,tag⟩ := q
  refine ⟨a,b,c,u,ha,hb,hc,?_⟩
  rcases tag with ⟨p,i,hi,v⟩|⟨p,i,f,s,v,hi,w⟩|⟨p,i,j,x,v,hj,w⟩
  · exact .inl ⟨p,i,liftLe _ hi,v⟩
  · exact .inr (.inl ⟨p,i,f,s,v,sub _ hi,w⟩)
  · exact .inr (.inr ⟨p,i,j,x,v,liftLe _ hj,w⟩)

omit [Nonempty M] in
theorem queryBound (ho : Omega.leastInductive E o) {z y : M}
    (q : Query E o t o z y) : ∃ h, E h o ∧ Query E o t h z y := by
  obtain ⟨a,b,c,u,ha,hb,hc,tag⟩ := q
  rcases tag with ⟨p,i,_,v,w⟩|⟨p,i,f,s,v,hi,w⟩|⟨p,i,j,x,v,_,h1,h2,map⟩
  · exact ⟨i,w.1.1,a,b,c,u,ha,hb,hc,.inl ⟨p,i,.inr rfl,v,w⟩⟩
  · obtain ⟨h,hh,succ⟩ := ho.1.2 _ hi
    exact ⟨h,hh,a,b,c,u,ha,hb,hc,.inr (.inl ⟨p,i,f,s,v,(succ i).mpr (.inr rfl),w⟩)⟩
  · exact ⟨j,map.1.2.1.1,a,b,c,u,ha,hb,hc,.inr (.inr ⟨p,i,j,x,v,.inr rfl,h1,h2,map⟩)⟩

theorem partialGraph (Z : SetTheory.models E Core.ZFC) (R : M → M → Prop)
    (defR : Def₂ E R) (uniq : ∀ z y w, R z y → R z w → y = w) (A : M) :
    ∃ d F, graphOn E F d ∧ ∀ z y, graphValue E F z y ↔ E z A ∧ R z y := by
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  have dom : D E (fun s : Unit → M => ∃ y, R (s ()) y) := by
    apply D.ex
    apply defR
  obtain ⟨m,φ,v,h⟩ := one (P := fun z => ∃ y, R z y) dom
  obtain ⟨d,hd⟩ := (separationSemantics E φ).mp (H _ (.inl (.inr ⟨m,φ,rfl⟩))) A v
  have spec (z) : E z d ↔ E z A ∧ ∃ y, R z y := (hd z).trans (and_congr_right fun _ => h z)
  obtain ⟨F,gf,sel⟩ := D01_09b1.Internal.selectGraph Z d R defR
    (fun z hz => ((spec z).mp hz).2)
  refine ⟨d,F,gf,?_⟩
  intro z y
  constructor
  · intro val
    have zd := (gf.1.1 _).mpr ⟨_,val⟩
    obtain ⟨w,vw,rw⟩ := sel z zd
    exact ⟨((spec z).mp zd).1,(gf.1.2 _ zd).unique vw val ▸ rw⟩
  · rintro ⟨za,ry⟩
    obtain ⟨w,vw,rw⟩ := sel z ((spec z).mpr ⟨za,y,ry⟩)
    exact uniq z w y rw ry ▸ vw

/-- Both requests under comparison occur in one finite table. Separation
and choice then assemble a single graph over the entire omega code. -/
theorem omegaTable (Z : SetTheory.models E Core.ZFC) {δ : TupleForm 4} {φ μ : TupleForm 6}
    (uni : InternalEvaluation.Uniform E δ φ μ) (ho : Omega.leastInductive E o)
    (tables : ∀ h, E h o → Table E o t h) : Table E o t o := by
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  obtain ⟨_,facts⟩ := omegaOrder E H o ho
  apply partialGraph Z _ (queryD uni o t o)
  intro z y w qy qw
  obtain ⟨i,hi,yi⟩ := queryBound ho qy
  obtain ⟨j,hj,wj⟩ := queryBound ho qw
  have both : ∃ n, E n o ∧ Query E o t n z y ∧ Query E o t n z w := by
    rcases (facts j hj).2.2.2.1 i hi with lt|rfl|gt
    · exact ⟨j,hj,queryMono ((facts j hj).1 _ lt) (.inl lt) yi,wj⟩
    · exact ⟨i,hi,yi,wj⟩
    · exact ⟨i,hi,yi,queryMono ((facts i hi).1 _ gt) (.inl gt) wj⟩
  obtain ⟨n,hn,yn,wn⟩ := both
  obtain ⟨A,hA⟩ := (pairingSemantics E).mp (H _ ((memZF _).mpr (by simp))) z z
  have za := (hA z).mpr (.inl rfl)
  obtain ⟨d,F,gf,read⟩ := tables n hn A
  have v := (read z y).mpr ⟨za,yn⟩
  exact (gf.1.2 _ ((gf.1.1 _).mpr ⟨y,v⟩)).unique v ((read z w).mpr ⟨za,wn⟩)

theorem indexFacts (H : modelsZF E) (nice : Nice E o t d) (le : Le E d o) :
    transSet E d ∧ setIncl E d o ∧
    (∀ i, E i d → Node E o t i) ∧
    (∀ i j, E i d → Next E i j → Prefix E o t j ∧ Node E o t j) ∧
    (E d o → Node E o t d) := by
  obtain ⟨tr,facts⟩ := omegaOrder E H o nice.1
  have td : transSet E d := le.elim (fun h => (facts d h).1) (fun e => e.symm ▸ tr)
  have sub : setIncl E d o := le.elim (tr d) (by rintro rfl; exact fun _ h => h)
  have node (n) (hn : E n o) (lt : setIncl E n d) : Node E o t n := by
    refine ⟨hn,?_⟩
    rcases (facts _ hn).2.2.1 with z|⟨i,_,s⟩
    · exact .inl z
    obtain ⟨x,hx⟩ := (nice.2.1.1.1 i).mp (lt _ ((s i).mpr (.inr rfl)))
    exact .inr ⟨i,x,s,hx⟩
  refine ⟨td,sub,fun i hi => node i (sub i hi) (td _ hi),?_,
    fun hd => node d hd fun _ h => h⟩
  intro i j hi succ
  obtain ⟨s,hs,suc⟩ := nice.1.1.2 _ (sub _ hi)
  have eq : j = s := (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp))) _ _
    fun x => (succ x).trans (suc x).symm
  subst s
  have lt : setIncl E j d := by
    intro x hx
    rcases (succ x).mp hx with l|rfl
    · exact td _ hi _ l
    · exact hi
  exact ⟨⟨hs,fun x hx => nice.2.1.1.2 x (lt x hx)⟩,node j hs lt⟩

/-- Consequences of the evaluation laws after the internal induction.
The assumptions here are intermediate obligations, not premises of stages. -/
theorem assemble (Z : SetTheory.models E Core.ZFC) {δ : TupleForm 4} {φ μ : TupleForm 6}
    (uni : InternalEvaluation.Uniform E δ φ μ)
    {T : L.Theory} (sub : T ⊆ Core.ZFC) (laws : Laws E o T)
    (nice : Nice E o t d) (le : Le E d o)
    (ev : ∀ i, Node E o t i → Evaluated E o t i)
    (models : ∀ i, Node E o t i → SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    (ord : ∀ i, Node E o t i → ∀ a, isOrdSet E a → Domain E o t i a)
    (closed : ∀ i, Node E o t i → Closed E (Domain E o t i))
    (elem : ∀ i j, Ancestor E o t i j → Elementary E o t i j)
    (wf : ∀ i b k r g, E i d → Active E t i b k r g →
      ∀ p, Coding E p k → Coding E p r → Founded E (Domain E o t b) p k r g)
    (agree : ∀ i j b k r g, E i d → Next E i j → Active E t i b k r g →
      AgreeBelow E (Domain E o t i) (Domain E o t j) r) : Result E o t d := by
  have H : modelsZF E := fun σ h => Z σ (.inr h)
  obtain ⟨td,inc,node,next,last⟩ := indexFacts H nice le
  obtain ⟨root,stable,table,pad,_,active⟩ := laws
  have pads (i j) (hi : E i d) (succ : Next E i j) := pad t i j
    (ev i (node i hi)) (next i j hi succ).1 succ
  refine ⟨fun z hz => (root t z hz).2,ev,?_,?_,models,ord,closed,elem,pads,?_⟩
  · rcases le with lt|rfl
    · exact table t d (ev d (last lt))
    · exact omegaTable Z uni nice.1 fun i hi => table t i (ev i (node i hi))
  · intro h hh s same
    have st := stable t s h hh.1 same
    exact ⟨st.1,st.2.mp (ev h hh)⟩
  intro i j b k r g hi succ act
  obtain ⟨bi,legal,_⟩ := activeData nice hi act
  have hb : E b d := bi.elim (td i hi b) (fun e => e.symm ▸ hi)
  have usable : Usable E (Domain E o t i) (Domain E o t b) o k r g :=
    ⟨legal,wf i b k r g hi act⟩
  have ms := models i (node i hi)
  have mp := models b (node b hb)
  have frag (S : Set M) (m : SetTheory.transitiveModel E S Core.ZFC) :
      SetTheory.transitiveModel E S T := ⟨m.1,m.2.1,fun σ h => m.2.2 σ (sub h)⟩
  obtain ⟨real,pres⟩ := active t i j b k r g (ev i (node i hi)) (next i j hi succ).1
    succ act bi (frag _ ms) (frag _ mp) usable
  have pr := pres ms mp
  refine ⟨?_,usable,?_,real,pr,?_,agree i j b k r g hi succ act⟩
  · exact markedAgreement H uni nice td hi (inc _ hi) act
      (fun m n mi sn p => (pads m n (td _ hi _ mi) sn p).2.1)
      (fun m n c l s h mi => agree m n c l s h (td _ hi _ mi))
  · intro p pk ps
    exact ⟨ambientComplete Z nice.1 ms.2.1 (closed i (node i hi)) legal pk ps,
      setLikeOfRealizes H real pk ps⟩
  · exact identitySeeds H uni real pr succ (supportLimit H nice.1 legal).1 ms.2.1 mp.2.1

namespace Cofinal
open FirstOrder.Language
open D01_09b1.Internal (selectGraph)
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private termIndex index from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ExtenderTruth

variable {N : Type u} [Nonempty N] {F : N → N → Prop} {j : M → N}

private theorem pairReal {α : Type} (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.pair x y z) s ↔
    kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

/- A finite basis for the cofinality argument. Sets of successful tests
are transported under the same map as the graphs and their domains. -/
def bottomF : TupleForm 4 := Core.ball 0 (Core.mem v0 (↑₁ 1)).not
def impF : TupleForm 4 := Core.ball 0 ((Core.mem v0 (↑₁ 1)).iff
  ((Core.mem v0 (↑₁ 2)).imp (Core.mem v0 (↑₁ 3))))
def eqF : TupleForm 4 := Core.ball 0 (Core.univ (Core.univ
  ((Core.eval (↑₃ 2) v2 v1).imp ((Core.eval (↑₃ 3) v2 v0).imp
    ((Core.mem v2 (↑₃ 1)).iff (Core.eq v1 v0))))))
def memF : TupleForm 4 := Core.ball 0 (Core.univ (Core.univ
  ((Core.eval (↑₃ 2) v2 v1).imp ((Core.eval (↑₃ 3) v2 v0).imp
    ((Core.mem v2 (↑₃ 1)).iff (Core.mem v1 v0))))))
def productF : TupleForm 4 := Core.ball 0 (Core.ball (↑₁ 1)
  (Core.bex (↑₂ 2) (Core.pair v2 v1 v0)))
def sndF : TupleForm 4 := Core.ball 0 (Core.univ (Core.univ
  ((Core.pair v1 v0 v2).imp (Core.eval (↑₃ 1) v2 v0))))
def pullF : TupleForm 4 := Core.ball 0 (Core.univ (Core.univ (Core.univ
  ((Core.pair v2 v1 v3).imp ((Core.eval (↑₄ 1) v2 v0).imp (Core.eval (↑₄ 2) v3 v0))))))
def upF : TupleForm 4 := Core.ball 0 (Core.univ (Core.univ
  ((Core.pair v1 v0 v2).imp ((Core.mem v1 (↑₃ 1)).imp (Core.mem v2 (↑₃ 2))))))
def downF : TupleForm 4 := Core.ball 0
  ((Core.mem v0 (↑₁ 1)).imp (Core.mem v0 (↑₁ 2)))

def tests : List (TupleForm 4) :=
  [Core.mem 0 1, Core.eval 0 1 2, Core.functionGraph 0 1,
    bottomF, impF, eqF, memF, productF, sndF, pullF, upF, downF]

def Moves (E : M → M → Prop) (F : N → N → Prop) (j : M → N) : Prop :=
  ∀ p ∈ tests, ∀ s, Core.truth E p s → Core.truth F p (j ∘ s)


theorem Moves.ofElementary (h : SetTheory.elementary E F j) : Moves E F j :=
  fun p _ s => (h p s).mp


namespace Moves
variable (h : Moves E F j)
include h

omit [Nonempty M] [Nonempty N] in
theorem mem {x a} (m : E x a) : F (j x) (j a) :=
  h (Core.mem 0 1) (by simp [tests]) ![x,a,a,a] m

theorem val {f x y} (v : graphValue E f x y) : graphValue F (j f) (j x) (j y) :=
  (graphFormulas F (j ∘ ![f,x,y,y]) (0 : Fin 4) 1 2).2.1.mp
    (h (Core.eval 0 1 2) (by simp [tests]) ![f,x,y,y]
      ((graphFormulas E ![f,x,y,y] 0 1 2).2.1.mpr v))

theorem fn {f d} (g : graphOn E f d) : graphOn F (j f) (j d) :=
  (graphFormulas F (j ∘ ![f,d,d,d]) (0 : Fin 4) 1 2).2.2.1.mp
    (h (Core.functionGraph 0 1) (by simp [tests]) ![f,d,d,d]
      ((graphFormulas E ![f,d,d,d] 0 1 2).2.2.1.mpr g))

omit [Nonempty M] [Nonempty N] in
theorem bottom (a X : M) (g : ∀ i, E i a → ¬ E i X) :
    ∀ i, F i (j a) → ¬ F i (j X) := by
  have m := h bottomF (by simp [tests]) ![a,X,X,X]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, bottomF, Core.ball, univClause, Formula.realize_imp,
    Formula.realize_not, memReal, Option.elim] at m
  exact m g

omit [Nonempty M] [Nonempty N] in
theorem imp (a X Y W : M) (g : ∀ i, E i a → (E i X ↔ (E i Y → E i W))) :
    ∀ i, F i (j a) → (F i (j X) ↔ (F i (j Y) → F i (j W))) := by
  have m := h impF (by simp [tests]) ![a,X,Y,W]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, impF, Core.ball, univClause, Formula.realize_imp,
    Formula.realize_iff, memReal, Option.elim] at m
  exact m g

theorem testEq (a X f g : M)
    (s : ∀ i, E i a → ∀ y z, graphValue E f i y → graphValue E g i z → (E i X ↔ y = z)) :
    ∀ i, F i (j a) → ∀ y z, graphValue F (j f) i y → graphValue F (j g) i z →
      (F i (j X) ↔ y = z) := by
  have m := h eqF (by simp [tests]) ![a,X,f,g]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, eqF, Core.ball, univClause, Formula.realize_imp,
    Formula.realize_iff, memReal, eqReal, evalReal, Option.elim] at m
  exact m s

theorem testMem (a X f g : M)
    (s : ∀ i, E i a → ∀ y z, graphValue E f i y → graphValue E g i z → (E i X ↔ E y z)) :
    ∀ i, F i (j a) → ∀ y z, graphValue F (j f) i y → graphValue F (j g) i z →
      (F i (j X) ↔ F y z) := by
  have m := h memF (by simp [tests]) ![a,X,f,g]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, memF, Core.ball, univClause, Formula.realize_imp,
    Formula.realize_iff, memReal, evalReal, Option.elim] at m
  exact m s

theorem product (a b c : M) (s : isProduct E a b c) (H : modelsZF E) :
    ∀ i, F i (j a) → ∀ y, F y (j b) → ∃ z, F z (j c) ∧ kuratowski F i y z := by
  have m := h productF (by simp [tests]) ![a,b,c,c]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, productF, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, memReal, pairReal, Option.elim] at m
  apply m
  intro i hi y hy
  obtain ⟨z,hz,_⟩ := pairExists E H i y
  exact ⟨z,(s _).mpr ⟨i,hi,y,hy,hz⟩,hz⟩

theorem snd (c g : M)
    (s : ∀ z, E z c → ∀ i y, kuratowski E i y z → graphValue E g z y) :
    ∀ z, F z (j c) → ∀ i y, kuratowski F i y z → graphValue F (j g) z y := by
  have m := h sndF (by simp [tests]) ![c,g,g,g]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, sndF, Core.ball, univClause, Formula.realize_imp, memReal,
    evalReal, pairReal, Option.elim] at m
  exact m s

theorem pull (c f g : M)
    (s : ∀ z, E z c → ∀ i y w, kuratowski E i y z → graphValue E f i w → graphValue E g z w) :
    ∀ z, F z (j c) → ∀ i y w, kuratowski F i y z → graphValue F (j f) i w →
      graphValue F (j g) z w := by
  have m := h pullF (by simp [tests]) ![c,f,g,g]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, pullF, Core.ball, univClause, Formula.realize_imp, memReal,
    evalReal, pairReal, Option.elim] at m
  exact m s

theorem up (c X Y : M)
    (s : ∀ z, E z c → ∀ i y, kuratowski E i y z → E i X → E z Y) :
    ∀ z, F z (j c) → ∀ i y, kuratowski F i y z → F i (j X) → F z (j Y) := by
  have m := h upF (by simp [tests]) ![c,X,Y,Y]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, upF, Core.ball, univClause, Formula.realize_imp, memReal,
    pairReal, Option.elim] at m
  exact m s

omit [Nonempty M] [Nonempty N] in
theorem down (a X Y : M) (s : ∀ i, E i a → E i X → E i Y) :
    ∀ i, F i (j a) → F i (j X) → F i (j Y) := by
  have m := h downF (by simp [tests]) ![a,X,Y,Y]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.truth, downF, Core.ball, univClause, Formula.realize_imp, memReal,
    Option.elim] at m
  exact m s
end Moves


variable {α β : Type} [Finite α] {n : ℕ}
abbrev Col (E : M → M → Prop) (a : M) := {f // graphOn E f a}

noncomputable def get (f : Col E a) (x : PreExtender.Below E a) :=
  (f.property.1.2 _ x.property).choose

omit [Nonempty M] in
theorem getSpec (f : Col E a) (x : PreExtender.Below E a) : graphValue E f.val x.val (get f x) :=
  (f.property.1.2 _ x.property).choose_spec.1

omit [Nonempty M] in
theorem getUnique (f : Col E a) (x : PreExtender.Below E a) {v} (h : graphValue E f.val x.val v) :
    get f x = v := (f.property.1.2 _ x.property).unique (getSpec f x) h

noncomputable def row {γ : Type} (f : γ → Col E a) (x : PreExtender.Below E a) :=
  fun i => get (f i) x

def reads (f : α → Col E a) (p : Form (Option α)) (x y : M) :=
  ∃ v : α → M, (∀ i, graphValue E (f i).val x (v i)) ∧
    Core.truth E p (fun i => i.elim y v)

omit [Nonempty M] [Finite α] in
theorem readsIff (f : α → Col E a) (p : Form (Option α)) (x : PreExtender.Below E a) (y : M) :
    reads f p x.val y ↔ Core.truth E p (fun i => i.elim y (row f x)) := by
  constructor
  · rintro ⟨v,hv,h⟩
    obtain rfl : row f x = v := funext fun i => getUnique _ x (hv i)
    exact h
  · exact fun h => ⟨_,fun i => getSpec _ _,h⟩

theorem readsD (f : α → Col E a) (p : Form (Option α)) : Def₂ E (reads f p) := by
  intro γ x y
  let T := Bool ⊕ α
  let q : Form (T ⊕ α) := Formula.iInf (fun i : α =>
    Core.eval (.inl (.inr i)) (.inl (.inl true)) (.inr i)) ⊓
      Formula.relabel (fun i => i.elim (.inl (.inl false)) Sum.inr) p
  let slots : T → γ ⊕ M := Sum.elim (fun b => .inl (if b then x else y)) (fun i => .inr (f i).val)
  refine ⟨T,inferInstance,Formula.iExs α q,slots,fun s => ?_⟩
  let _ := Core.interpret E
  simp only [Core.satisfies, Formula.realize_iExs, q, Formula.realize_inf,
    Formula.realize_iInf, evalReal, Formula.realize_relabel]
  apply exists_congr
  intro v
  apply and_congr Iff.rfl
  unfold Core.truth
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> rfl

def TestSet (p : L.BoundedFormula α n) (f : α → Col E a) (g : Fin n → Col E a) (X : M) :=
  ∀ x : PreExtender.Below E a, E x.val X ↔ holds E p (row f x) (row g x)

omit [Nonempty M] [Finite α] in
theorem sumRow (f : α → Col E a) (g : β → Col E a) (x : PreExtender.Below E a) :
    row (Sum.elim f g) x = Sum.elim (row f x) (row g x) := by
  funext i
  cases i <;> rfl

omit [Nonempty M] in
theorem snocRow (g : Fin n → Col E a) (c : Col E a) (x : PreExtender.Below E a) :
    row (Fin.snoc g c) x = Fin.snoc (row g x) (get c x) :=
  by funext i; cases i using Fin.lastCases <;> simp [row]

theorem subsetOfD (H : modelsZF E) (a : M) {P : M → Prop}
    (dp : D E (fun s : Unit → M => P (s ()))) :
    ∃ X, ∀ x, E x X ↔ E x a ∧ P x := by
  obtain ⟨n,p,w,r⟩ := one (P := P) dp
  obtain ⟨X,hX⟩ := (separationSemantics E p).mp (H _ (.inl (.inr ⟨n,p,rfl⟩))) a w
  exact ⟨X,fun x => (hX x).trans (and_congr_right fun _ => r x)⟩

theorem separate (H : modelsZF E) (p : L.BoundedFormula α n)
    (f : α → Col E a) (g : Fin n → Col E a) : ∃ X, TestSet p f g X := by
  let q := Formula.relabel some p.toFormula
  obtain ⟨X,hX⟩ := subsetOfD H a (P := fun i => reads (Sum.elim f g) q i i)
    (readsD _ _ () ())
  refine ⟨X,fun x => ?_⟩
  rw [hX,and_iff_right x.property,readsIff,sumRow]
  let _ := Core.interpret E
  unfold q Core.truth holds
  rw [Formula.realize_relabel]
  rw [BoundedFormula.realize_toFormula]; rfl

open private slot from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ExtenderTruth

theorem counterGraph (Z : SetTheory.models E Core.ZFC) (p : L.BoundedFormula α (n+1))
    (f : α → Col E a) (g : Fin n → Col E a) :
    ∃ c : Col E a, ∀ x : PreExtender.Below E a,
      holds E p (row f x) (Fin.snoc (row g x) (get c x)) → holds E p.all (row f x) (row g x) := by
  let R := reads (Sum.elim f g) (Formula.relabel slot p.toFormula)
  have dr : Def₂ E R := readsD _ _
  have e (x : PreExtender.Below E a) y : R x.val y ↔
      holds E p (row f x) (Fin.snoc (row g x) y) := by
    unfold R
    rw [readsIff,sumRow]
    let _ := Core.interpret E
    have u : Core.truth E p.toFormula (Sum.elim (row f x) (Fin.snoc (row g x) y)) ↔
        holds E p (row f x) (Fin.snoc (row g x) y) := by
      unfold Core.truth holds
      rw [BoundedFormula.realize_toFormula]; rfl
    rw [← u]
    unfold Core.truth
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext k
    cases k with
    | inl => rfl
    | inr k => cases k using Fin.lastCases <;> simp [slot]
  let W := fun i y => R i y → ∀ z, R i z
  have dw : Def₂ E W := by
    intro γ x y
    exact (dr x y).imp (D.all (dr (some x) none))
  obtain ⟨c,hc,w⟩ := selectGraph Z a W dw (by
    intro x _
    by_cases h : ∀ y, R x y
    · exact ⟨x,fun _ => h⟩
    obtain ⟨y,hy⟩ := Classical.not_forall.mp h
    exact ⟨y,fun r => (hy r).elim⟩)
  refine ⟨⟨c,hc⟩,fun x hx y => ?_⟩
  obtain ⟨z,hz,h⟩ := w _ x.property
  exact (e x y).mp (h ((getUnique ⟨c,hc⟩ x hz) ▸ (e x _).mpr hx) y)


section
variable {c : M} (Z : SetTheory.models E Core.ZFC) (prod : isProduct E a b c)
include Z prod

theorem rightColumn : ∃ v : Col E c, ∀ z, E z c → ∀ i y, kuratowski E i y z →
    graphValue E v.val z y := by
  let R := fun z y => ∃ i, kuratowski E i y z
  have d : Def₂ E R := by
    intro γ x y
    unfold R
    apply D.ex
    apply pairD
  obtain ⟨v,hv,h⟩ := selectGraph Z c R d (by
    intro z hz
    obtain ⟨i,_,y,_,p⟩ := (prod z).mp hz
    exact ⟨y,i,p⟩)
  refine ⟨⟨v,hv⟩,?_⟩
  intro z hz i y p
  obtain ⟨u,vu,l,e⟩ := h z hz
  exact (ChangeBase.pairUnique e p).2 ▸ vu

theorem liftColumn (f : Col E a) : ∃ g : Col E c, ∀ z, E z c → ∀ i y w,
    kuratowski E i y z → graphValue E f.val i w → graphValue E g.val z w := by
  let R := fun z w => ∃ i y, kuratowski E i y z ∧ graphValue E f.val i w
  have d : Def₂ E R := by
    intro γ x y
    unfold R
    repeat' first | apply pairD | apply graphC | apply D.ex | apply D.and
  obtain ⟨g,hg,h⟩ := selectGraph Z c R d (by
    intro z hz
    obtain ⟨i,hi,y,_,p⟩ := (prod z).mp hz
    exact ⟨_,i,y,p,getSpec f ⟨i,hi⟩⟩)
  refine ⟨⟨g,hg⟩,?_⟩
  intro z hz i y w p fw
  obtain ⟨u,vu,l,m,e,fu⟩ := h z hz
  obtain rfl := (ChangeBase.pairUnique p e).1
  exact (f.property.1.2 i ((f.property.1.1 _).mpr ⟨w,fw⟩)).unique fu fw ▸ vu
end

namespace Moves
variable (h : Moves E F j)
def col (f : Col E a) : Col F (j a) := ⟨j f.val,h.fn f.property⟩

omit [Nonempty M] [Nonempty N] in
theorem changeRow {γ : Type} (f : γ → Col E a) (g : γ → Col E b)
    (x : PreExtender.Below E a) (z : PreExtender.Below E b)
    (e : ∀ i w, graphValue E (f i).val x.val w → graphValue E (g i).val z.val w) :
    row g z = row f x := funext fun i => getUnique _ z (e i _ (getSpec _ x))

include h in
theorem liftRows (Z : SetTheory.models E Core.ZFC) {c : M} (prod : isProduct E a b c)
    {γ : Type} (f : γ → Col E a) :
    ∃ g : γ → Col E c,
    (∀ (z : PreExtender.Below E c) (x : PreExtender.Below E a) y,
      kuratowski E x.val y z.val → row g z = row f x) ∧
    ∀ (z : PreExtender.Below F (j c)) (x : PreExtender.Below F (j a)) y,
      kuratowski F x.val y z.val → row (h.col ∘ g) z = row (h.col ∘ f) x := by
  choose g hg using fun i => liftColumn Z prod (f i)
  refine ⟨g,fun z x y p => changeRow _ _ x z fun i w => hg i _ z.property _ y w p,
    fun z x y p => changeRow _ _ x z fun i w => ?_⟩
  exact h.pull c (f i).val (g i).val (hg i) _ z.property _ y w p

/-- Test a standard formula on rows of graphs. For a universally quantified
variable, cofinality supplies the second factor of a product in the source.
A graph choosing counterexamples in the source proves the converse. -/
theorem rows (Z : SetTheory.models E Core.ZFC) (h : Moves E F j)
    (cof : ∀ y, ∃ A, F y (j A)) (p : L.BoundedFormula α n)
    (f : α → Col E a) (g : Fin n → Col E a) {X : M} (test : TestSet p f g X) :
    TestSet p (h.col ∘ f) (h.col ∘ g) (j X) := by
  let _ := Core.interpret E
  let _ := Core.interpret F
  have H : modelsZF E := fun ψ hψ => Z ψ (.inr hψ)
  induction p generalizing a X with
  | falsum =>
    intro x
    exact iff_of_false (h.bottom a X (fun i hi => (test ⟨i,hi⟩).mp) _ x.property) id
  | equal t u =>
    let c := Sum.elim f g
    simp only [TestSet,holds,BoundedFormula.Realize,termIndex,← sumRow] at test ⊢
    have eq (i) (hi : E i a) (y z) (hy : graphValue E (c (index t)).val i y)
        (hz : graphValue E (c (index u)).val i z) : E i X ↔ y = z := by
      rw [← getUnique _ ⟨i,hi⟩ hy,← getUnique _ ⟨i,hi⟩ hz]
      exact test ⟨i,hi⟩
    intro x
    have same : Sum.elim (h.col ∘ f) (h.col ∘ g) = h.col ∘ c := by
      funext i; cases i <;> rfl
    rw [same]
    exact h.testEq a X _ _ eq _ x.property _ _
      (getSpec (h.col (c (index t))) x) (getSpec (h.col (c (index u))) x)
  | rel r ts =>
    let c := Sum.elim f g
    let l := index (ts (Fin.cast r.down.symm 0))
    let m := index (ts (Fin.cast r.down.symm 1))
    have eq (i) (hi : E i a) (y z) (hy : graphValue E (c l).val i y)
        (hz : graphValue E (c m).val i z) : E i X ↔ E y z := by
      rw [← getUnique _ ⟨i,hi⟩ hy,← getUnique _ ⟨i,hi⟩ hz]
      have hx := test ⟨i,hi⟩
      simp only [holds,BoundedFormula.Realize,termIndex,← sumRow] at hx
      exact hx
    intro x
    have same : Sum.elim (h.col ∘ f) (h.col ∘ g) = h.col ∘ c := by
      funext i; cases i <;> rfl
    simp only [holds,BoundedFormula.Realize,termIndex,← sumRow,same]
    exact h.testMem a X _ _ eq _ x.property _ _ (getSpec (h.col (c l)) x) (getSpec (h.col (c m)) x)
  | imp p q ih ik =>
    obtain ⟨Y,ty⟩ := separate H p f g
    obtain ⟨W,tw⟩ := separate H q f g
    have e (i) (hi : E i a) : E i X ↔ (E i Y → E i W) :=
      (test ⟨i,hi⟩).trans (imp_congr (ty ⟨i,hi⟩).symm (tw ⟨i,hi⟩).symm)
    exact fun x => (h.imp a X Y W e _ x.property).trans (imp_congr (ih f g ty x) (ik f g tw x))
  | @all n p ih =>
    intro x
    constructor
    · intro hx y
      obtain ⟨b,hy⟩ := cof y
      obtain ⟨c,prod,_⟩ := existsProduct E H a b
      obtain ⟨z,hz,pair⟩ := h.product a b c prod H _ x.property y hy
      obtain ⟨v,hv⟩ := rightColumn Z prod
      obtain ⟨f',sf,tf⟩ := h.liftRows Z prod f
      obtain ⟨g',sg,tg⟩ := h.liftRows Z prod g
      obtain ⟨Y,ty⟩ := separate H p f' (Fin.snoc g' v)
      have sub (w) (hw : E w c) (i d) (e : kuratowski E i d w) (hi : E i X) : E w Y := by
        obtain ⟨l,hl,m,_,u⟩ := (prod _).mp hw
        obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique e u
        apply (ty ⟨w,hw⟩).mpr
        rw [sf _ ⟨i,hl⟩ d e,snocRow,sg _ ⟨i,hl⟩ d e]
        exact (test ⟨i,hl⟩).mp hi _
      have hy' := (ih f' (Fin.snoc g' v) ty ⟨z,hz⟩).mp
        (h.up c X Y sub z hz _ y pair hx)
      have ccomp : h.col ∘ Fin.snoc g' v = Fin.snoc (h.col ∘ g') (h.col v) := by
        funext i; cases i using Fin.lastCases <;> simp
      rw [tf _ x y pair,ccomp,snocRow,tg _ x y pair,
        getUnique (h.col v) ⟨z,hz⟩ (h.snd c v.val hv z hz _ y pair)] at hy'
      exact hy'
    · intro hx
      obtain ⟨v,hv⟩ := counterGraph Z p f g
      obtain ⟨Y,ty⟩ := separate H p f (Fin.snoc g v)
      have sub (i) (hi : E i a) (m : E i Y) : E i X := by
        have w := (ty ⟨i,hi⟩).mp m
        rw [snocRow] at w
        exact (test ⟨i,hi⟩).mpr (hv _ w)
      apply h.down a Y X sub _ x.property
      apply (ih f (Fin.snoc g v) ty x).mpr
      have ccomp : h.col ∘ Fin.snoc g v = Fin.snoc (h.col ∘ g) (h.col v) := by
        funext i; cases i using Fin.lastCases <;> simp
      rw [ccomp,snocRow]
      exact hx _
end Moves


theorem transferTruth (Z : SetTheory.models E Core.ZFC) (h : Moves E F j)
    (cof : ∀ y, ∃ A, F y (j A)) (p : Form α) (s : α → M) (hp : Core.truth E p s) :
    Core.truth F p (j ∘ s) := by
  have H : modelsZF E := fun ψ hψ => Z ψ (.inr hψ)
  let w := Classical.arbitrary M
  obtain ⟨A,hA⟩ := (pairingSemantics E).mp (H _ ((memZF _).mpr (by simp))) w w
  let x : PreExtender.Below E A := ⟨w,(hA w).mpr (.inl rfl)⟩
  let y : PreExtender.Below F (j A) := ⟨j w,h.mem x.property⟩
  have ex (i : α) : ∃ f : Col E A, graphValue E f.val w (s i) := by
    have d : Def₂ E (fun _ z => z = s i) :=
      fun _ z => (eqD E true false).sub (fun k => if k then .inl z else .inr (s i))
    obtain ⟨f,hf,v⟩ := selectGraph Z A (fun _ z => z = s i) d (fun _ _ => ⟨_,rfl⟩)
    obtain ⟨_,e,rfl⟩ := v _ x.property
    exact ⟨⟨f,hf⟩,e⟩
  choose f hf using ex
  have src : row f x = s := funext fun i => getUnique _ _ (hf i)
  have dst : row (h.col ∘ f) y = j ∘ s :=
    funext fun i => getUnique _ _ (h.val (hf i))
  obtain ⟨X,t⟩ := separate H p f Fin.elim0
  have e := (t x).mpr (by
    rw [src,show row (Fin.elim0 : Fin 0 → Col E A) x = default from Subsingleton.elim _ _]
    exact hp)
  have v := (h.rows Z cof p f Fin.elim0 t y).mp (h.mem e)
  rw [dst,show row (h.col ∘ (Fin.elim0 : Fin 0 → Col E A)) y = default from
    Subsingleton.elim _ _] at v
  exact v

/-- A first-order sufficient criterion for full elementarity. All separation
and choice in the proof take place in the source. -/
theorem elementary (Z : SetTheory.models E Core.ZFC) (h : Moves E F j)
    (cof : ∀ y, ∃ A, F y (j A)) : SetTheory.elementary E F j := by
  intro n p s
  refine ⟨transferTruth Z h cof p s,fun e => ?_⟩
  let _ := Core.interpret E
  let _ := Core.interpret F
  by_contra bad
  exact Formula.realize_not.mp (transferTruth Z h cof p.not s (Formula.realize_not.mpr bad)) e
end Cofinal


open FirstOrder.Language
variable {δ : TupleForm 4} {φ μ : TupleForm 6} {z : M}
abbrev SAt (E : M → M → Prop) (o t i : M) : Set M := Domain E o t i
abbrev relOf (E : M → M → Prop) (S : Set M) := fun x y : S => E x.val y.val

def inStageFormula (δ : TupleForm 4) (p : TupleForm 4) : Form (Fin 4 ⊕ Fin 3) :=
  Core.translate (Formula.relabel ![some (.inr 0),some (.inr 1),some (.inr 2),none] δ)
    Sum.inl p

def atStage (E : M → M → Prop) (δ : TupleForm 4) (o t i : M)
    (p : TupleForm 4) (v : Fin 4 → M) :=
  Core.truth E (inStageFormula δ p) (Sum.elim v ![o,t,i])

theorem atStageIff (unif : InternalEvaluation.Uniform E δ φ μ) (p : TupleForm 4)
    (v : Fin 4 → SAt E o t i) :
    Core.truth (relOf E (SAt E o t i)) p v ↔ atStage E δ o t i p (Subtype.val ∘ v) := by
  apply interpretation E (SAt E o t i) _ _ _ _ _ (fun _ => rfl)
  intro a
  let _ := Core.interpret E
  unfold Core.truth
  rw [Formula.realize_relabel]
  refine Iff.trans ?_ (unif.1 o t i a)
  apply iff_of_eq
  unfold Core.satisfies
  congr 1
  funext m
  fin_cases m <;> rfl

def pass (E : M → M → Prop) (δ : TupleForm 4) (o t z i : M) (p : TupleForm 4) :=
  ∀ a b c d w x y u,
    Map E o t z i a w → Map E o t z i b x → Map E o t z i c y → Map E o t z i d u →
    Core.truth E p ![a,b,c,d] → atStage E δ o t i p ![w,x,y,u]

def RootTests (E : M → M → Prop) (δ : TupleForm 4) (o t z i : M) :=
  (∀ a, ∃ w, Map E o t z i a w) ∧
  (∀ y, Domain E o t i y → ∃ a w, Map E o t z i a w ∧ E y w) ∧
  ∀ p ∈ Cofinal.tests, pass E δ o t z i p

section
variable {α : Type}

theorem truthD (E : M → M → Prop) (p : TupleForm 4) (a b c d : α) :
    D E (fun s => Core.truth E p ![s a,s b,s c,s d]) := by
  refine ⟨Fin 4,inferInstance,p,![.inl a,.inl b,.inl c,.inl d],fun s => ?_⟩
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies Core.satisfies Core.truth
  congr 1
  funext m
  fin_cases m <;> rfl

theorem stageD (E : M → M → Prop) (δ : TupleForm 4) (o t : M)
    (p : TupleForm 4) (i a b c d : α) :
    D E (fun s => atStage E δ o t (s i) p ![s a,s b,s c,s d]) := by
  refine ⟨Fin 4 ⊕ Fin 3,inferInstance,inStageFormula δ p,
    Sum.elim ![.inl a,.inl b,.inl c,.inl d] ![.inr o,.inr t,.inl i],fun s => ?_⟩
  apply iff_of_eq
  unfold JointFoundations.FND02.satisfies atStage Core.satisfies Core.truth
  congr 1
  funext m
  cases m with
  | inl k => fin_cases k <;> rfl
  | inr k => fin_cases k <;> rfl

variable (uni : InternalEvaluation.Uniform E δ φ μ)
include uni

theorem rootMapD (o t z : M) (i x y : α) :
    D E (fun s => Map E o t z (s i) (s x) (s y)) :=
  (mapD uni o t (0 : Fin 4) 1 2 3).sub ![.inr z,.inl i,.inl x,.inl y]

theorem passD (o t z : M) (p : TupleForm 4) (i : α) :
    D E (fun s => pass E δ o t z (s i) p) := by
  unfold pass
  repeat' first | apply rootMapD uni | apply truthD | apply stageD | apply D.all | apply D.imp

theorem testsD (o t z : M) (i : α) : D E (fun s => RootTests E δ o t z (s i)) := by
  have list (ps : List (TupleForm 4)) : D E (fun s => ∀ p ∈ ps, pass E δ o t z (s i) p) := by
    induction ps with
    | nil => exact (eqD E i i).cong fun _ => by simp
    | cons p ps ih => exact ((passD uni o t z p i).and ih).cong fun s => by simp
  unfold RootTests
  apply D.and
  · apply D.all
    apply D.ex
    apply rootMapD uni
  apply D.and _ (list _)
  repeat' first | apply rootMapD uni | apply domainD uni | apply D.mem |
    apply D.all | apply D.imp | apply D.ex | apply D.and
end

omit [Nonempty M] in
theorem mapIn {x y : M} (h : Map E o t i j x y) : Domain E o t i x ∧ Domain E o t j y := by
  obtain ⟨_,_,_,_,_,s,e,d,_⟩ := h
  exact ⟨d _ _ s,d _ _ e⟩

def RootEmbedding (E : M → M → Prop) (o t z i : M) :=
  let S := SAt E o t i
  ∃ (_ne : Nonempty S) (j : M → S),
    (∀ x y, Map E o t z i x y ↔ (j x).val = y) ∧
    (∀ y : S, ∃ A, E y.val (j A).val) ∧
    SetTheory.elementary E (relOf E S) j

theorem embeddingOfTests (Z : SetTheory.models E Core.ZFC)
    (uni : InternalEvaluation.Uniform E δ φ μ) (ev : Evaluated E o t i)
    (h : RootTests E δ o t z i) : RootEmbedding E o t z i := by
  choose f hf using h.1
  let S := SAt E o t i
  let j : M → S := fun x => ⟨f x,(mapIn (hf x)).2⟩
  let : Nonempty S := ⟨j (Classical.arbitrary M)⟩
  have graph (x y) : Map E o t z i x y ↔ (j x).val = y := by
    refine ⟨fun m => ?_,by rintro rfl; exact hf _⟩
    exact (ev.total _ _ (.inr rfl) m.1 x (mapIn m).1).unique (hf x) m
  have co (y : S) : ∃ A, E y.val (j A).val := by
    obtain ⟨a,w,hw,e⟩ := h.2.1 _ y.property
    exact ⟨a,by rw [(graph _ _).mp hw]; exact e⟩
  refine ⟨inferInstance,j,graph,co,Cofinal.elementary Z ?_ co⟩
  intro p hp v hv
  apply (atStageIff uni p (j ∘ v)).mpr
  have e : ![v 0,v 1,v 2,v 3] = v := by funext k; fin_cases k <;> rfl
  have u : Subtype.val ∘ (j ∘ v) = ![f (v 0), f (v 1), f (v 2), f (v 3)] := by
    funext k; fin_cases k <;> rfl
  rw [u]
  exact h.2.2 p hp _ _ _ _ _ _ _ _ (hf _) (hf _) (hf _) (hf _) (by rwa [e])

theorem testsOfEmbedding (uni : InternalEvaluation.Uniform E δ φ μ)
    (e : RootEmbedding E o t z i) : RootTests E δ o t z i := by
  obtain ⟨ne,j,graph,co,el⟩ := e
  refine ⟨fun a => ⟨_,(graph _ _).mpr rfl⟩,fun y hy => ?_,?_⟩
  · obtain ⟨a,h⟩ := co ⟨y,hy⟩
    exact ⟨a,_,(graph _ _).mpr rfl,h⟩
  intro p _ a b c d w x y u m n k l hp
  rw [← (graph _ _).mp m,← (graph _ _).mp n,← (graph _ _).mp k,← (graph _ _).mp l]
  have v := (atStageIff uni p (j ∘ ![a,b,c,d])).mp ((el p _).mp hp)
  have eq : Subtype.val ∘ (j ∘ ![a,b,c,d]) = ![(j a).val,(j b).val,(j c).val,(j d).val] := by
    funext i; fin_cases i <;> rfl
  rwa [eq] at v

theorem modelOfEmbedding (Z : SetTheory.models E Core.ZFC) (ev : Evaluated E o t i)
    (e : RootEmbedding E o t z i) :
    SetTheory.transitiveModel E (Domain E o t i) Core.ZFC := by
  obtain ⟨ne,j,_,_,el⟩ := e
  refine ⟨⟨_,(j z).property⟩,fun x y h hy => ev.trans _ (.inr rfl) y hy x h,?_⟩
  intro σ hσ
  have m : SetTheory.models (relOf E (SAt E o t i)) Core.ZFC := by
    intro ψ hψ
    have move := el (Formula.relabel (Empty.elim : Empty → Fin 0) ψ) default
    let _ := Core.interpret E
    let _ := Core.interpret (relOf E (SAt E o t i))
    simp only [Core.satisfies,Formula.realize_relabel] at move
    rw [show (default : Fin 0 → M) ∘ (Empty.elim : Empty → Fin 0) = default from
      Subsingleton.elim _ _,show (j ∘ (default : Fin 0 → M)) ∘ (Empty.elim : Empty → Fin 0) =
      default from Subsingleton.elim _ _] at move
    exact move.mp (Z ψ hψ)
  exact m σ hσ


theorem ordinalsOfEmbedding (H : modelsZF E) (uni : InternalEvaluation.Uniform E δ φ μ)
    (ev : Evaluated E o t i) (e : RootEmbedding E o t z i) :
    ∀ a, isOrdSet E a → Domain E o t i a := by
  obtain ⟨ne,f,graph,_,el⟩ := e
  have tr : Core.transitiveClass E (SAt E o t i) :=
    fun x y l hy => ev.trans _ (.inr rfl) _ hy x l
  intro a ha
  have im : isOrdSet E (f a).val := by
    have h := (el (Core.ordinal (0 : Fin 1)) ![a]).mp
      ((ordinalRealize E ![a] 0).2.1.mpr ha)
    exact (Core.Absolute.ordIff H tr _).mp
      ((ordinalRealize (relOf E (SAt E o t i)) (f ∘ ![a]) 0).2.1.mp h)
  rcases (ordinalComparison E H a (f a).val ha im).1 with l | eq | bad
  · exact tr _ _ l (f a).property
  · exact eq.symm ▸ (f a).property
  let P := fun b => ∃ c, Map E o t z i b c ∧ E c b
  have dp : D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply D.ex
    apply D.and
    · exact (mapD uni o t (0 : Fin 4) 1 2 3).sub ![.inr z,.inr i,.inl (some ()),.inl none]
    · apply D.mem
  have move (b c) (h : E b c) : E (f b).val (f c).val :=
    (el (Core.mem (0 : Fin 2) 1) ![b,c]).mp h
  obtain ⟨b,hb,⟨c,hc,lt⟩,mn⟩ := minimal H a P dp
    ⟨_,bad,_,(graph _ _).mpr rfl,move _ _ bad⟩
  have no := mn c lt (ha.1 _ hb _ lt)
  apply False.elim
  apply no
  refine ⟨_,(graph _ _).mpr rfl,?_⟩
  rw [← (graph _ _).mp hc] at lt ⊢
  exact move _ _ lt

open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem cofinalDown {N : Type u} [Nonempty N] {F : N → N → Prop} {f : M → N}
    (H : modelsZF E) (el : SetTheory.elementary E F f)
    {x y : N} (l : F x y) (co : ∃ a, F y (f a)) : ∃ b, F x (f b) := by
  obtain ⟨a,ha⟩ := co
  obtain ⟨b,hb⟩ := (unionSemantics E).mp (H _ ((memZF _).mpr (by simp))) a
  let p : TupleForm 2 := Core.ball 0 (Core.ball none (Core.mem none (some (some 1))))
  have m := el p ![a,b]
  let _ := Core.interpret E
  let _ := Core.interpret F
  simp only [Core.satisfies,p,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim] at m
  exact ⟨b,m.mp (fun y hy x hx => (hb x).mpr ⟨y,hy,hx⟩) y ha x l⟩

theorem composeRoot (H : modelsZF E) (base : RootEmbedding E o t z b)
    (edge : Elementary E o t b j) (link : Ancestor E o t b j)
    (ev : Evaluated E o t j)
    (cover : ∀ y, Domain E o t j y → ∃ a w, Map E o t b j a w ∧ E y w) :
    RootEmbedding E o t z j := by
  obtain ⟨ne,f,hf,co,el⟩ := base
  obtain ⟨s,q,g,hg,eg⟩ := edge
  let : Nonempty (SAt E o t j) := ⟨⟨_,q.choose_spec⟩⟩
  have comp : SetTheory.elementary E (relOf E (SAt E o t j)) (g ∘ f) :=
    fun p v => (el p v).trans (eg p (f ∘ v))
  refine ⟨inferInstance,g ∘ f,?_,?_,comp⟩
  · intro x y
    rw [ev.compose z b j (.inr rfl) ((hf x _).mpr rfl).1 link]
    constructor
    · rintro ⟨w,hw,m⟩
      obtain rfl := (hf x w).mp hw
      exact congrArg Subtype.val ((hg (f x) ⟨y,(mapIn m).2⟩).mp m)
    · rintro rfl
      exact ⟨_,(hf x _).mpr rfl,(hg (f x) _).mpr rfl⟩
  intro y
  obtain ⟨a,w,m,lt⟩ := cover y.val y.property
  let x : SAt E o t b := ⟨a,(mapIn m).1⟩
  obtain ⟨A,hA⟩ := co x
  have gy : (g x).val = w := congrArg Subtype.val ((hg x ⟨w,(mapIn m).2⟩).mp m)
  have small : E y.val (g x).val := by rw [gy]; exact lt
  exact cofinalDown H comp (x := y) (y := g x) small
    ⟨A,(eg (Core.mem (0 : Fin 2) 1) ![x,f A]).mp hA⟩

omit [Nonempty M] in
theorem padEdge (model : SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    (same : ∀ x, Domain E o t j x ↔ Domain E o t i x)
    (map : ∀ x y, Map E o t i j x y ↔ Domain E o t i x ∧ x = y) :
    Elementary E o t i j ∧
    (∀ y, Domain E o t j y → ∃ a w, Map E o t i j a w ∧ E y w) := by
  let S := SAt E o t i
  let T := SAt E o t j
  have s : S.Nonempty := model.1
  have q : T.Nonempty := ⟨_,(same _).mpr s.choose_spec⟩
  let f : S → T := fun x => ⟨_,(same _).mpr x.property⟩
  let _ : Nonempty S := ⟨⟨_,s.choose_spec⟩⟩
  let _ : Nonempty T := ⟨⟨_,q.choose_spec⟩⟩
  have zs : SetTheory.models (relOf E S) Core.ZFC := model.2.2
  constructor
  · refine ⟨s,q,f,fun x y => (map _ _).trans ?_,?_⟩
    · exact (and_iff_right x.property).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
    · let _ := Core.interpret (relOf E S)
      let _ := Core.interpret (relOf E T)
      let u : L.Equiv S T :=
        { toFun := f
          invFun := fun y => ⟨_,(same _).mp y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_fun' := fun a => nomatch a
          map_rel' := fun _ _ => Iff.rfl }
      intro n p v
      change Fin n → S at v
      exact (StrongHomClass.realize_formula u p (v := v)).symm
  · intro y hy
    let x : S := ⟨y,(same _).mp hy⟩
    obtain ⟨a,ha⟩ := (pairingSemantics (relOf E S)).mp
      (zs _ (.inr ((memZF _).mpr (by simp)))) x x
    exact ⟨a.val,a.val,(map _ _).mpr ⟨a.property,rfl⟩,(ha x).mpr (.inl rfl)⟩

omit [Nonempty M] in
theorem presentationEdge (model : SetTheory.transitiveModel E (Domain E o t b) Core.ZFC)
    (pres : Presentation E o t i j b k r g) :
    Elementary E o t b j ∧
    (∀ y, Domain E o t j y → ∃ a w, Map E o t b j a w ∧ E y w) := by
  obtain ⟨s,q,w,A,_,_,_,_,_,_,_,map,el⟩ := pres
  refine ⟨⟨q,w,A.map,map,el⟩,?_⟩
  intro y hy
  obtain ⟨seed,_,_,gen⟩ := FiniteClosure.activeGenerators A
  let u : SAt E o t j := ⟨y,hy⟩
  obtain ⟨f,a,⟨v,hv,_,_,l,hl,p⟩,_⟩ := gen u
  have zf : modelsZF (stage E (SAt E o t b) q).r := fun ψ hh => model.2.2 ψ (.inr hh)
  have m := cofinalDown zf el (y := v) (x := l) ((p l).mpr (.inr rfl)) ⟨_,hv⟩
  obtain ⟨x,hx⟩ := cofinalDown zf el (x := u) (y := l) ((hl u).mpr (.inr rfl)) m
  exact ⟨x.val,(A.map x).val,(map x _).mpr rfl,hx⟩


namespace Lists
open D01_09b1.Internal (Chart Listed view activeClosure Named Coord)
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private lengthD from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

variable {S : Set M} {s : S.Nonempty}

def chart (E : M → M → Prop) {S : Set M} (s : S.Nonempty)
    (tr : Core.transitiveClass E S) (d : ∀ {α : Type} (x : α), D E (fun v => v x ∈ S)) :
    Chart E (stage E S s) where
  code := Subtype.val
  inj := Subtype.val_injective
  domain := (d ()).cong fun v => ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨x,e⟩ => e ▸ x.property⟩
  mem := by
    intro α x y
    refine ((d x).and ((d y).and (D.mem E x y))).cong ?_
    intro v
    constructor
    · exact fun ⟨hx,hy,l⟩ => ⟨⟨_,hx⟩,⟨_,hy⟩,rfl,rfl,l⟩
    · rintro ⟨a,b,h,k,l⟩
      rw [← h,← k]
      exact ⟨a.property,b.property,l⟩
  setLike := fun b => ⟨b.val,fun z => ⟨fun l => ⟨⟨z,tr _ _ l b.property⟩,l,rfl⟩,
    fun ⟨x,l,h⟩ => h ▸ l⟩⟩

variable (tr : Core.transitiveClass E S) (ds : ∀ {α : Type} (x : α), D E (fun v => v x ∈ S))

theorem idListed (H : modelsZF E) (a : M) :
    Listed E a (fun x => x.val) := by
  obtain ⟨g,hg,h⟩ := Codes.restriction H (S := Eq) (fun x y => eqD _ x y) a
    (fun x _ => ⟨x,rfl,fun _ he => he.symm⟩)
  exact ⟨g,hg,fun x => (h _ _).mpr ⟨x.property,rfl⟩⟩

theorem toChart (H : modelsZF E) (ord : ∀ a, isOrdSet E a → a ∈ S) (cl : Closed E S) :
    D01_09b1.Internal.Closed (chart E s tr ds) := by
  intro a len
  let b : S := ⟨a,ord a len.1⟩
  let l : PreExtender.Below E a ≃ PreExtender.Below (relOf E S) b :=
    { toFun := fun x => ⟨⟨x.val,tr _ _ x.property b.property⟩,x.property⟩
      invFun := fun x => ⟨x.val.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨b,fun x hx y hy => len.1.1 _ hx _ hy,l,fun _ _ => Iff.rfl,idListed H a,?_⟩
  intro g hg f h
  have gs : g ∈ S := by
    apply cl a len g hg
    intro i y v
    have hi := (hg.1.1 _).mpr ⟨_,v⟩
    obtain rfl := (hg.1.2 i hi).unique v (h ⟨i,hi⟩)
    exact (f _).property
  exact ⟨⟨g,gs⟩,graphInside tr _ _ hg,fun i => (valueAbs tr _ _ _).mpr (h i)⟩

theorem ofChart (H : modelsZF E) (ord : ∀ a, isOrdSet E a → a ∈ S)
    (cl : D01_09b1.Internal.Closed (chart E s tr ds)) : Closed E S := by
  intro a len g hg val
  obtain ⟨v⟩ := view cl a len
  let idx : PreExtender.Below E a → S := fun x => ⟨x.val,tr _ _ x.property (ord a len.1)⟩
  have ext : FiniteClosure.Ext (stage E S s) := by
    intro x y eq
    apply Subtype.ext
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro z
    exact ⟨fun h => (eq ⟨z,tr _ _ h x.property⟩).mp h,
      fun h => (eq ⟨z,tr _ _ h y.property⟩).mpr h⟩
  have same := v.unique H ext idx (idListed H a) (by
    intro i y
    exact ⟨fun l => ⟨⟨y.val,len.1.1 _ i.property _ l⟩,l,rfl⟩,by rintro ⟨k,l,rfl⟩; exact l⟩)
  have eq : v.b.val = a := by
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := v.e.surjective ⟨⟨_,tr _ _ hz v.b.property⟩,hz⟩
      have e : i.val = z := congrArg Subtype.val ((same i).symm.trans (congrArg Subtype.val hi))
      exact e ▸ i.property
    · intro hz
      have l := (v.e ⟨z,hz⟩).property
      rw [same] at l
      exact l
  choose f hf using fun i : PreExtender.Below E a => (hg.1.2 i.val i.property).exists
  obtain ⟨w,hw,vw⟩ := v.lists (fun i => ⟨f i,val _ _ (hf i)⟩) ⟨g,hg,hf⟩
  have gw := (Core.Absolute.graphIff tr w v.b).mp hw
  rw [eq] at gw
  have atW (i : PreExtender.Below E a) : graphValue E w.val i.val (f i) := by
    have k := vw i
    rw [same] at k
    exact (valueAbs tr _ _ _).mp k
  have e : g = w.val := by
    apply graphExt H hg gw
    intro i y
    constructor
    · intro v
      have hi := (hg.1.1 i).mpr ⟨y,v⟩
      exact (hg.1.2 _ hi).unique (hf ⟨i,hi⟩) v ▸ atW ⟨i,hi⟩
    · intro v
      have hi := (gw.1.1 i).mpr ⟨y,v⟩
      exact (gw.1.2 _ hi).unique (atW ⟨i,hi⟩) v ▸ hf ⟨i,hi⟩
  exact e.symm ▸ w.property

theorem domDef (uni : InternalEvaluation.Uniform E δ φ μ) (o t i : M) {α : Type} (x : α) :
    D E (fun v => v x ∈ SAt E o t i) :=
  (domainD uni o t true false).sub (fun b => if b then .inr i else .inl x)

theorem closedD (Z : SetTheory.models E Core.ZFC) (uni : InternalEvaluation.Uniform E δ φ μ)
    (o t : M) {α : Type} (i : α) : D E (fun v => Closed E (Domain E o t (v i))) := by
  have fn {β : Type} (x y : β) : D E (fun v => graphOn E (v x) (v y)) :=
    FiniteClosure.Local.graphOnD (⟨M,inferInstance,E⟩ : Iteration.Stage) x y
  unfold Closed
  repeat' first | apply domainD uni | apply lengthD Z | apply fn | apply graphD |
    apply D.all | apply D.imp
end Lists


open Lists

theorem presentationClosed (Z : SetTheory.models E Core.ZFC)
    (uni : InternalEvaluation.Uniform E δ φ μ)
    (ms : SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    (mp : SetTheory.transitiveModel E (Domain E o t b) Core.ZFC)
    (os : ∀ a, isOrdSet E a → Domain E o t i a)
    (op : ∀ a, isOrdSet E a → Domain E o t b a)
    (ot : ∀ a, isOrdSet E a → Domain E o t j a)
    (cs : Closed E (Domain E o t i)) (cp : Closed E (Domain E o t b))
    (step : Realizes E o t i j b k r g) (pres : Presentation E o t i j b k r g) :
    Closed E (Domain E o t j) := by
  have H : modelsZF E := fun ψ h => Z ψ (.inr h)
  obtain ⟨s,q,w,A,nice,crit,cut,supp,_,coord,names,_⟩ := pres
  have ts := ms.2.1
  have tp := mp.2.1
  have tt : Core.transitiveClass E (SAt E o t j) :=
    fun x y h hy => step.extended.1.trans _ (.inr rfl) _ hy _ h
  let sc := chart E s ts (domDef uni o t i)
  let pc := chart E q tp (domDef uni o t b)
  let tc := chart E w tt (domDef uni o t j)
  have dn : Def₂ E (D01_09b1.Internal.Named A sc pc tc) := by
    intro α x y
    have Dn {β : Type} (f c u : β) : D E (fun v =>
        QuotientName E o t i (v f) (v c) (v u)) :=
      (nameD uni o t (0 : Fin 4) 1 2 3).sub ![.inr i,.inl f,.inl c,.inl u]
    have de : D E (fun v : α → M => ∃ f c, kuratowski E f c (v x) ∧
        QuotientName E o t i f c (v y)) := by
      repeat' first | apply pairD | apply Dn | apply D.ex | apply D.and
    refine de.cong ?_
    intro v
    constructor
    · rintro ⟨f,c,e,n⟩
      obtain ⟨hf,gf,cr⟩ := step.legalNames _ _ _ n
      have ff : graphOn A.B.s (⟨f,hf⟩ : SAt E o t b) A.B.cut := by
        rw [A.parent]
        apply graphInside tp
        rw [cut]; exact gf
      rw [← supp] at cr
      let a : SAt E o t i := ⟨c,ts _ _ cr A.B.support.property⟩
      have mem : A.B.r a A.B.support := by rw [A.supply]; exact cr
      let F : Fn A.B := ⟨⟨f,hf⟩,ff⟩
      let C : A.B.Lg := ⟨a,mem⟩
      exact ⟨F,C,e,(step.names _ _ (step.legalNames _ _ _ n)).unique (names F C) n⟩
    · rintro ⟨f,c,e,h⟩
      exact ⟨_,_,e,h ▸ names f c⟩
  have dc : Def₂ E (D01_09b1.Internal.Coord A sc pc) := by
    intro α x y
    refine ((memC E x k).and (eqD E x y)).cong ?_
    intro v
    constructor
    · rintro ⟨hx,h⟩
      rw [← crit] at hx
      let a : SAt E o t i := ⟨v x,ts _ _ hx A.B.κ.property⟩
      have m : A.B.r a A.B.κ := by rw [A.supply]; exact hx
      exact ⟨⟨a,m⟩,rfl,(coord ⟨a,m⟩).trans h⟩
    · rintro ⟨a,e,h⟩
      rw [← e,← h,← crit]
      exact ⟨(congrArg (fun R => R a.val A.B.κ) A.supply).mp a.property,(coord a).symm⟩
  have left : D01_09b1.Internal.Closed sc := Lists.toChart ts _ H os cs
  have right : D01_09b1.Internal.Closed pc := Lists.toChart tp _ H op cp
  exact Lists.ofChart tt (domDef uni o t j) (s := w) H ot
    (D01_09b1.Internal.activeClosure A Z ms.2.2 mp.2.2 left right nice dn dc)

def Invariant (E : M → M → Prop) (δ : TupleForm 4) (o t z i : M) :=
  Evaluated E o t i ∧ RootTests E δ o t z i ∧ Closed E (Domain E o t i)

theorem invariantD (Z : SetTheory.models E Core.ZFC)
    (inv : StageInvariant.Expected.result.{u}) (uni : InternalEvaluation.Uniform E δ φ μ)
    (o t z : M) : D E (fun v : Unit → M => Invariant E δ o t z (v ())) :=
  (inv E Z uni o t ()).and ((testsD uni o t z ()).and (closedD Z uni o t ()))

theorem rootInvariant (Z : SetTheory.models E Core.ZFC) (uni : InternalEvaluation.Uniform E δ φ μ)
    (ev : Evaluated E o t z) (all : ∀ x, Domain E o t z x) : Invariant E δ o t z z := by
  refine ⟨ev,testsOfEmbedding uni ?_,fun _ _ _ _ _ => all _⟩
  let S := SAt E o t z
  let f : M → S := fun x => ⟨x,all x⟩
  let _ : Nonempty S := ⟨f z⟩
  refine ⟨inferInstance,f,fun x y => (ev.identity z (.inr rfl) x y).trans
    (and_iff_right (all x)),?_,?_⟩
  · intro y
    obtain ⟨p,hp⟩ := (pairingSemantics E).mp
      (Z _ (.inr ((memZF _).mpr (by simp)))) y.val y.val
    exact ⟨p,(hp y.val).mpr (.inl rfl)⟩
  · let _ := Core.interpret E
    let _ := Core.interpret (relOf E S)
    let e : L.Equiv M S :=
      { toFun := f
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_fun' := fun a => nomatch a
        map_rel' := fun _ _ => Iff.rfl }
    intro n p v
    exact (StrongHomClass.realize_formula e p (v := v)).symm


theorem usableStep (Z : SetTheory.models E Core.ZFC) (wf : StageFounded.Expected.result.{u})
    (ho : Omega.leastInductive E o) {S P : Set M}
    (ms : SetTheory.transitiveModel E S Core.ZFC) (cs : Closed E S)
    (leg : Legal E S P o k r g) : Usable E S P o k r g := by
  refine ⟨leg,fun p pk pr => wf E Z o ho S P p k r g leg pk pr
    (ambientComplete Z ho ms.2.1 cs leg pk pr) ⟨ms.1,ms.2.1,?_⟩⟩
  intro ψ h
  apply ms.2.2
  right
  rw [memZF]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> simp

variable {T : L.Theory}

theorem activeStep (Z : SetTheory.models E Core.ZFC)
    (wf : StageFounded.Expected.result.{u}) (uni : InternalEvaluation.Uniform E δ φ μ)
    (sub : T ⊆ Core.ZFC) (laws : Laws E o T) (nice : Nice E o t d) (le : Le E d o)
    (hi : E i d) (succ : Next E i j) (act : Active E t i b k r g)
    (si : Invariant E δ o t z i) (sb : Invariant E δ o t z b) :
    Realizes E o t i j b k r g ∧ Presentation E o t i j b k r g := by
  have H : modelsZF E := fun ψ h => Z ψ (.inr h)
  obtain ⟨bi,legal,_⟩ := activeData nice hi act
  have ms := modelOfEmbedding Z si.1 (embeddingOfTests Z uni si.1 si.2.1)
  have mp := modelOfEmbedding Z sb.1 (embeddingOfTests Z uni sb.1 sb.2.1)
  have frag (S : Set M) (m : SetTheory.transitiveModel E S Core.ZFC) :
      SetTheory.transitiveModel E S T := ⟨m.1,m.2.1,fun ψ h => m.2.2 ψ (sub h)⟩
  have pref := ((indexFacts H nice le).2.2.2.1 i j hi succ).1
  obtain ⟨real,pres⟩ := laws.2.2.2.2.2 t i j b k r g si.1 pref succ act bi
    (frag _ ms) (frag _ mp) (usableStep Z wf nice.1 ms si.2.2 legal)
  exact ⟨real,pres ms mp⟩

omit [Nonempty M] in
theorem parentBefore (bi : Le E b i) (succ : Next E i j) : E b j := (succ b).mpr bi

theorem nodeDef (o t : M) : D E (fun v : Unit → M => Node E o t (v ())) := by
  unfold Node InternalIteration.Zero Next
  repeat' first | apply graphC | apply D.mem | apply memC | apply eqD | apply iffD | apply orD | apply D.neg | apply D.ex | apply D.and | apply D.all

theorem allInvariants (Z : SetTheory.models E Core.ZFC)
    (inv : StageInvariant.Expected.result.{u}) (wf : StageFounded.Expected.result.{u})
    (uni : InternalEvaluation.Uniform E δ φ μ) (sub : T ⊆ Core.ZFC) (laws : Laws E o T)
    (nice : Nice E o t d) (le : Le E d o) (zero : Zero E z) :
    ∀ i, Node E o t i → Invariant E δ o t z i := by
  have H : modelsZF E := fun ψ h => Z ψ (.inr h)
  obtain ⟨td,_,node,next,_⟩ := indexFacts H nice le
  intro j hj
  refine inductionOnNodes H o (omegaOrder E H o nice.1).1
    (fun j => Node E o t j → Invariant E δ o t z j)
    ((nodeDef o t).imp (invariantD Z inv uni o t z)) ?_ j hj.1 hj
  intro j _ ih hj
  rcases hj.2 with h|⟨i,x,succ,v⟩
  · have eq : j = z := (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
      _ _ fun a => iff_of_false (h a) (zero a)
    subst j
    exact rootInvariant Z uni (laws.1 t z zero).1 (laws.1 t z zero).2
  have hi := (nice.2.1.1.1 i).mpr ⟨_,v⟩
  have si := ih i ((succ i).mpr (.inr rfl)) (node i hi)
  have es := embeddingOfTests Z uni si.1 si.2.1
  have ms := modelOfEmbedding Z si.1 es
  rcases nice.2.2 i hi with pad|⟨b,k,r,g,act,bi,_⟩
  · obtain ⟨ext,same,map⟩ := laws.2.2.2.1 t i j si.1 (next i j hi succ).1 succ pad
    obtain ⟨edge,co⟩ := padEdge ms same map
    refine ⟨ext.1,testsOfEmbedding uni (composeRoot H es edge ext.2.1 ext.1 co),?_⟩
    have eq : Domain E o t j = Domain E o t i := funext fun x => propext (same x)
    rw [eq]; exact si.2.2
  have hb : E b d := bi.elim (td _ hi _) (fun h => h.symm ▸ hi)
  have sb := ih b (parentBefore bi succ) (node b hb)
  have ep := embeddingOfTests Z uni sb.1 sb.2.1
  have mp := modelOfEmbedding Z sb.1 ep
  obtain ⟨real,pres⟩ := activeStep Z wf uni sub laws nice le hi succ act si sb
  obtain ⟨edge,co⟩ := presentationEdge mp pres
  have ev := real.extended.1
  have et := composeRoot H ep edge real.extended.2.1 ev co
  refine ⟨ev,testsOfEmbedding uni et,?_⟩
  exact presentationClosed Z uni ms mp (ordinalsOfEmbedding H uni si.1 es)
    (ordinalsOfEmbedding H uni sb.1 ep) (ordinalsOfEmbedding H uni ev et)
    si.2.2 sb.2.2 real pres


namespace Agreement
open FiniteClosure.Local
open PreExtender (Below)
open D01_09b1.Internal (selectGraph)

theorem levels {S : Iteration.Stage.{u}} (Z : SetTheory.models S.r Core.ZFC) {k : S.X}
    (ok : isOrdSet S.r k) : ∃ V, Hierarchy S k V ∧
      ∀ i l, graphValue S.r V i l → transSet S.r l := by
  have H : modelsZF S.r := fun ψ h => Z ψ (.inr h)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  let R := instanceRel S.r r Fin.elim0
  let L := instanceRel S.r q Fin.elim0
  have hh : Core.hierarchy S.r R L := hier S.r H Fin.elim0
  have d : Def₂ S.r L := by
    intro β x y
    refine ⟨_,inferInstance,q,fun i => .inl (i.elim y (fun j => j.elim x Fin.elim0)),?_⟩
    intro v
    unfold L instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|j)
    · rfl
    · rfl
    · exact Fin.elim0 j
  obtain ⟨V,hV,spec⟩ := Codes.restriction H d k (fun i hi => hh.2.2.1 i (ordMember ok hi))
  have level (i l) (e : graphValue S.r V i l) := hh.2.2.2.1 i l ((spec i l).mp e).2
  refine ⟨V,⟨hV,?_⟩,fun i l e => (level i l e).1⟩
  intro i l e x
  obtain ⟨a,ha,_⟩ := hh.1.1 x
  have law := ((level i l e).2.2.2.2.2 x a ha)
  have bound := (hh.1.2 x a ha).2.2.2
  have oi := ordMember ok ((spec _ _).mp e).1
  constructor
  · intro hx
    have ai := law.mp hx
    obtain ⟨y,hy⟩ := (hV.1.1 _).mp (ok.1 _ ((spec _ _).mp e).1 _ ai)
    refine ⟨a,y,ai,hy,fun z hz => ?_⟩
    obtain ⟨b,hb,_⟩ := hh.1.1 z
    exact ((level a y hy).2.2.2.2.2 z b hb).mpr
      ((bound a (hh.1.2 _ _ ha).1).mp (fun _ => id) z hz b hb)
  · rintro ⟨j,y,ji,hy,sub⟩
    have oj := ordMember oi ji
    have aj := (bound j oj).mpr fun z hz b hb => ((level j y hy).2.2.2.2.2 z b hb).mp (sub _ hz)
    apply law.mpr
    rcases (ordinalComparison _ H _ _ (hh.1.2 _ _ ha).1 oj).2.2.2.1.mp aj with h|rfl
    · exact oi.1 _ ji _ h
    · exact ji

theorem smallLevelsInternal {S : Iteration.Stage.{u}} (Z : SetTheory.models S.r Core.ZFC)
    {k V : S.X} (ina : Iteration.Inaccessible S k)
    (C : PreExtender.Coding S.r k) (cg : C.coded) (lv : Hierarchy S k V) :
    ∀ i, S.r i k → ∀ l, graphValue S.r V i l → ∃ d f, S.r d k ∧ ListsSet S l d f := by
  have H : modelsZF S.r := fun ψ h => Z ψ (.inr h)
  have ok := (ordinalRealize S.r (fun _ => k) ()).2.1.mp ina.1
  have basic := FiniteClosure.localOfZFC (S := S) Z k
  have ext := (extensionalitySemantics S.r).mp (H _ ((memZF _).mpr (by simp)))
  have ops := opsOf (S := S) ext basic
  let P := fun i => ∀ l, graphValue S.r V i l → ∃ d f, S.r d k ∧ ListsSet S l d f
  have dp : D S.r (fun v : Unit → S.X => P (v ())) := by
    unfold P
    repeat' first | apply listsSetD | apply graphC | apply memC | apply D.all | apply D.imp | apply D.ex | apply D.and
  refine inductionOnNodes H k ok.1 P dp ?_
  intro i hi ih l hl
  have no := noInjection ops ina (levelIndex ops (packing ops C cg) ina lv i hi l hl ih)
  obtain ⟨d,⟨card,_⟩,_⟩ := cardinalExists S.r H (Z _ (.inl rfl)) l
  obtain ⟨u,v⟩ := sizeInjections H card.2.1
  have dk : S.r d k := by
    by_contra bad
    have sub : setIncl S.r k d := by
      rcases (ordinalComparison _ H d k card.1 ok).1 with m | rfl | m
      · exact (bad m).elim
      · exact fun _ => id
      · exact card.1.1 _ m
    exact no (injectionTrans H (inclusionInjection H sub) v)
  obtain ⟨f,hf,ran,_⟩ := cantorBernstein S.r H d l v u
  exact ⟨d,f,dk,hf,ran⟩

variable {S U : Set M} {R : M → M → Prop}

theorem levelRanks (H : modelsZF E) (hr : isOrdSet E r)
    (sr : r ∈ S) (ts : Core.transitiveClass E S)
    (ds : ∀ {α : Type} (x : α), D E (fun v => v x ∈ S))
    (rank : Rank.ranks E R) (dr : Def₂ E R)
    {s : S.Nonempty} {V : S} (lv : Hierarchy (stage E S s) ⟨r,sr⟩ V) :
    ∀ i, E i r → ∀ l, graphValue E V.val i l → ∀ x, x ∈ S → ∀ b, R x b →
      (E x l ↔ E b i) := by
  let P := fun i => ∀ l, graphValue E V.val i l → ∀ x, x ∈ S → ∀ b, R x b → (E x l ↔ E b i)
  have dp : D E (fun v : Unit → M => P (v ())) := by
    unfold P
    repeat' first | apply graphC | apply ds | apply dr | apply D.mem | apply iffD |
      apply D.all | apply D.imp
  refine inductionOnNodes H r hr.1 P dp ?_
  intro i hi ih l vl x sx b rx
  let I : S := ⟨i,ts _ _ hi sr⟩
  let L : S := ⟨l,valueInside ts V.property vl⟩
  have step := lv.2 I L ((valueAbs ts _ _ _).mpr vl) ⟨x,sx⟩
  have oi := ordMember hr hi
  obtain ⟨ob,_,_,bound⟩ := rank.2 x b rx
  constructor
  · intro xl
    obtain ⟨a,y,ai,vy,xy⟩ := step.mp xl
    have ya := (valueAbs ts _ _ _).mp vy
    have ba := (bound a.val (ordMember oi ai)).mpr (by
      intro z hz u hu
      have sz := ts _ _ hz sx
      exact (ih a.val ai _ ya z sz u hu).mp (xy ⟨z,sz⟩ hz))
    rcases (ordinalComparison E H _ _ ob (ordMember oi ai)).2.2.2.1.mp ba with h|e
    · exact oi.1 _ ai _ h
    · exact e.symm ▸ ai
  · intro bi
    let B : S := ⟨b,ts _ _ (hr.1 _ hi _ bi) sr⟩
    obtain ⟨y,vy⟩ := (lv.1.1.1 B).mp (hr.1 _ hi _ bi)
    refine step.mpr ⟨B,y,bi,vy,?_⟩
    intro z hz
    obtain ⟨a,ha,_⟩ := rank.1 z.val
    exact (ih b bi _ ((valueAbs ts _ _ _).mp vy) z.val z.property a ha).mpr
      ((bound b ob).mp (fun _ => id) z.val hz _ ha)


theorem relationSet (H : modelsZF E) (d : M) (B : M → M → Prop) (db : Def₂ E B) :
    ∃ e, ∀ x y, E x d → E y d → (graphValue E e x y ↔ B x y) := by
  obtain ⟨A,prod,_⟩ := existsProduct E H d d
  let P := fun z => ∃ x y, kuratowski E x y z ∧ B x y
  have dp : D E (fun v : Unit → M => P (v ())) := by
    unfold P
    repeat' first | apply pairD | apply db | apply D.ex | apply D.and
  obtain ⟨e,h⟩ := Cofinal.subsetOfD H A (P := P) dp
  refine ⟨e,fun x y hx hy => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,p⟩
    obtain ⟨_,i,j,q,b⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact b
  · intro b
    obtain ⟨z,p,_⟩ := pairExists E H x y
    exact ⟨z,(h z).mpr ⟨(prod z).mpr ⟨x,hx,y,hy,p⟩,x,y,p,b⟩,p⟩

/-- A bounded binary relation in the supplier has a code on the same
indices in the target. -/
def Relations (E : M → M → Prop) (S U : Set M) (r : M) :=
  ∀ d, E d r → ∀ g, g ∈ S → ∃ h, h ∈ U ∧ ∀ x y, E x d → E y d →
    (graphValue E h x y ↔ graphValue E g x y)

def Traces (E : M → M → Prop) (S U : Set M) (r : M) :=
  ∀ d, E d r → ∀ x, x ∈ U → setIncl E x d → x ∈ S

open private calculate identify from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- Collapse inside U the relation on the indices of an enumeration of
a transitive set. Its evaluation in V is the given enumeration itself. -/
theorem copyEnumeration (H : modelsZF E)
    (ms : SetTheory.transitiveModel E S Core.ZFC)
    (mu : SetTheory.transitiveModel E U Core.ZFC)
    (rel : Relations E S U r) (lt : E d r) (sd : d ∈ S) (ud : d ∈ U)
    {l f : M} (sf : f ∈ S) (gf : graphOn E f d)
    (ran : isRange E f l) (tl : transSet E l) : f ∈ U := by
  let _ : Nonempty S := ⟨⟨d,sd⟩⟩
  let _ : Nonempty U := ⟨⟨d,ud⟩⟩
  have ts := ms.2.1
  have tu := mu.2.1
  have hs : modelsZF (relOf E S) := fun p h => ms.2.2 p (.inr h)
  have hu : modelsZF (relOf E U) := fun p h => mu.2.2 p (.inr h)
  let B := fun i j : S => ∃ x y, graphValue (relOf E S) ⟨f,sf⟩ i x ∧
    graphValue (relOf E S) ⟨f,sf⟩ j y ∧ E x.val y.val
  have db : Def₂ (relOf E S) B := by
    intro α x y
    unfold B
    apply D.ex
    apply D.ex
    apply D.and
    · apply graphC
    apply D.and
    · apply graphC
    exact D.mem _ (some none) none
  obtain ⟨g,hg⟩ := relationSet hs ⟨d,sd⟩ B db
  obtain ⟨e,ue,he⟩ := rel d lt g.val g.property
  let D' : U := ⟨d,ud⟩
  let I := Below (relOf E U) D'
  let m : I → M := fun p => p.val.val
  let n : I → M := fun p => (gf.1.2 _ (show E (m p) d from p.property)).choose
  have val (p : I) : graphValue E f (m p) (n p) := (gf.1.2 _ p.property).choose_spec.1
  have idx (i) (hi : E i d) : ∃ p : I, m p = i := ⟨⟨⟨i,tu _ _ hi ud⟩,hi⟩,rfl⟩
  have range (x) : E x l ↔ ∃ p : I, n p = x := by
    rw [ran]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨p,rfl⟩ := idx i ((gf.1.1 _).mpr ⟨_,hi⟩)
      exact ⟨p,(gf.1.2 _ p.property).unique (val p) hi⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,val p⟩
  have evaluation : CopyCut.Evaluation (relOf E U) D' ⟨e,ue⟩ E l n := by
    refine ⟨?_,range,fun p y hy => (range y).mp (tl _ ((range _).mpr ⟨p,rfl⟩) _ hy)⟩
    intro p q
    let i : S := ⟨m p,ts _ _ p.property sd⟩
    let j : S := ⟨m q,ts _ _ q.property sd⟩
    refine (valueAbs tu _ _ _).trans ((he _ _ p.property q.property).trans
      ((valueAbs ts g i j).symm.trans ((hg i j p.property q.property).trans ?_)))
    constructor
    · rintro ⟨x,y,hx,hy,xy⟩
      rw [(gf.1.2 _ p.property).unique (val p) ((valueAbs ts _ _ _).mp hx),
        (gf.1.2 _ q.property).unique (val q) ((valueAbs ts _ _ _).mp hy)]
      exact xy
    · intro xy
      exact ⟨⟨_,valueInside ts sf (val p)⟩,⟨_,valueInside ts sf (val q)⟩,
        (valueAbs ts _ _ _).mpr (val p),(valueAbs ts _ _ _).mpr (val q),xy⟩
  have L : CopyCut.Collapses (relOf E U) E E Subtype.val id := by
    refine ⟨(extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp))),?_,?_⟩
    · intro x y
      exact ⟨fun h => ⟨⟨y,tu _ _ h x.property⟩,h,rfl⟩,by rintro ⟨w,h,rfl⟩; exact h⟩
    · exact fun _ _ => ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩
  have dn : Def₂ E (fun x y => ∃ p : I, m p = x ∧ n p = y) := by
    intro α x y
    refine (graphC E f x y).cong ?_
    intro v
    constructor
    · intro h
      obtain ⟨p,hp⟩ := idx (v x) ((gf.1.1 _).mpr ⟨_,h⟩)
      rw [← hp] at h
      exact ⟨p,hp,(gf.1.2 _ p.property).unique (val p) h⟩
    · rintro ⟨p,hp,h⟩
      rw [← hp,← h]
      exact val p
  obtain ⟨u,calcU⟩ := calculate H L Subtype.val_injective evaluation dn hu
  have equal := identify H L Subtype.val_injective evaluation dn calcU
  have gu := (Core.Absolute.graphIff tu u D').mp calcU.1
  have eq : f = u.val := by
    apply graphExt H gf gu
    intro x y
    by_cases h : E x d
    · obtain ⟨p,rfl⟩ := idx x h
      obtain ⟨w,hw,_⟩ := calcU.1.1.2 _ p.property
      have ew : n p = w.val := equal p w hw
      have vw : graphValue E u.val (m p) (n p) := ew.symm ▸ (valueAbs tu _ _ _).mp hw
      exact ⟨fun h' => (gf.1.2 _ h).unique (val p) h' ▸ vw,
        fun h' => (gu.1.2 _ h).unique vw h' ▸ val p⟩
    · exact iff_of_false (fun v => h ((gf.1.1 _).mpr ⟨_,v⟩))
        (fun v => h ((gu.1.1 _).mpr ⟨_,v⟩))
  exact eq.symm ▸ u.property


/-- The common enumeration allows a subset in U to be recovered in S from
its characteristic set of indices. This also works for an empty level. -/
theorem recoverSubset (H : modelsZF E)
    (ms : SetTheory.transitiveModel E S Core.ZFC)
    (mu : SetTheory.transitiveModel E U Core.ZFC)
    (traces : Traces E S U r) (lt : E d r) (ud : d ∈ U)
    {l f x : M} (sl : l ∈ S) (sf : f ∈ S) (uf : f ∈ U)
    (gf : graphOn E f d) (ran : isRange E f l)
    (ux : x ∈ U) (sub : setIncl E x l) : x ∈ S := by
  let _ : Nonempty S := ⟨⟨l,sl⟩⟩
  let _ : Nonempty U := ⟨⟨d,ud⟩⟩
  have ts := ms.2.1
  have tu := mu.2.1
  have hs : modelsZF (relOf E S) := fun p h => ms.2.2 p (.inr h)
  have hu : modelsZF (relOf E U) := fun p h => mu.2.2 p (.inr h)
  let P := fun i : U => ∃ y, graphValue (relOf E U) ⟨f,uf⟩ i y ∧ relOf E U y ⟨x,ux⟩
  have dp : D (relOf E U) (fun v : Unit → U => P (v ())) := by
    unfold P
    apply D.ex
    exact (graphC _ _ _ _).and (memC _ _ _)
  obtain ⟨a,ha⟩ := Cofinal.subsetOfD hu ⟨d,ud⟩ (P := P) dp
  have asub : setIncl E a.val d := fun i hi => ((ha ⟨i,tu _ _ hi a.property⟩).mp hi).1
  have sa := traces d lt a.val a.property asub
  let Q := fun y : S => ∃ i, relOf E S i ⟨a.val,sa⟩ ∧ graphValue (relOf E S) ⟨f,sf⟩ i y
  have dq : D (relOf E S) (fun v : Unit → S => Q (v ())) := by
    unfold Q
    apply D.ex
    exact (memC _ _ _).and (graphC _ _ _ _)
  obtain ⟨b,hb⟩ := Cofinal.subsetOfD hs ⟨l,sl⟩ (P := Q) dq
  have eq : x = b.val := by
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro y
    constructor
    · intro yx
      have yl := sub y yx
      obtain ⟨i,hi⟩ := (ran y).mp yl
      have id := (gf.1.1 _).mpr ⟨_,hi⟩
      have ia : E i a.val := (ha ⟨i,tu _ _ id ud⟩).mpr
        ⟨id,⟨y,tu _ _ yx ux⟩,(valueAbs tu _ _ _).mpr hi,yx⟩
      exact (hb ⟨y,ts _ _ yl sl⟩).mpr ⟨yl,⟨i,ts _ _ ia sa⟩,ia,(valueAbs ts _ _ _).mpr hi⟩
    · intro h
      obtain ⟨_,i,ia,hi⟩ := (hb ⟨y,ts _ _ h b.property⟩).mp h
      obtain ⟨id,w,hw,wx⟩ := (ha ⟨i.val,tu _ _ ia a.property⟩).mp ia
      have e : w.val = y := (gf.1.2 _ id).unique ((valueAbs tu _ _ _).mp hw)
        ((valueAbs ts _ _ _).mp hi)
      exact e ▸ wx
  exact eq.symm ▸ b.property

/-- Enumerate each supplier level by an ordinal below the support. The
enumeration itself is common, because its membership diagram is common. -/
theorem commonLevels (H : modelsZF E)
    (ms : SetTheory.transitiveModel E S Core.ZFC)
    (mu : SetTheory.transitiveModel E U Core.ZFC)
    (ds : ∀ {α : Type} (x : α), D E (fun v => v x ∈ S))
    (ou : ∀ x, isOrdSet E x → x ∈ U)
    (rel : Relations E S U r) (hr : isOrdSet E r) (sr : r ∈ S)
    {s : S.Nonempty} (ina : Iteration.Inaccessible (stage E S s) ⟨r,sr⟩)
    (C : PreExtender.Coding (relOf E S) ⟨r,sr⟩) (cg : C.coded)
    (rank : Rank.ranks E R) (dr : Def₂ E R) (i : M) (ir : E i r) :
    ∃ l d f, l ∈ S ∧ E d r ∧ f ∈ S ∧ f ∈ U ∧ graphOn E f d ∧ isRange E f l ∧
      ∀ x, x ∈ S → ∀ b, R x b → (E x l ↔ E b i) := by
  let N := stage E S s
  have zs : SetTheory.models N.r Core.ZFC := ms.2.2
  have ts := ms.2.1
  have ok : isOrdSet N.r ⟨r,sr⟩ :=
    (ordinalRealize N.r (fun _ => (⟨r,sr⟩ : S)) ()).2.1.mp ina.1
  obtain ⟨V,lv,trans⟩ := levels (S := N) zs ok
  let I : S := ⟨i,ts _ _ ir sr⟩
  obtain ⟨l,hl⟩ := (lv.1.1.1 I).mp ir
  obtain ⟨d,f,lt,gf,hf⟩ := smallLevelsInternal (S := N) zs ina C cg lv I ir l hl
  have g := (Core.Absolute.graphIff ts f d).mp gf
  have ran : isRange E f.val l.val := by
    intro x
    constructor
    · intro h
      obtain ⟨a,v⟩ := (hf ⟨x,ts _ _ h l.property⟩).mp h
      exact ⟨_,(valueAbs ts _ _ _).mp v⟩
    · rintro ⟨a,v⟩
      have ad := (g.1.1 _).mpr ⟨_,v⟩
      exact (hf ⟨x,valueInside ts f.property v⟩).mpr
        ⟨⟨a,ts _ _ ad d.property⟩,(valueAbs ts _ _ _).mpr v⟩
  have tl := (Core.Absolute.transIff ts l).mp (trans I l hl)
  have uf := copyEnumeration H ms mu rel lt d.property (ou _ (ordMember hr lt))
    f.property g ran tl
  exact ⟨l.val,d.val,f.val,l.property,lt,f.property,uf,g,ran,
    levelRanks H hr sr ts ds rank dr (s := s) lv i ir _ ((valueAbs ts _ _ _).mp hl)⟩

theorem ofRelations (H : modelsZF E)
    (ms : SetTheory.transitiveModel E S Core.ZFC)
    (mu : SetTheory.transitiveModel E U Core.ZFC)
    (ds : ∀ {α : Type} (x : α), D E (fun v => v x ∈ S))
    (du : ∀ {α : Type} (x : α), D E (fun v => v x ∈ U))
    (ou : ∀ x, isOrdSet E x → x ∈ U)
    (rel : Relations E S U r) (traces : Traces E S U r)
    (hr : isOrdSet E r) (sr : r ∈ S) (lim : ∀ x, E x r → ∃ y, E y r ∧ E x y)
    {s : S.Nonempty} (ina : Iteration.Inaccessible (stage E S s) ⟨r,sr⟩)
    (C : PreExtender.Coding (relOf E S) ⟨r,sr⟩) (cg : C.coded) :
    AgreeBelow E S U r := by
  intro R rank dr
  have levels := commonLevels H ms mu ds ou rel hr sr ina C cg rank dr
  have back : ∀ i, E i r → ∀ x, R x i → x ∈ U → x ∈ S := by
    let P := fun i => ∀ x, R x i → x ∈ U → x ∈ S
    have dp : D E (fun v : Unit → M => P (v ())) := by
      unfold P
      repeat' first | apply dr | apply ds | apply du | apply D.all | apply D.imp
    refine inductionOnNodes H r hr.1 P dp ?_
    intro i hi ih x rx ux
    obtain ⟨l,d,f,sl,lt,sf,uf,gf,ran,rankL⟩ := levels i hi
    refine recoverSubset H ms mu traces lt (ou _ (ordMember hr lt)) sl sf uf gf ran ux ?_
    intro y yx
    obtain ⟨b,hb,_⟩ := rank.1 y
    have bi := ((rank.2 _ _ rx).2.1 b).mpr ⟨y,yx,b,hb,.inr rfl⟩
    exact (rankL y (ih b bi y hb (mu.2.1 _ _ yx ux)) b hb).mpr bi
  intro x i rx hi
  refine ⟨fun sx => ?_,back i hi x rx⟩
  obtain ⟨j,hj,ij⟩ := lim _ hi
  obtain ⟨l,d,f,_,_,_,uf,_,ran,rankL⟩ := levels j hj
  obtain ⟨a,v⟩ := (ran _).mp ((rankL x sx i rx).mpr ij)
  exact valueInside mu.2.1 uf v


open private seedTest extractColumn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

section
variable {P : Set M} {s : S.Nonempty} {p : P.Nonempty} {w : U.Nonempty}
    (A : Iteration.Active (stage E S s) (stage E P p) (stage E U w))
    (ms : SetTheory.transitiveModel E S Core.ZFC)
    (I : Fn A.B) (hi : ∀ i, value I i = ground i)
    (fixed : ∀ a, (seed A I a).val = a.val.val)

omit [Nonempty M] in
theorem supportMem (a : A.B.Lg) : E a.val.val A.B.support.val :=
  (congrArg (fun R => R a.val A.B.support) A.supply).mp a.property

include ms in
omit [Nonempty M] in
theorem coordinate (i : M) (l : E i A.B.support.val) :
    ∃ a : A.B.Lg, a.val.val = i := by
  let a : S := ⟨i,ms.2.1 _ _ l A.B.support.property⟩
  have e : A.B.r a A.B.support := by rw [A.supply]; exact l
  exact ⟨⟨a,e⟩,rfl⟩

include hi fixed ms in
omit [Nonempty M] in
theorem relationsOfSeeds (mu : SetTheory.transitiveModel E U Core.ZFC) (nice : A.Nice) :
    Relations E S U A.B.support.val := by
  intro d hd g sg
  obtain ⟨a,rfl⟩ := coordinate A ms d hd
  obtain ⟨B,dB,hB⟩ := D01_09b1.Internal.transferRelation A I hi nice ms.2.2 a ⟨g,sg⟩
  have hu : modelsZF (stage E U w).r := fun ψ h => mu.2.2 ψ (.inr h)
  obtain ⟨h,hh⟩ := relationSet hu (seed A I a) B dB
  have ord := (ordinalRealize _ (fun _ => A.B.support) ()).2.1.mp nice.1.1
  refine ⟨h.val,h.property,?_⟩
  intro x y hx hy
  obtain ⟨i,rfl⟩ := coordinate A ms x (show E x A.B.support.val from
    ord.1 _ hd ⟨x,ms.2.1 _ _ hx a.val.property⟩ hx)
  obtain ⟨j,rfl⟩ := coordinate A ms y (show E y A.B.support.val from
    ord.1 _ hd ⟨y,ms.2.1 _ _ hy a.val.property⟩ hy)
  have lift (l : A.B.Lg) (e : E l.val.val a.val.val) :
      (stage E U w).r (seed A I l) (seed A I a) := by
    change E (seed A I l).val (seed A I a).val
    rwa [fixed,fixed]
  have gv := (valueAbs mu.2.1 h (seed A I i) (seed A I j)).symm
  rw [fixed,fixed] at gv
  refine gv.trans ((hh _ _ (lift _ hx) (lift _ hy)).trans
    ((hB _ _).trans (Iff.trans ?_ (valueAbs ms.2.1 ⟨g,sg⟩ i.val j.val))))
  constructor
  · rintro ⟨l,m,_,_,v,e,u⟩
    rw [(seedFacts A I hi).1 e,(seedFacts A I hi).1 u]
    exact v
  · exact fun v => ⟨i,j,hx,hy,v,rfl,rfl⟩

/- The column test for an arbitrary target representative yields a supplier
set whose members are exactly the ordinals in that representative below the
support. Only the restriction of the target set is taken here. -/
include hi fixed ms in
theorem tracesOfSeeds (H : modelsZF E) (hr : isOrdSet E A.B.support.val) :
    Traces E S U A.B.support.val := by
  intro d lt y uy sub
  obtain ⟨⟨_,⟨f,b⟩,rfl⟩,hy⟩ := A.repr.surjective ⟨y,uy⟩
  change A.repr (name A.F A.rank (f,b)) = ⟨y,uy⟩ at hy
  obtain ⟨_,X,hx,_⟩ := mapsAll A.fragment A.F (Core.mem (0 : Fin 2) 1) ![I,f]
  have col (i j : A.B.K) : A.B.s (ground i) (value f j) ↔ A.B.small.pair i j ∈ X.val := by
    rw [← hi]
    exact hx ![i,j]
  obtain ⟨x,small,extract⟩ := extractColumn A
    (FiniteClosure.localOfZFC (S := stage E S s) ms.2.2 _) X b
  have test (a : A.B.Lg) : E a.val.val y ↔ E a.val.val x.val := by
    have iso := A.iso (Core.mem (0 : Fin 2) 1)
      ![name A.F A.rank (I,a),name A.F A.rank (f,b)]
    have h : E (seed A I a).val (A.repr (name A.F A.rank (f,b))).val ↔ E a.val.val x.val :=
      iso.symm.trans ((member A.fragment _ _ _ _).trans
        ((seedTest A.F I f hi X col a b).trans (extract a).symm))
    rw [fixed,hy] at h
    exact h
  have eq : y = x.val := by
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro z
    constructor
    · intro hz
      obtain ⟨a,rfl⟩ := coordinate A ms z (hr.1 _ lt _ (sub _ hz))
      exact (test a).mp hz
    · intro hz
      obtain ⟨a,rfl⟩ := coordinate A ms z (small ⟨z,ms.2.1 _ _ hz x.property⟩ hz)
      exact (test a).mpr hz
  exact eq.symm ▸ x.property
end


theorem activeAgreement (H : modelsZF E) (uni : InternalEvaluation.Uniform E δ φ μ)
    (ms : SetTheory.transitiveModel E (Domain E o t i) Core.ZFC)
    (mp : SetTheory.transitiveModel E (Domain E o t b) Core.ZFC)
    (mu : SetTheory.transitiveModel E (Domain E o t j) Core.ZFC)
    (ou : ∀ x, isOrdSet E x → Domain E o t j x)
    (succ : Next E i j) (hr : isOrdSet E r) (lim : ∀ x, E x r → ∃ y, E y r ∧ E x y)
    (step : Realizes E o t i j b k r g) (pres : Presentation E o t i j b k r g) :
    AgreeBelow E (Domain E o t i) (Domain E o t j) r := by
  have idNames := identitySeeds H uni step pres succ hr ms.2.1 mp.2.1
  obtain ⟨s,q,w,A,nice,crit,cut,supp,_,coord,names,_⟩ := pres
  subst r
  obtain ⟨I,hi⟩ := SeedOrdinal.identityFn A.fragment
  have gi : graphOn E I.val.val k := by
    rw [← cut]
    apply (Core.Absolute.graphIff mp.2.1 I.val A.B.cut).mp
    have h := I.property
    exact (congrArg (fun R => graphOn R I.val A.B.cut) A.parent).mp h
  have idI (x) (hx : E x k) : graphValue E I.val.val x x := by
    rw [← crit] at hx
    let u : SAt E o t i := ⟨x,ms.2.1 _ _ hx A.B.κ.property⟩
    have hu : A.B.r u A.B.κ := by rw [A.supply]; exact hx
    let l : A.B.K := ⟨u,hu⟩
    have v := readVal I l
    rw [hi] at v
    have v := (congrArg (fun R => graphValue R I.val (ground l) (ground l)) A.parent).mp v
    have e : (ground (B := A.B) l).val = x := coord l
    have h := (valueAbs mp.2.1 _ _ _).mp v
    rw [e] at h
    exact h
  have fixed (a : A.B.Lg) : (seed A I a).val = a.val.val := by
    have va := idNames _ I.val.property gi idI _ (supportMem A a)
    exact step.extended.1.functional i ((succ i).mpr (.inr rfl)) _ _ _ _ (names I a) va
  have cd : ∃ C : PreExtender.Coding (relOf E (SAt E o t i)) A.B.support, C.coded := by
    change ∃ C : PreExtender.Coding (stage E (SAt E o t i) s).r A.B.support, C.coded
    rw [← A.supply]
    exact ⟨A.B.large,A.B.ambientCode⟩
  obtain ⟨C,cg⟩ := cd
  exact ofRelations H ms mu (domDef uni o t i) (domDef uni o t j) ou
    (relationsOfSeeds A ms I hi fixed mu nice) (tracesOfSeeds A ms I hi fixed H hr)
    hr A.B.support.property lim (s := s) nice.1 C cg
end Agreement

/-- Specialize agreement to the whole ambient cumulative hierarchy level at
`r`. The ambient ZF axioms supply the rank relation and the level itself. -/
theorem AgreeBelow.level {S P : Set M} (h : AgreeBelow E S P r) (H : modelsZF E)
    (hr : isOrdSet E r) :
    ∃ R V, Core.hierarchy E R V ∧ Def₂ E R ∧
      ∃ L, V r L ∧ ∀ x, E x L → (x ∈ S ↔ x ∈ P) := by
  obtain ⟨R,V,hh,dr⟩ := ExtenderTruth.Codes.hierarchyExists H
  obtain ⟨L,hL,_⟩ := hh.2.2.1 r hr
  refine ⟨R,V,hh,dr,L,hL,fun x hx => ?_⟩
  obtain ⟨b,hb,_⟩ := hh.1.1 x
  exact h R hh.1 dr x b hb (((hh.2.2.2.1 r L hL).2.2.2.2.2 x b hb).mp hx)

open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

theorem linkIndex (H : modelsZF E) (nice : Nice E o t d)
    (hj : Node E o t j) (succ : Next E i j) : E i d := by
  have ij := (succ i).mpr (.inr rfl)
  obtain ⟨tr,nat⟩ := omegaOrder E H o nice.1
  rcases hj.2 with zero | ⟨m,x,s,v⟩
  · exact (zero _ ij).elim
  have md := (nice.2.1.1.1 m).mpr ⟨x,v⟩
  rcases (s i).mp ij with im|rfl
  · rcases (succ m).mp ((s m).mpr (.inr rfl)) with mi|rfl
    · exact (noSelf H i ((nat i (tr j hj.1 i ij)).1 m mi i im)).elim
    · exact md
  · exact md

/-- The four premises are the pending upstream interfaces. The root tests
make full ZFC available *before* invoking the presentation clause at a step. -/
theorem stages_conditional
    (evaluate : InternalEvaluation.Expected.evaluate.{u})
    (elementarity : StageElementarity.Expected.result.{u})
    (founded : StageFounded.Expected.result.{u})
    (invariant : StageInvariant.Expected.result.{u}) : Expected.stages.{u} := by
  obtain ⟨δ,φ,μ,T,sub,eval⟩ := evaluate
  intro M _ E Z o ho t d le nice
  obtain ⟨uni,atOmega⟩ := eval E Z
  have laws := atOmega o ho
  have H : modelsZF E := fun ψ h => Z ψ (.inr h)
  obtain ⟨z,_,hz⟩ := ho.1.1
  have all := allInvariants Z invariant founded uni sub laws nice le hz
  have ev (i) (n : Node E o t i) := (all i n).1
  have emb (i) (n : Node E o t i) := embeddingOfTests Z uni (ev i n) (all i n).2.1
  have models (i) (n : Node E o t i) := modelOfEmbedding Z (ev i n) (emb i n)
  have ord (i) (n : Node E o t i) := ordinalsOfEmbedding H uni (ev i n) (emb i n)
  have cl (i) (n : Node E o t i) := (all i n).2.2
  obtain ⟨td,_,node,next,_⟩ := indexFacts H nice le
  have parent {i b k r g} (hi : E i d) (a : Active E t i b k r g) : Node E o t b := by
    rcases (activeData nice hi a).1 with lt|rfl
    · exact node b (td i hi b lt)
    · exact node b hi
  have use {i j b k r g} (hi : E i d) (s : Next E i j) (a : Active E t i b k r g) :=
    activeStep Z founded uni sub laws nice le hi s a (all i (node _ hi)) (all b (parent hi a))
  have links (b j) (n : Node E o t j) (link : Link E t b j) :
      Ancestor E o t b j ∧ StageElementarity.Elementary E o t b j := by
    obtain ⟨i,s,step⟩ := link
    have hi := linkIndex H nice n s
    rcases step with ⟨pad,rfl⟩|⟨k,r,g,act⟩
    · obtain ⟨ext,same,map⟩ := laws.2.2.2.1 t _ j (ev _ (node _ hi)) (next _ _ hi s).1 s pad
      exact ⟨ext.2.1,(padEdge (models _ (node _ hi)) same map).1⟩
    · obtain ⟨real,pres⟩ := use hi s act
      exact ⟨real.extended.2.1,(presentationEdge (models b (parent hi act)) pres).1⟩
  have elem := elementarity E Z o ho δ φ μ uni t d le nice ev models links
  refine assemble Z uni sub laws nice le ev models ord cl elem ?_ ?_
  · intro i b k r g hi a
    exact (usableStep Z founded ho (models _ (node i hi)) (cl _ (node i hi))
      (activeData nice hi a).2.1).2
  · intro i j b k r g hi s a
    have nj := (next i j hi s).2
    obtain ⟨real,pres⟩ := use hi s a
    obtain ⟨hr,lim⟩ := supportLimit H ho (activeData nice hi a).2.1
    exact Agreement.activeAgreement H uni (models i (node _ hi)) (models b (parent hi a))
      (models j nj) (ord j nj) s hr lim real pres

end PC2D1.FND06.InternalStages

universe v8_closure_83b7fb23b34ab30f_u0
theorem _root_.«PC2D1».«FND06».«InternalStages».«stages» : _root_.«PC2D1».«FND06».«InternalStages».«Expected».«stages».{v8_closure_83b7fb23b34ab30f_u0} :=
  @_root_.«PC2D1».«FND06».«InternalStages».«stages_conditional».{v8_closure_83b7fb23b34ab30f_u0} (@_root_.«PC2D1».«FND06».«InternalEvaluation».«evaluate».{v8_closure_83b7fb23b34ab30f_u0}) (@_root_.«PC2D1».«FND06».«StageElementarity».«result».{v8_closure_83b7fb23b34ab30f_u0}) (@_root_.«PC2D1».«FND06».«StageFounded».«result».{v8_closure_83b7fb23b34ab30f_u0}) (@_root_.«PC2D1».«FND06».«StageInvariant».«result».{v8_closure_83b7fb23b34ab30f_u0})
