import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
import Batteries.Tactic.OpenPrivate

universe u
open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
open private internalGeneric from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open CoverProof
open private compF compReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
namespace PC2D1.FND06.BorelForcing

variable {W : Set ZFSet.{u}} [Nonempty W] {o a : W} {I : Ideal} {B : Data W}
  {G : ZFSet.{u}}

theorem preservesFirst
    (h : forcing W B.P.val B.R.val B.one.val)
    (pos : Core.Forcing.isForcing (rel W) B.P B.R B.one)
    (cc : Core.Forcing.ccc (rel W) B.P B.R)
    (ho : leastInductive (rel W) o)
    (g : generic W B.P.val B.R.val G) : Preserves W o B G := by
  obtain ⟨model,sub,hG,_⟩ := Forcing.preservation _ _ _ _ _ h g
  refine ⟨model,sub,hG,?_⟩
  let U := extension W B.P.val G
  let inc : W → U := fun t => ⟨t.val,sub t.property⟩
  let : Nonempty U := ⟨inc o⟩
  obtain ⟨tr,Z⟩ := groundZF W h.1
  obtain ⟨C,N,hC,all⟩ := Antichains.groundResults.{u}
  obtain ⟨law,_,_,_,_,_,_,first,_⟩ := all W h.1
  have chk := (namesAgree (rel W) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) Z N law).2.1
  obtain ⟨p,hp⟩ := (internalGeneric (P := B.P) (R := B.R) h g).1.2.1
  have sound (t ct : W) (ht : Names.check (rel W) N B.one t ct)
      (φ : TupleForm 3)
      (f : Specs.JointFoundations.FND02.Decisions.forced (rel W) C φ B.P B.R ct ct ct p) :
      Core.truth (rel U) φ ![inc t,inc t,inc t] := by
    have c := (chk _ _ _).mp ht
    have n := ForceAtomic.evaluations.1 _ _ h.2.2.2.2.1 _ _ c
    have v := (ForceAtomic.evaluations.2.2.1 _ _ _ _ h.2.2.2 g.1).1 _ _ c
    apply (ForceTruth.truth W B.P B.R _ _ h g C hC φ ![ct,ct,ct] ![inc t,inc t,inc t]
      (by intro i; fin_cases i <;> exact ⟨(API.nameLaws.1 _ _).mp n,v⟩)).mpr
    exact ⟨p,hp,f⟩
  intro k hk wk small
  obtain ⟨ck,hck,_⟩ := (law.2.2.1 B.one).1 k
  obtain ⟨yes,no⟩ := first _ _ _ p o k ck pos cc (g.1.1 _ hp) ho hk wk small hck
  refine ⟨inc k,rfl,(sizeRealize (rel U) ![inc k,inc k,inc k] 1 1).2.2.1.mp
    (sound k ck hck _ yes),?_⟩
  intro t tk wt ht
  let b : W := ⟨t.val,tr _ _ tk k.property⟩
  obtain ⟨cb,hcb,_⟩ := (law.2.2.1 B.one).1 b
  have ng := sound b cb hcb _ (no b cb tk wt hcb)
  let _ := Core.interpret (rel U)
  exact (Formula.realize_not.mp ng) ((sizeRealize (rel U) ![t,t,t] 1 1).2.2.1.mpr ht)

/-- A generic meets a member of every ground join that it contains. -/
theorem genericJoin (h : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation (rel W) o a I B) (joins : HasJoins (rel W) B)
    (g : generic W B.P.val B.R.val G) (A j : W) (sub : incl (rel W) A B.B)
    (hj : Join (rel W) B A j) : j.val ∈ G ↔ ∃ p : W, rel W p A ∧ p.val ∈ G := by
  obtain ⟨po,_,low,positive,ord,_⟩ := pres
  have gen := internalGeneric (P := B.P) (R := B.R) h g
  have up (s p : W) (hs : s.val ∈ G) (hp : rel W p B.B) (sp : graphValue (rel W) B.T s p) :
      p.val ∈ G := by
    have hs' := gen.1.1 s hs
    obtain ⟨sb,ne⟩ := (positive s).mp hs'
    have pp : rel W p B.P := (positive p).mpr ⟨hp,fun e =>
      ne ((po.1.2 s p sb hp sp (e.symm ▸ low s sb)).trans e)⟩
    exact gen.1.2.2.1 s hs p pp ((ord s p hs' pp).mpr sp)
  refine ⟨?_,fun ⟨p,hp,pg⟩ => up p j pg hj.1 (hj.2.1 p hp)⟩
  intro jg
  obtain ⟨k,hk,d⟩ := joins A sub
  have eq := po.1.2 j k hj.1 hk.1 (hj.2.2 k hk.1 hk.2.1) (hk.2.2 j hj.1 hj.2.1)
  subst k
  let test := fun s => Core.Forcing.incompatible (rel W) B.P B.R s j ∨
    ∃ p, rel W p A ∧ graphValue (rel W) B.T s p
  obtain ⟨D,hD⟩ := cut (groundZF W h.1).2 B.P test (k := 5)
    ((compF (some 0) (some 1) none (some 2)).not ⊔
      Core.bex (some 3) (Core.eval (some (some 4)) (some none) none))
    ![B.P,B.R,j,A,B.T] (by
      intro x
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Formula.realize_sup,Formula.realize_not,compReal,
        Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  have denseD : Core.Forcing.dense (rel W) B.P B.R D := by
    refine ⟨fun s hs => ((hD s).mp hs).1,?_⟩
    intro q hq
    have pre := (preorder W B.P B.R _ h).2.2
    by_cases c : Core.Forcing.compatible (rel W) B.P B.R q j
    · obtain ⟨r,hr,rq,rj⟩ := c
      obtain ⟨p,hp,s,hs,sr,sp⟩ := d r hr ((ord r j hr (gen.1.1 j jg)).mp rj)
      exact ⟨s,(hD s).mpr ⟨hs,.inr ⟨p,hp,sp⟩⟩,pre.2 s r q hs hr hq
        ((ord s r hs hr).mpr sr) rq⟩
    exact ⟨q,(hD q).mpr ⟨hq,.inl c⟩,pre.1 q hq⟩
  obtain ⟨s,sg,sd⟩ := gen.2 D denseD
  obtain ⟨r,rg,rs,rj⟩ := gen.1.2.2.2 s sg j jg
  obtain ⟨p,hp,sp⟩ := ((hD s).mp sd).2.resolve_left (fun no =>
    no ⟨r,gen.1.1 r rg,rs,rj⟩)
  exact ⟨p,hp,up s p sg (sub _ hp) sp⟩

open private selectDense choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The positive refinements of a family. -/
def Refines {M : Type u} (E : M → M → Prop) (D : Data M) (A s : M) :=
  ∃ p, E p A ∧ graphValue E D.T s p

private theorem refinementSet (Z : modelsZF (rel W)) (D : Data W) (A X : W) :
    ∃ F, ∀ q, rel W q F ↔ rel W q X ∧ Refines (rel W) D A q := by
  apply cut Z X _ (k := 2) (Core.bex (some 0)
    (Core.eval (some (some 1)) (some none) none)) ![A,D.T]
  intro q
  let _ := Core.interpret (rel W)
  simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
  rfl

theorem refinementAntichain (h : ground W) (pres : Presentation (rel W) o a I B)
    (A : W) (sub : incl (rel W) A B.B) :
    ∃ K, Core.Forcing.antichain (rel W) B.P B.R K ∧
      (∀ s, rel W s K → Refines (rel W) B A s) ∧
      ∀ s, rel W s B.P → Refines (rel W) B A s →
        ∃ t, rel W t K ∧ Core.Forcing.compatible (rel W) B.P B.R s t := by
  have Z := (groundZF W h).2
  obtain ⟨po,_,_,pos,ord,fp,_⟩ := pres
  obtain ⟨F,hF⟩ := refinementSet Z B A B.P
  let test := fun q => rel W q F ∨
    ¬ ∃ s, rel W s F ∧ graphValue (rel W) B.R s q
  obtain ⟨D,hD⟩ := cut Z B.P test (k := 2)
    (Core.mem none (some 0) ⊔ (Core.bex (some 0)
      (Core.eval (some (some 1)) none (some none))).not) ![F,B.R] (by
      intro q
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,Formula.realize_sup,
        Formula.realize_not,memReal,realEval,Option.elim]
      rfl)
  have denseD : Core.Forcing.denseBelow (rel W) B.P B.R D B.one := by
    refine ⟨fun q hq => ((hD q).mp hq).1,fp.2.1,?_⟩
    intro s hs _
    by_cases c : ∃ t, rel W t F ∧ graphValue (rel W) B.R t s
    · obtain ⟨t,ht,ts⟩ := c
      exact ⟨t,(hD t).mpr ⟨((hF t).mp ht).1,.inl ht⟩,ts⟩
    exact ⟨s,(hD s).mpr ⟨hs,.inr c⟩,fp.1.1.2.2.1 s hs⟩
  obtain ⟨L,ld,ant,pre⟩ := selectDense Z (choiceGround h) fp.1.1 denseD
  obtain ⟨K,hK⟩ := refinementSet Z B A L
  have kl : incl (rel W) K L := fun s hs => ((hK s).mp hs).1
  refine ⟨K,⟨fun s hs => ant.1 s (kl s hs),fun s t hs ht =>
    ant.2 s t (kl s hs) (kl t ht)⟩,fun s hs => ((hK s).mp hs).2,?_⟩
  rintro s hs ⟨p,hp,sp⟩
  obtain ⟨t,ht,r,hr,rs,rt⟩ := pre.2.2 s hs (fp.2.2 _ hs)
  have pb := sub p hp
  have rp := po.1.1.2.2.2 r s p ((pos r).mp hr).1 ((pos s).mp hs).1 pb
    ((ord r s hr hs).mp rs) sp
  have tf := ((hD t).mp (ld t ht)).2.resolve_right fun no =>
    no ⟨r,(hF r).mpr ⟨hr,p,hp,rp⟩,rt⟩
  exact ⟨t,(hK t).mpr ⟨ht,((hF t).mp tf).2⟩,r,hr,rs,rt⟩


/-- Reducing completeness to countable unions and separation of inequivalent classes. -/
theorem arbitraryJoin (h : ground W) (pres : Presentation (rel W) o a I B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R)
    (sep : ∀ p q, rel W p B.B → rel W q B.B → ¬ graphValue (rel W) B.T p q →
      ∃ s, rel W s B.P ∧ graphValue (rel W) B.T s p ∧
        ∀ t, rel W t B.P → graphValue (rel W) B.T t s → ¬ graphValue (rel W) B.T t q)
    (count : ∀ K, incl (rel W) K B.P → Core.Forcing.atMostCountable (rel W) K →
      ∃ j, PredenseJoin (rel W) B K j) (A : W) (sub : incl (rel W) A B.B) :
    ∃ j, PredenseJoin (rel W) B A j := by
  obtain ⟨K,ant,ref,denseK⟩ := refinementAntichain h pres A sub
  obtain ⟨j,hj,pre⟩ := count K ant.1 (cc _ ant)
  obtain ⟨po,_,_,pos,ord,_⟩ := pres
  have toB := fun s hs => ((pos s).mp hs).1
  have trans := po.1.1.2.2.2
  refine ⟨j,⟨hj.1,?_,?_⟩,?_⟩
  · intro p hp
    by_contra bad
    obtain ⟨s,hs,sp,no⟩ := sep p j (sub _ hp) hj.1 bad
    obtain ⟨t,ht,r,hr,rs,rt⟩ := denseK s hs ⟨p,hp,sp⟩
    have tp := ant.1 t ht
    exact no r hr ((ord r s hr hs).mp rs) (trans r t j (toB r hr) (toB t tp) hj.1
      ((ord r t hr tp).mp rt) (hj.2.1 t ht))
  · intro q hq upper
    apply hj.2.2 q hq
    intro t ht
    obtain ⟨p,hp,tp⟩ := ref t ht
    exact trans t p q (toB t (ant.1 t ht)) (sub _ hp) hq tp (upper p hp)
  intro r hr rj
  obtain ⟨t,ht,s,hs,sr,st⟩ := pre r hr rj
  obtain ⟨p,hp,tp⟩ := ref t ht
  exact ⟨p,hp,s,hs,sr,trans s t p (toB s hs) (toB t (ant.1 t ht)) (sub _ hp) st tp⟩

open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open GroundCodes.Category
open private digitPrefix from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open Core.Absolute

/-- All finite prefixes of an ambient real are in the ground, so its graph
is the union of the words whose cylinder classes belong to the filter. -/
theorem recoverReal (h : ground W) (ho : leastInductive (rel W) o)
    (cyl : Cylinders (rel W) o a I B) {x : ZFSet.{u}}
    (hx : finiteSeq Vmem a.val o.val x) (read : Reads W o a B G x) (z : ZFSet.{u}) :
    z ∈ x ↔ ∃ s p : W, Cylinder (rel W) o a B s p ∧ p.val ∈ G ∧ z ∈ s.val := by
  refine ⟨?_,fun ⟨s,p,c,hp,hz⟩ => (read.2 s p c).mp hp hz⟩
  intro hz
  have Z : modelsZF Vmem.{u} := ambient
  obtain ⟨tr,H⟩ := groundZF W h
  have d : Down Vmem W := tr
  have hw := omegaUp Z d ho (fun n hn => ((omegaOrder _ H o ho).2 n hn).2.2.1)
  obtain ⟨i,hi,b,k⟩ := hx.1.2 z hz
  obtain ⟨s,hs,sx,t,ht,l⟩ := digitPrefix Z hw hx hi
    (show graphValue Vmem x i b from ⟨z,hz,k⟩)
  let r : W := ⟨s,wordMem Z d H ho (a := a) hs⟩
  obtain ⟨p,_,c⟩ := cyl.1 r ((wordIff d o a r).mpr hs)
  exact ⟨r,p,c,(read.2 r p c).mpr (fun {_} e => sx _ e),
    (pairExists Vmem Z _ _).unique l k ▸ ht⟩

theorem recoverFilter (h : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation (rel W) o a I B) (g : generic W B.P.val B.R.val G)
    {x : ZFSet.{u}} (read : Reads W o a B G x) (z : ZFSet.{u}) :
    z ∈ G ↔ ∃ p : W, p.val = z ∧ ∃ c, Represents (rel W) o a B c p ∧
      Holds Vmem o.val (liftCode c) x := by
  refine ⟨?_,fun ⟨p,e,c,r,t⟩ => e ▸ (read.1 c p r).mpr t⟩
  intro hz
  let p : W := ⟨z,(groundZF W h.1).1 _ _ (g.1.1 z hz) B.P.property⟩
  obtain ⟨_,_,_,pos,_,_,_,_,range,onto,_⟩ := pres
  obtain ⟨b,hb⟩ := onto p ((pos p).mp (g.1.1 z hz)).1
  obtain ⟨c,hc⟩ := (range b p hb).2
  exact ⟨p,rfl,c,⟨b,hc,hb⟩,(read.1 c p ⟨b,hc,hb⟩).mp hz⟩

omit [Nonempty W] in
theorem avoidsOfReads (pres : Presentation (rel W) o a I B)
    (g : generic W B.P.val B.R.val G) {x : ZFSet.{u}}
    (hx : finiteSeq Vmem a.val o.val x) (read : Reads W o a B G x) :
    Avoids I W o a x := by
  refine ⟨hx,?_⟩
  intro c hc small t
  obtain ⟨_,_,_,pos,_,_,den,dom,_,_,_,zero⟩ := pres
  obtain ⟨b,hb⟩ := den c hc
  obtain ⟨p,hp,_⟩ := (dom b).mp ⟨c,hb⟩
  exact ((pos p).mp (g.1.1 _ ((read.1 c p ⟨b,hb,hp⟩).mpr t))).2
    ((zero c p ⟨b,hb,hp⟩).mpr small)

open Arithmetic GroundCodes.Coin
open private pointSpace from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open private closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private initialOmega from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

theorem binaryWords (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a) :
    ∃ S, (∀ s, rel W s S ↔ Word (rel W) o a s) ∧ injectsInto (rel W) S o := by
  have Z := (groundZF W h).2
  obtain ⟨z,hz,b,hb,ba⟩ := ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hb) ba
  obtain ⟨S,hs,inj,_⟩ := (finitePowers _ Z (choiceGround h) o o (initialOmega Z ho) ho
    (fun _ e => e) a (inclusionInjection Z ((omegaOrder _ Z o ho).1 _ ao))).2
  exact ⟨S,hs,inj⟩

theorem cylinderUnique (Z : modelsZF (rel W)) (pres : Presentation (rel W) o a I B)
    {s p q : W} (hp : Cylinder (rel W) o a B s p) (hq : Cylinder (rel W) o a B s q) :
    p = q := by
  obtain ⟨_,b,bp,bx⟩ := hp
  obtain ⟨_,d,dq,dx⟩ := hq
  have e : b = d := extSet Z fun x => (bx x).trans (dx x).symm
  subst d
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := pres
  exact ((dom b).mp (ran b p bp).2).unique bp dq

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₄" i:max => some (some (some (some i)))
local notation "↑₅" i:max => some (some (some (some (some i))))

private def refiner : BinaryForm (Fin 3) :=
  Core.exist (Core.exist (Core.eval (↑₄ 0) v0 v1 ⊓
    (Core.eval (↑₄ 1) v1 v3 ⊓ Core.univ
      ((Core.mem v0 v1).iff (Core.mem v0 (↑₅ 2) ⊓ Core.ball v3 (Core.mem v0 v1))))))

theorem categoryCCC (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B) (cyl : Cylinders (rel W) o a .meager B) :
    Core.Forcing.ccc (rel W) B.P B.R := by
  intro A ant
  have Z := (groundZF W h).2
  obtain ⟨S,hs,inj⟩ := binaryWords h ho ha
  obtain ⟨X,hX⟩ := pointSpace Z o a
  let test := fun q s => ∃ p b, graphValue (rel W) B.Q b p ∧ graphValue (rel W) B.R p q ∧
    ∀ x, rel W x b ↔ rel W x X ∧ incl (rel W) s x
  obtain ⟨f,hf,spec⟩ := uniform Z (choiceGround h) A S test refiner ![B.Q,B.R,X] (by
    intro q s
    let _ := Core.interpret (rel W)
    simp only [instanceRel,Core.satisfies,refiner,existClause,Formula.realize_inf,
      realEval,univClause,Formula.realize_iff,memReal,Core.ball,Formula.realize_imp,Option.elim]
    rfl) (by
      intro q hq
      obtain ⟨s,p,⟨w,b,g,r⟩,pq⟩ := cyl.2.2 rfl q (ant.1 q hq)
      exact ⟨s,(hs s).mpr w,p,b,g,pq,fun x => (r x).trans (and_congr_left' (hX x).symm)⟩)
  have read (s p : W) (v : graphValue (rel W) f p s) :
      ∃ r, Cylinder (rel W) o a B s r ∧ graphValue (rel W) B.R r p := by
    obtain ⟨m,r,b,g,rp,t⟩ := spec p s v
    exact ⟨r,⟨(hs s).mp m,b,g,fun x => (t x).trans (and_congr_left' (hX x))⟩,rp⟩
  refine ⟨o,ho,injectionTrans Z ⟨f,hf,fun p s v => (spec p s v).1,?_⟩ inj⟩
  intro p q s u v
  obtain ⟨r,cr,rp⟩ := read s p u
  obtain ⟨t,ct,tq⟩ := read s q v
  obtain ⟨k,hk,ck⟩ := cyl.1 s cr.1
  have e := cylinderUnique Z pres cr ck
  have d := cylinderUnique Z pres ct ck
  by_contra ne
  exact ant.2 p q ((hf.1.1 p).mpr ⟨s,u⟩) ((hf.1.1 q).mpr ⟨s,v⟩) ne
    ⟨k,hk,e ▸ rp,d ▸ tq⟩


private theorem zfc (h : ground W) : SetTheory.models (rel W) Core.ZFC := by
  intro σ hs
  rcases hs with rfl|hs
  · exact choiceGround h
  exact (groundZF W h).2 _ hs

open private valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- If a comeager part of [s] lies in [t] then t is a prefix of s.
Both one-bit extensions of s contain points escaping the cover. -/
theorem prefixOfComeager (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {s t f : W}
    (hs : Word (rel W) o a s) (ht : Word (rel W) o a t)
    (hf : Cover (rel W) o a .meager f)
    (sub : ∀ x, finiteSeq (rel W) a o x → incl (rel W) s x →
      ¬ Covered (rel W) o .meager f x → incl (rel W) t x) : incl (rel W) t s := by
  have Z := (groundZF W h).2
  obtain ⟨z,hz,b,hb,ba⟩ := ha
  have zb := (hb z).mpr (.inr rfl)
  have za := (ba z).mpr (.inl zb)
  have ab := (ba b).mpr (.inr rfl)
  obtain ⟨m,hm,u⟩ := hs
  obtain ⟨n,hn,v⟩ := ht
  have forced (i) (hi : rel W i a) {j} (hj : graphValue (rel W) t m j) : j = i := by
    obtain ⟨k,hk,mk⟩ := ho.1.2 m hm
    obtain ⟨r,⟨hr,w⟩,_⟩ := ((finiteSequences _ Z o ho a).2 m hm).2 s u |>.2.2 i hi k mk
    obtain ⟨x,hx,rx,avoid,_⟩ := avoidBoth (zfc h) ho ⟨z,za⟩ hf hf (s := r) ⟨k,hk,w⟩
    obtain ⟨p,hp,_⟩ := pairExists _ Z m i
    have tx := sub x hx (fun l hl => rx l ((hr l).mpr (.inl hl))) avoid
    exact (hx.1.1.2 _ hm).unique (valSub tx hj)
      ⟨p,rx p ((hr p).mpr (.inr hp)),hp⟩
  have nm : incl (rel W) n m := by
    have ord := (omegaOrder _ Z o ho).2
    rcases (ord m hm).2.2.2.1 n hn with l|rfl|l
    · exact (ord m hm).1 n l
    · exact fun _ hx => hx
    obtain ⟨j,hj⟩ := (v.1.1.1 m).mp l
    have e := (forced z za hj).symm.trans (forced b ab hj)
    exact (hz z (e.symm ▸ zb)).elim
  obtain ⟨x,hx,sx,avoid,_⟩ := avoidBoth (zfc h) ho ⟨z,za⟩ hf hf (s := s) ⟨m,hm,u⟩
  have tx := sub x hx sx avoid
  intro p hp
  obtain ⟨i,hi,j,k⟩ := v.1.2 p hp
  obtain ⟨d,q,hq,l⟩ := (u.1.1.1 i).mp (nm _ hi)
  have e := (hx.1.1.2 i ((omegaOrder _ Z o ho).1 n hn i hi)).unique
    (show graphValue (rel W) x i j from ⟨p,tx _ hp,k⟩)
    (show graphValue (rel W) x i d from ⟨q,sx _ hq,l⟩)
  subst d
  rwa [(pairExists _ Z _ _).unique k l]

theorem wordClass (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a I B) (s : W) (hs : Word (rel W) o a s) :
    ∃ p, Cylinder (rel W) o a B s p := by
  have Z := (groundZF W h).2
  obtain ⟨z,hz,b,hb,ba⟩ := ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hb) ba
  obtain ⟨n,hn,t⟩ := hs
  obtain ⟨c,hc⟩ := cylinderExists Z ho hn s
  obtain ⟨_,_,_,_,_,_,den,dom,_⟩ := pres
  obtain ⟨d,hd⟩ := den c (CylinderData.valid Z ho hn hc)
  obtain ⟨p,hp,_⟩ := (dom d).mp ⟨c,hd⟩
  exact ⟨p,⟨n,hn,t⟩,d,hp,fun x => (hd.2 x).trans (and_congr_right' (cylinderHolds
    (zfc h) ho ((omegaOrder _ Z o ho).1 a ao) hn t hc x))⟩

theorem categoryCylinders (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B) :
    Cylinders (rel W) o a .meager B := by
  have existsC := wordClass h ho ha pres
  obtain ⟨po,_,_,pos,ord,_,_,_,ran,onto,le,zero⟩ := pres
  have positive (s p) (cyl : Cylinder (rel W) o a B s p) : rel W p B.P := by
    obtain ⟨hs,b,bp,bs⟩ := cyl
    obtain ⟨pb,c,hc⟩ := ran b p bp
    refine (pos p).mpr ⟨pb,?_⟩
    intro e
    obtain ⟨f,hf,t⟩ := (zero c p ⟨b,hc,bp⟩).mp e
    obtain ⟨_,_,i,_,ia⟩ := ha
    obtain ⟨x,hx,sx,avoid,_⟩ := avoidBoth (zfc h) ho ⟨i,(ia i).mpr (.inr rfl)⟩ hf hf hs
    exact avoid (t x hx (((hc.2 x).mp ((bs x).mpr ⟨hx,sx⟩)).2))
  refine ⟨?_,?_,?_⟩
  · intro s hs
    obtain ⟨p,c⟩ := existsC s hs
    exact ⟨p,positive s p c,c⟩
  · intro s t p q cp cq
    apply (ord p q (positive s p cp) (positive t q cq)).trans
    obtain ⟨hs,b,bp,bs⟩ := cp
    obtain ⟨ht,d,dq,dt⟩ := cq
    apply (le b d p q bp dq).trans
    constructor
    · rintro ⟨f,hf,sub⟩
      apply prefixOfComeager h ho ha hs ht hf
      intro x hx sx avoid
      by_contra no
      exact avoid (sub x ((bs x).mpr ⟨hx,sx⟩) fun e => no (((dt x).mp e).2))
    intro ts
    obtain ⟨f,hf,_⟩ := (le b b p p bp bp).mp (po.1.1.2.2.1 p (ran b p bp).1)
    refine ⟨f,hf,?_⟩
    intro x xb no
    obtain ⟨hx,sx⟩ := (bs x).mp xb
    exact (no ((dt x).mpr ⟨hx,fun z hz => sx z (ts z hz)⟩)).elim
  · intro _ q hq
    obtain ⟨qb,ne⟩ := (pos q).mp hq
    obtain ⟨d,dq⟩ := onto q qb
    obtain ⟨c,hc⟩ := (ran d q dq).2
    have big := (GroundCodes.regularity _ (zfc h) o a ho ha c hc.1 .meager).mp
      (mt (zero c q ⟨d,hc,dq⟩).mpr ne)
    obtain ⟨s,hs,f,hf,inside⟩ := big
    obtain ⟨p,cp⟩ := existsC s hs
    refine ⟨s,p,cp,(ord p q (positive s p cp) hq).mpr ?_⟩
    obtain ⟨_,b,bp,bs⟩ := cp
    apply (le b d p q bp dq).mpr
    refine ⟨f,hf,?_⟩
    intro x xb no
    obtain ⟨hx,sx⟩ := (bs x).mp xb
    by_contra avoid
    exact no ((hc.2 x).mpr ⟨hx,inside x hx sx avoid⟩)

open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

/-- The cylinder map itself belongs to the ground. -/
theorem cylinderGraph (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a I B)
    (cyl : Cylinders (rel W) o a I B) :
    ∃ S L, (∀ s, rel W s S ↔ Word (rel W) o a s) ∧
      ∀ s p, graphValue (rel W) L s p ↔ Cylinder (rel W) o a B s p := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨X,hX⟩ := pointSpace Z o a
  let test := fun s p => ∃ b, graphValue (rel W) B.Q b p ∧
    ∀ x, rel W x b ↔ rel W x X ∧ incl (rel W) s x
  obtain ⟨L,_,l⟩ := relationOf Z S B.P test (k := 2)
    (Core.exist (Core.eval (some (some (some 0))) v0 v1 ⊓ Core.univ
      ((Core.mem v0 v1).iff (Core.mem v0 (↑₄ 1) ⊓ Core.ball v3 (Core.mem v0 v1)))))
    ![B.Q,X] (by
      intro s p
      let _ := Core.interpret (rel W)
      simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,
        realEval,univClause,Formula.realize_iff,memReal,Core.ball,Formula.realize_imp,Option.elim]
      rfl)
  refine ⟨S,L,hs,?_⟩
  intro s p
  apply (l s p).trans
  constructor
  · rintro ⟨w,_,b,v,t⟩
    exact ⟨(hs s).mp w,b,v,fun x => (t x).trans (and_congr_left' (hX x))⟩
  intro c
  obtain ⟨q,hq,d⟩ := cyl.1 s c.1
  have e := cylinderUnique Z pres d c
  obtain ⟨w,b,v,t⟩ := c
  exact ⟨(hs s).mpr w,e ▸ hq,b,v,fun x => (t x).trans (and_congr_left' (hX x).symm)⟩

theorem realInExtension (h : forcing W B.P.val B.R.val B.one.val)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a I B) (cyl : Cylinders (rel W) o a I B)
    (g : generic W B.P.val B.R.val G) {x : ZFSet.{u}}
    (hx : finiteSeq Vmem a.val o.val x) (read : Reads W o a B G x) :
    x ∈ extension W B.P.val G := by
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h.1 ho ha pres cyl
  obtain ⟨model,subW,hG,_⟩ := Forcing.preservation _ _ _ _ _ h g
  let U := extension W B.P.val G
  let inc : W → U := fun t => ⟨t.val,subW t.property⟩
  let H : U := ⟨G,hG⟩
  let : Nonempty U := ⟨H⟩
  have Z : modelsZF (rel U) := fun σ k => model.2.2 σ (Set.mem_insert_of_mem _ k)
  have d : Down Vmem U := model.2.1
  have dw : Down Vmem W := (groundZF W h.1).1
  have graph (s p : W) : graphValue (rel U) (inc L) (inc s) (inc p) ↔
      Cylinder (rel W) o a B s p :=
    (valueIff d (inc L) (inc s) (inc p)).trans ((valueIff dw L s p).symm.trans (l s p))
  obtain ⟨D,hD⟩ := cut Z (inc S) (fun s => ∃ p, rel U p H ∧ graphValue (rel U) (inc L) s p)
    (k := 2) (Core.bex (some 0) (Core.eval (some (some 1)) v1 v0)) ![H,inc L] (by
      intro s
      let _ := Core.interpret (rel U)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  obtain ⟨y,hy⟩ := unionSet Z D
  suffices x = y.val from this.symm ▸ y.property
  apply ZFSet.ext
  intro z
  rw [recoverReal h.1 ho cyl hx read]
  constructor
  · rintro ⟨s,p,c,pg,zs⟩
    let u : U := ⟨z,d _ _ zs (inc s).property⟩
    exact (hy u).mpr ⟨inc s,(hD _).mpr ⟨(hs s).mpr c.1,inc p,pg,(graph s p).mpr c⟩,zs⟩
  intro zy
  obtain ⟨s,sd,zs⟩ := (hy ⟨z,d _ _ zy y.property⟩).mp zy
  obtain ⟨m,p,pg,v⟩ := (hD s).mp sd
  let r : W := ⟨s.val,dw _ _ m S.property⟩
  let q : W := ⟨p.val,dw _ _ (g.1.1 _ pg) B.P.property⟩
  exact ⟨r,q,(graph r q).mp v,pg,zs⟩


open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic

theorem presentationForcing (h : ground W) (pres : Presentation (rel W) o a I B) :
    forcing W B.P.val B.R.val B.one.val := by
  have tr := (groundZF W h).1
  have L := inclLift tr
  obtain ⟨_,_,_,_,_,⟨⟨⟨ne,shape,reflT,transT⟩,anti⟩,topP,topT⟩,_⟩ := pres
  let elem : ∀ p, p ∈ B.P.val → W := fun p hp => ⟨p,tr _ _ hp B.P.property⟩
  refine ⟨h,B.P.property,B.R.property,⟨⟨?_,?_,?_,?_⟩,?_⟩,topP,?_⟩
  · exact ⟨ne.choose.val,ne.choose_spec⟩
  · intro z hz
    obtain ⟨q,hq,p,hp,e⟩ := shape ⟨z,tr _ _ hz B.R.property⟩ hz
    exact ⟨q.val,hq,p.val,hp,(Lift.pair L ..).mp e⟩
  · intro p hp
    exact (valueIff tr B.R (elem p hp) (elem p hp)).mp (reflT _ hp)
  · intro r q p hr hq hp rq qp
    exact (valueIff tr B.R (elem r hr) (elem p hp)).mp
      (transT _ (elem q hq) _ hr hq hp ((valueIff tr ..).mpr rq) ((valueIff tr ..).mpr qp))
  · intro p q hp hq pq qp
    exact congrArg Subtype.val (anti (elem p hp) (elem q hq) hp hq
      ((valueIff tr ..).mpr pq) ((valueIff tr ..).mpr qp))
  intro p hp
  exact (valueIff tr B.R (elem p hp) B.one).mp (topT _ hp)

theorem correspondenceOfReadings (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a I B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R) (joins : HasJoins (rel W) B)
    (cyl : Cylinders (rel W) o a I B)
    (forward : ∀ x, Avoids I W o a x → ∃ G, generic W B.P.val B.R.val G ∧ Reads W o a B G x)
    (backward : ∀ G, generic W B.P.val B.R.val G →
      ∃ x, finiteSeq Vmem a.val o.val x ∧ Reads W o a B G x)
    (definable : ∀ G x, generic W B.P.val B.R.val G → finiteSeq Vmem a.val o.val x →
      Reads W o a B G x → ∀ U : Set ZFSet.{u}, SetTheory.transitiveModel Vmem U Core.ZF →
        W ⊆ U → x ∈ U → G ∈ U) : Correspondence I W o a B := by
  have fp := presentationForcing h pres
  constructor
  · intro x hx
    obtain ⟨G,g,r⟩ := forward x hx
    refine ⟨G,⟨g,r⟩,?_⟩
    rintro H ⟨k,t⟩
    exact ZFSet.ext fun z => (recoverFilter fp pres k t z).trans (recoverFilter fp pres g r z).symm
  intro G g
  obtain ⟨x,hx,r⟩ := backward G g
  refine ⟨genericJoin fp pres joins g,preservesFirst fp pres.2.2.2.2.2.1 cc ho g,
    x,⟨avoidsOfReads pres g hx r,r,realInExtension fp ho ha pres cyl g hx r,?_⟩,?_⟩
  · intro U model sub xu
    exact Forcing.minimality _ _ _ _ _ fp g U model sub (definable G x g hx r U model sub xu)
  rintro y ⟨hy,t,_⟩
  exact ZFSet.ext fun z => (recoverReal h ho cyl hy.1 t z).trans (recoverReal h ho cyl hx r z).symm


open private comparablePrefixes from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes

theorem cylinderPositive (Z : modelsZF (rel W)) (pres : Presentation (rel W) o a I B)
    (cyl : Cylinders (rel W) o a I B) {s p : W} (cp : Cylinder (rel W) o a B s p) :
    rel W p B.P := by
  obtain ⟨q,hq,cq⟩ := cyl.1 s cp.1
  exact cylinderUnique Z pres cq cp ▸ hq

theorem extendWord (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B)
    {s : W} (hs : Word (rel W) o a s) :
    ∃ x, finiteSeq (rel W) a o x ∧ incl (rel W) s x := by
  obtain ⟨po,_,_,_,_,_,_,_,_,onto,le,_⟩ := pres
  obtain ⟨b,hb⟩ := onto B.one po.2.1
  obtain ⟨f,hf,_⟩ := (le b b _ _ hb hb).mp (po.1.1.2.2.1 _ po.2.1)
  obtain ⟨_,_,i,_,ia⟩ := ha
  obtain ⟨x,hx,sx,_⟩ := avoidBoth (zfc h) ho ⟨i,(ia i).mpr (.inr rfl)⟩ hf hf hs
  exact ⟨x,hx,sx⟩

/-- Every coordinate is decided on a dense collection of cylinders. -/
theorem categoryLong (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) (i : W) (hi : rel W i o) :
    ∃ s p, Cylinder (rel W) o a B s p ∧ p.val ∈ G ∧ ∃ b, graphValue (rel W) s i b := by
  have Z := (groundZF W h).2
  have cyl := categoryCylinders h ho ha pres
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing h pres) g
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h ho ha pres cyl
  let test := fun p => ∃ s, rel W s S ∧ graphValue (rel W) L s p ∧ ∃ b, graphValue (rel W) s i b
  obtain ⟨D,hD⟩ := cut Z B.P test (k := 3) (Core.bex (some 0)
    (Core.eval (some (some 1)) v0 v1 ⊓ Core.exist (Core.eval v1 (some (some (some 2))) v0)))
    ![S,L,i] (by
      intro q
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  have denseD : Core.Forcing.dense (rel W) B.P B.R D := by
    refine ⟨fun p hp => ((hD p).mp hp).1,?_⟩
    intro q hq
    obtain ⟨s,p,c,le⟩ := cyl.2.2 rfl q hq
    obtain ⟨x,hx,sx⟩ := extendWord h ho ha pres c.1
    obtain ⟨t,ht,tx,b,v⟩ := Search.tailExists Z ho hx hi
    rcases comparablePrefixes Z ho c.1 ht hx sx tx with e|e
    · obtain ⟨r,hr,d⟩ := cyl.1 t ht
      exact ⟨r,(hD r).mpr ⟨hr,t,(hs t).mpr ht,(l t r).mpr d,b,v⟩,
        pres.2.2.2.2.2.1.1.1.2.2.2 r p q hr (cylinderPositive Z pres cyl c) hq
          ((cyl.2.1 t s r p d c).mpr e) le⟩
    exact ⟨p,(hD p).mpr ⟨cylinderPositive Z pres cyl c,s,(hs s).mpr c.1,
      (l s p).mpr c,b,valSub e v⟩,le⟩
  obtain ⟨p,pg,pd⟩ := gen.2 D denseD
  obtain ⟨s,_,v,t⟩ := ((hD p).mp pd).2
  exact ⟨s,p,(l s p).mp v,pg,t⟩

/-- Construct the ambient Cohen real directly from a generic for the quotient. -/
theorem categoryReal (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) :
    ∃ x, finiteSeq Vmem a.val o.val x ∧
      ∀ s p, Cylinder (rel W) o a B s p → (p.val ∈ G ↔ s.val ⊆ x) := by
  obtain ⟨d,Z⟩ := groundZF W h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have cyl := categoryCylinders h ho ha pres
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing h pres) g
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h ho ha pres cyl
  let test := fun s => ∃ p, p ∈ G ∧ graphValue Vmem L.val s p
  obtain ⟨A,hA⟩ := cut V S.val test (k := 2)
    (Core.bex (some 0) (Core.eval (some (some 1)) v1 v0)) ![G,L.val] (by
      intro q
      let _ := Core.interpret Vmem.{u}
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  have mem (s) : s ∈ A ↔ ∃ t p : W, t.val = s ∧ Cylinder (rel W) o a B t p ∧ p.val ∈ G := by
    apply (hA s).trans
    constructor
    · rintro ⟨m,p,pg,v⟩
      let t : W := ⟨s,d _ _ m S.property⟩
      let r : W := ⟨p,d _ _ (g.1.1 _ pg) B.P.property⟩
      exact ⟨t,r,rfl,(l t r).mp ((valueIff d L t r).mpr v),pg⟩
    rintro ⟨t,p,rfl,c,pg⟩
    exact ⟨(hs t).mpr c.1,p.val,pg,(valueIff d L t p).mp ((l t p).mpr c)⟩
  have words (s) (m : s ∈ A) : Word Vmem o.val a.val s := by
    obtain ⟨t,p,rfl,c,_⟩ := (mem s).mp m
    exact (wordIff d o a t).mp c.1
  have linear : ∀ s ∈ A, ∀ t ∈ A, incl Vmem s t ∨ incl Vmem t s := by
    intro u hu v hv
    obtain ⟨s,p,rfl,c,pg⟩ := (mem u).mp hu
    obtain ⟨t,q,rfl,e,qg⟩ := (mem v).mp hv
    obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 p pg q qg
    obtain ⟨w,k,b,kr⟩ := cyl.2.2 rfl r (gen.1.1 r rg)
    have tr := pres.2.2.2.2.2.1.1.1.2.2.2
    have sub (y z) (m : Cylinder (rel W) o a B y z) (rz : graphValue (rel W) B.R r z) :=
      (cyl.2.1 w y k z b m).mp (tr k r z (cylinderPositive Z pres cyl b) (gen.1.1 r rg)
        (cylinderPositive Z pres cyl m) kr rz)
    obtain ⟨x,hx,wx⟩ := extendWord h ho ha pres b.1
    exact (comparablePrefixes Z ho c.1 e.1 hx (fun i hi => wx _ (sub s p c rp i hi))
      (fun i hi => wx _ (sub t q e rq i hi))).imp (inclIff d s t).mp (inclIff d t s).mp
  obtain ⟨x,hx,all⟩ := wordUnion V hw words linear (by
    intro i hi
    let j : W := ⟨i,d _ _ hi o.property⟩
    obtain ⟨s,p,c,pg,b,v⟩ := categoryLong h ho ha pres g j hi
    exact ⟨s.val,(mem _).mpr ⟨s,p,rfl,c,pg⟩,b.val,(valueIff d s j b).mp v⟩)
  refine ⟨x,hx,?_⟩
  intro s p c
  refine ⟨fun pg {_} hz => all s.val ((mem _).mpr ⟨s,p,rfl,c,pg⟩) _ hz,?_⟩
  intro sx
  obtain ⟨n,hn,sn⟩ := c.1
  obtain ⟨t,q,e,qg,b,v⟩ := categoryLong h ho ha pres g n hn
  have tail : Search.Tail Vmem o.val a.val x n.val t.val :=
    ⟨(wordIff d o a t).mp e.1,all t.val ((mem _).mpr ⟨t,q,rfl,e,qg⟩),
      b.val,(valueIff d t n b).mp v⟩
  have st := Search.prefixInside V hw hx tail ((finiteIff d a n s).mp sn) (fun _ hz => sx hz)
  exact gen.1.2.2.1 q qg p (cylinderPositive Z pres cyl c)
    ((cyl.2.1 t s q p e c).mpr ((inclIff d s t).mpr st))

/-- The generic selects a word from every ground dense open table. -/
theorem hitsTable (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) {U : W}
    (table : OpenTable (rel W) o a U) (denseU : DenseTable (rel W) o a U) :
    ∃ s p, rel W s U ∧ Cylinder (rel W) o a B s p ∧ p.val ∈ G := by
  have Z := (groundZF W h).2
  have cyl := categoryCylinders h ho ha pres
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing h pres) g
  obtain ⟨_,L,_,l⟩ := cylinderGraph h ho ha pres cyl
  let test := fun r => ∃ s, rel W s U ∧ ∃ p, graphValue (rel W) L s p ∧ graphValue (rel W) B.R r p
  obtain ⟨D,hD⟩ := cut Z B.P test (k := 3) (Core.bex (some 0)
    (Core.exist (Core.eval (some (some (some 1))) v1 v0 ⊓
      Core.eval (some (some (some 2))) v2 v0))) ![U,L,B.R] (by
      intro q
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  have denseD : Core.Forcing.dense (rel W) B.P B.R D := by
    refine ⟨fun p hp => ((hD p).mp hp).1,?_⟩
    intro q hq
    obtain ⟨s,p,c,le⟩ := cyl.2.2 rfl q hq
    obtain ⟨t,ht,st,u,hu,ut⟩ := denseU s c.1
    obtain ⟨r,hr,cr⟩ := cyl.1 t ht
    obtain ⟨k,_,ck⟩ := cyl.1 u (table u hu)
    exact ⟨r,(hD r).mpr ⟨hr,u,hu,k,(l u k).mpr ck,(cyl.2.1 t u r k cr ck).mpr ut⟩,
      pres.2.2.2.2.2.1.1.1.2.2.2 r p q hr (cylinderPositive Z pres cyl c) hq
        ((cyl.2.1 t s r p cr c).mpr st) le⟩
  obtain ⟨r,rg,rd⟩ := gen.2 D denseD
  obtain ⟨s,m,p,v,rp⟩ := ((hD r).mp rd).2
  have c := (l s p).mp v
  exact ⟨s,p,m,c,gen.1.2.2.1 r rg p (cylinderPositive Z pres cyl c) rp⟩

private theorem universeZFC : SetTheory.models Vmem.{u} Core.ZFC := by
  let _ := Core.interpret Vmem.{u}
  let _ : ZFSet.{u} ⊨ Core.ZFC := ambientZFC
  intro σ hs
  exact Theory.realize_sentence_of_mem Core.ZFC hs (M := ZFSet.{u})

open private decisionGraph readCorrect rawAbsolute from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes

theorem categoryEvaluation (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) {x : ZFSet.{u}} (hx : finiteSeq Vmem a.val o.val x)
    (read : ∀ s p, Cylinder (rel W) o a B s p → (p.val ∈ G ↔ s.val ⊆ x))
    {c : Code W} (hc : Valid (rel W) o c) :
    ∃ U, OpenTable (rel W) o a U ∧
      (Holds Vmem o.val (liftCode c) x ↔ Inside Vmem U.val x) ∧
      ∃ f, Cover (rel W) o a .meager f ∧ ∀ y, finiteSeq (rel W) a o y →
        ¬ Covered (rel W) o .meager f y → (Holds (rel W) o c y ↔ Inside (rel W) U y) := by
  obtain ⟨d,Z⟩ := groundZF W h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨F,ev⟩ := openEvalExists Z o S hc
  obtain ⟨U,u⟩ := (ev.1.1.1 _).mp hc.1
  obtain ⟨tab,app⟩ := approximationAt (zfc h) ho a hc hs ev u
  refine ⟨U,tab,?_,app⟩
  have val := (interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,d,zfc h⟩ o ho c).1.mp hc
  have all (s) : Vmem s S.val ↔ Word Vmem o.val a.val s := by
    constructor
    · intro m
      let t : W := ⟨s,d _ _ m S.property⟩
      exact (wordIff d o a t).mp ((hs t).mp m)
    intro w
    let t : W := ⟨s,wordMem V d Z ho (a := a) w⟩
    exact (hs t).mpr ((wordIff d o a t).mpr w)
  obtain ⟨D,hd,k⟩ := decisionGraph Z o S c F
  have dec : ∀ i, Vmem i o.val → ∃ s, Vmem s S.val ∧
      Decision Vmem o.val S.val (liftCode c) F.val i s ∧ incl Vmem s x := by
    intro i hi
    let j : W := ⟨i,d _ _ hi o.property⟩
    obtain ⟨T,v⟩ := (hd.1.1 j).mp hi
    obtain ⟨t,den⟩ := denseDecisions hs (k j T v)
    obtain ⟨s,p,m,cp,pg⟩ := hitsTable h ho ha pres g t den
    obtain ⟨sm,r⟩ := (k j T v s).mp m
    refine ⟨s.val,sm,?_,fun _ hz => (read s p cp).mp pg hz⟩
    rcases r with ⟨b,hb,raw,bs⟩|no
    · exact .inl ⟨b.val,hb,(rawAbsolute d o c F j b).mp raw,(inclIff d b s).mp bs⟩
    right
    rintro ⟨b,hb,raw,bs⟩
    let t' : W := ⟨b,d _ _ hb S.property⟩
    exact no ⟨t',hb,(rawAbsolute d o c F j t').mpr raw,
      bs.imp (inclIff d t' s).mpr (inclIff d s t').mpr⟩
  have r (b) (hb : Assignment Vmem o.val (liftCode c) x b) :=
    readCorrect V hw val all (openEvalUp d ev) hx ((checksIff V _ _ _ _).mp hb) dec _ val.1
  have w := (valueIff d F c.root U).mp u
  constructor
  · rintro ⟨b,hb,t⟩
    obtain ⟨Y,v,z⟩ := (r b hb).mpr t
    rwa [((openEvalUp d ev).1.1.2 _ val.1).unique w v]
  intro t
  obtain ⟨b,hb,_⟩ := GroundCodes.recursion _ universeZFC _ hw _ val x
  exact ⟨b,hb,(r b hb).mp ⟨_,w,t⟩⟩


theorem categoryBackward (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) :
    ∃ x, finiteSeq Vmem a.val o.val x ∧ Reads W o a B G x := by
  obtain ⟨x,hx,read⟩ := categoryReal h ho ha pres g
  refine ⟨x,hx,?_,read⟩
  rintro c p ⟨b,hb,bp⟩
  obtain ⟨U,tab,eval,f,hf,ap⟩ := categoryEvaluation h ho ha pres g hx read hb.1
  rw [eval]
  obtain ⟨d,Z⟩ := groundZF W h
  have cyl := categoryCylinders h ho ha pres
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing h pres) g
  obtain ⟨_,L,_,l⟩ := cylinderGraph h ho ha pres cyl
  have pr {s p} (u : Cylinder (rel W) o a B s p) := cylinderPositive Z pres cyl u
  obtain ⟨po,_,low,pos,ord,fp,_,_,ran,_,le,_⟩ := pres
  have tr := fp.1.1.2.2.2
  constructor
  · intro pg
    have hp := gen.1.1 p pg
    let test := fun r => Core.Forcing.incompatible (rel W) B.P B.R r p ∨
      ∃ s, rel W s U ∧ ∃ q, graphValue (rel W) L s q ∧ graphValue (rel W) B.R r q
    obtain ⟨D,hD⟩ := cut Z B.P test (k := 5)
      ((compF (some 0) (some 1) none (some 2)).not ⊔ Core.bex (some 3)
        (Core.exist (Core.eval (some (some (some 4))) v1 v0 ⊓
          Core.eval (some (some (some 1))) v2 v0))) ![B.P,B.R,p,U,L] (by
        intro r
        let _ := Core.interpret (rel W)
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,
          Formula.realize_sup,Formula.realize_not,compReal,Option.elim]
        rfl)
    have denseD : Core.Forcing.dense (rel W) B.P B.R D := by
      refine ⟨fun r hr => ((hD r).mp hr).1,?_⟩
      intro r hr
      by_cases compatible : Core.Forcing.compatible (rel W) B.P B.R r p
      case neg => exact ⟨r,(hD r).mpr ⟨hr,.inl compatible⟩,fp.1.1.2.2.1 _ hr⟩
      obtain ⟨z,hz,zr,zp⟩ := compatible
      obtain ⟨s,q,cs,qz⟩ := cyl.2.2 rfl z hz
      have hq := pr cs
      have qr := tr q z r hq hz hr qz zr
      have qp := tr q z p hq hz hp qz zp
      obtain ⟨w,b',bq,spec⟩ := cs
      obtain ⟨f',hf',inc⟩ := (le b' b q p bq bp).mp ((ord q p hq hp).mp qp)
      obtain ⟨_,_,i,_,ia⟩ := ha
      obtain ⟨y,hy,sy,av,av'⟩ := avoidBoth (zfc h) ho ⟨i,(ia i).mpr (.inr rfl)⟩ hf hf' w
      have yb : rel W y b := by
        by_contra no
        exact av' (inc y ((spec y).mpr ⟨hy,sy⟩) no)
      obtain ⟨t,ht,ty⟩ := (ap y hy av).mp (((hb.2 y).mp yb).2)
      obtain ⟨k,hk,ct⟩ := cyl.1 t (tab t ht)
      rcases comparablePrefixes Z ho w (tab t ht) hy sy ty with st|ts
      · exact ⟨k,(hD k).mpr ⟨hk,.inr ⟨t,ht,k,(l t k).mpr ct,fp.1.1.2.2.1 _ hk⟩⟩,
          tr k q r hk hq hr ((cyl.2.1 t s k q ct ⟨w,b',bq,spec⟩).mpr st) qr⟩
      exact ⟨q,(hD q).mpr ⟨hq,.inr ⟨t,ht,k,(l t k).mpr ct,
        (cyl.2.1 s t q k ⟨w,b',bq,spec⟩ ct).mpr ts⟩⟩,qr⟩
    obtain ⟨r,rg,rd⟩ := gen.2 D denseD
    obtain ⟨z,zg,zr,zp⟩ := gen.1.2.2.2 r rg p pg
    obtain ⟨s,m,q,v,rq⟩ := ((hD r).mp rd).2.resolve_left fun no =>
      no ⟨z,gen.1.1 z zg,zr,zp⟩
    have cs := (l s q).mp v
    have qg := gen.1.2.2.1 r rg q (pr cs) rq
    exact ⟨s.val,m,fun _ t => (read s q cs).mp qg t⟩
  rintro ⟨t,m,tx⟩
  let s : W := ⟨t,d _ _ m U.property⟩
  obtain ⟨q,hq,cs⟩ := cyl.1 s (tab s m)
  have qg := (read s q cs).mpr (fun {_} v => tx _ v)
  obtain ⟨_,b',bq,spec⟩ := cs
  have qp : graphValue (rel W) B.T q p := by
    apply (le b' b q p bq bp).mpr
    refine ⟨f,hf,?_⟩
    intro y yb no
    obtain ⟨hy,sy⟩ := (spec y).mp yb
    by_contra av
    exact no ((hb.2 y).mpr ⟨hy,(ap y hy av).mpr ⟨s,m,sy⟩⟩)
  have pb := (ran b p bp).1
  obtain ⟨qb,ne⟩ := (pos q).mp hq
  have hp := (pos p).mpr ⟨pb,fun e => ne ((po.1.2 q p qb pb qp (e.symm ▸ low q qb)).trans e)⟩
  exact gen.1.2.2.1 q qg p hp ((ord q p hq hp).mpr qp)

/-- For the category algebra the cylinder map suffices to define G from x,
even over a ZF model with no choice assumption. -/
theorem categoryFilterInModel (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (g : generic W B.P.val B.R.val G) {x : ZFSet.{u}} (read : Reads W o a B G x)
    (U : Set ZFSet.{u}) (model : SetTheory.transitiveModel Vmem U Core.ZF)
    (subW : W ⊆ U) (xu : x ∈ U) : G ∈ U := by
  obtain ⟨dw,Z⟩ := groundZF W h
  have cyl := categoryCylinders h ho ha pres
  have gen := internalGeneric (P := B.P) (R := B.R) (presentationForcing h pres) g
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h ho ha pres cyl
  obtain ⟨D,hD⟩ := cut Z B.P (fun r => ∃ s, rel W s S ∧ graphValue (rel W) L s r)
    (k := 2) (Core.bex (some 0) (Core.eval (some (some 1)) v0 v1)) ![S,L] (by
      intro r
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  let y : U := ⟨x,xu⟩
  let inc : W → U := fun t => ⟨t.val,subW t.property⟩
  let : Nonempty U := ⟨y⟩
  have zu : modelsZF (rel U) := model.2.2
  have d : Down Vmem U := model.2.1
  let test := fun p => ∃ s, rel U s (inc S) ∧ incl (rel U) s y ∧
    ∃ r, rel U r (inc B.P) ∧ graphValue (rel U) (inc L) s r ∧ graphValue (rel U) (inc B.R) r p
  obtain ⟨F,hF⟩ := cut zu (inc B.P) test (k := 5)
    (Core.bex (some 0) (Core.ball v0 (Core.mem v0 (some (some (some 1)))) ⊓
      Core.bex (some (some 2)) (Core.eval (some (some (some 3))) v1 v0 ⊓
        Core.eval (some (some (some 4))) v0 v2))) ![inc S,y,inc B.P,inc L,inc B.R] (by
      intro p
      let _ := Core.interpret (rel U)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim,
        Core.ball,univClause,Formula.realize_imp,memReal]
      rfl)
  have graph (m s p : W) : graphValue (rel U) (inc m) (inc s) (inc p) ↔ graphValue (rel W) m s p :=
    (valueIff d (inc m) (inc s) (inc p)).trans (valueIff dw m s p).symm
  suffices G = F.val from this.symm ▸ F.property
  apply ZFSet.ext
  intro z
  constructor
  · intro zg
    let p : W := ⟨z,dw _ _ (g.1.1 _ zg) B.P.property⟩
    have hp := gen.1.1 p zg
    have den : Core.Forcing.denseBelow (rel W) B.P B.R D p := by
      refine ⟨fun r hr => ((hD r).mp hr).1,hp,?_⟩
      intro q hq _
      obtain ⟨s,r,c,rq⟩ := cyl.2.2 rfl q hq
      exact ⟨r,(hD r).mpr ⟨cylinderPositive Z pres cyl c,s,(hs s).mpr c.1,(l s r).mpr c⟩,rq⟩
    obtain ⟨r,rg,rd,rp⟩ := JointFoundations.FND02.Forcing.genericMeetsBelow _ _ _ _ p D _
      Z pres.2.2.2.2.2.1 gen zg den
    obtain ⟨hr,s,m,v⟩ := (hD r).mp rd
    exact (hF (inc p)).mpr ⟨hp,inc s,m,(inclIff d (inc s) y).mpr
      (fun _ t => (read.2 s r ((l s r).mp v)).mp rg t),
      inc r,hr,(graph L s r).mpr v,(graph B.R r p).mpr rp⟩
  intro zf
  obtain ⟨hp,s,m,sx,r,hr,v,rp⟩ := (hF ⟨z,d _ _ zf F.property⟩).mp zf
  let p : W := ⟨z,dw _ _ hp B.P.property⟩
  let t : W := ⟨s.val,dw _ _ m S.property⟩
  let q : W := ⟨r.val,dw _ _ hr B.P.property⟩
  have c := (l t q).mp ((graph L t q).mp v)
  have qg := (read.2 t q c).mpr (fun {_} hz => (inclIff d s y).mp sx _ hz)
  exact gen.1.2.2.1 q qg p hp ((graph B.R q p).mp rp)


def MeetsDense (W : Set ZFSet.{u}) (o a : W) (x : ZFSet.{u}) :=
  ∀ T, OpenTable (rel W) o a T → DenseTable (rel W) o a T → Inside Vmem T.val x

/-- Project a dense set of quotient conditions to a dense table of words. -/
theorem denseWords (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a .meager B) {D : W}
    (denseD : Core.Forcing.dense (rel W) B.P B.R D) :
    ∃ T, OpenTable (rel W) o a T ∧ DenseTable (rel W) o a T ∧
      ∀ s, rel W s T → ∃ r p, Cylinder (rel W) o a B s r ∧ rel W p D ∧
        graphValue (rel W) B.R r p := by
  have Z := (groundZF W h).2
  have cyl := categoryCylinders h ho ha pres
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h ho ha pres cyl
  let test := fun s => ∃ r, graphValue (rel W) L s r ∧ ∃ p, rel W p D ∧ graphValue (rel W) B.R r p
  obtain ⟨T,hT⟩ := cut Z S test (k := 3) (Core.exist (Core.eval (some (some 0)) v1 v0 ⊓
    Core.bex (some (some 1)) (Core.eval (some (some (some 2))) v1 v0))) ![L,D,B.R] (by
      intro q
      let _ := Core.interpret (rel W)
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  refine ⟨T,fun s m => (hs s).mp ((hT s).mp m).1,?_,?_⟩
  · intro s w
    obtain ⟨q,hq,c⟩ := cyl.1 s w
    obtain ⟨p,m,pq⟩ := denseD.2 q hq
    obtain ⟨t,r,e,rp⟩ := cyl.2.2 rfl p (denseD.1 _ m)
    have rq := pres.2.2.2.2.2.1.1.1.2.2.2 r p q (cylinderPositive Z pres cyl e)
      (denseD.1 _ m) hq rp pq
    exact ⟨t,e.1,(cyl.2.1 t s r q e c).mp rq,t,(hT t).mpr
      ⟨(hs t).mpr e.1,r,(l t r).mpr e,p,m,rp⟩,fun _ hz => hz⟩
  intro s m
  obtain ⟨_,r,v,p,hp,rp⟩ := (hT s).mp m
  exact ⟨r,p,(l s r).mp v,hp,rp⟩

theorem categoryForwardDense (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    {x : ZFSet.{u}} (hx : finiteSeq Vmem a.val o.val x) (meet : MeetsDense W o a x) :
    ∃ G, generic W B.P.val B.R.val G ∧ Reads W o a B G x := by
  obtain ⟨d,Z⟩ := groundZF W h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) d ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have cyl := categoryCylinders h ho ha pres
  have fp := (presentationForcing h pres).2.2.2
  let test := fun p => ∃ s r, Cylinder (rel W) o a B s r ∧ s.val ⊆ x ∧ stronger B.R.val r.val p
  let H := ZFSet.sep test B.P.val
  have mem (p) : p ∈ H ↔ p ∈ B.P.val ∧ test p := ZFSet.mem_sep
  have hit {s r} (c : Cylinder (rel W) o a B s r) (sx : s.val ⊆ x) : r.val ∈ H :=
    (mem _).mpr ⟨cylinderPositive Z pres cyl c,s,r,c,sx,
      fp.1.1.2.2.1 _ (cylinderPositive Z pres cyl c)⟩
  have den (D : ZFSet.{u}) (m : D ∈ W) (e : dense B.P.val B.R.val D) :
      ∃ p ∈ H, p ∈ D := by
    let A : W := ⟨D,m⟩
    have aD : Core.Forcing.dense (rel W) B.P B.R A := by
      refine ⟨fun p hp => e.1 p.val hp,?_⟩
      intro p hp
      obtain ⟨r,hr,rp⟩ := e.2 p.val hp
      let q : W := ⟨r,d _ _ hr m⟩
      exact ⟨q,hr,(valueIff d B.R q p).mpr rp⟩
    obtain ⟨T,t,k,l⟩ := denseWords h ho ha pres aD
    obtain ⟨u,hu,ux⟩ := meet T t k
    let s : W := ⟨u,d _ _ hu T.property⟩
    obtain ⟨r,p,c,hp,rp⟩ := l s hu
    exact ⟨p.val,(mem _).mpr ⟨aD.1 p hp,s,r,c,fun {_} e => ux _ e,
      (valueIff d B.R r p).mp rp⟩,hp⟩
  have gen : generic W B.P.val B.R.val H := by
    refine ⟨⟨fun p hp => ((mem p).mp hp).1,?_,?_,?_⟩,den⟩
    · obtain ⟨p,hp,_⟩ := den B.P.val B.P.property ⟨fun _ e => e,
        fun q hq => ⟨q,hq,fp.1.1.2.2.1 q hq⟩⟩
      exact ⟨p,hp⟩
    · intro p hp q hq pq
      obtain ⟨m,s,r,c,sx,rp⟩ := (mem p).mp hp
      exact (mem q).mpr ⟨hq,s,r,c,sx,fp.1.1.2.2.2 _ _ _ (cylinderPositive Z pres cyl c) m hq rp pq⟩
    intro p hp q hq
    obtain ⟨m,s,r,c,sx,rp⟩ := (mem p).mp hp
    obtain ⟨n,t,k,e,tx,kq⟩ := (mem q).mp hq
    have hr := cylinderPositive Z pres cyl c
    have hk := cylinderPositive Z pres cyl e
    rcases comparablePrefixes V hw ((wordIff d o a s).mp c.1) ((wordIff d o a t).mp e.1)
        hx (fun _ v => sx v) (fun _ v => tx v) with st|ts
    · have kr := (cyl.2.1 t s k r e c).mpr ((inclIff d s t).mpr st)
      exact ⟨k.val,hit e tx,fp.1.1.2.2.2 _ _ _ hk hr m ((valueIff d B.R k r).mp kr) rp,kq⟩
    have rk := (cyl.2.1 s t r k c e).mpr ((inclIff d t s).mpr ts)
    exact ⟨r.val,hit c sx,rp,fp.1.1.2.2.2 _ _ _ hr hk n ((valueIff d B.R r k).mp rk) kq⟩
  obtain ⟨y,hy,read⟩ := categoryBackward h ho ha pres gen
  have eq : y = x := by
    apply ZFSet.ext
    intro z
    rw [recoverReal h ho cyl hy read]
    constructor
    · rintro ⟨s,p,c,pg,zs⟩
      obtain ⟨_,t,r,e,tx,rp⟩ := (mem _).mp pg
      have st := (cyl.2.1 t s r p e c).mp ((valueIff d B.R r p).mpr rp)
      exact tx ((inclIff d s t).mp st _ zs)
    intro zx
    obtain ⟨i,hi,b,l⟩ := hx.1.2 z zx
    obtain ⟨s,w,sx,t,ht,k⟩ := digitPrefix V hw hx hi
      (show graphValue Vmem x i b from ⟨z,zx,l⟩)
    let r : W := ⟨s,wordMem V d Z ho (a := a) w⟩
    obtain ⟨p,_,c⟩ := cyl.1 r ((wordIff d o a r).mpr w)
    exact ⟨r,p,c,hit c (fun {_} e => sx _ e),(pairExists Vmem V _ _).unique k l ▸ ht⟩
  exact ⟨H,gen,eq ▸ read⟩

namespace ClosedCode
open JointFoundations.FND02.Codes Core.Truth
open JointFoundations.FND02.Codes.Grid

/-- Tags for the three levels of a circuit for the complement of an open set.
The first coordinate is a bit, two, or three, respectively. -/
def Label (W : Set ZFSet.{u}) (K i j n : W) :=
  ∃ z, kuratowski (rel W) i j z ∧ graphValue (rel W) K z n

def Leaf (W : Set ZFSet.{u}) (o a K i j b : W) :=
  rel W j o ∧ rel W b a ∧ Label W K b j i

def Branch (W : Set ZFSet.{u}) (a U K F i s : W) :=
  rel W s U ∧ ∃ n, graphValue (rel W) F s n ∧ Label W K a n i

def Edge (W : Set ZFSet.{u}) (o a U K F r i q : W) :=
  (q = r ∧ ∃ s, Branch W a U K F i s) ∨
  ∃ s, Branch W a U K F q s ∧ ∃ j b, Leaf W o a K i j b ∧ graphValue (rel W) s j b

private def labelF {α : Type} (K i j n : α) : Form α :=
  Core.exist (Core.pair (some i) (some j) v0 ⊓ Core.eval (some K) v0 (some n))

private def leafF {α : Type} (o a K i j b : α) : Form α :=
  Core.mem j o ⊓ (Core.mem b a ⊓ labelF K b j i)

private def branchF {α : Type} (a U K F i s : α) : Form α :=
  Core.mem s U ⊓ Core.exist (Core.eval (some F) (some s) v0 ⊓
    labelF (some K) (some a) v0 (some i))

local notation "↑₃" i:max => some (some (some i))

private def edgeF : BinaryForm (Fin 6) :=
  (Core.eq v0 (some (some 5)) ⊓ Core.exist (branchF (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) v2 v0)) ⊔
    Core.exist (branchF (↑₃ 1) (↑₃ 2) (↑₃ 3) (↑₃ 4) v1 v0 ⊓
    Core.exist (Core.exist (leafF (↑₅ 0) (↑₅ 1) (↑₅ 3) v4 v1 v0 ⊓ Core.eval v2 v1 v0)))

structure Shape (W : Set ZFSet.{u}) (o a U K F r : W) (c : Code W) : Prop where
  nodes : c.nodes = o
  neg : c.neg = o
  root : c.root = r
  edge : ∀ i q, graphValue (rel W) c.edges i q ↔ rel W i o ∧ rel W q o ∧ Edge W o a U K F r i q
  index : ∀ i j, graphValue (rel W) c.indices i j ↔
    rel W i o ∧ rel W j o ∧ ∃ b, Leaf W o a K i j b
  bit : ∀ i b, graphValue (rel W) c.digits i b ↔
    rel W i o ∧ rel W b o ∧ ∃ j, Leaf W o a K i j b

theorem shape (Z : modelsZF (rel W)) (o a U K F r : W) :
    ∃ c, Shape W o a U K F r c := by
  obtain ⟨R,_,hr⟩ := relationOf Z o o (Edge W o a U K F r) edgeF ![o,a,U,K,F,r] (by
    intro i q
    simp only [instanceRel,edgeF,branchF,leafF,labelF,sat_ex,sat_or,sat_inf,sat_eq,
      sat_eval,sat_pair,memClause,Option.elim,Edge,Branch,Leaf,Label]
    rfl)
  obtain ⟨I,_,hi⟩ := relationOf Z o o (fun i j => ∃ b, Leaf W o a K i j b) (k := 3)
    (Core.exist (leafF (↑₃ 0) (↑₃ 1) (↑₃ 2) v2 v1 v0)) ![o,a,K] (by
      intro i j
      simp only [instanceRel,leafF,labelF,sat_ex,sat_inf,sat_eval,sat_pair,memClause,Option.elim,Leaf,Label]
      rfl)
  obtain ⟨D,_,hd⟩ := relationOf Z o o (fun i b => ∃ j, Leaf W o a K i j b) (k := 3)
    (Core.exist (leafF (↑₃ 0) (↑₃ 1) (↑₃ 2) v2 v0 v1)) ![o,a,K] (by
      intro i b
      simp only [instanceRel,leafF,labelF,sat_ex,sat_inf,sat_eval,sat_pair,memClause,Option.elim,Leaf,Label]
      rfl)
  exact ⟨⟨o,R,r,o,I,D⟩,rfl,rfl,rfl,hr,hi,hd⟩

structure Layers (W : Set ZFSet.{u}) (o a U K F r : W) : Prop where
  root : rel W r o
  bits : incl (rel W) a o
  leaves : ∀ j b, rel W j o → rel W b a → ∃ i, rel W i o ∧ Leaf W o a K i j b
  words : ∀ s, rel W s U → ∃ i, rel W i o ∧ Branch W a U K F i s
  uniqueL : ∀ {i j b k d}, Leaf W o a K i j b → Leaf W o a K i k d → j = k ∧ b = d
  uniqueB : ∀ {i s t}, Branch W a U K F i s → Branch W a U K F i t → s = t
  noL : ∀ {j b}, ¬ Leaf W o a K r j b
  noB : ∀ {s}, ¬ Branch W a U K F r s
  apart : ∀ {i s j b}, Branch W a U K F i s → ¬ Leaf W o a K i j b

theorem layers (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {U : W} (tab : OpenTable (rel W) o a U) : ∃ K F r, Layers W o a U K F r := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,F,funF,fr,fi⟩ := binaryWords h ho ha
  obtain ⟨P,hP,_,⟨K,funK,kr,ki⟩,_⟩ := infiniteSquare _ Z (choiceGround h) o o
    (initialOmega Z ho) ho (fun _ e => e)
  have lab (i j) (hi : rel W i o) (hj : rel W j o) :
      ∃ n, rel W n o ∧ Label W K i j n := by
    obtain ⟨z,k,_⟩ := pairExists _ Z i j
    obtain ⟨n,v⟩ := (funK.1.1 z).mp ((hP z).mpr ⟨i,hi,j,hj,k⟩)
    exact ⟨n,(kr n).mpr ⟨z,v⟩,z,k,v⟩
  have inj {i j k b n} (u : Label W K i j n) (v : Label W K k b n) : i = k ∧ j = b := by
    obtain ⟨x,p,xn⟩ := u
    obtain ⟨y,q,yn⟩ := v
    exact (pairEquality _ Z _ _ _ _ _ _ p q).mp (ki _ _ _ xn yn)
  obtain ⟨z,hz,b,hb,ba⟩ := ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hb) ba
  have sub := (omegaOrder _ Z o ho).1 a ao
  obtain ⟨t,ht,at'⟩ := ho.1.2 a ao
  obtain ⟨r,hr,v⟩ := lab t t ht ht
  have big := (at' a).mpr (.inr rfl)
  have irr := ((omegaOrder _ Z o ho).2 t ht).2.1
  refine ⟨K,F,r,hr,sub,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j d hj hd
    obtain ⟨n,hn,l⟩ := lab d j (sub _ hd) hj
    exact ⟨n,hn,hj,hd,l⟩
  · intro s m
    obtain ⟨j,vj⟩ := (funF.1.1 s).mp ((hs s).mpr (tab s m))
    obtain ⟨n,hn,l⟩ := lab a j ao (fr s j vj)
    exact ⟨n,hn,m,j,vj,l⟩
  · intro i j b k d l u
    exact (inj l.2.2 u.2.2).symm
  · rintro i s u ⟨_,j,f,l⟩ ⟨_,k,g,m⟩
    exact fi s u j f ((inj m l).2 ▸ g)
  · rintro j d ⟨_,hd,l⟩
    have dt := ((omegaOrder _ Z o ho).2 t ht).1 _ big d hd
    exact irr ((inj l v).1 ▸ dt)
  · rintro s ⟨_,j,_,l⟩
    exact irr ((inj l v).1 ▸ big)
  · rintro i s j d ⟨_,n,_,l⟩ ⟨_,hd,m⟩
    exact ((omegaOrder _ Z o ho).2 a ao).2.1 ((inj m l).1 ▸ hd)

variable {U K F r : W} {c : Code W}
omit [Nonempty W] in
theorem valid (d : Layers W o a U K F r) (e : Shape W o a U K F r c) : Valid (rel W) o c := by
  refine ⟨e.root.symm ▸ (e.nodes.symm ▸ d.root : rel W r c.nodes),?_,?_⟩
  · rw [e.nodes]
    exact fun _ h => h
  intro A _ ne
  by_contra bad
  have prev (q) (hq : rel W q A) : ∃ i, rel W i A ∧ Edge W o a U K F r i q := by
    by_contra no
    exact bad ⟨q,hq,fun i hi v => no ⟨i,hi,((e.edge i q).mp v).2.2⟩⟩
  have leaf {i j b} (hi : rel W i A) (l : Leaf W o a K i j b) : False := by
    obtain ⟨k,hk,m⟩ := prev i hi
    rcases m with ⟨rfl,_⟩ | ⟨_,w,_⟩
    · exact d.noL l
    exact d.apart w l
  have word {i s} (hi : rel W i A) (u : Branch W a U K F i s) : False := by
    obtain ⟨k,hk,hk'⟩ := prev i hi
    rcases hk' with ⟨rfl,_⟩ | ⟨_,_,j,b,l,_⟩
    · exact d.noB u
    exact leaf hk l
  obtain ⟨q,hq⟩ := ne
  obtain ⟨k,hk,m⟩ := prev q hq
  rcases m with ⟨_,s,u⟩ | ⟨s,u,_⟩
  · exact word hk u
  exact word hq u

theorem evaluate (h : ground W) (ho : leastInductive (rel W) o)
    (tab : OpenTable (rel W) o a U)
    (d : Layers W o a U K F r) (e : Shape W o a U K F r c) (x : ZFSet.{u}) :
    Holds Vmem o.val (liftCode c) x ↔ ¬ Inside Vmem U.val x := by
  obtain ⟨tr,Z⟩ := groundZF W h
  have V : modelsZF Vmem.{u} := ambient
  have hw := omegaUp V (S := W) tr ho (fun n hn => ((omegaOrder _ Z o ho).2 n hn).2.2.1)
  have vc := (interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,tr,zfc h⟩ o ho c).1.mp (valid d e)
  obtain ⟨f,hf,uniq⟩ := GroundCodes.recursion _ universeZFC _ hw _ vc x
  have t := (checksIff V _ _ _ _).mp hf
  let yes := fun i : W => graphValue Vmem f i.val o.val
  have rule (i : W) (hi : rel W i o) : yes i ↔ ¬
      ((∃ j, rel W j o ∧ Edge W o a U K F r j i ∧ yes j) ∨
      ∃ j b, Leaf W o a K i j b ∧ graphValue Vmem x j.val b.val) := by
    have ni : Vmem i.val (liftCode c).nodes := show rel W i c.nodes from e.nodes.symm ▸ hi
    have ng : Vmem i.val (liftCode c).neg := show rel W i c.neg from e.neg.symm ▸ hi
    have tg : Trigger Vmem o.val (liftCode c) x f i.val ↔
        ((∃ j, rel W j o ∧ Edge W o a U K F r j i ∧ yes j) ∨
        ∃ j b, Leaf W o a K i j b ∧ graphValue Vmem x j.val b.val) := by
      apply or_congr
      · constructor
        · rintro ⟨z,hz,v,w⟩
          let j : W := ⟨z,tr _ _ hz c.nodes.property⟩
          obtain ⟨m,_,edge⟩ := (e.edge j i).mp ((valueIff tr c.edges j i).mpr v)
          exact ⟨j,m,edge,w⟩
        rintro ⟨j,m,edge,w⟩
        exact ⟨j.val,show rel W j c.nodes from e.nodes.symm ▸ m,
          (valueIff tr c.edges j i).mp ((e.edge j i).mpr ⟨m,hi,edge⟩),w⟩
      constructor
      · rintro ⟨z,hz,v,y,hy,w,u⟩
        let j : W := ⟨z,tr _ _ hz o.property⟩
        let b : W := ⟨y,tr _ _ hy o.property⟩
        obtain ⟨_,_,b',l⟩ := (e.index i j).mp ((valueIff tr c.indices i j).mpr v)
        obtain ⟨_,_,j',k⟩ := (e.bit i b).mp ((valueIff tr c.digits i b).mpr w)
        exact ⟨j,b,(d.uniqueL l k).2 ▸ l,u⟩
      rintro ⟨j,b,l,u⟩
      have m := d.bits b l.2.1
      exact ⟨j.val,l.1,(valueIff tr c.indices i j).mp ((e.index i j).mpr ⟨hi,l.1,b,l⟩),
        b.val,m,(valueIff tr c.digits i b).mp ((e.bit i b).mpr ⟨hi,m,j,l⟩),u⟩
    rw [← tg]
    rcases t.2 i.val ni with ⟨u,v⟩|⟨u,v⟩
    · exact iff_of_true v (fun w => u.mp w ng)
    refine iff_of_false (fun w => ?_) (fun no => u (iff_of_false no (not_not.mpr ng)))
    have eq := (t.1.1.2 _ ni).unique v w
    have m := vc.2.1 _ vc.1
    exact ((omegaOrder _ V _ hw).2 _ m).2.1 (eq.symm ▸ m)
  have leaf {i j b} (hi : rel W i o) (l : Leaf W o a K i j b) :
      yes i ↔ ¬ graphValue Vmem x j.val b.val := by
    rw [rule i hi]
    apply not_congr
    constructor
    · rintro (⟨k,_,edge,_⟩|⟨k,y,v,u⟩)
      · rcases edge with ⟨rfl,_⟩|⟨s,w,_⟩
        · exact (d.noL l).elim
        exact (d.apart w l).elim
      obtain ⟨rfl,rfl⟩ := d.uniqueL l v
      exact u
    exact fun u => .inr ⟨j,b,l,u⟩
  have branch {i s} (hi : rel W i o) (w : Branch W a U K F i s) :
      yes i ↔ incl Vmem s.val x := by
    rw [rule i hi]
    constructor
    · intro no z hz
      let p : W := ⟨z,tr _ _ hz s.property⟩
      obtain ⟨n,hn,sn⟩ := tab s w.1
      obtain ⟨j,hj,b,k⟩ := sn.1.2 p hz
      have v : graphValue (rel W) s j b := ⟨p,hz,k⟩
      obtain ⟨q,hq,l⟩ := d.leaves j b ((omegaOrder _ Z o ho).1 n hn j hj) (sn.2 j b v)
      have u : graphValue Vmem x j.val b.val := by
        by_contra bad
        exact no (.inl ⟨q,hq,.inr ⟨s,w,j,b,l,v⟩,(leaf hq l).mpr bad⟩)
      obtain ⟨y,hy,g⟩ := u
      have kp : kuratowski Vmem j.val b.val z := pairUp tr k
      rwa [(pairExists _ V _ _).unique kp g]
    rintro sx (⟨q,hq,edge,tq⟩|⟨j,b,l,_⟩)
    · rcases edge with ⟨rfl,_⟩|⟨s',w',j,b,l,v⟩
      · exact d.noB w
      have eq := d.uniqueB w w'
      subst s'
      exact (leaf hq l).mp tq (valSub sx ((valueIff tr s j b).mp v))
    exact d.apart w l
  have root : Holds Vmem o.val (liftCode c) x ↔ yes r := by
    change (∃ g, Assignment Vmem o.val (liftCode c) x g ∧ graphValue Vmem g c.root.val o.val) ↔ _
    rw [e.root]
    exact ⟨fun ⟨g,v,w⟩ => by rw [uniq g v] at w; exact w,fun w => ⟨f,hf,w⟩⟩
  rw [root,rule _ d.root]
  apply not_congr
  constructor
  · rintro (⟨i,hi,edge,v⟩|⟨j,b,l,_⟩)
    · rcases edge with ⟨_,s,w⟩|⟨s,w,_⟩
      · exact ⟨s.val,w.1,(branch hi w).mp v⟩
      exact (d.noB w).elim
    exact (d.noL l).elim
  rintro ⟨y,hy,sx⟩
  let s : W := ⟨y,tr _ _ hy U.property⟩
  obtain ⟨i,hi,w⟩ := d.words s hy
  exact .inl ⟨i,hi,.inl ⟨rfl,s,w⟩,(branch hi w).mpr sx⟩

end ClosedCode
theorem meetsDenseOfAvoids (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {x : ZFSet.{u}} (hx : Avoids .meager W o a x) :
    MeetsDense W o a x := by
  intro U tab den
  obtain ⟨d,Z⟩ := groundZF W h
  obtain ⟨K,F,r,l⟩ := ClosedCode.layers h ho ha tab
  obtain ⟨c,e⟩ := ClosedCode.shape Z o a U K F r
  have hc := ClosedCode.valid l e
  have eval := ClosedCode.evaluate h ho tab l e
  have spec (i y) : instanceRel (rel W) (Core.eq v0 (some (some (0 : Fin 1)))) ![U] i y ↔ y = U := by
    simp only [instanceRel,JointFoundations.FND02.Codes.sat_eq,Option.elim]
    rfl
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph _ Z (Core.eq v0 (some (some (0 : Fin 1)))) ![U] o (by
    intro i _
    simp [spec])
  have small : Small (rel W) o a .meager c := by
    refine ⟨f,⟨hf,?_⟩,?_⟩
    · intro i hi T g
      rw [(spec i T).mp ((v i T).mp g).2]
      exact ⟨tab,den⟩
    intro y _ t
    obtain ⟨i,hi,_⟩ := ho.1.1
    have tv := ((interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,d,zfc h⟩ o ho c).2 hc y).mp t
    exact ⟨i,hi,U,(v i U).mpr ⟨hi,(spec i U).mpr rfl⟩,
      mt (insideIff d U y).mp ((eval y.val).mp tv)⟩
  exact not_not.mp (mt (eval x).mpr (hx.2 c hc small))

theorem categoryCorrespondence (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (joins : HasJoins (rel W) B) :
    Core.Forcing.ccc (rel W) B.P B.R ∧ Cylinders (rel W) o a .meager B ∧
      Correspondence .meager W o a B := by
  have cyl := categoryCylinders h ho ha pres
  have cc := categoryCCC h ho ha pres cyl
  exact ⟨cc,cyl,correspondenceOfReadings h ho ha pres cc joins cyl
    (fun _ hx => categoryForwardDense h ho ha pres hx.1 (meetsDenseOfAvoids h ho ha hx))
    (fun _ g => categoryBackward h ho ha pres g)
    (fun _ _ g _ read => categoryFilterInModel h ho ha pres g read)⟩


namespace Quotient
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
open Core.Recursion
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private trueReal trueF truthSets from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
local notation "↑₂" i:max => some (some i)
local notation "↑₃" i:max => some (some (some i))
local notation "↑₆" i:max => some (some (some (some (some (some i)))))
local notation "v5" => some (some (some (some (some none))))

variable {α : Type}

private def wfF (N R : α) : Form α :=
  Core.univ ((Core.subset v0 (some N)).imp ((Core.bex v0 ⊤).imp
    (Core.bex v0 (Core.ball v1 (Core.eval (↑₃ R) v0 v1).not))))

private theorem subReal (v : α → W) (s t : α) :
    Core.satisfies (rel W) (Core.subset s t) v ↔ incl (rel W) (v s) (v t) := by
  simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,incl]

private theorem wfReal (v : α → W) (N R : α) :
    Core.satisfies (rel W) (wfF N R) v ↔ minimalProperty (rel W) (v N) (v R) := by
  simp only [wfF,sat_all,subReal,sat_imp,sat_bex,Core.ball,memClause,sat_not,sat_eval,
    Option.elim,minimalProperty]
  let _ := Core.interpret (rel W)
  simp [Core.satisfies]

private def denotesF (o X b N R r C I D : α) : Form α :=
  (Core.mem r N ⊓ (Core.subset N o ⊓ wfF N R)) ⊓
    Core.univ ((Core.mem v0 (some b)).iff (Core.mem v0 (some X) ⊓
      trueF (some o) (some N) (some R) (some r) (some C) (some I) (some D) (some r) v0))

private theorem denotesReal (Z : modelsZF (rel W)) (v : α → W) (w X b N R r C I D : α)
    (hx : ∀ x, rel W x (v X) ↔ finiteSeq (rel W) a (v w) x) :
    Core.satisfies (rel W) (denotesF w X b N R r C I D) v ↔
      Denotes (rel W) (v w) a ⟨v N,v R,v r,v C,v I,v D⟩ (v b) := by
  simp only [denotesF,sat_inf,memClause,subReal,wfReal,sat_all,sat_iff,trueReal Z,Option.elim,hx]
  rfl

private def borelF (o X b : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (denotesF (↑₆ o) (↑₆ X) (↑₆ b) v5 v4 v3 v2 v1 v0))))))

theorem borelSets (Z : modelsZF (rel W)) (o a : W) :
    ∃ A, ∀ b, rel W b A ↔ ∃ c, Denotes (rel W) o a c b := by
  obtain ⟨X,hx⟩ := pointSpace Z o a
  obtain ⟨P,hp⟩ := power Z X
  obtain ⟨A,hA⟩ := cut Z P (fun b => ∃ c, Denotes (rel W) o a c b)
    (k := 2) (borelF (some 0) (some 1) v0) ![o,X] (by
      intro b
      simp only [borelF,sat_ex]
      have aux (N R r C I D : W) := denotesReal (a := a) Z
        (fun i => i.elim D (fun j => j.elim I (fun k => k.elim C (fun l => l.elim r
          (fun m => m.elim R (fun n => n.elim N (fun t => t.elim b ![o,X])))))))
        (↑₆ (some 0)) (↑₆ (some 1)) (↑₆ v0) v5 v4 v3 v2 v1 v0 hx
      constructor
      · rintro ⟨N,R,r,C,I,D,m⟩
        exact ⟨_,(aux N R r C I D).mp m⟩
      rintro ⟨⟨N,R,r,C,I,D⟩,m⟩
      exact ⟨N,R,r,C,I,D,(aux N R r C I D).mpr m⟩)
  refine ⟨A,fun b => (hA b).trans ⟨And.right,?_⟩⟩
  rintro ⟨c,hc⟩
  exact ⟨(hp b).mpr (fun x m => (hx x).mpr (((hc.2 x).mp m).1)),c,hc⟩

theorem denotation (Z : modelsZF (rel W)) (a : W) {c : Code W} (hc : Valid (rel W) o c) :
    ∃ b, Denotes (rel W) o a c b := by
  obtain ⟨X,hX⟩ := pointSpace Z o a
  obtain ⟨f,hf,s⟩ := truthSets Z o X c
  obtain ⟨b,v⟩ := (hf.1.1 _).mp hc.1
  exact ⟨b,hc,fun x => (s c.root b v x).trans (and_congr_left' (hX x))⟩

open GroundSandwich GroundDyadic GroundOpenLimit
open private tableReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundSandwich
open private insideReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
open private graphReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes

private def wordF (o a s : α) : Form α :=
  Core.bex o (seqForm (some a) v0 (some s))

private def denseF (o a U : α) : Form α :=
  Core.univ ((wordF (some o) (some a) v0).imp (Core.exist
    (wordF (↑₂ o) (↑₂ a) v0 ⊓ (Core.subset v1 v0 ⊓ insideF (↑₂ U) v0))))

private def coverF (I : Ideal) (o a f : α) : Form α :=
  Core.functionGraph f o ⊓ Core.ball o (Core.univ ((Core.eval (↑₂ f) v1 v0).imp
    (tableF (↑₂ o) (↑₂ a) v0 ⊓ match I with
      | .null => massForm (↑₂ o) (↑₂ a) v0 v1
      | .meager => denseF (↑₂ o) (↑₂ a) v0)))

private def coveredF (I : Ideal) (o f x : α) : Form α :=
  match I with
  | .null => Core.ball o (Core.univ ((Core.eval (↑₂ f) v1 v0).imp (insideF v0 (↑₂ x))))
  | .meager => Core.bex o (Core.exist (Core.eval (↑₂ f) v1 v0 ⊓ (insideF v0 (↑₂ x)).not))

private theorem coverReal (v : α → W) (I : Ideal) (o a f : α) :
    Core.satisfies (rel W) (coverF I o a f) v ↔ Cover (rel W) (v o) (v a) I (v f) := by
  cases I <;> simp only [coverF,GroundCodes.Cover,graphReal,sat_inf,Core.ball,sat_all,memClause,
    sat_imp,sat_eval,tableReal,massReal,denseF,wordF,sat_bex,seqSpec,sat_ex,subReal,
    insideReal,Option.elim,DenseTable,Word]

private theorem coveredReal (v : α → W) (I : Ideal) (o f x : α) :
    Core.satisfies (rel W) (coveredF I o f x) v ↔ Covered (rel W) (v o) I (v f) (v x) := by
  cases I <;> simp only [coveredF,Covered,Core.ball,sat_all,sat_imp,memClause,sat_eval,
    insideReal,Option.elim,sat_bex,sat_ex,sat_inf,sat_not]

private def belowF (I : Ideal) (o a b d : α) : Form α :=
  Core.exist (coverF I (some o) (some a) v0 ⊓ Core.ball (some b)
    ((Core.mem v0 (↑₂ d)).not.imp (coveredF I (↑₂ o) v1 v0)))

private theorem belowReal (v : α → W) (I : Ideal) (o a b d : α) :
    Core.satisfies (rel W) (belowF I o a b d) v ↔ Below (rel W) (v o) (v a) I (v b) (v d) := by
  simp only [belowF,sat_ex,sat_inf,coverReal,Core.ball,sat_all,sat_imp,memClause,sat_not,
    coveredReal,Option.elim,Below]

/-- Realize equivalence classes by principal lower sets. -/
theorem quotientMap (Z : modelsZF (rel W)) (o a : W) (I : Ideal) (A : W) :
    ∃ Q, graphOn (rel W) Q A ∧ ∀ b p, graphValue (rel W) Q b p ↔
      rel W b A ∧ ∀ d, rel W d p ↔ rel W d A ∧ Below (rel W) o a I d b := by
  apply graphOf Z A _ (k := 3) (Core.univ
    ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ belowF I (↑₃ 1) (↑₃ 2) v0 v2))) ![A,o,a]
  · intro b p
    simp only [instanceRel,sat_all,sat_iff,sat_inf,memClause,belowReal,Option.elim]
    rfl
  intro b _
  obtain ⟨p,hp⟩ := cut Z A (fun d => Below (rel W) o a I d b) (k := 3)
    (belowF I (some 0) (some 1) v0 (some 2)) ![o,a,b] (by
      intro d
      simp only [belowReal,Option.elim]
      rfl)
  exact ⟨p,hp,fun q hq => extSet Z fun d => (hq d).trans (hp d).symm⟩

private theorem subsetOrder (Z : modelsZF (rel W)) {B one : W} (m : rel W one B)
    (high : ∀ p, rel W p B → incl (rel W) p one) :
    ∃ T, Core.Forcing.isForcing (rel W) B T one ∧
      ∀ p q, graphValue (rel W) T p q ↔ rel W p B ∧ rel W q B ∧ incl (rel W) p q := by
  obtain ⟨T,shape,s⟩ := relationOf Z B B (incl (rel W)) (k := 0)
    (Core.subset v1 v0) Fin.elim0 (by
      intro p q
      simp only [instanceRel,subReal,Option.elim])
  refine ⟨T,⟨⟨⟨⟨one,m⟩,shape,fun p hp => (s p p).mpr ⟨hp,hp,fun _ h => h⟩,?_⟩,?_⟩,
    m,fun p hp => (s p one).mpr ⟨hp,m,high p hp⟩⟩,s⟩
  · intro r q p hr _ hp rq qp
    exact (s r p).mpr ⟨hr,hp,fun t ht => ((s q p).mp qp).2.2 t (((s r q).mp rq).2.2 t ht)⟩
  intro p q _ _ pq qp
  exact extSet Z fun t => ⟨((s p q).mp pq).2.2 t,((s q p).mp qp).2.2 t⟩

theorem presentation (Z : modelsZF (rel W)) (o a : W) (I : Ideal)
    (cover : ∃ f, GroundCodes.Cover (rel W) o a I f)
    (trans : ∀ b d e, (∀ x, rel W x b → finiteSeq (rel W) a o x) → Below (rel W) o a I b d → Below (rel W) o a I d e →
      Below (rel W) o a I b e)
    (bot : ∃ c, Valid (rel W) o c ∧ ∀ x, finiteSeq (rel W) a o x → ¬ Holds (rel W) o c x)
    (top : ∃ c, Valid (rel W) o c ∧ (∀ x, finiteSeq (rel W) a o x → Holds (rel W) o c x) ∧
      ¬ Small (rel W) o a I c) :
    ∃ B, Presentation (rel W) o a I B := by
  obtain ⟨A,hA⟩ := borelSets Z o a
  obtain ⟨Q,funQ,s⟩ := quotientMap Z o a I A
  obtain ⟨B,hB,_⟩ := existsRange _ Z Q
  have onto (p) := (hB p).mp
  have mem {b p} (v : graphValue (rel W) Q b p) := (hB p).mpr ⟨b,v⟩
  have dom {b p} (v : graphValue (rel W) Q b p) := ((s b p).mp v).1
  have below {b d} (bd : incl (rel W) b d) : Below (rel W) o a I b d :=
    ⟨cover.choose,cover.choose_spec,fun x xb xd => (xd (bd x xb)).elim⟩
  have le {b d p q} (v : graphValue (rel W) Q b p) (w : graphValue (rel W) Q d q) :
      incl (rel W) p q ↔ Below (rel W) o a I b d := by
    have hp := ((s b p).mp v).2
    have hq := ((s d q).mp w).2
    exact ⟨fun pq => ((hq b).mp (pq b ((hp b).mpr ⟨dom v,below fun _ e => e⟩))).2,
      fun bd t ht => (hq t).mpr ⟨((hp t).mp ht).1,trans _ _ _ (by
        obtain ⟨_,_,h⟩ := (hA t).mp (((hp t).mp ht).1)
        exact fun x m => ((h x).mp m).1) ((hp t).mp ht).2 bd⟩⟩
  obtain ⟨c,hc,empty⟩ := bot
  obtain ⟨z,hz⟩ := denotation Z a hc
  obtain ⟨zero,z0⟩ := (funQ.1.1 z).mp ((hA z).mpr ⟨c,hz⟩)
  have void (x) (m : rel W x z) : False := by
    obtain ⟨hx,v⟩ := (hz.2 x).mp m
    exact empty x hx v
  have low (p) (hp : rel W p B) : incl (rel W) zero p := by
    obtain ⟨b,v⟩ := onto p hp
    exact (le z0 v).mpr (below fun x m => (void x m).elim)
  have small (c p b) (t : Denotes (rel W) o a c b) (v : graphValue (rel W) Q b p) :
      p = zero ↔ Small (rel W) o a I c := by
    constructor
    · intro e
      obtain ⟨f,hf,u⟩ := (le v z0).mp (by subst p; exact fun _ m => m)
      exact ⟨f,hf,fun x hx k => u x ((t.2 x).mpr ⟨hx,k⟩) (void x)⟩
    rintro ⟨f,hf,u⟩
    have pz := (le v z0).mpr ⟨f,hf,fun x m _ => u x (((t.2 x).mp m).1) (((t.2 x).mp m).2)⟩
    exact extSet Z fun x => ⟨pz x,low p (mem v) x⟩
  obtain ⟨d,hd,full,big⟩ := top
  obtain ⟨X,hX⟩ := denotation Z a hd
  obtain ⟨one,x1⟩ := (funQ.1.1 X).mp ((hA X).mpr ⟨d,hX⟩)
  have high (p) (hp : rel W p B) : incl (rel W) p one := by
    obtain ⟨b,v⟩ := onto p hp
    obtain ⟨t,ht⟩ := (hA b).mp (dom v)
    apply (le v x1).mpr
    apply below
    intro x m
    have hx := ((ht.2 x).mp m).1
    exact (hX.2 x).mpr ⟨hx,full x hx⟩
  obtain ⟨T,ord,gt⟩ := subsetOrder Z (mem x1) high
  obtain ⟨P,hP⟩ := cut Z B (fun p => p ≠ zero) (k := 1) (Core.eq v0 (some 0)).not ![zero]
    (by intro p; simp only [sat_not,sat_eq,Option.elim]; rfl)
  obtain ⟨R,ord',gr⟩ := subsetOrder Z ((hP one).mpr ⟨mem x1,mt (small d one X hX x1).mp big⟩)
    (fun p m => high p ((hP p).mp m).1)
  refine ⟨⟨B,T,Q,zero,P,R,one⟩,ord,mem z0,fun p hp => (gt zero p).mpr ⟨mem z0,hp,low p hp⟩,
    hP,?_,ord',fun _ hc => denotation Z a hc,?_,fun b p v => ⟨mem v,(hA b).mp (dom v)⟩,
    onto,?_,?_⟩
  · intro p q hp hq
    exact (gr p q).trans ((and_iff_right hp).trans ((and_iff_right hq).trans
      ((gt p q).trans ((and_iff_right ((hP p).mp hp).1).trans
        (and_iff_right ((hP q).mp hq).1))).symm))
  · intro b
    exact (hA b).symm.trans ⟨fun m => funQ.1.2 b m,fun u => dom u.choose_spec.1⟩
  · intro b d p q v w
    exact (gt p q).trans ((and_iff_right (mem v)).trans
      ((and_iff_right (mem w)).trans (le v w)))
  rintro c p ⟨b,hb,v⟩
  exact small c p b hb v

private theorem nullTrans (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (b d e : W) (real : ∀ x, rel W x b → finiteSeq (rel W) a o x)
    (u : Below (rel W) o a .null b d) (v : Below (rel W) o a .null d e) :
    Below (rel W) o a .null b e := by
  obtain ⟨f,hf,t⟩ := u
  obtain ⟨g,hg,s⟩ := v
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨P,hP⟩ := power Z S
  let test := fun n U => OpenTable (rel W) o a U ∧ MassBound (rel W) o a U n ∧
    ∀ x, rel W x b → ¬ rel W x e → Inside (rel W) U x
  obtain ⟨k,hk,m⟩ := uniform Z (choiceGround h) o P test (n := 4)
    (tableF (↑₂ 0) (↑₂ 1) v0 ⊓ (massForm (↑₂ 0) (↑₂ 1) v0 v1 ⊓
      Core.ball (↑₂ 2) ((Core.mem v0 (↑₃ 3)).not.imp (insideF v1 v0))))
    ![o,a,b,e] (by
      intro n U
      simp only [instanceRel,sat_inf,tableReal,massReal,Core.ball,sat_all,memClause,sat_imp,
        sat_not,insideReal,Option.elim]
      rfl) (by
      intro n hn
      obtain ⟨j,hj,nj⟩ := ho.1.2 n hn
      obtain ⟨U,fu⟩ := (hf.1.1.1 _).mp hj
      obtain ⟨V,gv⟩ := (hg.1.1.1 _).mp hj
      obtain ⟨hu,bu⟩ := hf.2 _ hj _ fu
      obtain ⟨hv,bv⟩ := hg.2 _ hj _ gv
      obtain ⟨T,ht,bt,c⟩ := unionBound (zfc h) ho ha hn nj hu hv bu bv
      refine ⟨T,(hP T).mpr (fun z hz => (hs z).mpr (ht z hz)),ht,bt,?_⟩
      intro x xb xe
      apply c x (real _ xb)
      by_cases xd : rel W x d
      · exact .inr (s x xd xe j hj V gv)
      exact .inl (t x xb xd j hj U fu))
  exact ⟨k,⟨hk,fun n _ U y => ⟨(m n U y).2.1,(m n U y).2.2.1⟩⟩,
    fun x xb xe n _ U y => (m n U y).2.2.2 x xb xe⟩

theorem mergeCategory (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {f g : W} (hf : GroundCodes.Cover (rel W) o a .meager f)
    (hg : GroundCodes.Cover (rel W) o a .meager g) :
    ∃ k, GroundCodes.Cover (rel W) o a .meager k ∧ ∀ x,
      Covered (rel W) o .meager f x ∨ Covered (rel W) o .meager g x →
        Covered (rel W) o .meager k x := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  let test := fun n T => ∀ x, rel W x T ↔ rel W x S ∧ Meets (rel W) f n x ∧ Meets (rel W) g n x
  let meets := fun (f : Option (Option (Option (Fin 3)))) =>
    Core.univ ((Core.eval (some f) v3 v0).imp (insideF v0 v1))
  obtain ⟨k,hk,m⟩ := graphOf Z o test (k := 3)
    (Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓
      (meets (↑₃ 1) ⊓ meets (↑₃ 2))))) ![S,f,g] (by
      intro n T
      simp only [instanceRel,sat_all,sat_iff,sat_inf,memClause,meets,sat_imp,sat_eval,
        insideReal,Option.elim,test,Meets]
      rfl) (by
      intro n _
      obtain ⟨T,hT⟩ := cut Z S (fun x => Meets (rel W) f n x ∧ Meets (rel W) g n x) (k := 3)
        (Core.univ ((Core.eval (↑₂ 0) (↑₂ 2) v0).imp (insideF v0 v1)) ⊓
         Core.univ ((Core.eval (↑₂ 1) (↑₂ 2) v0).imp (insideF v0 v1))) ![f,g,n] (by
          intro x
          simp only [sat_inf,sat_all,sat_imp,sat_eval,insideReal,Option.elim,Meets]
          rfl)
      exact ⟨T,hT,fun U hU => extSet Z fun x => (hU x).trans (hT x).symm⟩)
  refine ⟨k,⟨hk,?_⟩,?_⟩
  · intro n hn T y
    have spec := ((m n T).mp y).2
    refine ⟨fun x hx => (hs x).mp (((spec x).mp hx).1),?_⟩
    intro x hx
    obtain ⟨z,hz,xz,u⟩ := meetOne hf hn hx
    obtain ⟨w,hw,zw,v⟩ := meetOne hg hn hz
    exact ⟨w,hw,fun i hi => zw i (xz i hi),w,(spec w).mpr
      ⟨(hs w).mpr hw,fun U p => insideMono (u U p) zw,v⟩,fun _ h => h⟩
  intro x bad
  have aux (n) (hn : rel W n o) (bad : ¬ (Meets (rel W) f n x ∧ Meets (rel W) g n x)) :
      Covered (rel W) o .meager k x := by
    obtain ⟨T,y⟩ := (hk.1.1 n).mp hn
    refine ⟨n,hn,T,y,?_⟩
    rintro ⟨w,hw,wx⟩
    obtain ⟨_,p,q⟩ := ((((m n T).mp y).2 w).mp hw)
    exact bad ⟨fun U v => insideMono (p U v) wx,fun U v => insideMono (q U v) wx⟩
  rcases bad with ⟨n,hn,U,v,no⟩|⟨n,hn,U,v,no⟩
  · exact aux n hn fun k => no (k.1 U v)
  exact aux n hn fun k => no (k.2 U v)

private theorem categoryTrans (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (b d e : W) (u : Below (rel W) o a .meager b d) (v : Below (rel W) o a .meager d e) :
    Below (rel W) o a .meager b e := by
  obtain ⟨f,hf,t⟩ := u
  obtain ⟨g,hg,s⟩ := v
  obtain ⟨k,hk,u⟩ := mergeCategory h ho ha hf hg
  refine ⟨k,hk,fun x xb xe => u x ?_⟩
  by_cases xd : rel W x d
  · exact .inr (s x xd xe)
  exact .inl (t x xb xd)

theorem closed (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {U : W} (tab : OpenTable (rel W) o a U) :
    ∃ c, Valid (rel W) o c ∧ (∀ x, Holds (rel W) o c x ↔ ¬ Inside (rel W) U x) ∧
      ∀ x, Holds Vmem o.val (liftCode c) x ↔ ¬ Inside Vmem U.val x := by
  obtain ⟨tr,Z⟩ := groundZF W h
  obtain ⟨K,F,r,l⟩ := ClosedCode.layers h ho ha tab
  obtain ⟨c,e⟩ := ClosedCode.shape Z o a U K F r
  have hc := ClosedCode.valid l e
  have eval := ClosedCode.evaluate h ho tab l e
  exact ⟨c,hc,fun x => ((interpretation _ universeZFC W ⟨⟨o.val,o.property⟩,tr,zfc h⟩
    o ho c).2 hc x).trans ((eval x.val).trans (not_congr (insideIff tr U x).symm)),eval⟩

private theorem constGraph (Z : modelsZF (rel W)) (o T : W) :
    ∃ f, graphOn (rel W) f o ∧ ∀ n U, graphValue (rel W) f n U → U = T := by
  obtain ⟨f,k,v⟩ := graphOf Z o (fun _ U => U = T) (k := 1)
    (Core.eq v0 (↑₂ 0)) ![T] (by intro n U; simp only [instanceRel,sat_eq,Option.elim]; rfl)
    (fun _ _ => ⟨T,rfl,fun _ h => h⟩)
  exact ⟨f,k,fun n U g => ((v n U).mp g).2⟩

theorem thickEmpty (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {z : W} (hz : voidSet (rel W) z) : Thick (rel W) o a z := by
  have Z := (groundZF W h).2
  obtain ⟨_,_,b,_,ba⟩ := ha
  obtain ⟨s,hs⟩ := constantWord Z ((ba b).mpr (.inr rfl)) z
  refine ⟨z,closeZero Z ho.1 hz,?_⟩
  intro k hk
  obtain ⟨X,hX,_⟩ := ((finiteSequences _ Z o ho a).2 k hk).1
  obtain ⟨D,hD⟩ := graphOf Z X (kuratowski (rel W) s) (k := 1)
    (Core.pair (↑₂ 0) v1 v0) ![s] (by
      intro x y
      simp only [instanceRel,sat_pair,Option.elim]
      rfl) (fun x _ => pairExists _ Z s x) |>.imp fun _ => And.right
  refine ⟨D,?_,?_⟩
  · intro x hx
    obtain ⟨p,l,_⟩ := pairExists _ Z s x
    exact ⟨p,⟨s,hs,x,⟨hx,Search.noInside hz x⟩,l⟩,(hD x p).mpr ⟨(hX x).mpr hx,l⟩⟩
  intro x y p _ _ u v
  exact (coords Z ((hD x p).mp u).2 ((hD y p).mp v).2).2

theorem build (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (I : Ideal) : ∃ B, Presentation (rel W) o a I B := by
  have Z := (groundZF W h).2
  obtain ⟨z,zo,hz⟩ := ho.1.1
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  have tab : OpenTable (rel W) o a S := fun s m => (hs s).mp m
  have emp : Word (rel W) o a z := by
    refine ⟨z,zo,⟨⟨⟨?_,fun i m => (hz i m).elim⟩,fun i m => (hz i m).elim⟩,?_⟩⟩
    · intro i
      exact ⟨fun m => (hz i m).elim,fun ⟨_,p,m,_⟩ => (hz p m).elim⟩
    exact fun _ _ ⟨p,m,_⟩ => (hz p m).elim
  have den : DenseTable (rel W) o a S := fun s w =>
    ⟨s,w,fun _ m => m,s,(hs s).mpr w,fun _ m => m⟩
  obtain ⟨c,hc,cx,_⟩ := closed h ho ha tab
  obtain ⟨d,hd,dx,_⟩ := closed h ho ha (U := z) (Search.emptyTable hz)
  have full (x) := (dx x).mpr (Search.noInside hz x)
  have cov : ∃ f, GroundCodes.Cover (rel W) o a .meager f := by
    obtain ⟨f,hf,v⟩ := constGraph Z o S
    refine ⟨f,hf,?_⟩
    intro i _ U g
    rw [v i U g]
    exact ⟨tab,den⟩
  refine presentation Z o a I ?_ ?_
    ⟨c,hc,fun x _ t => (cx x).mp t ⟨z,(hs z).mpr emp,fun i m => (hz i m).elim⟩⟩
    ⟨d,hd,fun x _ => full x,?_⟩
  · cases I with
    | meager => exact cov
    | null =>
      obtain ⟨f,hf,v⟩ := constGraph Z o z
      refine ⟨f,hf,?_⟩
      intro i _ U g
      rw [v i U g]
      refine ⟨Search.emptyTable hz,?_⟩
      intro k _
      have no (p) : ¬ Copies (rel W) a i
          (fun t => finiteSeq (rel W) a k t ∧ Inside (rel W) z t) p := by
        rintro ⟨_,_,t,⟨_,m⟩,_⟩
        exact Search.noInside hz t m
      exact ⟨z,fun p v => (no p v).elim,fun p _ _ v => (no p v).elim⟩
  · cases I with
    | null => exact nullTrans h ho ha
    | meager => exact fun b d e _ => categoryTrans h ho ha b d e
  apply (GroundCodes.regularity _ (zfc h) _ _ ho ha d hd I).mpr
  cases I with
  | meager => exact ⟨z,emp,cov.choose,cov.choose_spec,fun x _ _ _ => full x⟩
  | null => exact ⟨z,Search.emptyTable hz,thickEmpty h ho ha hz,fun x _ _ => full x⟩


private theorem valueRule (Z : modelsZF (rel W)) (ho : leastInductive (rel W) o)
    {c : Code W} (hc : Valid (rel W) o c) {x f : W} (t : Checks (rel W) o c x f)
    (i : W) (hi : rel W i c.nodes) :
    graphValue (rel W) f i o ↔ (Trigger (rel W) o c x f i ↔ ¬ rel W i c.neg) := by
  rcases t.2 i hi with ⟨v,e⟩|⟨v,e⟩
  · exact iff_of_true e v
  refine iff_of_false (fun u => ?_) v
  have m := hc.2.1 _ hc.1
  exact ((omegaOrder _ Z _ ho).2 _ m).2.1 ((t.1.1.2 i hi).unique e u |>.symm ▸ m)

/-- Changing the sign at the root complements the result, even when the
root is a child at another gate. A minimal disagreement must be the root. -/
theorem complement (h : ground W) (ho : leastInductive (rel W) o)
    {c : Code W} (hc : Valid (rel W) o c) :
    ∃ d, Valid (rel W) o d ∧ ∀ x, Holds (rel W) o d x ↔ ¬ Holds (rel W) o c x := by
  have Z := (groundZF W h).2
  obtain ⟨N,hN⟩ := cut Z c.nodes (fun i => rel W i c.neg ↔ i ≠ c.root) (k := 2)
    ((Core.mem v0 (some 0)).iff (Core.eq v0 (some 1)).not) ![c.neg,c.root] (by
      intro i
      simp only [sat_iff,memClause,sat_not,sat_eq,Option.elim]
      rfl)
  let d := {c with neg := N}
  have hd : Valid (rel W) o d := hc
  refine ⟨d,hd,?_⟩
  intro x
  obtain ⟨f,hf,u⟩ := GroundCodes.recursion _ (zfc h) o ho c hc x
  obtain ⟨g,hg,v⟩ := GroundCodes.recursion _ (zfc h) o ho d hd x
  have cf := valueRule Z ho hc ((checksIff Z o c x f).mp hf)
  have dg := valueRule Z ho hd ((checksIff Z o d x g).mp hg)
  let bad := fun i => i = c.root ∨ ¬ (graphValue (rel W) f i o ↔ graphValue (rel W) g i o)
  obtain ⟨A,hA⟩ := cut Z c.nodes bad (k := 4)
    (Core.eq v0 (some 0) ⊔ ((Core.eval (some 1) v0 (some 3)).iff
      (Core.eval (some 2) v0 (some 3))).not) ![c.root,f,g,o] (by
        intro i
        simp only [sat_or,sat_eq,sat_not,sat_iff,sat_eval,Option.elim]
        rfl)
  obtain ⟨i,m,minimal⟩ := hc.2.2 A (fun j hj => ((hA j).mp hj).1)
    ⟨c.root,(hA _).mpr ⟨hc.1,.inl rfl⟩⟩
  obtain ⟨hi,fail⟩ := (hA i).mp m
  have eq : Trigger (rel W) o c x f i ↔ Trigger (rel W) o d x g i := by
    refine or_congr (exists_congr fun j => and_congr_right fun hj => and_congr_right
      fun edge => ?_) Iff.rfl
    by_contra no
    exact minimal j ((hA j).mpr ⟨hj,.inr no⟩) edge
  have root : i = c.root := by
    by_contra ne
    apply fail.resolve_left ne
    rw [cf i hi,dg i hi,eq]
    have k : rel W i d.neg ↔ rel W i c.neg := by
      simp [d,hN,hi,ne]
    rw [k]
  subst i
  have sign : rel W c.root d.neg ↔ ¬ rel W c.root c.neg := by
    simp [d,hN,hi]
  have lc : Holds (rel W) o c x ↔ graphValue (rel W) f c.root o :=
    ⟨fun ⟨y,t,b⟩ => by rwa [u y t] at b,fun b => ⟨f,hf,b⟩⟩
  have ld : Holds (rel W) o d x ↔ graphValue (rel W) g c.root o :=
    ⟨fun ⟨y,t,b⟩ => by rw [v y t] at b; exact b,fun b => ⟨g,hg,b⟩⟩
  rw [ld,lc,cf _ hi,dg _ hi,eq,sign]
  generalize Trigger (rel W) o d x g c.root = P
  generalize rel W c.root c.neg = Q
  by_cases q : Q <;> simp [q]

theorem complementClass (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B) (b p) (v : graphValue (rel W) B.Q b p) :
    ∃ d q, graphValue (rel W) B.Q d q ∧
      ∀ x, rel W x d ↔ finiteSeq (rel W) a o x ∧ ¬ rel W x b := by
  obtain ⟨_,_,_,_,_,_,den,dom,ran,_⟩ := pres
  obtain ⟨c,t⟩ := (ran b p v).2
  obtain ⟨e,he,k⟩ := complement h ho t.1
  obtain ⟨d,w⟩ := den e he
  obtain ⟨q,g,_⟩ := (dom d).mp ⟨e,w⟩
  exact ⟨d,q,g,fun x => (w.2 x).trans (and_congr_right fun hx =>
    (k x).trans (not_congr ((t.2 x).trans (and_iff_right hx)).symm))⟩


theorem approximate (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a .meager B)
    {b p} (bp : graphValue (rel W) B.Q b p) :
    ∃ U f, OpenTable (rel W) o a U ∧ GroundCodes.Cover (rel W) o a .meager f ∧
      (∀ x, finiteSeq (rel W) a o x → ¬ Covered (rel W) o .meager f x →
        (rel W x b ↔ Inside (rel W) U x)) ∧
      ∀ s q, rel W s U → Cylinder (rel W) o a B s q → graphValue (rel W) B.T q p := by
  obtain ⟨_,_,_,_,_,_,_,_,ran,_,le,_⟩ := pres
  obtain ⟨c,t⟩ := (ran _ _ bp).2
  obtain ⟨U,hu,f,hf,u⟩ := openApproximation (zfc h) ho a t.1
  have app (x) (hx : finiteSeq (rel W) a o x) (no : ¬ Covered (rel W) o .meager f x) :=
    (t.2 x).trans ((and_iff_right hx).trans (u x hx no))
  refine ⟨U,f,hu,hf,app,?_⟩
  rintro s q m ⟨_,d,dq,r⟩
  refine (le d b q p dq bp).mpr ⟨f,hf,?_⟩
  intro x xd xb
  obtain ⟨hx,sx⟩ := (r x).mp xd
  by_contra no
  exact xb ((app x hx no).mpr ⟨s,m,sx⟩)

theorem separativeCategory (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (p q : W) (hp : rel W p B.B) (hq : rel W q B.B)
    (bad : ¬ graphValue (rel W) B.T p q) :
    ∃ s, rel W s B.P ∧ graphValue (rel W) B.T s p ∧
      ∀ t, rel W t B.P → graphValue (rel W) B.T t s → ¬ graphValue (rel W) B.T t q := by
  have cyl := categoryCylinders h ho ha pres
  have app := fun {b p} (bp : graphValue (rel W) B.Q b p) => approximate h ho pres bp
  have comp := complementClass h ho pres
  have positive {w l} (u : Cylinder (rel W) o a B w l) := cylinderPositive (groundZF W h).2 pres cyl u
  obtain ⟨po,_,_,pos,ord,_,_,_,ran,onto,le,_⟩ := pres
  obtain ⟨b,bp⟩ := onto p hp
  obtain ⟨d,dq⟩ := onto q hq
  obtain ⟨e,r,er,ec⟩ := comp d q dq
  obtain ⟨U,f,hu,hf,ub,up⟩ := app bp
  obtain ⟨V,g,hv,hg,ve,vr⟩ := app er
  obtain ⟨k,hk,both⟩ := mergeCategory h ho ha hf hg
  have ex : ∃ x, rel W x b ∧ ¬ rel W x d ∧ ¬ Covered (rel W) o .meager k x := by
    by_contra! no
    exact bad ((le b d p q bp dq).mpr ⟨k,hk,no⟩)
  obtain ⟨x,xb,xd,no⟩ := ex
  obtain ⟨_,_,t⟩ := (ran b p bp).2
  have hx := ((t x).mp xb).1
  obtain ⟨u,mu,ux⟩ := (ub x hx (fun y => no (both x (.inl y)))).mp xb
  obtain ⟨v,mv,vx⟩ := (ve x hx (fun y => no (both x (.inr y)))).mp ((ec x).mpr ⟨hx,xd⟩)
  obtain ⟨i,hi,ci⟩ := cyl.1 u (hu _ mu)
  obtain ⟨j,hj,cj⟩ := cyl.1 v (hv _ mv)
  have tr := po.1.1.2.2.2
  have hr := (ran e r er).1
  have common : ∃ s, rel W s B.P ∧ graphValue (rel W) B.T s p ∧ graphValue (rel W) B.T s r := by
    rcases comparablePrefixes (groundZF W h).2 ho (hu _ mu) (hv _ mv) hx ux vx with uv|vu
    · exact ⟨j,hj,tr j i p ((pos j).mp hj).1 ((pos i).mp hi).1 hp
        ((ord j i hj hi).mp ((cyl.2.1 v u j i cj ci).mpr uv)) (up u i mu ci),vr v j mv cj⟩
    exact ⟨i,hi,up u i mu ci,tr i j r ((pos i).mp hi).1 ((pos j).mp hj).1 hr
      ((ord i j hi hj).mp ((cyl.2.1 u v i j ci cj).mpr vu)) (vr v j mv cj)⟩
  obtain ⟨s,hs,sp,sr⟩ := common
  refine ⟨s,hs,sp,?_⟩
  intro t ht ts tq
  obtain ⟨w,l,⟨hw,z,zl,wz⟩,lt⟩ := cyl.2.2 rfl t ht
  have hl := (ran z l zl).1
  have tl := (ord l t (positive (show Cylinder (rel W) o a B w l from ⟨hw,z,zl,wz⟩)) ht).mp lt
  have tb := ((pos t).mp ht).1
  obtain ⟨f',hf',fd⟩ := (le z d l q zl dq).mp (tr l t q hl tb hq tl tq)
  obtain ⟨g',hg',ge⟩ := (le z e l r zl er).mp
    (tr l t r hl tb hr tl (tr t s r tb ((pos s).mp hs).1 hr ts sr))
  obtain ⟨_,_,j',_,ja⟩ := ha
  obtain ⟨y,hy,wy,m,n⟩ := avoidBoth (zfc h) ho ⟨j',(ja j').mpr (.inr rfl)⟩ hf' hg' hw
  have yz := (wz y).mpr ⟨hy,wy⟩
  exact m (fd y yz fun yd => n (ge y yz fun ye => ((ec y).mp ye).2 yd))

theorem categoryJoin (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a .meager B)
    (A : W) (sub : incl (rel W) A B.B) : ∃ j, PredenseJoin (rel W) B A j := by
  have Z := (groundZF W h).2
  have cyl := categoryCylinders h ho ha pres
  obtain ⟨S,L,hs,l⟩ := cylinderGraph h ho ha pres cyl
  let test := fun s => ∃ r, graphValue (rel W) L s r ∧ ∃ p, rel W p A ∧ graphValue (rel W) B.T r p
  obtain ⟨U,hU⟩ := cut Z S test (k := 3) (Core.exist (Core.eval (↑₂ 0) v1 v0 ⊓
    Core.bex (↑₂ 1) (Core.eval (↑₃ 2) v1 v0))) ![L,A,B.T] (by
      intro s
      simp only [sat_ex,sat_inf,sat_eval,sat_bex,Option.elim]
      rfl)
  have tab : OpenTable (rel W) o a U := fun s m => (hs s).mp ((hU s).mp m).1
  obtain ⟨c,hc,e,_⟩ := closed h ho ha tab
  obtain ⟨d,hd,neg⟩ := complement h ho hc
  have sep := separativeCategory h ho ha pres
  have app := fun {b p} (bp : graphValue (rel W) B.Q b p) => approximate h ho pres bp
  have positive {w r} (u : Cylinder (rel W) o a B w r) := cylinderPositive Z pres cyl u
  obtain ⟨po,_,_,pos,ord,_,den,dom,ran,onto,le,_⟩ := pres
  obtain ⟨b,hb⟩ := den d hd
  obtain ⟨j,bj,_⟩ := (dom b).mp ⟨d,hb⟩
  have jb := (ran b j bj).1
  have spec (x) : rel W x b ↔ finiteSeq (rel W) a o x ∧ Inside (rel W) U x :=
    (hb.2 x).trans (and_congr_right' ((neg x).trans ((not_congr (e x)).trans not_not)))
  have tr := po.1.1.2.2.2
  have pre (r) (hr : rel W r B.P) (rj : graphValue (rel W) B.T r j) :
      ∃ p, rel W p A ∧ ∃ s, rel W s B.P ∧ graphValue (rel W) B.T s r ∧
        graphValue (rel W) B.T s p := by
    obtain ⟨w,t,cw,tr'⟩ := cyl.2.2 rfl r hr
    have ht := positive cw
    have tb := ((pos t).mp ht).1
    have rb := ((pos r).mp hr).1
    have rt := (ord t r ht hr).mp tr'
    obtain ⟨hw,z,zt,wz⟩ := cw
    obtain ⟨f,hf,m⟩ := (le z b t j zt bj).mp (tr t r j tb rb jb rt rj)
    obtain ⟨_,_,i,_,ia⟩ := ha
    obtain ⟨x,hx,wx,no,_⟩ := avoidBoth (zfc h) ho ⟨i,(ia i).mpr (.inr rfl)⟩ hf hf hw
    have xb : rel W x b := by
      by_contra bad
      exact no (m x ((wz x).mpr ⟨hx,wx⟩) bad)
    obtain ⟨u,mu,ux⟩ := ((spec x).mp xb).2
    obtain ⟨_,s,v,p,mp,sp⟩ := (hU u).mp mu
    have cs := (l u s).mp v
    have ps := positive cs
    have sb := ((pos s).mp ps).1
    rcases comparablePrefixes Z ho hw cs.1 hx wx ux with wu|uw
    · have st := (ord s t ps ht).mp ((cyl.2.1 u w s t cs ⟨hw,z,zt,wz⟩).mpr wu)
      exact ⟨p,mp,s,ps,tr s t r sb tb rb st rt,sp⟩
    have ts := (ord t s ht ps).mp ((cyl.2.1 w u t s ⟨hw,z,zt,wz⟩ cs).mpr uw)
    exact ⟨p,mp,t,ht,rt,tr t s p tb sb (sub p mp) ts sp⟩
  refine ⟨j,⟨jb,?_,?_⟩,pre⟩
  · intro p hp
    obtain ⟨z,v⟩ := onto p (sub _ hp)
    obtain ⟨V,f,t,hf,approxV,under⟩ := app v
    refine (le z b p j v bj).mpr ⟨f,hf,?_⟩
    intro x xz no
    obtain ⟨_,_,r⟩ := (ran z p v).2
    have hx := ((r x).mp xz).1
    by_contra avoid
    obtain ⟨s,m,sx⟩ := (approxV x hx avoid).mp xz
    obtain ⟨q,_,cs⟩ := cyl.1 s (t _ m)
    exact no ((spec x).mpr ⟨hx,s,(hU s).mpr
      ⟨(hs s).mpr (t _ m),q,(l s q).mpr cs,p,hp,under s q m cs⟩,sx⟩)
  intro q hq upper
  by_contra bad
  obtain ⟨r,hr,rj,no⟩ := sep j q jb hq bad
  obtain ⟨p,m,s,ps,sr,sp⟩ := pre r hr rj
  exact no s ps sr (tr s p q ((pos s).mp ps).1 (sub _ m) hq sp (upper p m))

/-- A single set representing the six parameters, for internal choice. -/
def Pack {M : Type u} (E : M → M → Prop) (c : Code M) (z : M) : Prop :=
  ∃ s t u v, kuratowski E c.nodes c.edges s ∧ kuratowski E c.root c.neg t ∧
    kuratowski E c.indices c.digits u ∧ kuratowski E s t v ∧ kuratowski E v u z

theorem packUnique (Z : modelsZF (rel W)) {c d : Code W} {z : W}
    (p : Pack (rel W) c z) (q : Pack (rel W) d z) : c = d := by
  obtain ⟨s,t,u,v,a,b,e,f,g⟩ := p
  obtain ⟨s',t',u',v',a',b',e',f',g'⟩ := q
  obtain ⟨rfl,rfl⟩ := coords Z g g'
  obtain ⟨rfl,rfl⟩ := coords Z f f'
  cases c
  cases d
  obtain ⟨rfl,rfl⟩ := coords Z a a'
  obtain ⟨rfl,rfl⟩ := coords Z b b'
  obtain ⟨rfl,rfl⟩ := coords Z e e'
  rfl

private def packF (N R r C I D z : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (Core.pair (↑₄ N) (↑₄ R) v3 ⊓ (Core.pair (↑₄ r) (↑₄ C) v2 ⊓
     (Core.pair (↑₄ I) (↑₄ D) v1 ⊓ (Core.pair v3 v2 v0 ⊓ Core.pair v0 v1 (↑₄ z))))))))

private theorem packReal (v : α → W) (N R r C I D z : α) :
    Core.satisfies (rel W) (packF N R r C I D z) v ↔
      Pack (rel W) ⟨v N,v R,v r,v C,v I,v D⟩ (v z) := by
  simp only [packF,sat_ex,sat_inf,sat_pair,Option.elim]
  rfl

private def chooseF : BinaryForm (Fin 2) :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    (packF v5 v4 v3 v2 v1 v0 (↑₆ v0) ⊓
      denotesF (↑₆ (↑₂ 0)) (↑₆ (↑₂ 1)) (↑₆ v1) v5 v4 v3 v2 v1 v0))))))

theorem chooseCodes (h : ground W) (o a F : W)
    (borel : ∀ b, rel W b F → ∃ c, Denotes (rel W) o a c b) :
    ∃ f, graphOn (rel W) f F ∧ ∀ b z, graphValue (rel W) f b z →
      ∃ c, Pack (rel W) c z ∧ Denotes (rel W) o a c b := by
  have Z := (groundZF W h).2
  obtain ⟨X,hx⟩ := pointSpace Z o a
  let test := fun b z => ∃ c, Pack (rel W) c z ∧ Denotes (rel W) o a c b
  have spec (b z) : instanceRel (rel W) chooseF ![o,X] b z ↔ test b z := by
    simp only [instanceRel,chooseF,sat_ex,sat_inf,packReal]
    have aux (N R r C I D : W) := denotesReal (a := a) Z
      (fun i => i.elim D (fun j => j.elim I (fun k => k.elim C (fun l => l.elim r
        (fun m => m.elim R (fun n => n.elim N (fun t => t.elim z (fun u => u.elim b ![o,X]))))))))
      (↑₆ (↑₂ 0)) (↑₆ (↑₂ 1)) (↑₆ v1) v5 v4 v3 v2 v1 v0 hx
    constructor
    · rintro ⟨N,R,r,C,I,D,k,m⟩
      exact ⟨_,k,(aux N R r C I D).mp m⟩
    rintro ⟨⟨N,R,r,C,I,D⟩,k,m⟩
    exact ⟨N,R,r,C,I,D,k,(aux N R r C I D).mpr m⟩
  obtain ⟨B,t⟩ := collectionScheme _ Z chooseF ![o,X] F (by
    intro b m
    obtain ⟨c,hc⟩ := borel b m
    obtain ⟨s,hs,_⟩ := pairExists _ Z c.nodes c.edges
    obtain ⟨t,ht,_⟩ := pairExists _ Z c.root c.neg
    obtain ⟨u,hu,_⟩ := pairExists _ Z c.indices c.digits
    obtain ⟨v,hv,_⟩ := pairExists _ Z s t
    obtain ⟨z,hz,_⟩ := pairExists _ Z v u
    exact ⟨z,(spec b z).mpr ⟨c,⟨s,t,u,v,hs,ht,hu,hv,hz⟩,hc⟩⟩)
  obtain ⟨f,hf,r⟩ := uniform Z (choiceGround h) F B test chooseF ![o,X] spec (by
    intro b m
    obtain ⟨z,k,w⟩ := t b m
    exact ⟨z,k,(spec b z).mp w⟩)
  exact ⟨f,hf,fun b z v => (r b z v).2⟩

open ClosedCode
open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

structure Numbering (W : Set ZFSet.{u}) (o F L r : W) : Prop where
  root : rel W r o
  existsLabel : ∀ b i, rel W b F → rel W i o → ∃ q, Label W L b i q
  bounds : ∀ {b i q}, Label W L b i q → rel W b F ∧ rel W i o ∧ rel W q o ∧ q ≠ r
  unique : ∀ {b i q t}, Label W L b i q → Label W L b i t → q = t
  inj : ∀ {b i d j q}, Label W L b i q → Label W L d j q → b = d ∧ i = j

theorem numbering (h : ground W) (ho : leastInductive (rel W) o) {F : W}
    (count : Core.Forcing.atMostCountable (rel W) F) :
    ∃ L r, Numbering W o F L r := by
  have Z := (groundZF W h).2
  obtain ⟨w,hw,f,hf,fr,fi⟩ := count
  have eq : w = o := extSet Z fun x => ⟨hw.2 o ho.1 x,ho.2 w hw.1 x⟩
  subst w
  obtain ⟨P,hP,_,⟨K,funK,kr,ki⟩,_⟩ := infiniteSquare _ Z (choiceGround h) o o
    (initialOmega Z ho) ho (fun _ e => e)
  obtain ⟨X,hX,_⟩ := existsProduct _ Z F o
  let test := fun x q => ∃ b i j z n, kuratowski (rel W) b i x ∧ graphValue (rel W) f b j ∧
    kuratowski (rel W) j i z ∧ graphValue (rel W) K z n ∧ nextSet (rel W) n q
  obtain ⟨L,hL,k⟩ := uniform Z (choiceGround h) X o test (n := 2)
    (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
      (Core.pair v4 v3 (↑₅ v1) ⊓ (Core.eval (↑₆ (some 0)) v4 v2 ⊓
        (Core.pair v2 v3 v1 ⊓ (Core.eval (↑₆ (some 1)) v1 v0 ⊓ Core.successor v0 v5)))))))))
    ![f,K] (by
      intro x q
      simp only [instanceRel,sat_ex,sat_inf,sat_pair,sat_eval,Compiler.sat_succ,Option.elim,test]
      rfl) (by
      intro x hx
      obtain ⟨b,hb,i,hi,t⟩ := (hX x).mp hx
      obtain ⟨j,v⟩ := (hf.1.1 b).mp hb
      obtain ⟨z,p,_⟩ := pairExists _ Z j i
      obtain ⟨n,l⟩ := (funK.1.1 _).mp ((hP z).mpr ⟨j,fr _ _ v,i,hi,p⟩)
      obtain ⟨q,hq,s⟩ := ho.1.2 n ((kr n).mpr ⟨z,l⟩)
      exact ⟨q,hq,b,i,j,z,n,t,v,p,l,s⟩)
  obtain ⟨r,hr,void⟩ := ho.1.1
  refine ⟨L,r,hr,?_,?_,?_,?_⟩
  · intro b i hb hi
    obtain ⟨z,p,_⟩ := pairExists _ Z b i
    obtain ⟨q,v⟩ := (hL.1.1 _).mp ((hX z).mpr ⟨b,hb,i,hi,p⟩)
    exact ⟨q,z,p,v⟩
  · rintro b i q ⟨z,p,v⟩
    obtain ⟨b',hb,i',hi,p'⟩ := (hX z).mp ((hL.1.1 z).mpr ⟨q,v⟩)
    obtain ⟨rfl,rfl⟩ := coords Z p p'
    obtain ⟨m,_,_,_,_,n,_,_,_,_,s⟩ := k _ _ v
    exact ⟨hb,hi,m,fun e => void n (e ▸ (s n).mpr (.inr rfl))⟩
  · rintro b i q t ⟨z,p,v⟩ ⟨y,p',u⟩
    have e := (pairExists _ Z b i).unique p p'
    subst y
    exact (hL.1.2 z ((hL.1.1 z).mpr ⟨_,v⟩)).unique v u
  rintro b i d j q ⟨x,p,v⟩ ⟨y,w,u⟩
  obtain ⟨_,a,l,m,s,n,p',am,t,sn,g⟩ := k _ _ v
  obtain ⟨_,a',l',m',s',n',w',am',t',sn',g'⟩ := k _ _ u
  obtain ⟨rfl,rfl⟩ := coords Z p p'
  obtain ⟨rfl,rfl⟩ := coords Z w w'
  have en : n = n' := by
    by_contra ne
    have nn := ((g' n).mp ((g n).mpr (.inr rfl))).resolve_right ne
    have mm := ((g n').mp ((g' n').mpr (.inr rfl))).resolve_right (Ne.symm ne)
    have hn := (kr n).mpr ⟨s,sn⟩
    exact ((omegaOrder _ Z _ ho).2 n hn).2.1 (((omegaOrder _ Z _ ho).2 n hn).1 _ mm _ nn)
  subst n'
  have es := ki _ _ _ sn sn'
  subst s'
  obtain ⟨rfl,rfl⟩ := coords Z t t'
  exact ⟨fi _ _ _ am am',rfl⟩

local notation "↑₇" x:max => some (↑₆ x)
local notation "↑₈" x:max => some (↑₇ x)
local notation "v6" => some (v5)
local notation "v7" => some (v6)

inductive Field
  | neg | edge | index | bit

def Selected (W : Set ZFSet.{u}) (f b : W) (c : Code W) :=
  ∃ z, graphValue (rel W) f b z ∧ Pack (rel W) c z

def Gate (W : Set ZFSet.{u}) (L f q b i : W) (c : Code W) :=
  Label W L b i q ∧ Selected W f b c ∧ rel W i c.nodes

def Test (W : Set ZFSet.{u}) (L r : W) (k : Field) (c : Code W) (b i t : W) : Prop :=
  match k with
  | .neg => rel W i c.neg
  | .edge => (i = c.root ∧ t = r) ∨
    ∃ j, Label W L b j t ∧ rel W j c.nodes ∧ graphValue (rel W) c.edges i j
  | .index => graphValue (rel W) c.indices i t
  | .bit => graphValue (rel W) c.digits i t

def Entry (W : Set ZFSet.{u}) (L f r : W) (k : Field) (q t : W) :=
  ∃ b i c, Gate W L f q b i c ∧ Test W L r k c b i t

private def selectedF (f b N R r C I D : α) : Form α :=
  Core.exist (Core.eval (some f) (some b) v0 ⊓
    packF (some N) (some R) (some r) (some C) (some I) (some D) v0)

private def testF (k : Field) (L r b i N R root C I D t : α) : Form α :=
  match k with
  | .neg => Core.mem i C
  | .edge => (Core.eq i root ⊓ Core.eq t r) ⊔
    Core.exist (labelF (some L) (some b) v0 (some t) ⊓
      (Core.mem v0 (some N) ⊓ Core.eval (some R) (some i) v0))
  | .index => Core.eval I i t
  | .bit => Core.eval D i t

private def entryF (k : Field) (L f r q t : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (Core.exist
    ((labelF (↑₈ L) v7 v6 (↑₈ q) ⊓
      (selectedF (↑₈ f) v7 v5 v4 v3 v2 v1 v0 ⊓ Core.mem v6 v5)) ⊓
      testF k (↑₈ L) (↑₈ r) v7 v6 v5 v4 v3 v2 v1 v0 (↑₈ t)))))))))

private theorem labelReal (v : α → W) (K i j n : α) :
    Core.satisfies (rel W) (labelF K i j n) v ↔ Label W (v K) (v i) (v j) (v n) := by
  simp only [labelF,sat_ex,sat_inf,sat_pair,sat_eval,Option.elim,Label]

private theorem selectedReal (v : α → W) (f b N R r C I D : α) :
    Core.satisfies (rel W) (selectedF f b N R r C I D) v ↔
      Selected W (v f) (v b) ⟨v N,v R,v r,v C,v I,v D⟩ := by
  simp only [selectedF,sat_ex,sat_inf,sat_eval,packReal,Option.elim,Selected]

private theorem testReal (v : α → W) (k : Field) (L r b i N R root C I D t : α) :
    Core.satisfies (rel W) (testF k L r b i N R root C I D t) v ↔
      Test W (v L) (v r) k ⟨v N,v R,v root,v C,v I,v D⟩ (v b) (v i) (v t) := by
  cases k <;> simp only [testF,sat_or,sat_eq,sat_inf,sat_ex,sat_eval,labelReal,memClause,Option.elim,Test]

private theorem entryReal (v : α → W) (k : Field) (L f r q t : α) :
    Core.satisfies (rel W) (entryF k L f r q t) v ↔
      Entry W (v L) (v f) (v r) k (v q) (v t) := by
  simp only [entryF,sat_ex,sat_inf,testReal,labelReal,selectedReal,memClause,Option.elim]
  constructor
  · rintro ⟨b,i,N,R,a,C,I,D,m⟩
    exact ⟨b,i,⟨N,R,a,C,I,D⟩,m⟩
  rintro ⟨b,i,⟨N,R,a,C,I,D⟩,m⟩
  exact ⟨b,i,N,R,a,C,I,D,m⟩

structure SumCode (W : Set ZFSet.{u}) (o L f r : W) (d : Code W) : Prop where
  nodes : d.nodes = o
  root : d.root = r
  neg : ∀ q, rel W q d.neg ↔ rel W q o ∧ Entry W L f r .neg q q
  edge : ∀ q t, graphValue (rel W) d.edges q t ↔ rel W q o ∧ rel W t o ∧ Entry W L f r .edge q t
  index : ∀ q t, graphValue (rel W) d.indices q t ↔ rel W q o ∧ rel W t o ∧ Entry W L f r .index q t
  bit : ∀ q t, graphValue (rel W) d.digits q t ↔ rel W q o ∧ rel W t o ∧ Entry W L f r .bit q t

theorem sumCode (Z : modelsZF (rel W)) (o L f r : W) : ∃ d, SumCode W o L f r d := by
  have table (k : Field) := relationOf Z o o (Entry W L f r k) (k := 3)
    (entryF k (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0) ![L,f,r] (by
      intro q t
      simp only [instanceRel,entryReal,Option.elim]
      rfl)
  obtain ⟨R,_,e⟩ := table .edge
  obtain ⟨I,_,i⟩ := table .index
  obtain ⟨D,_,d⟩ := table .bit
  obtain ⟨C,c⟩ := cut Z o (fun q => Entry W L f r .neg q q) (k := 3)
    (entryF .neg (some 0) (some 1) (some 2) v0 v0) ![L,f,r] (by
      intro q
      simp only [entryReal,Option.elim]
      rfl)
  exact ⟨⟨o,R,r,C,I,D⟩,rfl,rfl,c,e,i,d⟩

structure Family (W : Set ZFSet.{u}) (o a F f : W) : Prop where
  graph : graphOn (rel W) f F
  desc : ∀ b z, graphValue (rel W) f b z → ∃ c, Pack (rel W) c z ∧ Denotes (rel W) o a c b

variable {L f F r : W} {c d : Code W}
omit [Nonempty W] in
theorem Family.get (fam : Family W o a F f) {b} (hb : rel W b F) :
    ∃ c, Selected W f b c ∧ Denotes (rel W) o a c b := by
  obtain ⟨z,v⟩ := (fam.graph.1.1 b).mp hb
  obtain ⟨c,t,m⟩ := fam.desc b z v
  exact ⟨c,⟨z,v,t⟩,m⟩

theorem Family.unique (Z : modelsZF (rel W)) (fam : Family W o a F f)
    {b} (p : Selected W f b c) (q : Selected W f b d) : c = d := by
  obtain ⟨z,v,s⟩ := p
  obtain ⟨y,u,t⟩ := q
  have e := (fam.graph.1.2 b ((fam.graph.1.1 b).mpr ⟨z,v⟩)).unique u v
  subst y
  exact packUnique Z s t

theorem Family.denotes (Z : modelsZF (rel W)) (fam : Family W o a F f)
    {b} (p : Selected W f b c) : Denotes (rel W) o a c b := by
  obtain ⟨z,v,t⟩ := p
  obtain ⟨d,s,u⟩ := fam.desc _ _ v
  exact packUnique Z s t ▸ u

theorem entryAt (Z : modelsZF (rel W)) (fam : Family W o a F f)
    (num : Numbering W o F L r) {b i q} (g : Gate W L f q b i c) (k : Field) (t : W) :
    Entry W L f r k q t ↔ Test W L r k c b i t := by
  refine ⟨?_,fun m => ⟨b,i,c,g,m⟩⟩
  rintro ⟨b',i',c',p,u⟩
  obtain ⟨rfl,rfl⟩ := num.inj g.1 p.1
  exact fam.unique Z p.2.1 g.2.1 ▸ u

omit [Nonempty W] in
theorem noEntry (num : Numbering W o F L r) (k : Field) (t : W) :
    ¬ Entry W L f r k r t := by
  rintro ⟨b,i,c,g,_⟩
  exact (num.bounds g.1).2.2.2 rfl

theorem incoming (Z : modelsZF (rel W)) (fam : Family W o a F f)
    (num : Numbering W o F L r) (s : SumCode W o L f r d)
    {b i q} (g : Gate W L f q b i c) {t} (edge : graphValue (rel W) d.edges t q) :
    ∃ j, Gate W L f t b j c ∧ graphValue (rel W) c.edges j i := by
  obtain ⟨_,_,b',j,c',p,u⟩ := (s.edge _ _).mp edge
  rcases u with ⟨_,e⟩|⟨i',l,_,v⟩
  · exact ((num.bounds g.1).2.2.2 e).elim
  obtain ⟨rfl,rfl⟩ := num.inj g.1 l
  have eq := fam.unique Z p.2.1 g.2.1
  subst c'
  exact ⟨j,p,v⟩

theorem sumValid (Z : modelsZF (rel W)) (fam : Family W o a F f)
    (num : Numbering W o F L r) (s : SumCode W o L f r d) : Valid (rel W) o d := by
  refine ⟨by rw [s.nodes,s.root]; exact num.root,by rw [s.nodes]; exact fun _ e => e,?_⟩
  rintro A sub ⟨z,hz⟩
  by_contra no
  have prev (q) (m : rel W q A) : ∃ t, rel W t A ∧ graphValue (rel W) d.edges t q := by
    by_contra bad
    exact no ⟨q,m,fun t ht u => bad ⟨t,ht,u⟩⟩
  obtain ⟨q,m,e⟩ := prev z hz
  obtain ⟨_,_,b,i,c,g,_⟩ := (s.edge _ _).mp e
  obtain ⟨X,hX⟩ := cut Z c.nodes (fun i => ∃ q, rel W q A ∧ Label W L b i q)
    (k := 3) (Core.bex (some 0) (labelF (↑₂ 1) (↑₂ 2) v1 v0)) ![A,L,b] (by
      intro x
      simp only [sat_bex,labelReal,Option.elim]
      rfl)
  obtain ⟨j,jm,minimal⟩ := (fam.denotes Z g.2.1).1.2.2 X
    (fun k hk => ((hX k).mp hk).1) ⟨i,(hX i).mpr ⟨g.2.2,q,m,g.1⟩⟩
  obtain ⟨jc,t,tm,lab⟩ := (hX j).mp jm
  obtain ⟨w,wm,edge⟩ := prev t tm
  obtain ⟨k,u,v⟩ := incoming Z fam num s
    (show Gate W L f t b j c from ⟨lab,g.2.1,jc⟩) edge
  exact minimal k ((hX k).mpr ⟨u.2.2,w,wm,u.1⟩) v


theorem gateValue (Z : modelsZF (rel W)) (ho : leastInductive (rel W) o)
    (fam : Family W o a F f) (num : Numbering W o F L r) (s : SumCode W o L f r d)
    {x u v b : W} (sel : Selected W f b c)
    (cu : Checks (rel W) o c x u) (dv : Checks (rel W) o d x v)
    (i q) (ic : rel W i c.nodes) (l : Label W L b i q) :
    graphValue (rel W) u i o ↔ graphValue (rel W) v q o := by
  let bad := fun i => ∃ q, Label W L b i q ∧
    ¬ (graphValue (rel W) u i o ↔ graphValue (rel W) v q o)
  obtain ⟨A,hA⟩ := cut Z c.nodes bad (k := 5)
    (Core.exist (labelF (↑₂ 0) (↑₂ 1) v1 v0 ⊓
      ((Core.eval (↑₂ 2) v1 (↑₂ 4)).iff (Core.eval (↑₂ 3) v0 (↑₂ 4))).not))
    ![L,b,u,v,o] (by
      intro j
      simp only [sat_ex,sat_inf,labelReal,sat_not,sat_iff,sat_eval,Option.elim]
      rfl)
  have hc := (fam.denotes Z sel).1
  by_contra fail
  obtain ⟨j,hj,minimal⟩ := hc.2.2 A (fun k hk => ((hA k).mp hk).1)
    ⟨i,(hA i).mpr ⟨ic,q,l,fail⟩⟩
  obtain ⟨jc,t,lab,no⟩ := (hA j).mp hj
  have g : Gate W L f t b j c := ⟨lab,sel,jc⟩
  obtain ⟨hb,_,ht,_⟩ := num.bounds lab
  have prev (k w) (gate : Gate W L f w b k c) (e : graphValue (rel W) c.edges k j) :
      graphValue (rel W) u k o ↔ graphValue (rel W) v w o := by
    by_contra ne
    exact minimal k ((hA k).mpr ⟨gate.2.2,w,gate.1,ne⟩) e
  apply no
  rw [valueRule Z ho hc cu j jc,valueRule Z ho (sumValid Z fam num s) dv t (s.nodes.symm ▸ ht)]
  have neg : rel W t d.neg ↔ rel W j c.neg :=
    (s.neg t).trans ((and_iff_right ht).trans (entryAt Z fam num g .neg t))
  rw [neg]
  refine iff_congr ?_ Iff.rfl
  apply or_congr
  · constructor
    · rintro ⟨k,kc,e,ku⟩
      obtain ⟨w,wl⟩ := num.existsLabel b k hb (hc.2.1 k kc)
      have hw := (num.bounds wl).2.2.1
      have gate : Gate W L f w b k c := ⟨wl,sel,kc⟩
      exact ⟨w,s.nodes.symm ▸ hw,(s.edge w t).mpr ⟨hw,ht,b,k,c,gate,
        .inr ⟨j,lab,jc,e⟩⟩,(prev k w gate e).mp ku⟩
    rintro ⟨w,_,e,wv⟩
    obtain ⟨k,gate,r⟩ := incoming Z fam num s g e
    exact ⟨k,gate.2.2,r,(prev k w gate r).mpr wv⟩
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

theorem sumHolds (h : ground W) (ho : leastInductive (rel W) o)
    (fam : Family W o a F f) (num : Numbering W o F L r) (s : SumCode W o L f r d)
    {x} (hx : finiteSeq (rel W) a o x) :
    Holds (rel W) o d x ↔ ∃ b, rel W b F ∧ rel W x b := by
  have Z := (groundZF W h).2
  have hd := sumValid Z fam num s
  obtain ⟨v,hv,uv⟩ := GroundCodes.recursion _ (zfc h) o ho d hd x
  have dv := (checksIff Z o d x v).mp hv
  have atRoot : Holds (rel W) o d x ↔ Trigger (rel W) o d x v r := by
    have neg : ¬ rel W r d.neg := fun m =>
      noEntry num .neg r (((s.neg r).mp m).2)
    have ev : Holds (rel W) o d x ↔ graphValue (rel W) v d.root o :=
      ⟨fun ⟨y,t,b⟩ => by rwa [uv y t] at b,fun b => ⟨v,hv,b⟩⟩
    rw [ev,s.root,valueRule Z ho hd dv r (s.nodes.symm ▸ num.root)]
    simp [neg]
  rw [atRoot]
  constructor
  · rintro (⟨q,_,e,y⟩|⟨j,_,m,_⟩)
    · obtain ⟨_,_,b,i,c,g,test⟩ := (s.edge q r).mp e
      rcases test with ⟨rfl,_⟩|⟨j,l,_⟩
      · have t := fam.denotes Z g.2.1
        obtain ⟨u,hu,_⟩ := GroundCodes.recursion _ (zfc h) o ho c t.1 x
        have w := gateValue Z ho fam num s g.2.1 ((checksIff Z o c x u).mp hu) dv _ _ g.2.2 g.1
        exact ⟨b,(num.bounds g.1).1,(t.2 x).mpr ⟨hx,u,hu,w.mpr y⟩⟩
      exact ((num.bounds l).2.2.2 rfl).elim
    exact (noEntry num .index j (((s.index r j).mp m).2.2)).elim
  rintro ⟨b,hb,xb⟩
  obtain ⟨c,sel,t⟩ := fam.get hb
  obtain ⟨u,hu,y⟩ := ((t.2 x).mp xb).2
  obtain ⟨q,l⟩ := num.existsLabel b c.root hb (t.1.2.1 _ t.1.1)
  have hq := (num.bounds l).2.2.1
  exact .inl ⟨q,s.nodes.symm ▸ hq,(s.edge q r).mpr
    ⟨hq,num.root,b,c.root,c,⟨l,sel,t.1.1⟩,.inl ⟨rfl,rfl⟩⟩,
    (gateValue Z ho fam num s sel ((checksIff Z o c x u).mp hu) dv _ _ t.1.1 l).mp y⟩

theorem countableUnion (h : ground W) (ho : leastInductive (rel W) o)
    (count : Core.Forcing.atMostCountable (rel W) F)
    (borel : ∀ b, rel W b F → ∃ c, Denotes (rel W) o a c b) :
    ∃ b c, (∀ x, rel W x b ↔ ∃ t, rel W t F ∧ rel W x t) ∧ Denotes (rel W) o a c b := by
  have Z := (groundZF W h).2
  obtain ⟨f,g,t⟩ := chooseCodes h o a F borel
  have fam : Family W o a F f := ⟨g,t⟩
  obtain ⟨L,r,num⟩ := numbering h ho count
  obtain ⟨d,s⟩ := sumCode Z o L f r
  obtain ⟨b,hb⟩ := denotation Z a (sumValid Z fam num s)
  refine ⟨b,d,?_,hb⟩
  intro x
  apply (hb.2 x).trans
  constructor
  · exact fun ⟨hx,m⟩ => (sumHolds h ho fam num s hx).mp m
  rintro ⟨u,hu,xu⟩
  obtain ⟨_,_,v⟩ := borel u hu
  have hx := ((v x).mp xu).1
  exact ⟨hx,(sumHolds h ho fam num s hx).mpr ⟨u,hu,xu⟩⟩


theorem chooseCovers (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    {e : W} (upper : ∀ b, rel W b F → Below (rel W) o a I b e) :
    ∃ g, graphOn (rel W) g F ∧ ∀ b f, graphValue (rel W) g b f →
      GroundCodes.Cover (rel W) o a I f ∧
      ∀ x, rel W x b → ¬ rel W x e → Covered (rel W) o I f x := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨P,hp⟩ := power Z S
  obtain ⟨D,hd,_⟩ := existsProduct _ Z o P
  obtain ⟨Y,hy⟩ := power Z D
  let test := fun b f => GroundCodes.Cover (rel W) o a I f ∧
      ∀ x, rel W x b → ¬ rel W x e → Covered (rel W) o I f x
  obtain ⟨g,hg,v⟩ := uniform Z (choiceGround h) F Y test (n := 3)
    (coverF I (↑₂ 0) (↑₂ 1) v0 ⊓
      Core.ball v1 ((Core.mem v0 (↑₃ 2)).not.imp (coveredF I (↑₃ 0) v1 v0)))
    ![o,a,e] (by
      intro b f
      simp only [instanceRel,sat_inf,coverReal,Core.ball,sat_all,sat_imp,memClause,
        sat_not,coveredReal,Option.elim,test]
      rfl) (by
      intro b m
      obtain ⟨f,hf,t⟩ := upper b m
      refine ⟨f,(hy f).mpr ?_,hf,t⟩
      intro z hz
      obtain ⟨i,hi,U,p⟩ := hf.1.2 z hz
      refine (hd z).mpr ⟨i,hi,U,(hp U).mpr ?_,p⟩
      intro s u
      exact (hs s).mpr ((hf.2 i hi U ⟨z,hz,p⟩).1 s u))
  exact ⟨g,hg,fun b f v' => (v b f v').2⟩

theorem categoryUpper (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (count : Core.Forcing.atMostCountable (rel W) F)
    {b e : W} (eq : ∀ x, rel W x b ↔ ∃ t, rel W t F ∧ rel W x t)
    (upper : ∀ t, rel W t F → Below (rel W) o a .meager t e) :
    Below (rel W) o a .meager b e := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨g,hg,v⟩ := chooseCovers h ho ha upper
  obtain ⟨L,r,num⟩ := numbering h ho count
  let test := fun q U => ∀ t i, Label W L t i q → ∀ f, graphValue (rel W) g t f →
    graphValue (rel W) f i U
  obtain ⟨P,hp⟩ := power Z S
  let good := fun q U => DenseTable (rel W) o a U ∧ test q U
  obtain ⟨k,hk,read⟩ := uniform Z (choiceGround h) o P good (n := 4)
    (denseF (↑₂ 0) (↑₂ 1) v0 ⊓ Core.univ (Core.univ
      ((labelF (↑₄ 2) v1 v0 v3).imp (Core.univ
        ((Core.eval (↑₅ 3) v2 v0).imp (Core.eval v0 v1 v3)))))) ![o,a,L,g] (by
      intro q U
      simp only [instanceRel,sat_inf,denseF,wordF,seqSpec,sat_bex,sat_ex,insideReal,
        subReal,sat_all,sat_imp,labelReal,sat_eval,Option.elim,good,test,DenseTable,Word]
      rfl) (by
      intro q _
      by_cases p : ∃ t i, Label W L t i q
      · obtain ⟨t,i,l⟩ := p
        obtain ⟨m,hi,_⟩ := num.bounds l
        obtain ⟨f,u⟩ := (hg.1.1 t).mp m
        have hf := (v t f u).1
        obtain ⟨U,w⟩ := (hf.1.1.1 i).mp hi
        obtain ⟨tab,den⟩ := hf.2 i hi U w
        refine ⟨U,(hp U).mpr (fun s z => (hs s).mpr (tab s z)),den,?_⟩
        intro t' i' l' f' u'
        obtain ⟨rfl,rfl⟩ := num.inj l l'
        rwa [(hg.1.2 t m).unique u' u]
      exact ⟨S,(hp S).mpr (fun _ z => z),fun s w =>
        ⟨s,w,fun _ m => m,s,(hs s).mpr w,fun _ z => z⟩,fun t i l => (p ⟨t,i,l⟩).elim⟩)
  refine ⟨k,⟨hk,fun q _ U m => ⟨fun s z => (hs s).mp (((hp U).mp (read q U m).1) s z),
    (read q U m).2.1⟩⟩,?_⟩
  intro x xb xe
  obtain ⟨t,m,xt⟩ := (eq x).mp xb
  obtain ⟨f,u⟩ := (hg.1.1 t).mp m
  obtain ⟨i,hi,U,w,no⟩ := (v t f u).2 x xt xe
  obtain ⟨q,l⟩ := num.existsLabel t i m hi
  have hq := (num.bounds l).2.2.1
  obtain ⟨T,z⟩ := (hk.1.1 q).mp hq
  exact ⟨q,hq,T,z,by rwa [((v t f u).1.1.1.2 i hi).unique ((read q T z).2.2 t i l f u) w]⟩

theorem literalJoins (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B)
    (upper : ∀ F, Core.Forcing.atMostCountable (rel W) F → ∀ b e,
      (∀ x, rel W x b ↔ ∃ t, rel W t F ∧ rel W x t) →
      (∀ x, rel W x b → finiteSeq (rel W) a o x) →
      (∀ t, rel W t F → Below (rel W) o a I t e) → Below (rel W) o a I b e)
    (F : W) (count : Core.Forcing.atMostCountable (rel W) F)
    (all : ∀ b, rel W b F → ∃ p, graphValue (rel W) B.Q b p) :
    ∃ A b j, (∀ p, rel W p A ↔ ∃ d, rel W d F ∧ graphValue (rel W) B.Q d p) ∧
      (∀ x, rel W x b ↔ ∃ d, rel W d F ∧ rel W x d) ∧
      graphValue (rel W) B.Q b j ∧ Join (rel W) B A j := by
  have Z := (groundZF W h).2
  obtain ⟨po,_,_,_,_,_,_,dom,ran,onto,le,_⟩ := pres
  obtain ⟨b,c,eq,t⟩ := countableUnion h ho (a := a) count (by
    intro b m
    obtain ⟨p,v⟩ := all b m
    exact (ran b p v).2)
  obtain ⟨j,v,_⟩ := (dom b).mp ⟨c,t⟩
  obtain ⟨A,m⟩ := cut Z B.B (fun p => ∃ d, rel W d F ∧ graphValue (rel W) B.Q d p)
    (k := 2) (Core.bex (some 0) (Core.eval (↑₂ 1) v0 v1)) ![F,B.Q] (by
      intro p
      simp only [sat_bex,sat_eval,Option.elim]
      rfl)
  have spec (p) : rel W p A ↔ ∃ d, rel W d F ∧ graphValue (rel W) B.Q d p :=
    (m p).trans ⟨And.right,fun ⟨d,u,k⟩ => ⟨(ran d p k).1,d,u,k⟩⟩
  have jb := (ran _ _ v).1
  refine ⟨A,b,j,spec,eq,v,jb,?_,?_⟩
  · intro p hp
    obtain ⟨d,u,k⟩ := (spec p).mp hp
    obtain ⟨f,hf,_⟩ := (le _ _ _ _ v v).mp (po.1.1.2.2.1 _ jb)
    exact (le _ _ _ _ k v).mpr ⟨f,hf,fun x xd no => (no ((eq x).mpr ⟨d,u,xd⟩)).elim⟩
  intro q hq cap
  obtain ⟨e,w⟩ := onto q hq
  apply (le _ _ _ _ v w).mpr
  apply upper F count b e eq (fun x xb => ((t.2 x).mp xb).1)
  intro d u
  obtain ⟨p,k⟩ := all d u
  exact (le _ _ _ _ k w).mp (cap _ ((spec p).mpr ⟨d,u,k⟩))

end Quotient
theorem meagerForcing (W : Set ZFSet.{u}) (h : ground W) (o a : W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a) :
    ∃ B : Data W, Presentation (rel W) o a .meager B ∧
      forcing W B.P.val B.R.val B.one.val ∧ Core.Forcing.ccc (rel W) B.P B.R ∧
      Complete (rel W) o a B ∧ Cylinders (rel W) o a .meager B ∧
      Correspondence .meager W o a B := by
  let : Nonempty W := ⟨o⟩
  obtain ⟨B,p⟩ := Quotient.build h ho ha .meager
  have f := presentationForcing h p
  have j := Quotient.categoryJoin h ho ha p
  obtain ⟨cc,cyl,corr⟩ := categoryCorrespondence h ho ha p j
  exact ⟨B,p,f,cc,⟨Quotient.complementClass h ho p,j,Quotient.literalJoins h ho p
    (fun _ k _ _ e _ => Quotient.categoryUpper h ho ha k e)⟩,cyl,corr⟩

namespace Quotient
open GroundSandwich GroundDyadic GroundOpenLimit
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private tableReal schedule Schedule Pick restStart from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundSandwich
open private insideReal Early from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit

local notation "↑₂" i:max => some (some i)
local notation "↑₃" i:max => some (some (some i))

/-- Geometric budget for a countable family of open sets. Use the
finite-prefix gap estimate with the empty set as every approximand. -/
private theorem budget (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) {p n b g z : W} (hn : rel W n o) (nb : nextSet (rel W) n b)
    (hp : graphOn (rel W) p o) (s : Schedule (rel W) o p)
    (hz : voidSet (rel W) z) (v : graphValue (rel W) p z b)
    (hg : graphOn (rel W) g o)
    (good : ∀ i U, graphValue (rel W) g i U → OpenTable (rel W) o a U ∧
      ∃ d, graphValue (rel W) p i d ∧ ∃ e, nextSet (rel W) d e ∧ MassBound (rel W) o a U e) :
    ∃ T, OpenTable (rel W) o a T ∧ MassBound (rel W) o a T n ∧
      ∀ x, finiteSeq (rel W) a o x → (∃ i, rel W i o ∧ ∃ U, graphValue (rel W) g i U ∧
        Inside (rel W) U x) → Inside (rel W) T x := by
  have Z := (groundZF W h).2
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨f,hf,t⟩ := constGraph Z o z
  have pick (i U) (u : graphValue (rel W) g i U) : Pick (rel W) o a f p i U := by
    obtain ⟨tab,d,w,e,de,m⟩ := good i U u
    obtain ⟨Y,y⟩ := (hf.1.1 i).mp ((hg.1.1 i).mpr ⟨_,u⟩)
    have eq := t i Y y
    subst Y
    refine ⟨z,y,d,w,e,de,tab,S,U,fun s q => (hs s).mp q,tab,m,?_⟩
    intro x _
    refine ⟨fun k => (hz x k).elim,fun _ => ⟨z,(hs z).mpr ?_,fun j m => (hz j m).elim⟩,fun l _ => l⟩
    refine ⟨z,closeZero Z ho.1 hz,⟨⟨⟨?_,fun i m => (hz i m).elim⟩,fun i m => (hz i m).elim⟩,?_⟩⟩
    · intro i
      exact ⟨fun m => (hz i m).elim,fun ⟨_,q,m,_⟩ => (hz q m).elim⟩
    exact fun _ _ ⟨q,m,_⟩ => (hz q m).elim
  obtain ⟨k,hk,T,hT,mt,tail⟩ := tailBound (zfc h) ho ha hg (fun i _ U u => (good i U u).1)
    (closeNext Z ho.1 hn nb)
  obtain ⟨d,w,V,G,_,hG,mg,c⟩ := restStart (X := z) (zfc h) ho ha hp s hg pick
    (fun _ _ i _ Y y m => (t i Y y) ▸ m) hk hz
  have db := (hp.1.2 z (closeZero Z ho.1 hz)).unique w v
  subst d
  obtain ⟨A,tab,m,cov⟩ := unionBound (zfc h) ho ha hn nb hT hG mt mg
  refine ⟨A,tab,m,?_⟩
  intro x hx hit
  apply cov x hx
  by_cases early : Early (rel W) g k x
  · exact .inr ((c x hx).2 early (by rintro ⟨i,hi,_⟩; exact hz i hi) ((c x hx).1 (hz x)))
  exact .inl (tail x hx hit early)

theorem nullUpper (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (F : W) (count : Core.Forcing.atMostCountable (rel W) F)
    (b e : W) (eq : ∀ x, rel W x b ↔ ∃ t, rel W t F ∧ rel W x t)
    (real : ∀ x, rel W x b → finiteSeq (rel W) a o x)
    (upper : ∀ t, rel W t F → Below (rel W) o a .null t e) :
    Below (rel W) o a .null b e := by
  have Z := (groundZF W h).2
  obtain ⟨w,hw,f,hf,fr,fi⟩ := count
  have wo : w = o := extSet Z fun i => ⟨hw.2 o ho.1 i,ho.2 w hw.1 i⟩
  subst w
  obtain ⟨S,hs,_⟩ := binaryWords h ho ha
  obtain ⟨P,hP⟩ := power Z S
  let test := fun n U => OpenTable (rel W) o a U ∧ MassBound (rel W) o a U n ∧
    ∀ x, rel W x b → ¬ rel W x e → Inside (rel W) U x
  have ex (n) (hn : rel W n o) : ∃ U, rel W U P ∧ test n U := by
    obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
    obtain ⟨p,hp,s,z,hz,v⟩ := schedule (zfc h) ho hm
    let ok := fun i U => OpenTable (rel W) o a U ∧
      (∃ d, graphValue (rel W) p i d ∧ ∃ j, nextSet (rel W) d j ∧ MassBound (rel W) o a U j) ∧
      ∀ t, graphValue (rel W) f t i → ∀ x, rel W x t → ¬ rel W x e → Inside (rel W) U x
    obtain ⟨g,hg,r⟩ := uniform Z (choiceGround h) o P ok (n := 5)
      (tableF (↑₂ 0) (↑₂ 1) v0 ⊓
        (Core.exist (Core.eval (↑₃ 2) v2 v0 ⊓ Core.exist (Core.successor v1 v0 ⊓
          massForm (↑₄ 0) (↑₄ 1) v2 v0)) ⊓
        Core.univ ((Core.eval (↑₃ 3) v0 v2).imp
          (Core.ball v0 ((Core.mem v0 (↑₄ 4)).not.imp (insideF v2 v0))))))
      ![o,a,p,f,e] (by
        intro i U
        simp only [instanceRel,sat_inf,tableReal,sat_ex,sat_eval,Compiler.sat_succ,massReal,
          Core.ball,sat_all,sat_imp,memClause,sat_not,insideReal,Option.elim,ok]
        rfl) (by
        intro i hi
        obtain ⟨d,hd,k,_⟩ := s i hi
        obtain ⟨j,hj,dj⟩ := ho.1.2 d hd
        by_cases existsT : ∃ t, graphValue (rel W) f t i
        · obtain ⟨t,y⟩ := existsT
          obtain ⟨u,hu,sub⟩ := upper t ((hf.1.1 t).mpr ⟨i,y⟩)
          obtain ⟨U,aU⟩ := (hu.1.1.1 j).mp hj
          obtain ⟨tab,mass⟩ := hu.2 j hj U aU
          refine ⟨U,(hP U).mpr (fun l m => (hs l).mpr (tab l m)),tab,⟨d,k,j,dj,mass⟩,?_⟩
          intro t' y'
          have ident := fi t' t i y' y
          subst t'
          exact fun x xb xe => sub x xb xe j hj U aU
        refine ⟨z,(hP z).mpr (fun i m => (hz i m).elim),Search.emptyTable hz,⟨d,k,j,dj,?_⟩,
          fun t v => (existsT ⟨t,v⟩).elim⟩
        intro l _
        have no (p) : ¬ Copies (rel W) a j
            (fun t => finiteSeq (rel W) a l t ∧ Inside (rel W) z t) p := by
          rintro ⟨_,_,t,⟨_,m⟩,_⟩
          exact Search.noInside hz t m
        exact ⟨z,fun p v => (no p v).elim,fun p _ _ v => (no p v).elim⟩)
    obtain ⟨T,tab,mass,c⟩ := budget h ho ha hn nm hp s hz v hg (fun i U y =>
      ⟨(r i U y).2.1,(r i U y).2.2.1⟩)
    refine ⟨T,(hP T).mpr (fun l m => (hs l).mpr (tab l m)),tab,mass,?_⟩
    intro x xb xe
    obtain ⟨t,m,xt⟩ := (eq x).mp xb
    obtain ⟨i,y⟩ := (hf.1.1 t).mp m
    have hi := fr t i y
    obtain ⟨U,u⟩ := (hg.1.1 i).mp hi
    exact c x (real _ xb) ⟨i,hi,U,u,(r i U u).2.2.2 t y x xt xe⟩
  obtain ⟨k,hk,m⟩ := uniform Z (choiceGround h) o P test (n := 4)
    (tableF (↑₂ 0) (↑₂ 1) v0 ⊓ (massForm (↑₂ 0) (↑₂ 1) v0 v1 ⊓
      Core.ball (↑₂ 2) ((Core.mem v0 (↑₃ 3)).not.imp (insideF v1 v0))))
    ![o,a,b,e] (by
      intro n U
      simp only [instanceRel,sat_inf,tableReal,massReal,Core.ball,sat_all,memClause,sat_imp,
        sat_not,insideReal,Option.elim]
      rfl) ex
  exact ⟨k,⟨hk,fun n _ U y => ⟨(m n U y).2.1,(m n U y).2.2.1⟩⟩,
    fun x xb xe n _ U y => (m n U y).2.2.2 x xb xe⟩

open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem pairCount (Z : modelsZF (rel W)) (ho : leastInductive (rel W) o)
    {F x y : W} (hf : twoSet (rel W) x y F) : Core.Forcing.atMostCountable (rel W) F := by
  obtain ⟨z,hz,e⟩ := ho.1.1
  obtain ⟨u,hu,g⟩ := ho.1.2 z hz
  have ne : z ≠ u := fun eq => e z (eq.symm ▸ (g z).mpr (.inr rfl))
  let test := fun t i => (t = x ∧ i = z) ∨ (t ≠ x ∧ i = u)
  obtain ⟨f,k,v⟩ := graphOf Z F test (k := 3)
    ((Core.eq v1 (↑₂ 0) ⊓ Core.eq v0 (↑₂ 1)) ⊔ ((Core.eq v1 (↑₂ 0)).not ⊓ Core.eq v0 (↑₂ 2)))
    ![x,z,u] (by
      intro t i
      simp only [instanceRel,sat_or,sat_inf,sat_eq,sat_not,Option.elim]
      rfl) (by
      intro t _
      by_cases h : t = x <;> simp [test,h])
  refine ⟨o,ho,f,k,?_,?_⟩
  · intro t i m
    rcases ((v t i).mp m).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hz
    exact hu
  intro t w i m n
  obtain ⟨tm,h1⟩ := (v t i).mp m
  obtain ⟨wm,h2⟩ := (v w i).mp n
  have txy := (hf t).mp tm
  have wxy := (hf w).mp wm
  unfold test at h1 h2
  grind

theorem unionPair (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B) {b p d q}
    (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d q) :
    ∃ e r, graphValue (rel W) B.Q e r ∧ ∀ x, rel W x e ↔ rel W x b ∨ rel W x d := by
  have Z := (groundZF W h).2
  obtain ⟨F,hF⟩ := two Z b d
  obtain ⟨_,_,_,_,_,_,_,dom,ran,_⟩ := pres
  obtain ⟨e,c,m,n⟩ := countableUnion h ho (a := a) (pairCount Z ho hF) (by
    intro t ht
    rcases (hF t).mp ht with rfl|rfl
    · exact (ran _ _ bp).2
    exact (ran _ _ dq).2)
  obtain ⟨r,v,_⟩ := (dom e).mp ⟨c,n⟩
  refine ⟨e,r,v,?_⟩
  intro x
  rw [m]
  unfold twoSet at hF
  simp only [hF,or_and_right,exists_or,exists_eq_left]

theorem difference (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B) {b p d q}
    (bp : graphValue (rel W) B.Q b p) (dq : graphValue (rel W) B.Q d q) :
    ∃ e r, graphValue (rel W) B.Q e r ∧ ∀ x, rel W x e ↔ rel W x b ∧ ¬ rel W x d := by
  obtain ⟨y,u,v,m⟩ := complementClass h ho pres b p bp
  obtain ⟨z,t,k,n⟩ := unionPair h ho pres v dq
  obtain ⟨e,r,w,l⟩ := complementClass h ho pres z t k
  refine ⟨e,r,w,?_⟩
  intro x
  rw [l,n,m]
  by_cases hx : finiteSeq (rel W) a o x
  · simp [hx]
  obtain ⟨_,_,_,_,_,_,_,_,ran,_⟩ := pres
  obtain ⟨_,_,s⟩ := (ran _ _ bp).2
  simp [hx,s]

/-- Literal union represents the join for either ideal, with countability in W. -/
theorem countableJoins (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a I B)
    (F : W) (count : Core.Forcing.atMostCountable (rel W) F)
    (all : ∀ b, rel W b F → ∃ p, graphValue (rel W) B.Q b p) :
    ∃ A b j, (∀ p, rel W p A ↔ ∃ d, rel W d F ∧ graphValue (rel W) B.Q d p) ∧
      (∀ x, rel W x b ↔ ∃ d, rel W d F ∧ rel W x d) ∧
      graphValue (rel W) B.Q b j ∧ Join (rel W) B A j := by
  refine literalJoins h ho pres ?_ F count all
  cases I with
  | null => exact nullUpper h ho ha
  | meager => exact fun _ k _ _ e _ => categoryUpper h ho ha k e

end Quotient
end PC2D1.FND06.BorelForcing
