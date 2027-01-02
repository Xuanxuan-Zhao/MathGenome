import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelWitness
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.BorelWitness
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open ForceAtomic ForceData GroundCodes BorelForcing RankSearch.Internal
open private universeZFC from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
open private boundedWitness ofWitness from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13
open private Common Common.mk edgeDown from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
open private closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private initialOmega from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover

variable {W : Set ZFSet.{u}} [Nonempty W] {o a : W}

private theorem ambientZF : modelsZF Vmem.{u} :=
  fun σ h => universeZFC σ (Set.mem_insert_of_mem _ h)

private theorem omegaInside {U : Set ZFSet.{u}} [Nonempty U]
    (m : SetTheory.transitiveModel Vmem U Core.ZFC) {w : U}
    (hw : leastInductive Vmem w.val) : leastInductive (rel U) w := by
  have Z : modelsZF (rel U) := fun σ h => m.2.2 σ (Set.mem_insert_of_mem _ h)
  obtain ⟨v,⟨hv,_⟩,_⟩ := omegaExists _ Z
  have d : Down Vmem U := m.2.1
  have up := omegaUp ambientZF d hv (fun i hi => ((omegaOrder _ Z v hv).2 i hi).2.2.1)
  have eq : v = w := Subtype.ext (ZFSet.ext fun i => ⟨up.2 _ hw.1 i,hw.2 _ up.1 i⟩)
  exact eq ▸ hv

theorem countableGround {B : Data W} {G : ZFSet.{u}}
    (h : ground W) (ho : leastInductive (rel W) o)
    (pr : Preserves W o B G)
    (b : extension W B.P.val G) (ord : isOrdSet (rel (extension W B.P.val G)) b)
    (ct : CountableIn (rel (extension W B.P.val G)) ⟨o.val,pr.2.1 o.property⟩ b) :
    ∃ t : W, t.val = b.val ∧ isOrdSet (rel W) t ∧ CountableIn (rel W) o t := by
  let U := extension W B.P.val G
  let w : U := ⟨o.val,pr.2.1 o.property⟩
  let : Nonempty U := ⟨w⟩
  have Z := (groundZF W h).2
  have Zu : modelsZF (rel U) := fun σ e => pr.1.2.2 σ (Set.mem_insert_of_mem _ e)
  obtain ⟨k,hk,_⟩ := hartogsSuccessor _ Z o (initialOmega Z ho)
  have bound := (successorBounds _ Z o k hk).2.2
  obtain ⟨l,eq,il,_⟩ := pr.2.2.2 k hk.2.1 hk.2.2.1 (fun t ht => ((bound t).mp ht).2)
  have wl : rel U w l := show o.val ∈ l.val from eq.symm ▸ (show o.val ∈ k.val from hk.2.2.1)
  obtain ⟨f,⟨gf,rf⟩,inj⟩ := ct
  have small : injectsInto (rel U) b w := ⟨f,gf,rf,inj⟩
  have bl : rel U b l := by
    by_contra no
    have lb : setIncl (rel U) l b := by
      rcases (ordinalComparison _ Zu b l ord il.1).1 with e|e|e
      · exact (no e).elim
      · exact e ▸ fun _ h => h
      · exact ord.1 l e
    exact il.2 w wl (cantorBernstein _ Zu l w
      (injectionTrans Zu (inclusionInjection Zu lb) small) (inclusionInjection Zu (il.1.1 w wl)))
  have bk : b.val ∈ k.val := eq ▸ (show b.val ∈ l.val from bl)
  let t : W := ⟨b.val,(groundZF W h).1 _ _ bk k.property⟩
  obtain ⟨ot,g,gg,rg,ig⟩ := (bound t).mp bk
  exact ⟨t,rfl,ot,g,⟨gg,rg⟩,ig⟩

/-- Keep both the real and its rank labelling in the extension. In
particular both have names, while the range ordinal is small in W. -/
theorem extensionWitness (h : ground W) (allOrd : ∀ b, isOrdSet Vmem b → b ∈ W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (t : W) {I : Ideal} {x : ZFSet.{u}} (hx : Avoids I W o a x)
    (yes : D01_13.Holds Vmem o.val t.val x) :
    ∃ (B : Data W) (G : ZFSet.{u}), Presentation (rel W) o a I B ∧
      forcing W B.P.val B.R.val B.one.val ∧ Core.Forcing.ccc (rel W) B.P B.R ∧
      Complete (rel W) o a B ∧ Cylinders (rel W) o a I B ∧ Correspondence I W o a B ∧
      generic W B.P.val B.R.val G ∧ Reads W o a B G x ∧
      ∃ b : W, isOrdSet (rel W) b ∧ CountableIn (rel W) o b ∧
        ∃ y l : ZFSet.{u}, y ∈ extension W B.P.val G ∧ l ∈ extension W B.P.val G ∧
        Maps Vmem x o.val o.val ∧ Maps Vmem y o.val o.val ∧ Certified Vmem o.val t.val x y b.val l := by
  obtain ⟨B,pres,fp,cc,comp,cyl,corr⟩ := borelForcing W h o a ho ha I
  obtain ⟨G,⟨g,read⟩,_⟩ := corr.1 x hx
  refine ⟨B,G,pres,fp,cc,comp,cyl,corr,g,read,?_⟩
  have pr := (corr.2 G g).2.1
  let U := extension W B.P.val G
  let inc : W → U := fun r => ⟨r.val,pr.2.1 r.property⟩
  let : Nonempty U := ⟨inc o⟩
  let X : U := ⟨x,realInExtension fp ho ha pres cyl g hx.1 read⟩
  have Z := (groundZF W h).2
  have d : Down Vmem W := (groundZF W h).1
  have du : Down Vmem U := pr.1.2.1
  have up := omegaUp ambientZF d ho (fun i hi => ((omegaOrder _ Z o ho).2 i hi).2.2.1)
  have hu := omegaInside pr.1 (w := inc o) up
  obtain ⟨z,hz,v,hv,va⟩ := ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hv) va
  have mx : Maps Vmem x o.val o.val :=
    ⟨hx.1.1,fun i j e => (omegaOrder _ ambientZF o.val up).1 a.val ao j (hx.1.2 i j e)⟩
  have xi : Maps (rel U) X (inc o) (inc o) := (finiteIff du (inc o) (inc o) X).mpr mx
  have inside := (D01_13.sigma12 Vmem universeZFC U pr.1 (inc o) hu
    (fun b ob _ => pr.2.1 (allOrd b ob)) (inc t) X xi).mpr yes
  have model : SetTheory.models (rel U) Core.ZFC := pr.1.2.2
  obtain ⟨k,ok,_,ct,u,y,l,_,my,fix,ml,decr⟩ := boundedWitness model hu xi inside
  have eq : u = X := fix X rfl
  subst u
  obtain ⟨b,eb,ob,cb⟩ := countableGround h ho pr k ok ct
  refine ⟨b,ob,cb,y.val,l.val,y.property,l.property,mx,(finiteIff du _ _ _).mp my,?_⟩
  rw [eb]
  refine ⟨(finiteIff du _ _ _).mp ml,?_⟩
  intro i j edge s r vi vj
  have outer : Maps Vmem l.val o.val k.val := (finiteIff du _ _ _).mp ml
  let i' : U := ⟨i,du _ _ ((outer.1.1.1 i).mpr ⟨s,vi⟩) (inc o).property⟩
  let j' : U := ⟨j,du _ _ ((outer.1.1.1 j).mpr ⟨r,vj⟩) (inc o).property⟩
  let s' : U := ⟨s,du _ _ (outer.2 _ _ vi) k.property⟩
  let r' : U := ⟨r,du _ _ (outer.2 _ _ vj) k.property⟩
  have ei : Edge (rel U) (inc o) (inc t) X y i' j' := by
    exact edgeDown (Common.mk ambientZF (fun σ e => model σ (Set.mem_insert_of_mem _ e)) du hu) edge
  exact decr i' j' ei s' r' ((valueIff du l i' s').mpr vi) ((valueIff du l j' r').mpr vj)

variable {I : Ideal} {B : Data W}

/-- Boolean values read fixed formulas simultaneously for all generic
points. The representing code is chosen before the generic filter. -/
theorem formulaCode (fp : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation (rel W) o a I B) (comp : Complete (rel W) o a B)
    (corr : Correspondence I W o a B) {α : Type} (φ : Form α) (v : α → W) :
    ∃ c : Code W, Valid (rel W) o c ∧
      ∀ G x, generic W B.P.val B.R.val G → Reads W o a B G x →
      ∀ w : α → extension W B.P.val G,
        (∀ i, name B.P.val (v i).val ∧ valuation G (v i).val (w i).val) →
        (Holds Vmem o.val (liftCode c) x ↔ Core.truth (rel (extension W B.P.val G)) φ w) := by
  obtain ⟨C,hC⟩ := ForceAtomic.programs.{u}
  obtain ⟨_,_,_,pos,_,po,_,_,ran,onto,_⟩ := pres
  obtain ⟨A,hA⟩ := (ForceTruth.laws _ (groundZF W fp.1).2 C hC B.P B.R po.1.1 v
    (Core.ForcingSyntax.parse φ) Fin.elim0).2.1
  have sub : incl (rel W) A B.B := fun q hq => ((pos q).mp ((hA q).mp hq).1).1
  obtain ⟨j,hj,_⟩ := comp.2.1 A sub
  obtain ⟨b,hb⟩ := onto j hj.1
  obtain ⟨c,hc⟩ := (ran b j hb).2
  refine ⟨c,hc.1,?_⟩
  intro G x g read w hw
  exact ((read.1 c j ⟨b,hc,hb⟩).symm.trans (((corr.2 G g).1 A j sub hj).trans
    (show (∃ p : W, rel W p A ∧ p.val ∈ G) ↔ _ from
      ⟨fun ⟨p,hp,e⟩ => ⟨p,e,((hA p).mp hp).2⟩,
       fun ⟨p,e,k⟩ => ⟨p,(hA p).mpr ⟨g.1.1 _ e,k⟩,e⟩⟩))).trans
         (ForceTruth.truth W B.P B.R _ _ fp g C hC φ v w hw).symm

open Specs.JointFoundations.FND02.Decisions
open private agree from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth

private theorem checkValues (fp : forcing W B.P.val B.R.val B.one.val)
    {N : Names.Codes} (law : Names.laws (rel W) N)
    {G} (g : generic W B.P.val B.R.val G) {t ct : W}
    (hc : Names.check (rel W) N B.one t ct) :
    name B.P.val ct.val ∧ valuation G ct.val t.val := by
  obtain ⟨tr,Z⟩ := groundZF W fp.1
  have c := ((namesAgree (rel W) Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) Z N law).2.1 _ _ _).mp hc
  exact ⟨(API.nameLaws.1 _ _).mp (ForceAtomic.evaluations.1 _ _ fp.2.2.2.2.1 _ _ c),
    (ForceAtomic.evaluations.2.2.1 _ _ _ _ fp.2.2.2 g.1).1 _ _ c⟩

theorem digitCode (fp : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation (rel W) o a I B) (comp : Complete (rel W) o a B)
    (corr : Correspondence I W o a B) (f i j : W) (nf : name B.P.val f.val) :
    ∃ c : Code W, Valid (rel W) o c ∧
      ∀ G x y, generic W B.P.val B.R.val G → Reads W o a B G x →
        valuation G f.val y →
        (Holds Vmem o.val (liftCode c) x ↔ graphValue Vmem y i.val j.val) := by
  obtain ⟨N,hN⟩ := recognition.{u}
  have law := (hN _ (groundZF W fp.1).2).1
  obtain ⟨ci,hi,_⟩ := (law.2.2.1 B.one).1 i
  obtain ⟨cj,hj,_⟩ := (law.2.2.1 B.one).1 j
  obtain ⟨c,hc,H⟩ := formulaCode fp pres comp corr valueAt ![f,ci,cj]
  refine ⟨c,hc,?_⟩
  intro G x y g r v
  let U := extension W B.P.val G
  have pr := (corr.2 G g).2.1
  let inc : W → U := fun t => ⟨t.val,pr.2.1 t.property⟩
  let Y : U := ⟨y,f.val,f.property,nf,v⟩
  let : Nonempty U := ⟨Y⟩
  have d : Down Vmem U := pr.1.2.1
  refine (H G x g r ![Y,inc i,inc j] ?_).trans
    ((graphFormulas (rel U) ![Y,inc i,inc j] 0 1 2).2.1.trans (valueIff d Y (inc i) (inc j)))
  intro k
  fin_cases k
  · exact ⟨nf,v⟩
  · exact checkValues fp law g hi
  · exact checkValues fp law g hj

/-- Each extension function admits a name and one condition below which
every coordinate has a countable predense antichain deciding its value. -/
theorem decisions (fp : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation (rel W) o a I B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R)
    {G} (g : generic W B.P.val B.R.val G)
    (b : W) {y : ZFSet.{u}} (hy : y ∈ extension W B.P.val G)
    (my : Maps Vmem y o.val b.val) :
    ∃ (f p : W) (C : Atomic.Codes) (N : Names.Codes), Programs.{u} C ∧ Names.laws (rel W) N ∧
      name B.P.val f.val ∧ valuation G f.val y ∧ p.val ∈ G ∧
      ∀ i, rel W i o → ∃ K, Core.Forcing.antichain (rel W) B.P B.R K ∧
        Core.Forcing.predenseBelow (rel W) B.P B.R K p ∧ Core.Forcing.atMostCountable (rel W) K ∧
        ∀ q, rel W q K → graphValue (rel W) B.R q p ∧
          ∃ j, rel W j b ∧ ∃ ci cj, Names.check (rel W) N B.one i ci ∧
            Names.check (rel W) N B.one j cj ∧ forced (rel W) C valueAt B.P B.R f ci cj q := by
  obtain ⟨C,N,hC,all⟩ := Antichains.groundResults.{u}
  obtain ⟨law,_,_,pick,_⟩ := all W fp.1
  obtain ⟨co,ho,_⟩ := (law.2.2.1 B.one).1 o
  obtain ⟨cb,hb,_⟩ := (law.2.2.1 B.one).1 b
  obtain ⟨model,sub,_⟩ := Forcing.preservation _ _ _ _ _ fp g
  let U := extension W B.P.val G
  let inc : W → U := fun t => ⟨t.val,sub t.property⟩
  let Y : U := ⟨y,hy⟩
  let : Nonempty U := ⟨Y⟩
  have d : Down Vmem U := model.2.1
  have m := (finiteIff d (inc b) (inc o) Y).mpr my
  have yes : Core.truth (rel U) mapping ![Y,inc o,inc b] := by
    apply (graphFormulas (rel U) ![Y,inc o,inc b] 1 2 0).2.2.2.2.2.2.2.2.mpr
    refine ⟨m.1,?_⟩
    intro z hz
    obtain ⟨i,hi,j,k⟩ := m.1.2 z hz
    exact ⟨i,hi,j,m.2 i j ⟨z,hz,k⟩,k⟩
  obtain ⟨s,hs,nf,v⟩ := hy
  let f : W := ⟨s,hs⟩
  obtain ⟨p,hp,force⟩ := (ForceTruth.truth W B.P B.R _ _ fp g C hC mapping ![f,co,cb]
    ![Y,inc o,inc b] (by
      intro i
      fin_cases i
      · exact ⟨nf,v⟩
      · exact checkValues fp law g ho
      · exact checkValues fp law g hb)).mp yes
  refine ⟨f,p,C,N,hC,law,nf,v,hp,?_⟩
  intro i hi
  obtain ⟨ci,hci,_⟩ := (law.2.2.1 B.one).1 i
  obtain ⟨D,K,e,_,subK,ant,pred,ct⟩ := pick B.P B.R B.one p f o b i co cb ci
    pres.2.2.2.2.2.1 (g.1.1 _ hp) ((agree fp.1 B.P f).mpr nf) hi ho hb hci force
  refine ⟨K,ant,pred,ct cc,?_⟩
  intro q hq
  obtain ⟨_,qp,j,hj,cj,hcj,k⟩ := (e q).mp (subK _ hq)
  exact ⟨qp,j,hj,ci,cj,hci,hcj,k⟩


open BorelForcing.Avoidance BorelForcing.Quotient
open private extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private choiceGround from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
open Core.Truth
open JointFoundations.FND02.Codes hiding code
local notation "E" => rel W

structure Context (W : Set ZFSet.{u}) (o a : W) : Prop where
  ground : ForceData.ground W
  omega : leastInductive (rel W) o
  two : Two (rel W) a
  point : ∃ x, finiteSeq Vmem a.val o.val x

variable (H : Context W o a)
def Event (o a : W) (P : W → Prop) (Q : ZFSet.{u} → Prop) :=
  ∃ b c, Denotes E o a c b ∧ (∀ y, E y b ↔ finiteSeq E a o y ∧ P y) ∧
    ∀ z, finiteSeq Vmem a.val o.val z → (Seen o a b z ↔ Q z)

include H in
theorem outsideFamily {F : W} (ct : Core.Forcing.atMostCountable E F)
    (bor : ∀ b, E b F → ∃ c, Denotes E o a c b) :
    Event o a (fun y => ¬ ∃ b, E b F ∧ E y b) (fun z => ¬ ∃ b, E b F ∧ Seen o a b z) := by
  obtain ⟨x,hx⟩ := H.point
  obtain ⟨b,c,d,m,_⟩ := outside H.ground H.omega H.two hx ct bor
  refine ⟨b,c,d,m,?_⟩
  intro z hz
  obtain ⟨t,_,_,n,v⟩ := outside H.ground H.omega H.two hz ct bor
  have e : b = t := extSet (groundZF W H.ground).2 fun y => (m y).trans (n y).symm
  exact e.symm ▸ v

variable {P R : W → Prop} {Q T : ZFSet.{u} → Prop}

omit [Nonempty W] in
theorem Event.congr (e : Event o a P Q)
    (p : ∀ y, finiteSeq E a o y → (P y ↔ R y))
    (q : ∀ z, finiteSeq Vmem a.val o.val z → (Q z ↔ T z)) : Event o a R T := by
  obtain ⟨b,c,d,m,v⟩ := e
  exact ⟨b,c,d,fun y => (m y).trans (and_congr_right (p y)),fun z hz => (v z hz).trans (q z hz)⟩

include H in
theorem nor (e : Event o a P Q) (f : Event o a R T) :
    Event o a (fun y => ¬ (P y ∨ R y)) (fun z => ¬ (Q z ∨ T z)) := by
  obtain ⟨b,c,d,m,v⟩ := e
  obtain ⟨t,k,g,n,w⟩ := f
  have Z := (groundZF W H.ground).2
  obtain ⟨F,hF⟩ := two Z b t
  have ev := outsideFamily H (pairCount Z H.omega hF) (by
    intro r hr
    rcases (hF r).mp hr with rfl|rfl
    · exact ⟨c,d⟩
    exact ⟨k,g⟩)
  unfold twoSet at hF
  apply ev.congr
  · intro y hy
    simp only [hF,or_and_right,exists_or,exists_eq_left,m,n,hy,true_and]
  intro z hz
  simp only [hF,or_and_right,exists_or,exists_eq_left,v z hz,w z hz]

include H in
theorem negEvent (e : Event o a P Q) : Event o a (fun y => ¬ P y) (fun z => ¬ Q z) := by
  simpa only [or_self] using nor H e e

include H in
theorem andEvent (e : Event o a P Q) (f : Event o a R T) :
    Event o a (fun y => P y ∧ R y) (fun z => Q z ∧ T z) := by
  simpa only [not_or,not_not] using nor H (negEvent H e) (negEvent H f)

open private pointSpace from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundCodes
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open JointFoundations.FND02.Codes.Grid
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "u2" i:max => some (some i)
local notation "u3" i:max => some (some (some i))

/- A definable family on ground reals suffices. Its interpretation on
outer reals need not itself be an object of the ground. -/
include H in
theorem someEvent {S : W} (cnt : injectsInto E S o)
    (D : W → W → Prop) (V : W → ZFSet.{u} → Prop)
    {k : ℕ} (p : BinaryForm (Fin k)) (v : Fin k → W)
    (real : ∀ i y, instanceRel E p v i y ↔ D i y)
    (ev : ∀ i, E i S → Event o a (D i) (V i)) :
    Event o a (fun y => ∃ i, E i S ∧ D i y) (fun z => ∃ i, E i S ∧ V i z) := by
  have Z := (groundZF W H.ground).2
  obtain ⟨X,hX⟩ := pointSpace Z o a
  obtain ⟨L,_,hL⟩ := relationOf Z S X D p v real
  obtain ⟨A,hA⟩ := borelSets Z o a
  let row (b i : W) := ∀ y, E y b ↔ graphValue E L i y
  let rf : BinaryForm (Fin 1) :=
    Core.univ ((Core.mem v0 v2).iff (Core.eval (u3 0) v1 v0))
  have spec (b i) : instanceRel E rf ![L] b i ↔ row b i := by
    simp only [instanceRel,rf,sat_all,sat_iff,memClause,sat_eval,Option.elim]
    rfl
  obtain ⟨F,hF⟩ := cut Z A (fun b => ∃ i, E i S ∧ row b i) (k := 2)
    (Core.bex (some 0) (Core.univ ((Core.mem v0 v2).iff (Core.eval (u3 1) v1 v0))))
    ![S,L] (by
      intro b
      simp only [sat_bex,sat_all,sat_iff,memClause,sat_eval,Option.elim]
      rfl)
  obtain ⟨f,g,t⟩ := uniform Z (choiceGround H.ground) F S row rf ![L] spec
    (fun b hb => ((hF b).mp hb).2)
  have inj : injectsInto E F S := by
    refine ⟨f,g,fun b i e => (t b i e).1,?_⟩
    intro b c i e m
    exact extSet Z fun y => ((t b i e).2 y).trans ((t c i m).2 y).symm
  have eq (i) (hi : E i S) (b) : row b i ↔ ∀ y, E y b ↔ finiteSeq E a o y ∧ D i y := by
    simp only [row,hL,hX,hi,true_and]
  have rows (i) (hi : E i S) : ∃ b, E b F ∧ row b i ∧
      ∀ z, finiteSeq Vmem a.val o.val z → (Seen o a b z ↔ V i z) := by
    obtain ⟨b,c,hb,m,r⟩ := ev i hi
    have br := (eq i hi b).mpr m
    exact ⟨b,(hF b).mpr ⟨(hA b).mpr ⟨c,hb⟩,i,hi,br⟩,br,r⟩
  have e := outsideFamily H (F := F) ⟨o,H.omega,injectionTrans Z inj cnt⟩
    (fun b hb => (hA b).mp ((hF b).mp hb).1)
  apply (negEvent H e).congr
  · intro y hy
    rw [not_not]
    constructor
    · rintro ⟨b,hb,m⟩
      obtain ⟨i,hi,r⟩ := ((hF b).mp hb).2
      exact ⟨i,hi,(((eq i hi b).mp r y).mp m).2⟩
    rintro ⟨i,hi,dy⟩
    obtain ⟨b,hb,r,_⟩ := rows i hi
    exact ⟨b,hb,((eq i hi b).mp r y).mpr ⟨hy,dy⟩⟩
  intro z hz
  rw [not_not]
  constructor
  · rintro ⟨b,hb,m⟩
    obtain ⟨i,hi,r⟩ := ((hF b).mp hb).2
    obtain ⟨c,_,s,w⟩ := rows i hi
    have bc : b = c := extSet Z fun y => (r y).trans (s y).symm
    exact ⟨i,hi,(w z hz).mp (bc ▸ m)⟩
  rintro ⟨i,hi,vz⟩
  obtain ⟨b,hb,_,r⟩ := rows i hi
  exact ⟨b,hb,(r z hz).mpr vz⟩

open CoverProof DecisionProof Specs.JointFoundations.FND02.Cover
open private potF potReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private code CodesFor from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open FirstOrder FirstOrder.Language
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "u4" i:max => some (some (some (some i)))
local notation "u5" i:max => some (some (some (some (some i))))
local notation "u6" i:max => some (some (some (some (some (some i)))))

private def joinForm {α : Type} (D T A j : α) :=
  Core.mem j D ⊓ (Core.ball A (Core.eval (some T) v0 (some j)) ⊓
    Core.ball D ((Core.ball (some A) (Core.eval (u2 T) v0 v1)).imp
      (Core.eval (some T) (some j) v0)))

def Cell (L i j b : W) := ∃ p, kuratowski E i j p ∧ graphValue E L p b
def InRow (L i j y : W) := ∃ b, Cell L i j b ∧ E y b
def OutRow (o a L i j : W) (z : ZFSet.{u}) := ∃ b, Cell L i j b ∧ Seen o a b z

structure Reader (o a b L : W) (x y : ZFSet.{u}) : Prop where
  event : ∀ i j, Event o a (InRow L i j) (OutRow o a L i j)
  reads : ∀ i, rel W i o → ∀ j, rel W j b →
    (OutRow o a L i j x ↔ graphValue Vmem y i.val j.val)

private def Chooses (B : Data W) (C : Atomic.Codes) (N : Names.Codes) (f p b : W) :=
  ∃ i j, kuratowski E i j p ∧ ∃ A, (∀ q, E q A ↔
    possible E C N valueAt B.P B.R B.one B.one f i j q) ∧
    ∃ t, Join E B A t ∧ graphValue E B.Q b t

private theorem choiceForm (B : Data W) (C : Atomic.Codes) (N : Names.Codes) (f : W) :
    ∃ (p : BinaryForm (Fin 7)) (v : Fin 7 → W), ∀ r b,
      instanceRel E p v r b ↔ Chooses B C N f r b := by
  obtain ⟨l,hl⟩ := code.{u+1} C valueAt
  let p : BinaryForm (Fin 7) :=
    Core.exist (Core.exist (Core.pair v1 v0 v3 ⊓ Core.exist
      (Core.univ ((Core.mem v0 v1).iff
        (potF N l (u6 0) (u6 1) (u6 2) (u6 2) (u6 3) v3 v2 v0)) ⊓
       Core.exist (joinForm (u6 4) (u6 5) v1 v0 ⊓ Core.eval (u6 6) v4 v0))))
  refine ⟨p,![B.P,B.R,B.one,f,B.B,B.T,B.Q],?_⟩
  intro r b
  simp only [instanceRel,p,sat_ex,sat_inf,sat_pair,sat_all,sat_iff,memClause,sat_eval,
    Option.elim,joinForm,Core.ball,sat_imp,Chooses,Join]
  let _ := Core.interpret E
  simp only [Core.satisfies,potReal hl]
  rfl

include H in
theorem constantEvent (p : Prop) : Event o a (fun _ => p) (fun _ => p) := by
  have Z := (groundZF W H.ground).2
  obtain ⟨e,he,empty⟩ := H.omega.1.1
  have ct : injectsInto E e o := inclusionInjection Z fun i hi => (empty i hi).elim
  have t : Event o a (fun _ => True) (fun _ => True) := by
    apply (outsideFamily H (F := e) ⟨o,H.omega,ct⟩ (fun i hi => (empty i hi).elim)).congr
    · exact fun _ _ => iff_true_intro fun ⟨i,hi,_⟩ => empty i hi
    exact fun _ _ => iff_true_intro fun ⟨i,hi,_⟩ => empty i hi
  by_cases hp : p
  · simpa [hp] using t
  simpa [hp] using negEvent H t

include H in
theorem buildReader (fp : forcing W B.P.val B.R.val B.one.val)
    (pres : Presentation E o a I B) (comp : Complete E o a B)
    (corr : Correspondence I W o a B)
    {G x y} (g : generic W B.P.val B.R.val G) (r : Reads W o a B G x)
    (hx : finiteSeq Vmem a.val o.val x)
    (b : W) (hy : y ∈ extension W B.P.val G) : ∃ L, Reader o a b L x y := by
  obtain ⟨C,N,hC,all⟩ := Antichains.groundResults.{u}
  have law := (all W H.ground).1
  obtain ⟨tr,Z⟩ := groundZF W H.ground
  obtain ⟨_,_,_,pos,_,po,_,_,ran,onto,_⟩ := pres
  obtain ⟨s,hs,nf,v⟩ := hy
  let f : W := ⟨s,hs⟩
  obtain ⟨A,hA⟩ := borelSets Z o a
  obtain ⟨D,hD,_⟩ := existsProduct _ Z o b
  obtain ⟨p,w,hp⟩ := choiceForm B C N f
  have sub (i j U : W) (u : ∀ q, E q U ↔ possible E C N valueAt B.P B.R B.one B.one f i j q) :
      incl E U B.B := fun q hq => ((pos q).mp ((u q).mp hq).1).1
  obtain ⟨l,hl⟩ := code.{u+1} C valueAt
  have tot (t) (ht : E t D) : ∃ c, E c A ∧ Chooses B C N f t c := by
    obtain ⟨i,_,j,_,k⟩ := (hD t).mp ht
    obtain ⟨U,m⟩ := cut Z B.P (possible E C N valueAt B.P B.R B.one B.one f i j)
      (k := 6) (potF N l (some 0) (some 1) (some 2) (some 2) (some 3) (some 4) (some 5) v0)
      ![B.P,B.R,B.one,f,i,j] (by
        intro q
        let _ := Core.interpret E
        exact potReal hl _ _ _ _ _ _ _ _ _)
    have u (q) : E q U ↔ possible E C N valueAt B.P B.R B.one B.one f i j q :=
      (m q).trans ⟨And.right,fun e => ⟨e.1,e⟩⟩
    obtain ⟨t',join,_⟩ := comp.2.1 U (sub i j U u)
    obtain ⟨c,kc⟩ := onto t' join.1
    exact ⟨c,(hA c).mpr (ran _ _ kc).2,i,j,k,U,u,t',join,kc⟩
  obtain ⟨L,gl,get⟩ := uniform Z (choiceGround H.ground) D A _ p w hp tot
  have unique (i j c d : W) (e : Cell L i j c) (k : Cell L i j d) : c = d := by
    obtain ⟨u,hu,v⟩ := e
    obtain ⟨t,ht,w⟩ := k
    obtain rfl := (pairExists _ Z i j).unique hu ht
    exact (gl.1.2 u ((gl.1.1 u).mpr ⟨c,v⟩)).unique v w
  refine ⟨L,?_,?_⟩
  · intro i j
    by_cases ex : ∃ c, Cell L i j c
    · obtain ⟨c,hc⟩ := ex
      have hc' := hc
      obtain ⟨u,_,e⟩ := hc'
      obtain ⟨d,m⟩ := (hA c).mp (get u c e).1
      refine ⟨c,d,m,?_,?_⟩
      · intro z
        refine ⟨fun hz => ⟨((m.2 z).mp hz).1,c,hc,hz⟩,?_⟩
        rintro ⟨_,t,k,hz⟩
        exact unique _ _ _ _ k hc ▸ hz
      intro z _
      refine ⟨fun hz => ⟨c,hc,hz⟩,?_⟩
      rintro ⟨t,k,hz⟩
      exact unique _ _ _ _ k hc ▸ hz
    apply (constantEvent H False).congr
    · exact fun _ _ => iff_false_intro (fun ⟨c,hc,_⟩ => ex ⟨c,hc⟩) |>.symm
    exact fun _ _ => iff_false_intro (fun ⟨c,hc,_⟩ => ex ⟨c,hc⟩) |>.symm
  intro i hi j hj
  obtain ⟨u,ku,_⟩ := pairExists _ Z i j
  obtain ⟨c,e⟩ := (gl.1.1 u).mp ((hD u).mpr ⟨i,hi,j,hj,ku⟩)
  have cell : Cell L i j c := ⟨u,ku,e⟩
  obtain ⟨hc,i',j',ku',U,m,t,jt,ct⟩ := get u c e
  obtain ⟨rfl,rfl⟩ := (pairEquality _ Z _ _ _ _ _ _ ku ku').mp rfl
  obtain ⟨d,hd⟩ := (hA c).mp hc
  have seen : OutRow o a L i j x ↔ Seen o a c x := by
    refine ⟨?_,fun h => ⟨c,cell,h⟩⟩
    rintro ⟨t,k,z⟩
    exact unique _ _ _ _ k cell ▸ z
  rw [seen,seenIff H.ground H.omega H.two hx hd,← r.1 d t ⟨c,hd,ct⟩,
    (corr.2 G g).1 U t (sub i j U m) jt]
  let V := extension W B.P.val G
  have pr := (corr.2 G g).2.1
  let inc : W → V := fun t => ⟨t.val,pr.2.1 t.property⟩
  let Y : V := ⟨y,s,hs,nf,v⟩
  let : Nonempty V := ⟨Y⟩
  have dV : Down Vmem V := pr.1.2.1
  have truth (ci cj) (ki : Names.check E N B.one i ci) (kj : Names.check E N B.one j cj) :
      graphValue Vmem y i.val j.val ↔ ∃ q : W, q.val ∈ G ∧ forced E C valueAt B.P B.R f ci cj q := by
    refine (valueIff dV Y (inc i) (inc j)).symm.trans
      ((graphFormulas (rel V) ![Y,inc i,inc j] 0 1 2).2.1.symm.trans ?_)
    apply ForceTruth.truth W B.P B.R _ _ fp g C hC valueAt ![f,ci,cj] ![Y,inc i,inc j]
    intro k
    fin_cases k
    · exact ⟨nf,v⟩
    · exact checkValues fp law g ki
    · exact checkValues fp law g kj
  constructor
  · rintro ⟨q,hq,qg⟩
    obtain ⟨_,_,ci,cj,ki,kj,k⟩ := (m q).mp hq
    exact (truth ci cj ki kj).mpr ⟨q,qg,k⟩
  intro val
  obtain ⟨ci,ki,_⟩ := (law.2.2.1 B.one).1 i
  obtain ⟨cj,kj,_⟩ := (law.2.2.1 B.one).1 j
  obtain ⟨q,qg,k⟩ := (truth ci cj ki kj).mp val
  exact ⟨q,(m q).mpr ⟨g.1.1 _ qg,po.2.2 _ (g.1.1 _ qg),ci,cj,ki,kj,k⟩,qg⟩

open private zfc from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelAlgebra
open private entryForm entryReal entryIff subReal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
open private valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {b L K t S T' : W} {x y l : ZFSet.{u}} {α : Type}
private def rowF (L i j z : α) :=
  Core.exist (Core.exist (Core.pair (u2 i) (u2 j) v0 ⊓ Core.eval (u2 L) v0 v1) ⊓
    Core.mem (some z) v0)

private theorem rowReal (v : α → W) (L i j z : α) :
    Core.satisfies E (rowF L i j z) v ↔ InRow (v L) (v i) (v j) (v z) := by
  simp only [rowF,sat_ex,sat_inf,sat_pair,sat_eval,memClause,Option.elim]
  rfl

def Total (o b : W) (R : W → W → Prop) :=
  ¬ ∃ i, E i o ∧ ¬ ∃ j, E j b ∧ R i j

def MatchWord (o v : W) (R : W → W → Prop) :=
  ¬ ∃ i, E i o ∧ ∃ j, E j o ∧ graphValue E v i j ∧ ¬ R i j

private def matchF (o L v z : α) :=
  (Core.bex o (Core.bex (some o)
    (Core.eval (u2 v) v1 v0 ⊓ (rowF (u2 L) v1 v0 (u2 z)).not))).not

private theorem matchReal (s : α → W) (o L v z : α) :
    Core.satisfies E (matchF o L v z) s ↔
      MatchWord (s o) (s v) (fun i j => InRow (s L) i j (s z)) := by
  simp only [matchF,sat_not,sat_bex,sat_inf,sat_eval,rowReal,Option.elim,MatchWord]

private theorem selfInj (h : ground W) (o : W) : injectsInto E o o :=
  inclusionInjection (groundZF W h).2 fun _ m => m

include H in
theorem totalEvent (cnt : injectsInto E b o) (r : Reader o a b L x y) :
    Event o a (fun z => Total o b (fun i j => InRow L i j z))
      (fun z => Total o b (fun i j => OutRow o a L i j z)) := by
  unfold Total
  apply negEvent H
  refine someEvent H (selfInj H.ground o)
    (fun i z => ¬ ∃ j, E j b ∧ InRow L i j z)
    (fun i z => ¬ ∃ j, E j b ∧ OutRow o a L i j z)
    (k := 2) (Core.bex (u2 0) (rowF (u3 1) v2 v0 v1)).not ![b,L] ?_ ?_
  · intro i z
    simp only [instanceRel,sat_not,sat_bex,rowReal,Option.elim]
    rfl
  intro i _
  apply negEvent H
  refine someEvent H cnt (InRow L i) (OutRow o a L i)
    (k := 2) (rowF (u2 0) (u2 1) v1 v0) ![L,i] ?_ (fun j _ => r.event i j)
  intro j z
  exact rowReal _ _ _ _ _

include H in
theorem matchEvent (r : Reader o a o L x y) (v : W) :
    Event o a (fun z => MatchWord o v (fun i j => InRow L i j z))
      (fun z => MatchWord o v (fun i j => OutRow o a L i j z)) := by
  unfold MatchWord
  apply negEvent H
  have cnt := selfInj H.ground o
  refine someEvent H cnt
    (fun i z => ∃ j, E j o ∧ graphValue E v i j ∧ ¬ InRow L i j z)
    (fun i z => ∃ j, E j o ∧ graphValue E v i j ∧ ¬ OutRow o a L i j z)
    (k := 3) (Core.bex (u2 0) (Core.eval (u3 1) v2 v0 ⊓ (rowF (u3 2) v2 v0 v1).not))
    ![o,v,L] ?_ ?_
  · intro i z
    simp only [instanceRel,sat_bex,sat_inf,sat_eval,sat_not,rowReal,Option.elim]
    rfl
  intro i _
  refine someEvent H cnt
    (fun j z => graphValue E v i j ∧ ¬ InRow L i j z)
    (fun j z => graphValue E v i j ∧ ¬ OutRow o a L i j z)
    (k := 3) (Core.eval (u2 0) (u2 1) v1 ⊓ (rowF (u2 2) (u2 1) v1 v0).not)
    ![v,i,L] ?_ (fun j _ => andEvent H (constantEvent H _) (negEvent H (r.event i j)))
  intro j z
  simp only [instanceRel,sat_inf,sat_eval,sat_not,rowReal,Option.elim]
  rfl

include H in
theorem cylinderEvent {s : W} (hs : Word E o a s) :
    Event o a (incl E s) (incl Vmem s.val) := by
  have Z := (groundZF W H.ground).2
  obtain ⟨z,hz,v,hv,va⟩ := H.two
  have ao := closeNext Z H.omega.1 (closeNext Z H.omega.1 (closeZero Z H.omega.1 hz) hv) va
  obtain ⟨c,hc,m,n⟩ := GroundCodes.cylinders _ universeZFC W
    ⟨⟨o.val,o.property⟩,(groundZF W H.ground).1,zfc H.ground⟩ o a s H.omega
    ((omegaOrder _ Z o H.omega).1 a ao) hs
  obtain ⟨d,k⟩ := denotation Z a hc
  exact ⟨d,c,k,fun i => (k.2 i).trans (and_congr_right (m i)),
    fun i hi => (seenIff H.ground H.omega H.two hi k).trans (n i hi)⟩

def Violation (o a t i j s r n u' v : W) (D R : W → W → Prop) (J : W → Prop) :=
  R i s ∧ R j r ∧ ¬ E s r ∧ finiteSeq E a n u' ∧ finiteSeq E o n v ∧
    Entry E o t n u' v i j ∧ J u' ∧ MatchWord o v D

private def violationF (o a t i j s r n u' v L K z : α) :=
  rowF K i s z ⊓ (rowF K j r z ⊓ ((Core.mem s r).not ⊓ (seqForm a n u' ⊓
    (seqForm o n v ⊓ (entryForm o t n u' v i j ⊓ (Core.subset u' z ⊓ matchF o L v z))))))

private theorem violationReal (w : α → W) (o a t i j s r n u' v L K z : α) :
    Core.satisfies E (violationF o a t i j s r n u' v L K z) w ↔
    Violation (w o) (w a) (w t) (w i) (w j) (w s) (w r) (w n) (w u') (w v)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [violationF,sat_inf,rowReal,sat_not,memClause,seqSpec,entryReal,subReal,matchReal,Violation]

include H in
theorem violationEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (t i j s r n u' v : W) (hu : Word E o a u') :
    Event o a
      (fun z => Violation o a t i j s r n u' v (fun i j => InRow L i j z)
        (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => Violation o a t i j s r n u' v (fun i j => OutRow o a L i j z)
        (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) :=
  andEvent H (k.event i s) (andEvent H (k.event j r) (andEvent H (constantEvent H _)
    (andEvent H (constantEvent H _) (andEvent H (constantEvent H _)
      (andEvent H (constantEvent H _) (andEvent H (cylinderEvent H hu) (matchEvent H d v)))))))

def AtPrefix (o a t T' i j s r n u' : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ v, E v T' ∧ Violation o a t i j s r n u' v D R J

private def atPrefixF (o a t T' i j s r n u' L K z : α) :=
  Core.bex T' (violationF (some o) (some a) (some t) (some i) (some j) (some s) (some r) (some n) (some u') v0 (some L) (some K) (some z))

private theorem atPrefixReal (w : α → W) (o a t T' i j s r n u' L K z : α) :
    Core.satisfies E (atPrefixF o a t T' i j s r n u' L K z) w ↔
    AtPrefix (w o) (w a) (w t) (w T') (w i) (w j) (w s) (w r) (w n) (w u')
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [atPrefixF,sat_bex,violationReal,Option.elim]
  rfl

include H in
theorem atPrefixEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (ct : injectsInto E T' o)
    (t i j s r n u' : W) (hu : Word E o a u') :
    Event o a (fun z => AtPrefix o a t T' i j s r n u'
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => AtPrefix o a t T' i j s r n u'
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H ct
      (fun v z => Violation o a t i j s r n u' v
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun v z => Violation o a t i j s r n u' v
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 11) (violationF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) (u2 8) v1 (u2 9) (u2 10) v0)
      ![o,a,t,i,j,s,r,n,u',L,K] ?_ ?_
  · intro v z
    exact violationReal _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro v h
  exact violationEvent H d k  t i j s r n u' v hu

def AtLength (o a t S T' i j s r n : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ u', E u' S ∧ AtPrefix o a t T' i j s r n u' D R J

private def atLengthF (o a t S T' i j s r n L K z : α) :=
  Core.bex S (atPrefixF (some o) (some a) (some t) (some T') (some i) (some j) (some s) (some r) (some n) v0 (some L) (some K) (some z))

private theorem atLengthReal (w : α → W) (o a t S T' i j s r n L K z : α) :
    Core.satisfies E (atLengthF o a t S T' i j s r n L K z) w ↔
    AtLength (w o) (w a) (w t) (w S) (w T') (w i) (w j) (w s) (w r) (w n)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [atLengthF,sat_bex,atPrefixReal,Option.elim]
  rfl

include H in
theorem atLengthEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t i j s r n : W)  :
    Event o a (fun z => AtLength o a t S T' i j s r n
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => AtLength o a t S T' i j s r n
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H cs
      (fun u' z => AtPrefix o a t T' i j s r n u'
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun u' z => AtPrefix o a t T' i j s r n u'
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 11) (atPrefixF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) (u2 8) v1 (u2 9) (u2 10) v0)
      ![o,a,t,T',i,j,s,r,n,L,K] ?_ ?_
  · intro u' z
    exact atPrefixReal _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro u' h
  exact atPrefixEvent H d k ct t i j s r n u' ((bs _).mp h)

def TriggeredEdge (o a t S T' i j s r : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ n, E n o ∧ AtLength o a t S T' i j s r n D R J

private def triggeredEdgeF (o a t S T' i j s r L K z : α) :=
  Core.bex o (atLengthF (some o) (some a) (some t) (some S) (some T') (some i) (some j) (some s) (some r) v0 (some L) (some K) (some z))

private theorem triggeredEdgeReal (w : α → W) (o a t S T' i j s r L K z : α) :
    Core.satisfies E (triggeredEdgeF o a t S T' i j s r L K z) w ↔
    TriggeredEdge (w o) (w a) (w t) (w S) (w T') (w i) (w j) (w s) (w r)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [triggeredEdgeF,sat_bex,atLengthReal,Option.elim]
  rfl

include H in
theorem triggeredEdgeEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t i j s r : W)  :
    Event o a (fun z => TriggeredEdge o a t S T' i j s r
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => TriggeredEdge o a t S T' i j s r
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H (selfInj H.ground o)
      (fun n z => AtLength o a t S T' i j s r n
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun n z => AtLength o a t S T' i j s r n
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 11) (atLengthF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) (u2 8) v1 (u2 9) (u2 10) v0)
      ![o,a,t,S,T',i,j,s,r,L,K] ?_ ?_
  · intro n z
    exact atLengthReal _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro n h
  exact atLengthEvent H d k bs cs ct t i j s r n

def FromLabel (o a b t S T' i j s : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ r, E r b ∧ TriggeredEdge o a t S T' i j s r D R J

private def fromLabelF (o a b t S T' i j s L K z : α) :=
  Core.bex b (triggeredEdgeF (some o) (some a) (some t) (some S) (some T') (some i) (some j) (some s) v0 (some L) (some K) (some z))

private theorem fromLabelReal (w : α → W) (o a b t S T' i j s L K z : α) :
    Core.satisfies E (fromLabelF o a b t S T' i j s L K z) w ↔
    FromLabel (w o) (w a) (w b) (w t) (w S) (w T') (w i) (w j) (w s)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [fromLabelF,sat_bex,triggeredEdgeReal,Option.elim]
  rfl

include H in
theorem fromLabelEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (cb : injectsInto E b o) (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t i j s : W)  :
    Event o a (fun z => FromLabel o a b t S T' i j s
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => FromLabel o a b t S T' i j s
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H cb
      (fun r z => TriggeredEdge o a t S T' i j s r
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun r z => TriggeredEdge o a t S T' i j s r
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 10) (triggeredEdgeF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) v1 (u2 8) (u2 9) v0)
      ![o,a,t,S,T',i,j,s,L,K] ?_ ?_
  · intro r z
    exact triggeredEdgeReal _ _ _ _ _ _ _ _ _ _ _ _ _
  intro r h
  exact triggeredEdgeEvent H d k bs cs ct t i j s r

def FromPair (o a b t S T' i j : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ s, E s b ∧ FromLabel o a b t S T' i j s D R J

private def fromPairF (o a b t S T' i j L K z : α) :=
  Core.bex b (fromLabelF (some o) (some a) (some b) (some t) (some S) (some T') (some i) (some j) v0 (some L) (some K) (some z))

private theorem fromPairReal (w : α → W) (o a b t S T' i j L K z : α) :
    Core.satisfies E (fromPairF o a b t S T' i j L K z) w ↔
    FromPair (w o) (w a) (w b) (w t) (w S) (w T') (w i) (w j)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [fromPairF,sat_bex,fromLabelReal,Option.elim]
  rfl

include H in
theorem fromPairEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (cb : injectsInto E b o) (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t i j : W)  :
    Event o a (fun z => FromPair o a b t S T' i j
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => FromPair o a b t S T' i j
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H cb
      (fun s z => FromLabel o a b t S T' i j s
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun s z => FromLabel o a b t S T' i j s
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 10) (fromLabelF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) (u2 7) v1 (u2 8) (u2 9) v0)
      ![o,a,b,t,S,T',i,j,L,K] ?_ ?_
  · intro s z
    exact fromLabelReal _ _ _ _ _ _ _ _ _ _ _ _ _
  intro s h
  exact fromLabelEvent H d k cb bs cs ct t i j s

def FromLeft (o a b t S T' i : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ j, E j o ∧ FromPair o a b t S T' i j D R J

private def fromLeftF (o a b t S T' i L K z : α) :=
  Core.bex o (fromPairF (some o) (some a) (some b) (some t) (some S) (some T') (some i) v0 (some L) (some K) (some z))

private theorem fromLeftReal (w : α → W) (o a b t S T' i L K z : α) :
    Core.satisfies E (fromLeftF o a b t S T' i L K z) w ↔
    FromLeft (w o) (w a) (w b) (w t) (w S) (w T') (w i)
      (fun i j => InRow (w L) i j (w z)) (fun i j => InRow (w K) i j (w z))
      (fun u' => incl E u' (w z)) := by
  simp only [fromLeftF,sat_bex,fromPairReal,Option.elim]
  rfl

include H in
theorem fromLeftEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (cb : injectsInto E b o) (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t i : W)  :
    Event o a (fun z => FromLeft o a b t S T' i
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => FromLeft o a b t S T' i
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H (selfInj H.ground o)
      (fun j z => FromPair o a b t S T' i j
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun j z => FromPair o a b t S T' i j
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 9) (fromPairF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) (u2 6) v1 (u2 7) (u2 8) v0)
      ![o,a,b,t,S,T',i,L,K] ?_ ?_
  · intro j z
    exact fromPairReal _ _ _ _ _ _ _ _ _ _ _ _
  intro j h
  exact fromPairEvent H d k cb bs cs ct t i j

def Failure (o a b t S T' : W) (D R : W → W → Prop) (J : W → Prop) :=
  ∃ i, E i o ∧ FromLeft o a b t S T' i D R J

include H in
theorem failureEvent (d : Reader o a o L x y) (k : Reader o a b K x l)
    (cb : injectsInto E b o) (bs : ∀ u, E u S ↔ Word E o a u) (cs : injectsInto E S o) (ct : injectsInto E T' o)
    (t : W)  :
    Event o a (fun z => Failure o a b t S T'
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun z => Failure o a b t S T'
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z)) := by
  refine someEvent H (selfInj H.ground o)
      (fun i z => FromLeft o a b t S T' i
        (fun i j => InRow L i j z) (fun i j => InRow K i j z) (fun u' => incl E u' z))
      (fun i z => FromLeft o a b t S T' i
        (fun i j => OutRow o a L i j z) (fun i j => OutRow o a K i j z) (fun u' => incl Vmem u'.val z))
      (k := 8) (fromLeftF (u2 0) (u2 1) (u2 2) (u2 3) (u2 4) (u2 5) v1 (u2 6) (u2 7) v0)
      ![o,a,b,t,S,T',L,K] ?_ ?_
  · intro i z
    exact fromLeftReal _ _ _ _ _ _ _ _ _ _ _
  intro i h
  exact fromLeftEvent H d k cb bs cs ct t i

private theorem totalAt (h : ground W) (r : Reader o a b L x y)
    (m : Maps Vmem y o.val b.val) : Total o b (fun i j => OutRow o a L i j x) := by
  rintro ⟨i,hi,no⟩
  obtain ⟨j,hj⟩ := (m.1.1.1 i.val).mp hi
  let J : W := ⟨j,(groundZF W h).1 _ _ (m.2 _ _ hj) b.property⟩
  exact no ⟨J,m.2 _ _ hj,(r.reads i hi J (m.2 _ _ hj)).mpr hj⟩

/-- A nongeneric point can lie in several representatives at the same
coordinate. Pick any one. The failure test checks every possible choice. -/
private theorem selectRows (h : ground W) {D : W → W → Prop} (tot : Total o b D) :
    ∃ f, Maps Vmem f o.val b.val ∧ ∀ i j : W, graphValue Vmem f i.val j.val → D i j := by
  have down := (groundZF W h).1
  have existsRow (i : ZFSet.{u}) (hi : i ∈ o.val) :
      ∃ j : W, E j b ∧ D ⟨i,down _ _ hi o.property⟩ j := by
    by_contra no
    exact tot ⟨⟨i,down _ _ hi o.property⟩,hi,no⟩
  choose F hf using existsRow
  obtain ⟨p,hp,_⟩ := existsProduct _ ambientZF o.val b.val
  let f := ZFSet.sep (fun z => ∃ i, ∃ hi : i ∈ o.val, kuratowski Vmem i (F i hi).val z) p
  have val (i j) : graphValue Vmem f i j ↔ ∃ hi : i ∈ o.val, (F i hi).val = j := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨u,hu,g⟩ := (ZFSet.mem_sep.mp hz).2
      obtain ⟨rfl,eq⟩ := (pairEquality _ ambientZF _ _ _ _ _ _ g k).mp rfl
      exact ⟨hu,eq⟩
    rintro ⟨hi,rfl⟩
    obtain ⟨z,hz,_⟩ := pairExists _ ambientZF i (F i hi).val
    exact ⟨z,ZFSet.mem_sep.mpr ⟨(hp z).mpr ⟨i,hi,_,(hf i hi).1,hz⟩,i,hi,hz⟩,hz⟩
  refine ⟨f,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fun i => ⟨fun hi => ⟨_,(val i _).mpr ⟨hi,rfl⟩⟩,
      fun ⟨j,hj⟩ => ((val i j).mp hj).choose⟩
  · intro i hi
    exact ⟨_,(val i _).mpr ⟨hi,rfl⟩,fun j e => ((val i j).mp e).choose_spec.symm⟩
  · intro z hz
    obtain ⟨i,hi,k⟩ := (ZFSet.mem_sep.mp hz).2
    exact ⟨i,hi,_,k⟩
  · intro i j e
    obtain ⟨hi,rfl⟩ := (val i j).mp e
    exact (hf i hi).1
  intro i j e
  obtain ⟨hi,eq⟩ := (val i.val j.val).mp e
  have hJ : F i.val hi = j := Subtype.ext eq
  exact hJ ▸ (hf i.val hi).2

include H in
private theorem common : Common Vmem W o :=
  Common.mk ambientZF (groundZF W H.ground).2 (groundZF W H.ground).1 H.omega

include H in
private theorem noFailure (d : Reader o a o L x y) (k : Reader o a b K x l)
    (cert : Certified Vmem o.val t.val x y b.val l) (S T' : W) :
    ¬ Failure o a b t S T' (fun i j => OutRow o a L i j x)
      (fun i j => OutRow o a K i j x) (fun u => incl Vmem u.val x) := by
  rintro ⟨i,hi,j,hj,s,hs,r,hr,n,hn,u,_,v,_,is',jr,ns,hu,hv,e,ux,m⟩
  have dw : Down Vmem W := (groundZF W H.ground).1
  have Z := (groundZF W H.ground).2
  have vy : incl Vmem v.val y := by
    intro z hz
    let w : W := ⟨z,dw _ _ hz v.property⟩
    obtain ⟨p,hp,q,pair⟩ := hv.1.2 w hz
    have val : graphValue E v p q := ⟨w,hz,pair⟩
    have po := (omegaOrder _ Z o H.omega).1 n hn p hp
    have qo := hv.2 p q val
    have seen : OutRow o a L p q x := by
      by_contra no
      exact m ⟨p,po,q,qo,val,no⟩
    obtain ⟨w',hw',pair'⟩ := (d.reads p po q qo).mp seen
    change Vmem w.val y
    exact (pairExists _ ambientZF _ _).unique pair' (pairUp dw pair) ▸ hw'
  obtain ⟨z,hz,w,hw,wa⟩ := H.two
  have ao := closeNext Z H.omega.1 (closeNext Z H.omega.1 (closeZero Z H.omega.1 hz) hw) wa
  have uo : Maps E u n o := ⟨hu.1,fun p q g => (omegaOrder _ Z o H.omega).1 a ao q (hu.2 p q g)⟩
  have edge : Edge Vmem o.val t.val x y i.val j.val :=
    ⟨n.val,hn,u.val,v.val,(finiteIff dw o n u).mp uo,(finiteIff dw o n v).mp hv,ux,vy,
      (entryIff (r := t) (common H) n u v i j).mp e⟩
  exact ns (cert.2 _ _ edge _ _ ((k.reads i hi s hs).mp is') ((k.reads j hj r hr).mp jr))

include H in
private theorem sound (bs : ∀ u, E u S ↔ Word E o a u) (bt : ∀ v, E v T' ↔ Word E o o v)
    (ord : isOrdSet E b) {z : ZFSet.{u}} (hz : finiteSeq Vmem a.val o.val z)
    {D R : W → W → Prop} (dt : Total o o D) (rt : Total o b R)
    (good : ¬ Failure o a b t S T' D R (fun u => incl Vmem u.val z)) :
    D01_13.Holds Vmem o.val t.val z := by
  obtain ⟨Y,my,dy⟩ := selectRows H.ground dt
  obtain ⟨F,mf,rf⟩ := selectRows H.ground rt
  obtain ⟨tr,Z⟩ := groundZF W H.ground
  have dw : Down Vmem W := tr
  have up := omegaUp ambientZF dw H.omega (fun i hi => ((omegaOrder _ Z o H.omega).2 i hi).2.2.1)
  obtain ⟨e,he,w,hw,wa⟩ := H.two
  have ao := closeNext Z H.omega.1 (closeNext Z H.omega.1 (closeZero Z H.omega.1 he) hw) wa
  have mz : Maps Vmem z o.val o.val :=
    ⟨hz.1,fun p q g => (omegaOrder _ ambientZF o.val up).1 a.val ao q (hz.2 p q g)⟩
  apply ofWitness universeZFC up ((ordIff ambientZF dw b).mp ord)
  refine ⟨z,Y,F,mz,my,fun _ e => Option.some.inj e,mf,?_⟩
  rintro i j ⟨n,hn,u,v,hu,hv,uz,vy,en⟩ s r is' jr
  have hi := (mf.1.1.1 i).mpr ⟨s,is'⟩
  have hj := (mf.1.1.1 j).mpr ⟨r,jr⟩
  have hs := mf.2 _ _ is'
  have hr := mf.2 _ _ jr
  let I : W := ⟨i,dw _ _ hi o.property⟩
  let J : W := ⟨j,dw _ _ hj o.property⟩
  let A : W := ⟨s,dw _ _ hs b.property⟩
  let B : W := ⟨r,dw _ _ hr b.property⟩
  let N : W := ⟨n,dw _ _ hn o.property⟩
  have ua : finiteSeq Vmem a.val n u := ⟨hu.1,fun p q g => hz.2 p q (valSub uz g)⟩
  let U : W := ⟨u,wordMem ambientZF dw Z H.omega (a := a) ⟨n,hn,ua⟩⟩
  let V : W := ⟨v,wordMem ambientZF dw Z H.omega (a := o) ⟨n,hn,hv⟩⟩
  have iu := (finiteIff dw a N U).mpr ua
  have iv := (finiteIff dw o N V).mpr hv
  by_contra no
  apply good
  refine ⟨I,hi,J,hj,A,hs,B,hr,N,hn,U,(bs U).mpr ⟨N,hn,iu⟩,V,(bt V).mpr ⟨N,hn,iv⟩,
    rf I A is',rf J B jr,no,iu,iv,(entryIff (r := t) (common H) N U V I J).mpr en,uz,?_⟩
  rintro ⟨p,_,q,_,g,fail⟩
  exact fail (dy p q (valSub vy ((valueIff dw V p q).mp g)))

open Arithmetic
theorem witness : Expected.witness.{u} := by
  intro W h ord o a t ho ha _ I x hx yes
  let : Nonempty W := ⟨o⟩
  have H : Context W o a := ⟨h,ho,ha,x,hx.1⟩
  obtain ⟨B,G,pres,fp,_,comp,_,corr,g,r,b,ob,⟨f,⟨gf,rf⟩,inj⟩,y,l,hy,hl,_,my,cert⟩ :=
    extensionWitness h ord ho ha t hx yes
  have cb : injectsInto (rel W) b o := ⟨f,gf,rf,inj⟩
  obtain ⟨L,d⟩ := buildReader H fp pres comp corr g r hx.1 o hy
  obtain ⟨K,k⟩ := buildReader H fp pres comp corr g r hx.1 b hl
  obtain ⟨S,bs,cs⟩ := binaryWords h ho ha
  have Z := (groundZF W h).2
  obtain ⟨T',bt,ct,_⟩ := (finitePowers _ Z (choiceGround h) o o (initialOmega Z ho) ho
    (fun _ e => e) o (selfInj h o)).2
  obtain ⟨m,c,hc,_,read⟩ := andEvent H (totalEvent H (selfInj h o) d)
    (andEvent H (totalEvent H cb k) (negEvent H (failureEvent H d k cb bs cs ct t)))
  refine ⟨c,hc.1,(seenIff h ho ha hx.1 hc).mp ((read x hx.1).mpr
    ⟨totalAt h d my,totalAt h k cert.1,noFailure H d k cert S T'⟩),?_⟩
  intro z hz m
  obtain ⟨dt,rt,good⟩ := (read z hz).mp ((seenIff h ho ha hz hc).mpr m)
  exact sound H bs bt ob hz dt rt good

open private testIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13

/-- Application to a real predicate. The same hierarchy programs work
for all parameters. The tree table can be any set recursive in r, and
the tested real need not belong to the ground. -/
theorem relativeWitness :
    ∃ P : Core.Truth.Programs, ∀ w : ZFSet.{u}, leastInductive Vmem w →
    ∀ r, incl Vmem r w →
    let M := PC2D1.FND06.Constructible.relativeL Vmem P r
    Core.Constructible.HierarchyLaws Vmem P false true r ∧ ground M ∧ r ∈ M ∧
    ∃ o : M, o.val = w ∧ leastInductive (rel M) o ∧
    ∃ ν, D01_13.Numerals Vmem w ν ∧
    ∀ d, FND05.Oracle.turingLE d {n | Vmem (ν n) r} →
    ∀ a : M, Two (rel M) a → ∀ I x, Avoids I M o a x →
      D01_13.TestHolds Vmem w ν d x →
      ∃ c : Code M, Valid (rel M) o c ∧ Holds Vmem w (liftCode c) x ∧
        ∀ z, finiteSeq Vmem a.val w z → Holds Vmem w (liftCode c) z →
          D01_13.TestHolds Vmem w ν d z := by
  obtain ⟨P,_,_,_,_,setup⟩ := PC2D1.FND06.Constructible.construction.{u+1}
  refine ⟨P,?_⟩
  intro w hw r hr M
  obtain ⟨laws,model,mem,_⟩ := ((setup Vmem ambientZF).2.2 w hw).2 r hr
  obtain ⟨c,_,eq⟩ := Verify.towerOf laws
  change Core.classSet Vmem c = M at eq
  have h : ground M := by
    refine .inr ⟨c,eq.symm,(definableInnerModel_iff _ _ _).mpr ?_⟩
    rw [eq]
    exact model
  refine ⟨laws,h,mem,?_⟩
  let R : M := ⟨r,mem⟩
  let : Nonempty M := ⟨R⟩
  let o : M := ⟨w,laws.2.2.1 w (Verify.omegaOrd ambientZF hw)⟩
  have tr : SetTheory.transitiveModel Vmem M Core.ZFC :=
    ⟨⟨r,mem⟩,(groundZF M h).1,zfc h⟩
  have ho := omegaInside tr (w := o) hw
  obtain ⟨η,_,nu,compute⟩ := D01_13.relativeTests Vmem universeZFC ZFSet.mem_wf M tr o ho
    (fun i hi _ => laws.2.2.1 i hi)
  refine ⟨o,rfl,ho,Subtype.val ∘ η,nu,?_⟩
  intro d hd a ha I x hx yes
  obtain ⟨t,ht,bits,_⟩ := compute R d hd
  have Z := (groundZF M h).2
  obtain ⟨z,hz,v,hv,va⟩ := ha
  have ao := closeNext Z ho.1 (closeNext Z ho.1 (closeZero Z ho.1 hz) hv) va
  have test (y) (hy : finiteSeq Vmem a.val w y) :
      D01_13.TestHolds Vmem w (Subtype.val ∘ η) d y ↔ D01_13.Holds Vmem w t.val y :=
    testIff universeZFC ZFSet.mem_wf hw nu bits
      ⟨hy.1,fun i j g => (omegaOrder _ ambientZF w hw).1 a.val ao j (hy.2 i j g)⟩
  obtain ⟨k,hk,m,sub⟩ := witness M h laws.2.2.1 o a t ho ⟨z,hz,v,hv,va⟩ ht I x hx
    ((test x hx.1).mp yes)
  exact ⟨k,hk,m,fun y hy e => (test y hy).mpr (sub y hy e)⟩

end PC2D1.FND06.BorelWitness
