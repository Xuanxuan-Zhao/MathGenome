import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.DenseEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.D03
open Core Core.Names Core.Forcing Core.Atomic Core.ForcingSyntax Core.TwoStep
open TwoStep NameProof HierarchyProof SyntaxProof FormulaTruth
open Specs.JointFoundations.FND02.D03
open private memReal eqReal extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal inductionOn useOne oneReal pairUp pairDown graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private child modelView pack Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open Mixing
open private Context Context.compose Context.mono Context.transport Context.sub Context.bothEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open ExtensionProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

theorem general : general_type.{w,u} :=
  ⟨Dense.ground,Dense.actual,TwoStep.ground,TwoStep.actual,TwoStep.localTests⟩

set_option maxHeartbeats 1600000
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "s₅" x:max => some (some (some (some (some x))))
local notation "s₆" x:max => some (some (some (some (some (some x)))))

section Abstract
variable {A F : Type w} [Nonempty A] [Nonempty F] {E : A → A → Prop} {C : Atomic.Codes}
  {P R Q S t B I J : A} {G K : Set A} {D : F → F → Prop} {v : A → F}
  (h : View E C P R G D v) (d : Data E C P R) (f : Factor E C P R Q S t)
  (i : Iteration E C P R Q S B I J)
include h d f i

private theorem recover (k : genericOver E I J K) (e : G = first E P R I K) :
    K = {a | E a I ∧ ∃ p x, kuratowski E p x a ∧ p ∈ G ∧
      (D (v x) (v Q) ∧ ∃ b ∈ K, ∃ q y, kuratowski E q y b ∧ stronger D (v S) (v y) (v x))} := by
  have key {a p x} (ha : a ∈ K) (ka : kuratowski E p x a) :
      p ∈ G ∧ isName E P x ∧ D (v x) (v Q) := by
    obtain ⟨hp,hx,m⟩ := d.info i (k.1.1 a ha) ka
    have pg : p ∈ G := (Set.ext_iff.mp e p).mpr ⟨hp,a,ha,k.1.1 a ha,p,x,ka,d.refl hp⟩
    exact ⟨pg,i.names _ hx,(h.memIff (i.names _ hx) f.carrier).mpr ⟨p,pg,m⟩⟩
  ext a
  constructor
  · intro ha
    obtain ⟨p,x,j,_⟩ := (i.cond a).mp (k.1.1 _ ha)
    obtain ⟨pg,_,m⟩ := key ha j
    exact ⟨k.1.1 _ ha,p,x,j,pg,m,a,ha,p,x,j,h.reflexive f m⟩
  rintro ⟨ha,p,x,j,pg,_,b,hb,q,y,l,yx⟩
  obtain ⟨pp,bx,mx⟩ := d.info i ha j
  obtain ⟨r,rg,le⟩ := (h.orderIff f (key hb l).2.1 (i.names _ bx)).mp yx
  obtain ⟨s,sg,sp,sr⟩ := h.gen.1.2.2.2 _ pg _ rg
  obtain ⟨ps,c,hc,ic,u,z,m,us⟩ := (Set.ext_iff.mp e s).mp sg
  obtain ⟨a',ha',ab,ac⟩ := k.1.2.2.2 _ hb _ hc
  have ia := k.1.1 _ ha'
  obtain ⟨w,o,g,pw,bo,mo⟩ := (i.cond _).mp ia
  obtain ⟨wq,oy⟩ := (i.rel _ _ _ _ _ _ ia (k.1.1 _ hb) g l).mp ab
  have wu := ((i.rel _ _ _ _ _ _ ia ic g m).mp ac).1
  have ws := d.tr pw (d.info i ic m).1 ps wu us
  have wp := d.tr pw ps pp ws sp
  have wr := d.tr pw ps (h.gen.1.1 _ rg) ws sr
  obtain ⟨pq,by',my⟩ := d.info i (k.1.1 _ hb) l
  exact k.1.2.2.1 _ ha' _ ha ((i.rel _ _ _ _ _ _ ia ha g j).mpr ⟨wp,
    f.trans w o y x pw (i.names _ bo) (i.names _ by') (i.names _ bx) mo
      (d.down pq pw wq my) (d.down pp pw wp mx) oy (d.lower (h.gen.1.1 _ rg) pw wr le)⟩)

private theorem projections {H : Set F} (g : genericOver D (v Q) (v S) H)
    (j : K = {a | E a I ∧ ∃ p x, kuratowski E p x a ∧ p ∈ G ∧ v x ∈ H}) :
    G = first E P R I K ∧
    ∀ u, u ∈ H ↔ ∃ a ∈ K, ∃ p x, kuratowski E p x a ∧ v x = u := by
  have pick (u) (hu : u ∈ H) (p) (pg : p ∈ G) :
      ∃ a ∈ K, ∃ q x, kuratowski E q x a ∧ stronger E R q p ∧ v x = u := by
    obtain ⟨z,nz,rfl⟩ := h.onto u
    obtain ⟨s,sg,m⟩ := (h.memIff nz f.carrier).mp (g.1.1 _ hu)
    obtain ⟨q,qg,qp,qs⟩ := h.gen.1.2.2.2 _ pg _ sg
    have pq := h.gen.1.1 _ qg
    have mq := d.down (h.gen.1.1 _ sg) pq qs m
    obtain ⟨x,bx,l⟩ := i.cover q z pq nz mq
    have e := (h.eqIff nz (i.names x bx)).mpr ⟨q,qg,l⟩
    obtain ⟨a,ia,k⟩ := d.make i pq bx (d.substMem pq l mq)
    exact ⟨a,(Set.ext_iff.mp j a).mpr ⟨ia,q,x,k,qg,e ▸ hu⟩,q,x,k,qp,e.symm⟩
  constructor
  · ext p
    constructor
    · intro pg
      obtain ⟨u,hu⟩ := g.1.2.1
      obtain ⟨a,ha,q,x,l,qp,_⟩ := pick u hu p pg
      exact ⟨h.gen.1.1 _ pg,a,ha,((Set.ext_iff.mp j a).mp ha).1,q,x,l,qp⟩
    rintro ⟨pp,a,ha,_,q,x,l,qp⟩
    obtain ⟨_,r,y,m,rg,_⟩ := (Set.ext_iff.mp j a).mp ha
    obtain ⟨rfl,rfl⟩ := Data.unique d.H l m
    exact h.gen.1.2.2.1 _ rg _ pp qp
  intro u
  constructor
  · intro hu
    obtain ⟨p,pg⟩ := h.gen.1.2.1
    obtain ⟨a,ha,q,x,l,_,e⟩ := pick u hu p pg
    exact ⟨a,ha,q,x,l,e⟩
  rintro ⟨a,ha,q,x,l,rfl⟩
  obtain ⟨_,r,y,m,_,hy⟩ := (Set.ext_iff.mp j a).mp ha
  obtain ⟨rfl,rfl⟩ := Data.unique d.H l m
  exact hy
end Abstract

section Actual
open Preservation
open private imageVal checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "base" M:max => inner Vmem M
variable {M W Z G K H : ZFSet.{u}} {N : Names.Codes}

private theorem codes (tr : transSet Vmem M) [Nonempty ↥M] (m : modelsZF (base M)) :
    ∃ D : Names.Codes, laws (M := ZFSet.{u}) Vmem D ∧ evaluations (M := ZFSet.{u}) Vmem D ∧
      laws (base M) D ∧ absolute Vmem D M := by
  obtain ⟨D,s,h⟩ := names.{u+1}
  obtain ⟨l,e,a⟩ := (h Vmem).2 ambient
  have b := ((h (base M)).2 m).1
  exact ⟨D,l,e,b,a M tr ((h _).1.mpr ⟨b,fun x y => (pairExists _ m x y).exists⟩)⟩

private theorem closedVal (l : laws (M := ZFSet.{u}) Vmem N)
    (tz : transSet Vmem Z) [Nonempty ↥Z] (z : modelsZF (base Z))
    {x y : ZFSet.{u}} (hg : G ∈ Z) (hx : x ∈ Z) (v : val Vmem N G x y) : y ∈ Z := by
  obtain ⟨D,a,_,b,c⟩ := codes tz z
  obtain ⟨u,h,_⟩ := (b.2.2.2.2.1 ⟨G,hg⟩).1 ⟨x,hx⟩
  have e := (a.2.2.2.2.1 G).1 x
  exact e.unique ((c.2.2.2.1 _ _ _).mp h) (changeVal l a G y x v) ▸ u.property

private theorem minimal (l : laws (M := ZFSet.{u}) Vmem N)
    (tz : transSet Vmem Z) [Nonempty ↥Z] (z : modelsZF (base Z))
    {P} (hw : Ext N M P G W) (sub : M ⊆ Z) (hg : G ∈ Z) : W ⊆ Z := by
  intro y hy
  obtain ⟨x,hx,_,v⟩ := (hw y).mp hy
  exact closedVal l tz z hg (sub hx) v

private theorem extend (l : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) [Nonempty ↥M] (m : modelsZF (base M))
    (P R o : ↥M) (pre : isPreorder (base M) P R) (top : greatest (base M) P R o)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∃ Z : ZFSet.{u}, Ext N M P.val G Z ∧ transSet Vmem Z ∧ M ⊆ Z ∧ G ∈ Z ∧
      ∀ [Nonempty ↥Z], modelsZF (base Z) := by
  obtain ⟨Q,S,f,j,t,_⟩ := Reduction.quotientOrder _ m P R o pre top
  obtain ⟨a,fa⟩ := (j.fn.1.1 o).mp top.1
  have pos := (ExternalGround.groundPoset M tr Q S a).mp (t a fa)
  have emb : Core.Dense.Emb (base M) P R Q S f :=
    ⟨pre,j.pos.1,j.fn,fun {p b} h => (j.onto b).mpr ⟨p,h⟩,j.order,by
      intro b hb
      obtain ⟨p,h⟩ := (j.onto b).mp hb
      exact ⟨p,b,h,j.pos.1.2.2.1 _ hb⟩⟩
  obtain ⟨_,D,ld,_,ad⟩ := Dense.actual.{u}
  obtain ⟨U,_,gu,_,_,same,_⟩ := (ad M tr m P R Q S f emb).1 G gen
  obtain ⟨L,ll,th,_⟩ := extensionTheorem.{u}
  obtain ⟨Z,hz,tz,sub,_,_⟩ := (th M tr m).1 _ _ _ _ Q.property S.property pos gu.1
  have ez : Ext D M Q.val U Z := changeExt ll ld hz
  have eg : Ext D M P.val G Z := fun y => (ez y).trans (same y).symm
  refine ⟨Z,changeExt ld l eg,tz,sub,?_,by intro ne; exact ((th M tr m).2 Q S _ _ pos gu Z hz).1⟩
  obtain ⟨F,b,ev,c,abs⟩ := codes tr m
  obtain ⟨x,hx,_⟩ := (c.2.2.2.1 o).1 P
  have ax := (abs.2.2.1 o P x).mp hx
  have ho : o.val ∈ P.val := top.1
  obtain ⟨p,hp⟩ := gen.1.2.1
  let q : ↥M := ⟨p,tr _ P.property _ (gen.1.1 _ hp)⟩
  have go : o.val ∈ G := gen.1.2.2.1 _ hp _ ho (graphUp tr (top.2 q (gen.1.1 _ hp)))
  apply (changeExt ld b eg G).mpr
  exact ⟨x.val,x.property,ev.2.1 _ _ ho _ ax,imageVal ambient b o.val G x.val P.val G id
    ((b.2.2.2.1 _).2 _ _ ax) (fun i => ⟨fun hi => ⟨gen.1.1 i hi,hi⟩,And.right⟩)
    (fun i _ s hs => (checkFacts ambient b P.val o.val G ho go i s hs).2)⟩

private theorem separate (tz : transSet Vmem Z) [Nonempty ↥Z] (z : modelsZF (base Z))
    {U Y : ZFSet.{u}} (hz : U ∈ Z) (sub : Y ⊆ U) (D : ↥Z → Prop)
    {k} (φ : Form (Option (Fin k))) (v : Fin k → ↥Z)
    (real : ∀ a, Core.satisfies (base Z) φ (fun i => i.elim a v) ↔ D a)
    (iff : ∀ a : ↥Z, a.val ∈ U → (a.val ∈ Y ↔ D a)) : Y ∈ Z := by
  obtain ⟨b,hb⟩ := cut z ⟨U,hz⟩ D φ v real
  suffices b.val = Y from this ▸ b.property
  apply ZFSet.ext
  intro a
  constructor
  · intro ha
    let x : ↥Z := ⟨a,tz _ b.property _ ha⟩
    obtain ⟨m,n⟩ := (hb x).mp ha
    exact (iff x m).mpr n
  intro ha
  let x : ↥Z := ⟨a,tz _ hz _ (sub ha)⟩
  exact (hb x).mpr ⟨sub ha,(iff x (sub ha)).mp ha⟩

variable (l : laws (M := ZFSet.{u}) Vmem N)
  (tr : transSet Vmem M) (tz : transSet Vmem Z) [Nonempty ↥Z] (z : modelsZF (base Z))
  (sub : M ⊆ Z) {P R I J : ↥M}
  (g : isGeneric Vmem M P.val R.val G) (k : isGeneric Vmem M I.val J.val K)
include tr tz z sub k
private theorem firstIn (hk : K ∈ Z) (e : {p : ↥M | p.val ∈ G} =
    first (base M) P R I {a | a.val ∈ K}) (sg : G ⊆ P.val) : G ∈ Z := by
  let b : ↥Z := ⟨K,hk⟩
  let r : ↥Z := ⟨R.val,sub R.property⟩
  refine separate tz z (sub P.property) sg
    (fun p => ∃ q x, graphValue (base Z) b q x ∧ graphValue (base Z) r q p)
    (k := 2) (exist (exist (Core.eval (s₃ 0) v1 v0 ⊓ Core.eval (s₃ 1) v1 v2))) ![b,r] ?_ ?_
  · intro a
    let _ := interpret (base Z)
    simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
    rfl
  intro p hp
  let a : ↥M := ⟨p.val,tr _ P.property _ hp⟩
  refine (Set.ext_iff.mp e a).trans ?_
  constructor
  · rintro ⟨_,c,hc,_,q,x,j,m⟩
    obtain ⟨hq,hx,u⟩ := graphDown tz (x := b) (show graphValue Vmem K q.val x.val from
      ⟨c.val,hc,pairUp tr j⟩)
    obtain ⟨_,_,v⟩ := graphDown tz (x := r) (graphUp tr m)
    exact ⟨_,_,u,v⟩
  rintro ⟨q,x,u,v⟩
  obtain ⟨c,hc,j⟩ := graphUp tz u
  have ci := k.1.1 _ hc
  let c' : ↥M := ⟨c,tr _ I.property _ ci⟩
  obtain ⟨hq,hx,j'⟩ := pairDown tr (z := c') j
  obtain ⟨_,_,m⟩ := graphDown tr (x := R) (graphUp tz v)
  exact ⟨hp,c',hc,ci,_,_,j',m⟩

include l
omit sub in
private theorem secondIn (hk : K ∈ Z) (hg : G ∈ Z) {U : ZFSet.{u}} (hu : U ∈ Z) (sh : H ⊆ U)
    (e : ∀ y, y ∈ H ↔ ∃ a : ↥M, a.val ∈ K ∧ ∃ p x : ↥M,
      kuratowski (base M) p x a ∧ val Vmem N G x.val y) : H ∈ Z := by
  obtain ⟨F,b,_,_,abs⟩ := codes tz z
  let u : ↥Z := ⟨G,hg⟩
  let c : ↥Z := ⟨K,hk⟩
  refine separate tz z hu sh
    (fun y => ∃ p x, graphValue (base Z) c p x ∧ val (base Z) F u x y)
    (k := 2) (exist (exist (Core.eval (s₃ 0) v1 v0 ⊓ useOne F.valF (s₃ 1) v0 v2))) ![c,u] ?_ ?_
  · intro a
    let _ := interpret (base Z)
    simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,oneReal,Option.elim,val]
    rfl
  intro y _
  refine (e y.val).trans ?_
  constructor
  · rintro ⟨a,ha,p,x,j,v⟩
    obtain ⟨_,_,m⟩ := graphDown tz (x := c) (show graphValue Vmem K p.val x.val from
      ⟨a.val,ha,pairUp tr j⟩)
    exact ⟨_,_,m,(abs.2.2.2.1 _ _ _).mpr (changeVal l b G _ _ v)⟩
  rintro ⟨p,x,m,v⟩
  obtain ⟨a,ha,j⟩ := graphUp tz m
  let a' : ↥M := ⟨a,tr _ I.property _ (k.1.1 _ ha)⟩
  obtain ⟨_,_,j'⟩ := pairDown tr (z := a') j
  exact ⟨a',ha,_,_,j',changeVal b l G _ _ ((abs.2.2.2.1 _ _ _).mp v)⟩

private theorem joinIn (hg : G ∈ Z) (hh : H ∈ Z)
    (e : ∀ a : ↥M, a.val ∈ K ↔ a.val ∈ I.val ∧
      ∃ p x : ↥M, kuratowski (base M) p x a ∧ p.val ∈ G ∧
        ∃ y ∈ H, val Vmem N G x.val y) : K ∈ Z := by
  obtain ⟨F,b,_,_,abs⟩ := codes tz z
  let u : ↥Z := ⟨G,hg⟩
  let c : ↥Z := ⟨H,hh⟩
  refine separate tz z (sub I.property) (fun _ m => k.1.1 _ m)
    (fun a => ∃ p x y, kuratowski (base Z) p x a ∧ p.val ∈ G ∧ y.val ∈ H ∧ val (base Z) F u x y)
    (k := 2) (exist (exist (exist (Core.pair v2 v1 v3 ⊓ (mem v2 (s₄ 0) ⊓
      (mem v0 (s₄ 1) ⊓ useOne F.valF (s₄ 0) v1 v0)))))) ![u,c] ?_ ?_
  · intro a
    let _ := interpret (base Z)
    simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,memReal,oneReal,Option.elim]
    rfl
  intro a ha
  let a' : ↥M := ⟨a.val,tr _ I.property _ ha⟩
  refine (e a').trans ?_
  constructor
  · rintro ⟨_,p,x,j,hp,y,hy,v⟩
    obtain ⟨_,_,m⟩ := pairDown tz (z := a) (pairUp tr j)
    exact ⟨_,_,⟨y,tz _ hh _ hy⟩,m,hp,hy,(abs.2.2.2.1 _ _ _).mpr (changeVal l b G _ _ v)⟩
  rintro ⟨p,x,y,j,hp,hy,v⟩
  obtain ⟨_,_,m⟩ := pairDown tr (z := a') (pairUp tz j)
  exact ⟨ha,_,_,m,hp,y.val,hy,changeVal b l G _ _ ((abs.2.2.2.1 _ _ _).mp v)⟩
end Actual

private theorem trim {A : Type w} [Nonempty A] {E : A → A → Prop}
    (m : modelsZF E) {U V t : A} {H : Set A} (ht : E t U)
    (top : ∀ x, E x U → stronger E V x t)
    (re : ∀ x, E x U → stronger E V x x)
    (trans : ∀ x y z, E x U → E y U → E z U →
      stronger E V x y → stronger E V y z → stronger E V x z)
    (g : genericOver E U V H) :
    ∃ S, isPreorder E U S ∧ greatest E U S t ∧ genericOver E U S H := by
  obtain ⟨D,d,_⟩ := existsProduct E m U U
  obtain ⟨S,s⟩ := cut m D (fun x => E x V) (mem none (some (0 : Fin 1))) ![V] (fun _ => Iff.rfl)
  have up {x y} (h : stronger E S x y) : stronger E V x y := by
    obtain ⟨a,ha,j⟩ := h
    exact ⟨a,((s a).mp ha).2,j⟩
  have dn {x y} (hx : E x U) (hy : E y U) (h : stronger E V x y) : stronger E S x y := by
    obtain ⟨a,ha,j⟩ := h
    exact ⟨a,(s a).mpr ⟨(d a).mpr ⟨x,hx,y,hy,j⟩,ha⟩,j⟩
  refine ⟨S,⟨⟨t,ht⟩,fun a ha => (d a).mp ((s a).mp ha).1,fun x hx => dn hx hx (re x hx),
    fun x y z hx hy hz a b => dn hx hz (trans _ _ _ hx hy hz (up a) (up b))⟩,
    ⟨ht,fun x hx => dn hx ht (top x hx)⟩,⟨g.1.1,g.1.2.1,
    fun x hx y hy l => g.1.2.2.1 _ hx _ hy (up l),?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,a,b⟩ := g.1.2.2.2 _ hx _ hy
    exact ⟨z,hz,dn (g.1.1 _ hz) (g.1.1 _ hx) a,dn (g.1.1 _ hz) (g.1.1 _ hy) b⟩
  intro X h
  apply g.2 X
  refine ⟨h.1,?_⟩
  intro x hx
  obtain ⟨y,hy,l⟩ := h.2 x hx
  exact ⟨y,hy,up l⟩

section Finish
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "base" M:max => inner Vmem M
variable {M W G K H : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W]
  {C : Atomic.Codes} {N : Names.Codes} {P R o Q S t B I J : ↥M} {v : ↥M → ↥W}

private theorem finish (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) (tw : transSet Vmem W)
    (d : Data (base M) C P R) (top : greatest (base M) P R o)
    (f : Factor (base M) C P R Q S t) (i : Iteration (base M) C P R Q S B I J)
    (gen : isGeneric Vmem M P.val R.val G) (hw : extension N M P G W)
    (ev : ∀ x, isName (base M) P x → ∀ y, val Vmem N G x.val y ↔ (v x).val = y)
    (h : View (base M) C P R {p | p.val ∈ G} (base W) v)
    (gh : isGeneric Vmem W (v Q).val (v S).val H)
    (gk : isGeneric Vmem M I.val J.val K)
    (j : {a : ↥M | a.val ∈ K} = {a | (base M) a I ∧ ∃ p x, kuratowski (base M) p x a ∧
      p.val ∈ G ∧ (v x).val ∈ H}) : correspondence N M P R I G W (v Q).val H K := by
  have gu := (ExternalGround.groundGeneric W tw (v Q) (v S) H (fun _ m => gh.1.1 _ m)).mpr gh
  obtain ⟨eg,eh⟩ := projections h d f i gu j
  have eH : ∀ y, y ∈ H ↔ ∃ a : ↥M, a.val ∈ K ∧ ∃ p x : ↥M,
      kuratowski (base M) p x a ∧ val Vmem N G x.val y := by
    intro y
    constructor
    · intro hy
      let u : ↥W := ⟨y,tw _ (v Q).property _ (gh.1.1 _ hy)⟩
      obtain ⟨a,ha,p,x,k,e⟩ := (eh u).mp hy
      exact ⟨a,ha,p,x,k,(ev _ (i.names _ (d.info i (gk.1.1 _ ha) k).2.1) _).mpr
        (congrArg Subtype.val e)⟩
    rintro ⟨a,ha,p,x,k,l⟩
    rw [← (ev _ (i.names _ (d.info i (gk.1.1 _ ha) k).2.1) _).mp l]
    exact (eh (v x)).mpr ⟨a,ha,p,x,k,rfl⟩
  have eK : ∀ a : ↥M, a.val ∈ K ↔ a.val ∈ I.val ∧
      ∃ p x : ↥M, kuratowski (base M) p x a ∧ p.val ∈ G ∧
        ∃ y ∈ H, val Vmem N G x.val y := by
    intro a
    refine (Set.ext_iff.mp j a).trans ?_
    constructor
    · rintro ⟨ha,p,x,k,hp,m⟩
      exact ⟨ha,p,x,k,hp,_,m,(ev _ (i.names _ (d.info i ha k).2.1) _).mpr rfl⟩
    rintro ⟨ha,p,x,k,hp,y,hy,l⟩
    exact ⟨ha,p,x,k,hp,show (v x).val ∈ H by
      rwa [(ev _ (i.names _ (d.info i ha k).2.1) _).mp l]⟩
  obtain ⟨W',hw',_,sw,gw,mw⟩ := extend law tr d.H P R o d.ord top gen
  have ew : W' = W := ZFSet.ext fun y => (hw' y).trans (hw y).symm
  subst W'
  have mw' : modelsZF (base W) := mw
  obtain ⟨p,hp⟩ := h.gen.1.2.1
  have mt := (h.memIff f.top f.carrier).mpr ⟨p,hp,f.mem _ (h.gen.1.1 _ hp)⟩
  have greatest' (x) (hx : (base W) x (v Q)) : stronger (base W) (v S) x (v t) := by
    obtain ⟨y,ny,rfl⟩ := h.onto x
    obtain ⟨q,hq,m⟩ := (h.memIff ny f.carrier).mp hx
    exact (h.orderIff f ny f.top).mpr ⟨q,hq,f.greatest q y (h.gen.1.1 _ hq) ny m⟩
  obtain ⟨T,pre,one,g⟩ := trim mw' mt greatest' (fun _ => h.reflexive f)
    (fun _ _ _ => h.transitive d f) gu
  obtain ⟨Y,hy,ty,sy,hh,my⟩ := extend law tw mw' (v Q) T (v t) pre one
    ((ExternalGround.groundGeneric W tw (v Q) T H (fun _ m => gh.1.1 _ m)).mp g)
  obtain ⟨a,ta⟩ := i.one
  obtain ⟨Z,hz,tz,sz,hk,mz⟩ := extend law tr d.H I J a i.pre ta gk
  have : Nonempty ↥Y := ⟨⟨H,hh⟩⟩
  have : Nonempty ↥Z := ⟨⟨K,hk⟩⟩
  have gz := firstIn tr tz mz sz gk hk eg (fun _ h => gen.1.1 _ h)
  have wz := minimal law tz mz (P := P.val) hw sz gz
  have hz' := secondIn law tr tz mz gk hk gz (wz (v Q).property) (fun _ m => gh.1.1 _ m) eH
  have ky := joinIn law tr ty my (show M ⊆ Y from fun _ m => sy (sw m)) gk (sy gw) hh eK
  have eq : Z = Y := ZFSet.ext fun _ => ⟨fun h => minimal law ty my hz (fun _ m => sy (sw m)) ky h,
    fun h => minimal law tz mz hy wz hz' h⟩
  exact ⟨eg,eH,eK,Z,hz,eq.symm ▸ hy⟩

open private absoluteName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private sameValue treeTransfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

/-- Translate the truth test through the quotient. The extension, valuation
map and both generic constructions below still refer to the original P. -/
theorem iterationPreorder : iterationPreorder_type.{u} := by
  obtain ⟨C,N,law,ok,mix⟩ := Mixing.generic.{u}
  refine ⟨C,N,law,?_⟩
  intro M _ tr E m ac P R o Q S t pre top
  have good := ok E m P R pre
  refine ⟨good,?_⟩
  intro f B I J i
  have d : Data E C P R := ⟨m,ac,pre,good⟩
  obtain ⟨A,T,r,j,one,corr⟩ := Reduction.quotientOrder E m P R o pre top
  obtain ⟨a,ra⟩ := (j.fn.1.1 o).mp top.1
  have pos := (ExternalGround.groundPoset M tr A T a).mp (one a ra)
  obtain ⟨_,qa,qtruth⟩ := mix M tr m ac A T a.val pos
  obtain ⟨c,_,translate⟩ := Reduction.transport.{u+1}
  have maps := (translate E m P R A T r pre j).1
  have na := absoluteName law tr m P
  have viewFor (G) (gen : isGeneric Vmem M P.val R.val G) :
      ∃ W : ZFSet.{u}, extension N M P G W ∧ Nonempty ↥W ∧ transSet Vmem W ∧
        ∃ v : ↥M → ↥W, (∀ x, isName E P x → ∀ y, val Vmem N G x.val y ↔ (v x).val = y) ∧
          View E C P R {p | p.val ∈ G} (base W) v := by
    have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
    obtain ⟨L,gl,el⟩ := pack tr A T _ ((corr.2.2.2.1 _ g.1).2.2.mp g)
    obtain ⟨W,hw,test⟩ := qtruth L gl
    have value {x y : ↥M} (nx : isName E P x) (xy : Core.Reduction.trName E c r x y) (z) :
        val Vmem N G x.val z ↔ val Vmem N L y.val z := by
      have eq := sameValue tr m law j maps.1 g.1 el
      constructor
      · intro vz
        obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 L).1 y.val
        exact (eq z x y nx xy w vz vw).symm ▸ vw
      · intro vz
        obtain ⟨w,vw,_⟩ := (law.2.2.2.2.1 G).1 x.val
        exact eq w x y nx xy z vw vz ▸ vw
    have original : extension N M P G W := by
      intro z
      refine (hw z).trans ?_
      constructor
      · rintro ⟨y,hy,n,v⟩
        have ny := (qa ⟨y,hy⟩).mpr n
        obtain ⟨x,l,_⟩ := maps.2.1.1 ⟨y,hy⟩
        have nx := (maps.2.1.2 _ _ ny l).1
        exact ⟨x.val,x.property,(na x).mp nx,(value nx (maps.2.2 _ _ ny l) z).mpr v⟩
      · rintro ⟨x,hx,n,v⟩
        have nx := (na ⟨x,hx⟩).mpr n
        obtain ⟨y,l,_⟩ := maps.1.1 ⟨x,hx⟩
        exact ⟨y.val,y.property,(qa y).mp (maps.1.2 _ _ nx l).1,(value nx l z).mp v⟩
    refine ⟨W,original,modelView law tr m P R Q f.carrier G gen na original ?_⟩
    intro α n u w s z uw sz φ
    choose u' hu using fun l => (maps.1.1 (u l)).exists
    choose s' hs using fun l => (maps.1.1 (s l)).exists
    have liftVal {x y : ↥M} {b} (xy : Core.Reduction.trName E c r x y)
        (h : name Vmem N P.val x.val ∧ val Vmem N G x.val b) :
        name Vmem N A.val y.val ∧ val Vmem N L y.val b := by
      have nx := (na _).mpr h.1
      exact ⟨(qa y).mp (maps.1.2 _ _ nx xy).1,(value nx xy b).mp h.2⟩
    refine (test u' w s' z (fun l => liftVal (hu l) (uw l))
      (fun l => liftVal (hs l) (sz l)) φ).trans ?_
    have transfer := treeTransfer m j maps good.1 (ok E m A T j.pos.1).1 φ
      u u' (fun l => ⟨(na _).mpr (uw l).1,hu l⟩)
      s s' (fun l => ⟨(na _).mpr (sz l).1,hs l⟩)
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨p,hp,l⟩ := (Set.ext_iff.mp el q).mp hq
      exact ⟨p,hp,(transfer p q l).mpr h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,l⟩ := (j.fn.1.1 p).mp (g.1.1 p hp)
      exact ⟨q,(Set.ext_iff.mp el q).mpr ⟨p,hp,l⟩,(transfer p q l).mp h⟩
  constructor
  · intro G gen
    obtain ⟨W,hw,ne,tw,v,ev,h⟩ := viewFor G gen
    have := ne
    refine ⟨W,(v Q).val,(v S).val,hw,(ev _ f.carrier _).mpr rfl,(ev _ f.order _).mpr rfl,?_⟩
    intro H gh
    have gu := (ExternalGround.groundGeneric W tw (v Q) (v S) H (fun _ l => gh.1.1 _ l)).mpr gh
    obtain ⟨K,gk,j⟩ := pack tr I J _ (h.joinGeneric d f i _ gu)
    exact ⟨K,gk,finish law tr tw d top f i gen hw ev h gh gk j⟩
  intro K gk
  have k := (ExternalGround.groundGeneric M tr I J K (fun _ l => gk.1.1 _ l)).mpr gk
  obtain ⟨G,gen,eg⟩ := pack tr P R _ (d.project f i _ k)
  obtain ⟨W,hw,ne,tw,v,ev,h⟩ := viewFor G gen
  have := ne
  obtain ⟨H,gh,eh⟩ := pack tw (v Q) (v S) _ (h.secondGeneric d f i k eg)
  refine ⟨G,W,(v Q).val,(v S).val,H,gen,hw,(ev _ f.carrier _).mpr rfl,
    (ev _ f.order _).mpr rfl,gh,finish law tr tw d top f i gen hw ev h gh gk ?_⟩
  refine (recover h d f i k eg).trans ?_
  ext a
  exact and_congr_right' (exists_congr fun p => exists_congr fun x =>
    and_congr_right' (and_congr_right' (Set.ext_iff.mp eh (v x)).symm))

theorem iteration : iteration_type.{u} := by
  obtain ⟨C,N,law,h⟩ := iterationPreorder.{u}
  refine ⟨C,N,law,?_⟩
  intro M _ tr E m ac P R o Q S t pos
  exact h M tr m ac P R o Q S t pos.1.1 pos.2
end Finish

section Constant
open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {C : Atomic.Codes}
  {N : Names.Codes} {P R o p q r x y z a b c Q S t : A}
local notation "IN" => test E C.member P R
local notation "EQ" => test E C.equal P R
local notation "L" => stronger E R
local notation "NM" => isName E P
local notation "CK" => check E N o
local notation "KP" => kuratowski E
variable (d : Data E C P R) (l : laws E N) (top : greatest E P R o)
include d l top

private theorem named (h : CK x a) : NM a :=
  (l.1 P a).mp (checkFacts d.H l P o P top.1 top.1 x a h).1

omit top in
private theorem entry (ha : CK x a) (hb : CK y b) (m : E x y) :
    graphValue E b a o := by
  obtain ⟨z,k,_⟩ := pairExists E d.H a o
  exact ⟨z,((l.2.2.1 o).2 y b hb z).mpr ⟨x,m,a,ha,k⟩,k⟩

private theorem pickCheck (hb : CK y b) (hp : E p P) (m : IN a b p) :
    ∃ r, E r P ∧ L r p ∧ ∃ x c, E x y ∧ CK x c ∧ EQ a c r := by
  obtain ⟨r,hr,rp,u,s,⟨z,hz,k⟩,_,e⟩ := (d.V.1.1 _ _ _).mp m p hp (d.refl hp)
  obtain ⟨x,hx,c,hc,j⟩ := ((l.2.2.1 o).2 y b hb z).mp hz
  obtain ⟨rfl,rfl⟩ := Data.unique d.H k j
  exact ⟨r,hr,rp,x,u,hx,hc,e⟩

private theorem reflects (x) : ∀ y a b p, E p P → CK x a → CK y b → EQ a b p → x = y := by
  refine inductionOn d.H (fun x => ∀ y a b p, E p P → CK x a → CK y b → EQ a b p → x = y)
    (k := 3) (univ (univ (univ (univ ((mem v0 (s₅ 0)).imp
      ((useOne N.checkF (s₅ 2) v4 v2).imp ((useOne N.checkF (s₅ 2) v3 v1).imp
        ((Formula.relabel ![s₅ 0,s₅ 1,v2,v1,v0] C.equal).imp (Core.eq v4 v3)))))))))
    ![P,R,o] ?_ ?_ x
  · intro u
    let _ := interpret E
    simp only [ClassRec.point,Core.satisfies,univClause,Formula.realize_imp,memReal,oneReal,
      atomAt,eqReal,Option.elim]
    rfl
  intro X ih Y a b p hp ha hb e
  apply extSet d.H
  intro u
  obtain ⟨c,hc,_⟩ := (l.2.2.1 o).1 u
  constructor
  · intro hu
    have m := Context.sub (Data.ctx d) hp e _ _ (entry d l hc ha hu) p hp (d.refl hp) (top.2 p hp)
    obtain ⟨r,hr,_,w,k,hw,hk,g⟩ := pickCheck d l top hb hp m
    exact (ih u (.inl hu) w c k r hr hc hk g).symm ▸ hw
  intro hu
  have m := Context.sub (Data.ctx d) hp (d.symEq hp e) _ _
    (entry d l hc hb hu) p hp (d.refl hp) (top.2 p hp)
  obtain ⟨r,hr,_,w,k,hw,hk,g⟩ := pickCheck d l top ha hp m
  exact (ih w (.inl hw) u k c r hr hk hc (d.symEq hr g)) ▸ hw

private theorem checkedMem (ha : CK x a) (hb : CK y b) (hp : E p P) :
    IN a b p ↔ E x y := by
  constructor
  · intro m
    obtain ⟨r,hr,_,w,k,hw,hk,g⟩ := pickCheck d l top hb hp m
    exact (reflects d l top x w a k r hr ha hk g).symm ▸ hw
  intro m
  exact (d.V.1.1 _ _ _).mpr fun q hq _ =>
    ⟨q,hq,d.refl hq,a,o,entry d l ha hb m,top.2 _ hq,d.selfEq hq a⟩

private theorem pairMember {u v w : A} (ha : CK x a) (hb : CK y b) (hc : CK z c)
    (pair : twoSet E x y z) (hp : E p P) (ea : EQ u a p) (eb : EQ v b p) :
    negative E P R (fun q => negative E P R (EQ w u) q ∧ negative E P R (EQ w v) q) p ↔
      IN w c p := by
  constructor
  · intro n
    apply (d.V.1.1 _ _ _).mpr
    intro q hq qp
    by_contra bad
    have no {s i j} (e : EQ s i p) (h : CK j i) (m : E j z) :
        negative E P R (EQ w s) q := by
      intro r hr rq g
      exact bad ⟨r,hr,rq,i,o,entry d l h hc m,top.2 _ hr,
        Context.compose (Data.ctx d) s w i r hr g
          (Context.mono (Data.ctx d) hp hr (d.tr hr hq hp rq qp) e)⟩
    exact n q hq qp ⟨no ea ha ((pair x).mpr (.inl rfl)),no eb hb ((pair y).mpr (.inr rfl))⟩
  rintro m q hq qp ⟨na,nb⟩
  obtain ⟨r,hr,rq,j,i,mj,hi,g⟩ := pickCheck d l top hc hq (d.down hp hq qp m)
  have aux {s k} (e : EQ s k p) (n : negative E P R (EQ w s) q) (h : CK j k) : False := by
    obtain rfl := ((l.2.2.1 o).1 j).unique hi h
    exact n r hr rq (Context.compose (Data.ctx d) i w s r hr g
      (d.symEq hr (Context.mono (Data.ctx d) hp hr (d.tr hr hq hp rq qp) e)))
  rcases (pair j).mp mj with rfl | rfl
  · exact aux ea na ha
  · exact aux eb nb hb

omit l top in
private theorem universal {n} (v : Fin 3 → A) (b : Fin n → A) (t : T (n+1)) (hp : E p P) :
    forces E C P R Set.univ v (.neg (.ex (.neg t))) b p ↔
    ∀ q, E q P → L q p → ∀ x, NM x → forces E C P R Set.univ v t (Fin.snoc b x) q := by
  constructor
  · intro h q hq qp x nx
    apply ((d.goodF v t (Fin.snoc b x)).2.1 q hq).mp
    intro r hr rq
    by_contra bad
    apply h r hr (d.tr hr hq hp rq qp)
    intro s hs sr
    exact ⟨s,hs,d.refl hs,x,nx,Set.mem_univ _,fun u hu us g =>
      bad ⟨u,hu,d.tr hu hs hr us sr,g⟩⟩
  intro h q hq qp g
  obtain ⟨r,hr,rq,x,nx,_,bad⟩ := g q hq (d.refl hq)
  exact bad r hr (d.refl hr) (h r hr (d.tr hr hq hp rq qp) x nx)

private theorem forcedPair {n} (v : Fin 3 → A) (s : Fin n → A) (i j k : Fin n)
    (ha : CK x a) (hb : CK y b) (hc : CK z c) (pair : twoSet E x y z)
    (hp : E p P) (ea : EQ (s i) a p) (eb : EQ (s j) b p) (nk : NM (s k)) :
    forces E C P R Set.univ v (Core.TwoStep.two i j k) s p ↔ EQ (s k) c p := by
  unfold Core.TwoStep.two
  rw [universal d v s _ hp]
  simp only [forces,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc]
  let F (w : A) := negative E P R (fun q =>
    negative E P R (EQ w (s i)) q ∧ negative E P R (EQ w (s j)) q)
  have iff (w q) (hq : E q P) (qp : L q p) : F w q ↔ IN w c q :=
    pairMember d l top ha hb hc pair hq (Context.mono (Data.ctx d) hp hq qp ea)
      (Context.mono (Data.ctx d) hp hq qp eb)
  constructor
  · intro h
    apply Context.bothEq (Data.ctx d) hp
    · intro w r g q hq qp qr
      have m := Context.sub (Data.ctx d) hq (d.selfEq hq _) w r g q hq (d.refl hq) qr
      apply ((d.V.2.1 w c).2.2 q hq).mp
      intro u hu uq
      by_contra no
      have up := d.tr hu hq hp uq qp
      apply (h u hu up w (child d.H nk g)).1 u hu (d.refl hu)
      exact ⟨d.down hq hu uq m,fun a ha' au f =>
        no ⟨a,ha',au,(iff w a ha' (d.tr ha' hu hp au up)).mp f⟩⟩
    intro w r g q hq qp qr
    have m := Context.sub (Data.ctx d) hq (d.selfEq hq _) w r g q hq (d.refl hq) qr
    apply ((d.V.2.1 w (s k)).2.2 q hq).mp
    intro u hu uq
    by_contra no
    have up := d.tr hu hq hp uq qp
    apply (h u hu up w (child d.H (named d l top hc) g)).2 u hu (d.refl hu)
    exact ⟨(iff w u hu up).mpr (d.down hq hu uq m),fun a ha' au f => no ⟨a,ha',au,f⟩⟩
  intro e q hq qp w _
  constructor
  · rintro u hu uq ⟨m,bad⟩
    have up := d.tr hu hq hp uq qp
    exact bad u hu (d.refl hu) ((iff w u hu up).mpr (Context.transport (Data.ctx d) hu
      (d.selfEq hu w) (Context.mono (Data.ctx d) hp hu up e) m))
  rintro u hu uq ⟨m,bad⟩
  have up := d.tr hu hq hp uq qp
  exact bad u hu (d.refl hu) (Context.transport (Data.ctx d) hu (d.selfEq hu w)
    (d.symEq hu (Context.mono (Data.ctx d) hp hu up e)) ((iff w u hu up).mp m))

omit l top in
private theorem existsIff {n} (v : Fin 3 → A) (s : Fin n → A) (t : T (n+1)) (hp : E p P) :
    forces E C P R Set.univ v (.ex t) s p ↔
      ∃ x, NM x ∧ forces E C P R Set.univ v t (Fin.snoc s x) p := by
  constructor
  · exact (Mixing.ground E d.H d.ac C P R d.ord d.V).2.1 v s t p hp
  rintro ⟨x,nx,g⟩ q hq qp
  exact ⟨q,hq,d.refl hq,x,nx,Set.mem_univ _,(d.goodF v t (Fin.snoc s x)).1 _ _ hp hq qp g⟩

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
private theorem checkedOrder (Q' : A) (ha : CK x a) (hb : CK y b) (hs : CK S c)
    (hp : E p P) : Core.TwoStep.below E C P R Q' c a b p ↔ stronger E S x y := by
  obtain ⟨i,hi⟩ := two d.H x x
  obtain ⟨j,hj⟩ := two d.H x y
  obtain ⟨k,hk⟩ := two d.H i j
  obtain ⟨u,hu,_⟩ := (l.2.2.1 o).1 i
  obtain ⟨v,hv,_⟩ := (l.2.2.1 o).1 j
  obtain ⟨w,hw,_⟩ := (l.2.2.1 o).1 k
  have kp : KP x y k := ⟨i,hi,j,hj,hk⟩
  let A₀ := ![c,Q',Q']
  have one (r s : A) (ns : NM s) :
      forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 4) 1 1 3) ![b,a,r,s] p ↔ EQ s u p :=
    forcedPair d l top A₀ ![b,a,r,s] 1 1 3 ha ha hu hi hp (d.selfEq hp _) (d.selfEq hp _) ns
  have left (r s t : A) (nt : NM t) :
      forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 5) 1 0 4) ![b,a,r,s,t] p ↔ EQ t v p :=
    forcedPair d l top A₀ ![b,a,r,s,t] 1 0 4 ha hb hv hj hp (d.selfEq hp _) (d.selfEq hp _) nt
  have right (r s t : A) (nr : NM r) (e : EQ s u p) (g : EQ t v p) :
      forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 5) 3 4 2) ![b,a,r,s,t] p ↔ EQ r w p :=
    forcedPair d l top A₀ ![b,a,r,s,t] 3 4 2 hu hv hw hk hp e g nr
  have snoc {n} (s t : Fin n → A) (h : ∀ i, s i = t i) : s = t := funext h
  have form : Core.TwoStep.below E C P R Q' c a b p ↔
      ∃ r, NM r ∧ IN r c p ∧ ∃ s, NM s ∧
        forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 4) 1 1 3) ![b,a,r,s] p ∧
        ∃ t, NM t ∧ forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 5) 1 0 4) ![b,a,r,s,t] p ∧
          forces E C P R Set.univ A₀ (Core.TwoStep.two (n := 5) 3 4 2) ![b,a,r,s,t] p := by
    unfold Core.TwoStep.below edge
    rw [existsIff d _ _ _ hp]
    refine exists_congr fun r => and_congr_right' ?_
    rw [forces,existsIff d _ _ _ hp]
    refine and_congr_right' (exists_congr fun s => and_congr_right' ?_)
    rw [forces,existsIff d _ _ _ hp]
    have e : Fin.snoc (α := fun _ => A) (Fin.snoc (α := fun _ => A) ![b,a] r) s = ![b,a,r,s] :=
      snoc _ _ (by intro i; fin_cases i <;> rfl)
    rw [e]
    refine and_congr_right' (exists_congr fun t => and_congr_right' ?_)
    have g : Fin.snoc (α := fun _ => A) ![b,a,r,s] t = ![b,a,r,s,t] :=
      snoc _ _ (by intro i; fin_cases i <;> rfl)
    rw [g,forces]
  rw [form]
  constructor
  · rintro ⟨r,nr,m,s,ns,e,t,nt,g,j'⟩
    have er := (right r s t nr ((one r s ns).mp e) ((left r s t nt).mp g)).mp j'
    exact ⟨k,(checkedMem d l top hw hs hp).mp (d.substMem hp er m),kp⟩
  rintro ⟨z,hz,kz⟩
  obtain rfl := (pairEquality E d.H _ _ _ _ _ _ kp kz).mpr ⟨rfl,rfl⟩
  have nu := named d l top hu
  have nv := named d l top hv
  have nw := named d l top hw
  exact ⟨w,nw,(checkedMem d l top hw hs hp).mpr hz,u,nu,(one _ _ nu).mpr (d.selfEq hp u),
    v,nv,(left _ _ _ nv).mpr (d.selfEq hp v),
    (right _ _ _ nw (d.selfEq hp u) (d.selfEq hp v)).mpr (d.selfEq hp w)⟩

private theorem constant (pre : isPreorder E Q S) (one : greatest E Q S t)
    (ha : CK Q a) (hb : CK S b) (hc : CK t c) : Factor E C P R a b c := by
  refine ⟨named d l top ha,named d l top hb,named d l top hc,
    fun _ hp => (checkedMem d l top hc ha hp).mpr one.1,?_,?_,?_⟩
  · intro p x hp _ m
    apply ((d.goodF ![b,a,a] edge ![c,x]).2.1 _ hp).mp
    intro q hq qp
    obtain ⟨r,hr,rq,u,i,mu,hi,e⟩ := pickCheck d l top ha hq (d.down hp hq qp m)
    exact ⟨r,hr,rq,d.substLE hr (d.symEq hr e) (d.selfEq hr c)
      ((checkedOrder d l top a hi hc hb hr).mpr (one.2 _ mu))⟩
  · intro p x hp _ m
    apply ((d.goodF ![b,a,a] edge ![x,x]).2.1 _ hp).mp
    intro q hq qp
    obtain ⟨r,hr,rq,u,i,mu,hi,e⟩ := pickCheck d l top ha hq (d.down hp hq qp m)
    exact ⟨r,hr,rq,d.substLE hr (d.symEq hr e) (d.symEq hr e)
      ((checkedOrder d l top a hi hi hb hr).mpr (pre.2.2.1 _ mu))⟩
  intro p x y z hp _ _ _ mx my mz xy yz
  apply ((d.goodF ![b,a,a] edge ![z,x]).2.1 _ hp).mp
  intro q hq qp
  obtain ⟨r,hr,rq,u,i,mu,hi,ex⟩ := pickCheck d l top ha hq (d.down hp hq qp mx)
  have rp := d.tr hr hq hp rq qp
  obtain ⟨s,hs,sr,v,j,mv,hj,ey⟩ := pickCheck d l top ha hr (d.down hp hr rp my)
  have sp := d.tr hs hr hp sr rp
  obtain ⟨w,hw,ws,k,m,mk,hm,ez⟩ := pickCheck d l top ha hs (d.down hp hs sp mz)
  have wp := d.tr hw hs hp ws sp
  have wr := d.tr hw hs hr ws sr
  have xi := Context.mono (Data.ctx d) hr hw wr ex
  have yj := Context.mono (Data.ctx d) hs hw ws ey
  have uv := (checkedOrder d l top a hi hj hb hw).mp (d.substLE hw xi yj (d.lower hp hw wp xy))
  have vk := (checkedOrder d l top a hj hm hb hw).mp (d.substLE hw yj ez (d.lower hp hw wp yz))
  exact ⟨w,hw,d.tr hw hr hq wr rq,d.substLE hw (d.symEq hw xi) (d.symEq hw ez)
    ((checkedOrder d l top a hi hm hb hw).mpr (pre.2.2.2 _ _ _ mu mv mk uv vk))⟩
end Constant

section Graph
variable {A : Type w} [Nonempty A] {E : A → A → Prop}

private theorem relation (m : modelsZF E) (D I : A) (F : A → A → Prop)
    {k} (φ : Form (Option (Option (Fin k)))) (v : Fin k → A)
    (real : ∀ a b, Core.satisfies E φ (fun i => i.elim b (fun j => j.elim a v)) ↔ F a b) :
    ∃ f, (∀ z, E z f → ∃ a, E a D ∧ ∃ b, E b I ∧ kuratowski E a b z) ∧
      ∀ a b, graphValue E f a b ↔ E a D ∧ E b I ∧ F a b := by
  obtain ⟨U,u,_⟩ := existsProduct E m D I
  let ρ : Option (Option (Fin k)) → Option (Option (Option (Fin k))) :=
    fun i => i.elim none (fun j => j.elim v1 (fun l => s₃ l))
  obtain ⟨f,h⟩ := cut m U (fun z => ∃ a b, kuratowski E a b z ∧ F a b)
    (exist (exist (Core.pair v1 v0 v2 ⊓ Formula.relabel ρ φ))) v (by
      intro z
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,Formula.realize_relabel,Option.elim]
      refine exists_congr fun a => exists_congr fun b => and_congr_right' ?_
      refine Iff.trans ?_ (real a b)
      unfold Core.satisfies
      apply iff_of_eq
      congr 1
      funext i
      rcases i with _ | (_ | i) <;> rfl)
  refine ⟨f,fun z hz => (u z).mp ((h z).mp hz).1,?_⟩
  intro a b
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨uz,c,d,j,r⟩ := (h z).mp hz
    obtain ⟨rfl,rfl⟩ := Data.unique m k j
    obtain ⟨c,hc,d,hd,g⟩ := (u z).mp uz
    obtain ⟨rfl,rfl⟩ := Data.unique m k g
    exact ⟨hc,hd,r⟩
  rintro ⟨ha,hb,r⟩
  obtain ⟨z,k,_⟩ := pairExists E m a b
  exact ⟨z,(h z).mpr ⟨(u z).mpr ⟨a,ha,b,hb,k⟩,a,b,k,r⟩,k⟩

private theorem pullback (m : modelsZF E) (D I J f : A) (pre : isPreorder E I J)
    (fn : graphOn E f D) (dst : ∀ {a b}, graphValue E f a b → E b I)
    (den : ∀ {b}, E b I → ∃ a c, graphValue E f a c ∧ stronger E J c b) :
    ∃ T, Core.Dense.Emb E D T I J f := by
  obtain ⟨T,rel,ord⟩ := relation m D D
    (fun a b => ∃ x y, graphValue E f a x ∧ graphValue E f b y ∧ stronger E J x y)
    (k := 2) (exist (exist (Core.eval (s₄ 0) v3 v1 ⊓
      (Core.eval (s₄ 0) v2 v0 ⊓ Core.eval (s₄ 1) v1 v0)))) ![f,J] (by
        intro a b
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
        rfl)
  have src {a b} (h : graphValue E f a b) := (fn.1.1 a).mpr ⟨b,h⟩
  have iff {a x b y} (u : graphValue E f a x) (v : graphValue E f b y) :
      stronger E T a b ↔ stronger E J x y := by
    rw [stronger,ord]
    constructor
    · rintro ⟨ha,hb,i,j,l,k,g⟩
      obtain rfl := (fn.1.2 _ ha).unique u l
      obtain rfl := (fn.1.2 _ hb).unique v k
      exact g
    exact fun g => ⟨src u,src v,x,y,u,v,g⟩
  refine ⟨T,⟨?_,rel,?_,?_⟩,pre,fn,dst,iff,den⟩
  · obtain ⟨b,hb⟩ := pre.1
    obtain ⟨a,c,h,_⟩ := den hb
    exact ⟨a,src h⟩
  · intro a ha
    obtain ⟨x,h⟩ := (fn.1.1 _).mp ha
    exact (iff h h).mpr (pre.2.2.1 _ (dst h))
  intro a b c ha hb hc ab bc
  obtain ⟨x,h⟩ := (fn.1.1 _).mp ha
  obtain ⟨y,g⟩ := (fn.1.1 _).mp hb
  obtain ⟨z,k⟩ := (fn.1.1 _).mp hc
  exact (iff h k).mpr (pre.2.2.2 _ _ _ (dst h) (dst g) (dst k)
    ((iff h g).mp ab) ((iff g k).mp bc))
end Graph


theorem product : product_type.{w} := by
  intro A _ E m ac C P R o Q S t pre top valid ord one
  have d : Data E C P R := ⟨m,ac,pre,valid⟩
  obtain ⟨N,_,h⟩ := names.{w}
  have l := ((h E).2 m).1
  obtain ⟨a,ha,_⟩ := (l.2.2.1 o).1 Q
  obtain ⟨b,hb,_⟩ := (l.2.2.1 o).1 S
  obtain ⟨c,hc,_⟩ := (l.2.2.1 o).1 t
  have factor := constant d l top ord one ha hb hc
  obtain ⟨X,hX,_⟩ := existsDomain E m a
  obtain ⟨B,I,J,inc,i⟩ := d.build factor top X
  obtain ⟨D,prod,_⟩ := existsProduct E m P Q
  let F (u v : A) := ∃ p x y, kuratowski E p x u ∧ check E N o x y ∧ kuratowski E p y v
  obtain ⟨f,rel,graph⟩ := relation m D I F
    (k := 1) (exist (exist (exist (Core.pair v2 v1 v4 ⊓
      (useOne N.checkF (s₅ 0) v1 v0 ⊓ Core.pair v2 v0 v3))))) ![o] (by
        intro u v
        let _ := interpret E
        simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,oneReal,Option.elim]
        rfl)
  have literal {p x y v} (hp : E p P) (hx : E x Q) (hy : check E N o x y)
      (j : kuratowski E p y v) : E v I :=
    (i.cond _).mpr ⟨p,y,j,hp,inc y ((hX y).mpr ⟨o,entry d l hy ha hx⟩)
      (named d l top hy),(checkedMem d l top hy ha hp).mpr hx⟩
  have info {p x u} (hu : E u D) (j : kuratowski E p x u) : E p P ∧ E x Q := by
    obtain ⟨q,hq,y,hy,k⟩ := (prod u).mp hu
    obtain ⟨rfl,rfl⟩ := Data.unique m j k
    exact ⟨hq,hy⟩
  have desc (u v) : graphValue E f u v ↔ E u D ∧ F u v := by
    rw [graph]
    refine ⟨fun h => ⟨h.1,h.2.2⟩,?_⟩
    rintro ⟨hu,p,x,y,j,g,k⟩
    exact ⟨hu,literal (info hu j).1 (info hu j).2 g k,p,x,y,j,g,k⟩
  have make {u p x y} (hu : E u D) (j : kuratowski E p x u) (g : check E N o x y) :
      ∃ v, graphValue E f u v ∧ kuratowski E p y v := by
    obtain ⟨v,k,_⟩ := pairExists E m p y
    exact ⟨v,(desc _ _).mpr ⟨hu,p,x,y,j,g,k⟩,k⟩
  have totalF (u) (hu : E u D) : ∃! v, graphValue E f u v := by
    obtain ⟨p,hp,x,hx,j⟩ := (prod u).mp hu
    obtain ⟨y,g,_⟩ := (l.2.2.1 o).1 x
    obtain ⟨v,e,k⟩ := make hu j g
    refine ⟨v,e,?_⟩
    intro w hw
    obtain ⟨_,q,z,s,j',g',k'⟩ := (desc _ _).mp hw
    obtain ⟨rfl,rfl⟩ := Data.unique m j j'
    obtain rfl := ((l.2.2.1 o).1 x).unique g g'
    exact (pairEquality E m _ _ _ _ _ _ k' k).mpr ⟨rfl,rfl⟩
  have fn : graphOn E f D := by
    refine ⟨⟨fun u => ⟨fun hu => (totalF u hu).exists,?_⟩,totalF⟩,?_⟩
    · rintro ⟨v,g⟩
      exact ((desc _ _).mp g).1
    intro z hz
    obtain ⟨u,hu,v,_,j⟩ := rel z hz
    exact ⟨u,hu,v,j⟩
  have dst {u v} (g : graphValue E f u v) := ((graph u v).mp g).2.1
  have den {v} (hv : E v I) : ∃ u w, graphValue E f u w ∧ stronger E J w v := by
    obtain ⟨p,x,j,hp,hx,mx⟩ := (i.cond v).mp hv
    obtain ⟨q,hq,qp,y,z,hy,hz,e⟩ := pickCheck d l top ha hp mx
    obtain ⟨u,k,_⟩ := pairExists E m q y
    obtain ⟨w,g,r⟩ := make ((prod u).mpr ⟨q,hq,y,hy,k⟩) k hz
    have re := factor.refl q x hq (i.names x hx) (d.down hp hq qp mx)
    exact ⟨u,w,g,(i.rel _ _ _ _ _ _ (dst g) hv r j).mpr ⟨qp,d.substLE hq e (d.selfEq hq x) re⟩⟩
  obtain ⟨T,emb⟩ := pullback m D I J f i.pre fn dst den
  refine ⟨N,a,b,c,B,I,J,D,T,f,l,ha,hb,hc,factor,i,prod,?_,emb,desc⟩
  intro u v p x q y hu hv j k
  obtain ⟨r,hr,_⟩ := (l.2.2.1 o).1 x
  obtain ⟨s,hs,_⟩ := (l.2.2.1 o).1 y
  obtain ⟨w,g,hg⟩ := make hu j hr
  obtain ⟨z,e,he⟩ := make hv k hs
  exact (emb.order g e).trans ((i.rel _ _ _ _ _ _ (dst g) (dst e) hg he).trans
    (and_congr_right' (checkedOrder d l top a hr hs hb (info hu j).1)))
end JointFoundations.FND02.D03
