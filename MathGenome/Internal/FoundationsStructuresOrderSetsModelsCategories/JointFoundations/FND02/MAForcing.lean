import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MACodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.DenseEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MACountableTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAProjection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MASecondNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Cohen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Iterations
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MACountableTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAProjection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MASecondNames
open FirstOrder FirstOrder.Language
universe w u
namespace JointFoundations.FND02.MAForcing
open Core Core.Forcing Core.Names Core.Iterations Core.MACodes Core.MAIteration
open Core.ForcingSyntax
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Delta.injF Delta.ri from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D01_01

theorem localTests_conditional : Specs.JointFoundations.FND02.MAForcing.local_type.{u} :=
  TwoStep.localTests

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

def filterF (P R G : α) : Form α :=
  Core.subset G P ⊓ (exist (Core.mem v0 (some G)) ⊓
    (Core.ball G (Core.ball (some P) ((Core.eval (↑₂ R) v1 v0).imp (Core.mem v0 (↑₂ G)))) ⊓
    Core.ball G (Core.ball (some G) (Core.bex (↑₂ G)
      (Core.eval (↑₃ R) v0 v2 ⊓ Core.eval (↑₃ R) v0 v1)))))

theorem filterReal (P R G : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (filterF P R G) s ↔ isFilter E (s P) (s R) (s G) := by
  let _ := interpret E
  simp only [filterF, Core.subset, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, memReal, realEval, Option.elim]
  rfl

def familyF (P R k : α) : Form α :=
  univ ((Core.ball v0 (Cohen.DenseF (↑₂ P) (↑₂ R) v0)).imp
    ((Delta.injF v0 (some k)).imp (exist (filterF (↑₂ P) (↑₂ R) v0 ⊓
      Core.ball v1 (Core.bex v1 (Core.mem v0 v1))))))

def axiomF (k : α) : Form α :=
  initialOrdinal k ⊓ univ (univ (univ ((Cohen.ForceF v2 v1 v0).imp
    ((Cohen.ChainF v2 v1).imp (familyF v2 v1 (↑₃ k))))))

theorem axiomReal : Specs.JointFoundations.FND02.MAForcing.expresses.{w} (axiomF 0) := by
  intro A _ E l
  let _ := interpret E
  simp only [Core.satisfies, axiomF, familyF, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_inf, Formula.realize_imp, memReal, Cohen.rForce, Cohen.rChain,
    Cohen.rDense, Delta.ri, filterReal, Option.elim]
  rfl

variable {C : Atomic.Codes} {N : Names.Codes} {φ : Form (Fin 6)}
  {o l k f r z u X Ls Q S T F P R B : A}

theorem diagram (g : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F) :
    Results E C F Q S T :=
  Iterations.verification E g.zf g.ac C g.valid false k Q S T F
    h.system.1 h.system.2.1 h.system.2.2.1 h.system.2.2.2.1

theorem codeBound (g : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F) :
    injectsInto E X l := by
  obtain ⟨_,_,_,hc⟩ := h.codes
  exact (sizeInjections g.zf hc.2.1).1

/-- A name from a proper stage receives an actual slot in the iteration.
The same slot gives the translated name and the forced branch rule. -/
theorem locate (g : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F)
    {a U V D n : A} (ha : E a k) (s : stage E F a U V D)
    (hn : nice E N T l a U V X n) :
    ∃ i b j P' R' B' t q d, E i k ∧ E b k ∧ E a b ∧ assigned E f a i b ∧
      graphValue E Ls a j ∧ graphValue E j i n ∧ stage E F b P' R' B' ∧
      greatest E P' R' t ∧ isRestriction E T b t ∧ graphValue E Q b q ∧ graphValue E S b d ∧
      ∃ e c m cl cz cu, (∀ x y, graphValue E e x y ↔ E x U ∧ E y P' ∧ pad E T a b x y) ∧
        Core.Reduction.translates E U P' (graphValue E e) (Core.Reduction.trName E c e) ∧
        Core.Reduction.trName E c e n m ∧ check E N t l cl ∧ check E N t z cz ∧
        check E N t u cu ∧ forces E C P' R' Set.univ ![m,cl,cz,cu,q,d] (parse φ) Fin.elim0 t := by
  obtain ⟨j,hj⟩ := (h.lists.1.1 a).mp ha
  obtain ⟨_,Y,hy,_,list⟩ := h.enumerates a U V D j s hj
  obtain ⟨i,hi⟩ := (hy n).mp ((list n).mpr hn)
  have ik := ((h.enumerates a U V D j s hj).1.1.1 i).mpr ⟨n,hi⟩
  obtain ⟨A',prod,inj⟩ := h.plan.1
  obtain ⟨x,hx,_⟩ := pairExists E g.zf a i
  obtain ⟨b,hb⟩ := (inj.1.1.1 x).mp ((prod x).mpr ⟨a,ha,i,ik,hx⟩)
  have bk := inj.2.1 x b hb
  have ab : assigned E f a i b := ⟨x,hx,hb⟩
  obtain ⟨P',R',B',sb⟩ := h.system.2.2.1.full b (.inl bk)
  obtain ⟨t,ht,rt⟩ := ((diagram g h).pre _ _ _ _ sb).2
  obtain ⟨q,hq⟩ := (h.system.2.1.1.1.1 b).mp bk
  obtain ⟨d,hd⟩ := (h.system.2.1.2.1.1.1 b).mp bk
  exact ⟨i,b,j,P',R',B',t,q,d,ik,bk,h.plan.2.2.1 a i b ab,ab,hj,hi,sb,ht,rt,hq,hd,
    h.scheduled a i b j n U V D P' R' B' t q d ab hj hi s sb rt hq hd⟩

theorem capture (bounded : Specs.JointFoundations.FND02.MACodes.bounded_type.{w})
    (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{w})
    (g : Ground E C N o l k)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F)
    (s : stage E F k P R B) {p τ t y : A} (hp : E p P) (hn : isName E P τ)
    (ht : isRestriction E T k t) (hy : check E N t X y)
    (sub : Atomic.test E C.inclusion P R τ y p) :
    ∃ n a U V D m, replaces E C N T l k P R X τ p n ∧ E a k ∧ stage E F a U V D ∧
      nice E N T l a U V X m ∧ descent E N T k a X n m ∧
      ∃ i b j, E b k ∧ E a b ∧ assigned E f a i b ∧ graphValue E Ls a j ∧ graphValue E j i m := by
  have cc := preserve E C N o l k g Q S T F h.system h.forced
  obtain ⟨rep,down⟩ := bounded E C N o l k g Q S T F h.system P R B X s
    (cc _ _ _ _ s) (codeBound g h)
  obtain ⟨n,repl⟩ := rep p τ t y hp hn ht hy sub
  obtain ⟨a,U,V,D,m,ha,sa,_,hm,ds,_⟩ := down n repl.1
  obtain ⟨i,b,j,_,_,_,_,_,_,_,bk,ab,slot,hj,hi,_⟩ := locate g h ha sa hm
  exact ⟨n,a,U,V,D,m,repl,ha,sa,hm,ds,i,b,j,bk,ab,slot,hj,hi⟩

section Transfer
variable {D : Type w} {J : D → D → Prop} {j : A → D}

/-- Membership inclusion between transitive stages. -/
structure Inclusion (E : A → A → Prop) (J : D → D → Prop) (j : A → D) : Prop where
  inj : Function.Injective j
  mem : ∀ x y, J (j x) (j y) ↔ E x y
  lift : ∀ {x y}, J x (j y) → ∃ t, E t y ∧ j t = x

namespace Inclusion
variable (i : Inclusion E J j)
include i
omit [Nonempty A] in
theorem two {a b c : A} : twoSet J (j a) (j b) (j c) ↔ twoSet E a b c := by
  constructor
  · intro h x
    rw [← i.mem, h, i.inj.eq_iff, i.inj.eq_iff]
  · intro h x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := i.lift hx
      exact ((h _).mp hy).imp (congrArg j) (congrArg j)
    · rintro (rfl|rfl)
      · exact (i.mem _ _).mpr ((h a).mpr (.inl rfl))
      · exact (i.mem _ _).mpr ((h b).mpr (.inr rfl))

omit [Nonempty A] in
theorem pair {a b c : A} (p : kuratowski E a b c) : kuratowski J (j a) (j b) (j c) := by
  obtain ⟨s,hs,t,ht,h⟩ := p
  exact ⟨j s,i.two.mpr hs,j t,i.two.mpr ht,i.two.mpr h⟩

omit [Nonempty A] in
theorem up {f a b : A} (p : graphValue E f a b) : graphValue J (j f) (j a) (j b) := by
  obtain ⟨c,hc,h⟩ := p
  exact ⟨j c,(i.mem _ _).mpr hc,i.pair h⟩

omit [Nonempty A] in
theorem down {f : A} {x y : D} (p : graphValue J (j f) x y) :
    ∃ a b, graphValue E f a b ∧ j a = x ∧ j b = y := by
  obtain ⟨c,hc,s,hs,t,ht,h⟩ := p
  obtain ⟨c',hc',rfl⟩ := i.lift hc
  obtain ⟨s',_,rfl⟩ := i.lift ((h s).mpr (.inl rfl))
  obtain ⟨t',_,rfl⟩ := i.lift ((h t).mpr (.inr rfl))
  obtain ⟨a,_,rfl⟩ := i.lift ((ht x).mpr (.inl rfl))
  obtain ⟨b,_,rfl⟩ := i.lift ((ht y).mpr (.inr rfl))
  exact ⟨a,b,⟨c',hc',s',i.two.mp hs,t',i.two.mp ht,i.two.mp h⟩,rfl,rfl⟩

omit [Nonempty A] in
theorem reflect {f x y : A} (p : graphValue J (j f) (j x) (j y)) : graphValue E f x y := by
  obtain ⟨a,b,h,ha,hb⟩ := i.down p
  rwa [← i.inj ha, ← i.inj hb]

omit [Nonempty A] in
theorem graph {f X : A} (h : graphOn E f X) : graphOn J (j f) (j X) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := i.lift hx
      obtain ⟨b,hb⟩ := (h.1.1 a).mp ha
      exact ⟨j b,i.up hb⟩
    · rintro ⟨y,hy⟩
      obtain ⟨a,b,g,rfl,rfl⟩ := i.down hy
      exact (i.mem _ _).mpr ((h.1.1 a).mpr ⟨b,g⟩)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := i.lift hx
    obtain ⟨b,hb,uniq⟩ := h.1.2 a ha
    refine ⟨j b,i.up hb,?_⟩
    intro y hy
    obtain ⟨c,d,g,e,rfl⟩ := i.down hy
    exact congrArg j (uniq d (i.inj e ▸ g))
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := i.lift hz
    obtain ⟨a,ha,b,hb⟩ := h.2 c hc
    exact ⟨j a,(i.mem _ _).mpr ha,j b,i.pair hb⟩

omit [Nonempty A] in
theorem injection {X Y : A} (h : injectsInto E X Y) : injectsInto J (j X) (j Y) := by
  obtain ⟨f,hf,into,inj⟩ := h
  refine ⟨j f,i.graph hf,?_,?_⟩
  · intro x y p
    obtain ⟨a,b,g,rfl,rfl⟩ := i.down p
    exact (i.mem _ _).mpr (into a b g)
  · intro x y z p q
    obtain ⟨a,b,g,rfl,rfl⟩ := i.down p
    obtain ⟨c,d,h,rfl,e⟩ := i.down q
    exact congrArg j (inj a c b g (i.inj e ▸ h))

omit [Nonempty A] in
theorem anti {P R X : A} (h : antichain E P R X) : antichain J (j P) (j R) (j X) := by
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := i.lift hx
    exact (i.mem _ _).mpr (h.1 a ha)
  · intro x y hx hy ne
    obtain ⟨a,ha,rfl⟩ := i.lift hx
    obtain ⟨b,hb,rfl⟩ := i.lift hy
    rintro ⟨z,hz,p,q⟩
    obtain ⟨c,hc,rfl⟩ := i.lift hz
    exact h.2 a b ha hb (fun e => ne (congrArg j e)) ⟨c,hc,i.reflect p,i.reflect q⟩

variable [Nonempty D]
theorem cccDown (H : modelsZF E) (ac : satisfies E choiceAx default)
    (K : modelsZF J) {P R o l : A} (ho : Omega.leastInductive E o)
    (hl : isSuccessorCardinal E o l) (wo : Omega.leastInductive J (j o))
    (wl : isSuccessorCardinal J (j o) (j l)) (cc : ccc J (j P) (j R)) : ccc E P R := by
  intro X hX
  refine ⟨o,ho,?_⟩
  change injectsInto E X o
  by_contra bad
  obtain ⟨t,⟨ht,_⟩,_⟩ := cardinalExists E H ac X
  obtain ⟨xt,tx⟩ := sizeInjections H ht.2.1
  have lt := (successorBounds E H o l hl).2.1 t ht.1 (fun e => bad (injectionTrans H xt e))
  have sub : setIncl E l t := by
    rcases lt with e|e
    · exact ht.1.1 l e
    · exact e ▸ fun _ h => h
  obtain ⟨b,hb,small⟩ := cc _ (i.anti hX)
  exact (successorBounds J K _ _ wl).1 (injectionTrans K
    (i.injection (injectionTrans H (inclusionInjection H sub) tx))
    (injectionTrans K (show injectsInto J (j X) b from small)
      (inclusionInjection K (hb.2 _ wo.1))))

theorem pairReflect (H : modelsZF E) (K : modelsZF J) {a b c : A}
    (p : kuratowski J (j a) (j b) (j c)) : kuratowski E a b c := by
  obtain ⟨t,ht,_⟩ := pairExists E H a b
  have e := (pairEquality J K _ _ _ _ _ _ p (i.pair ht)).mpr ⟨rfl,rfl⟩
  rwa [i.inj e]

theorem orderDown (H : modelsZF E) (K : modelsZF J) {P R z : A}
    (h : isForcing J (j P) (j R) (j z)) : isForcing E P R z := by
  obtain ⟨⟨⟨⟨x,hx⟩,rel,refl,trans⟩,asym⟩,hz,top⟩ := h
  obtain ⟨a,ha,_⟩ := i.lift hx
  refine ⟨⟨⟨⟨a,ha⟩,?_,?_,?_⟩,?_⟩,(i.mem _ _).mp hz,?_⟩
  · intro t ht
    obtain ⟨b,hb,c,hc,p⟩ := rel _ ((i.mem _ _).mpr ht)
    obtain ⟨b',hb',rfl⟩ := i.lift hb
    obtain ⟨c',hc',rfl⟩ := i.lift hc
    exact ⟨b',hb',c',hc',i.pairReflect H K p⟩
  · exact fun _ h => i.reflect (refl _ ((i.mem _ _).mpr h))
  · exact fun _ _ _ h k l p q => i.reflect (trans _ _ _ ((i.mem _ _).mpr h)
      ((i.mem _ _).mpr k) ((i.mem _ _).mpr l) (i.up p) (i.up q))
  · exact fun _ _ h k p q => i.inj (asym _ _ ((i.mem _ _).mpr h)
      ((i.mem _ _).mpr k) (i.up p) (i.up q))
  · exact fun _ h => i.reflect (top _ ((i.mem _ _).mpr h))

omit [Nonempty A] [Nonempty D] in
theorem denseDown {P R X : A} (h : dense J (j P) (j R) (j X)) : dense E P R X := by
  refine ⟨fun _ hx => (i.mem _ _).mp (h.1 _ ((i.mem _ _).mpr hx)),?_⟩
  intro x hx
  obtain ⟨y,hy,p⟩ := h.2 _ ((i.mem _ _).mpr hx)
  obtain ⟨a,ha,rfl⟩ := i.lift hy
  exact ⟨a,ha,i.reflect p⟩

theorem graphDown (H : modelsZF E) (K : modelsZF J) {f X : A}
    (h : graphOn J (j f) (j X)) : graphOn E f X := by
  have ex (a : A) (ha : E a X) : ∃ b, graphValue E f a b := by
    obtain ⟨b,hb⟩ := (h.1.1 _).mp ((i.mem _ _).mpr ha)
    obtain ⟨x,y,p,e,_⟩ := i.down hb
    exact ⟨y,i.inj e ▸ p⟩
  refine ⟨⟨fun a => ⟨ex a,?_⟩,?_⟩,?_⟩
  · rintro ⟨b,p⟩
    exact (i.mem _ _).mp ((h.1.1 _).mpr ⟨_,i.up p⟩)
  · intro a ha
    obtain ⟨b,hb⟩ := ex a ha
    exact ⟨b,hb,fun c hc => i.inj ((h.1.2 _ ((i.mem _ _).mpr ha)).unique (i.up hc) (i.up hb))⟩
  · intro z hz
    obtain ⟨a,ha,b,p⟩ := h.2 _ ((i.mem _ _).mpr hz)
    obtain ⟨x,y,_,rfl,rfl⟩ := i.down (f := f) (x := a) (y := b) ⟨_,(i.mem _ _).mpr hz,p⟩
    exact ⟨x,(i.mem _ _).mp ha,y,i.pairReflect H K p⟩

theorem indexedDown (H : modelsZF E) (ac : satisfies E choiceAx default)
    (K : modelsZF J) {P R o l z d : A} (ho : Omega.leastInductive E o)
    (hl : isSuccessorCardinal E o l) (wo : Omega.leastInductive J (j o))
    (wl : isSuccessorCardinal J (j o) (j l))
    (h : Core.Reduction.indexed J (j l) (j z) (j P) (j R) (j d)) :
    Core.Reduction.indexed E l z P R d :=
  ⟨fun _ hx => (i.mem _ _).mp (h.1 _ ((i.mem _ _).mpr hx)),
    i.orderDown H K h.2.1,i.cccDown H ac K ho hl wo wl h.2.2.1,
    i.graphDown H K h.2.2.2.1,fun _ _ p => i.denseDown (h.2.2.2.2 _ _ (i.up p))⟩

open Core.Reduction
theorem recordIff (H : modelsZF E) (K : modelsZF J) {a b x y t : A} :
    record J (j a) (j b) (j x) (j y) (j t) ↔ record E a b x y t := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    obtain ⟨p',hp',_⟩ := pairExists E H a b
    obtain ⟨q',hq',_⟩ := pairExists E H x y
    have ep := (pairEquality J K _ _ _ _ _ _ hp (i.pair hp')).mpr ⟨rfl,rfl⟩
    have eq := (pairEquality J K _ _ _ _ _ _ hq (i.pair hq')).mpr ⟨rfl,rfl⟩
    exact ⟨p',q',hp',hq',i.pairReflect H K (ep ▸ eq ▸ h)⟩
  · rintro ⟨p,q,hp,hq,h⟩
    exact ⟨_,_,i.pair hp,i.pair hq,i.pair h⟩

theorem encodedIff (H : modelsZF E) (K : modelsZF J) {z u Q S d t : A} :
    encoded J (j z) (j u) (j Q) (j S) (j d) (j t) ↔ encoded E z u Q S d t := by
  constructor
  · rintro (⟨x,hx,p⟩|⟨x,y,hxy,p⟩|⟨a,D',x,ha,hx,p⟩)
    · obtain ⟨a,ha,rfl⟩ := i.lift hx
      exact .inl ⟨a,ha,(i.recordIff H K).mp p⟩
    · obtain ⟨a,b,g,rfl,rfl⟩ := i.down hxy
      exact .inr (.inl ⟨a,b,g,(i.recordIff H K).mp p⟩)
    · obtain ⟨a',b,g,rfl,rfl⟩ := i.down ha
      obtain ⟨c,hc,rfl⟩ := i.lift hx
      exact .inr (.inr ⟨a',b,c,g,hc,(i.recordIff H K).mp p⟩)
  · rintro (⟨x,hx,p⟩|⟨x,y,hxy,p⟩|⟨a,D',x,ha,hx,p⟩)
    · exact .inl ⟨_,(i.mem _ _).mpr hx,(i.recordIff H K).mpr p⟩
    · exact .inr (.inl ⟨_,_,i.up hxy,(i.recordIff H K).mpr p⟩)
    · exact .inr (.inr ⟨_,_,_,i.up ha,(i.mem _ _).mpr hx,(i.recordIff H K).mpr p⟩)

open private Reduction.decode from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
theorem branchChoice (H : modelsZF E) (ac : satisfies E choiceAx default)
    (K : modelsZF J) {P R o l z u d n q s : A} (ho : Omega.leastInductive E o)
    (hl : isSuccessorCardinal E o l) (wo : Omega.leastInductive J (j o))
    (wl : isSuccessorCardinal J (j o) (j l)) (ne : z ≠ u)
    (h : indexed J (j l) (j z) (j P) (j R) (j d))
    (code : ∀ t, J t (j n) ↔ encoded J (j z) (j u) (j P) (j R) (j d) t)
    (choice : branch E ![n,l,z,u,q,s]) :
    indexed E l z P R d ∧ q = P ∧ s = R := by
  have good := i.indexedDown H ac K ho hl wo wl h
  have eq (t) : E t n ↔ encoded E z u P R d t :=
    (i.mem _ _).symm.trans ((code _).trans (i.encodedIff H K))
  refine ⟨good,?_⟩
  change decodes E n l z u q s ∨ ((¬ ∃ a b, decodes E n l z u a b) ∧ trivial E z q s) at choice
  rcases choice with ⟨d',hd',eq'⟩|⟨bad,_⟩
  · obtain ⟨p,r,_⟩ := Reduction.decode H ne hd' good (fun t => (eq' t).symm.trans (eq t))
    exact ⟨p,r⟩
  · exact (bad ⟨P,R,d,good,eq⟩).elim
end Inclusion
end Transfer

section Generic
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W
variable {W Z : ZFSet.{u}}

def liftSet (sub : W ⊆ Z) (a : ↥W) : ↥Z := ⟨a.val,sub a.property⟩

theorem ambientInclusion (tw : transSet Vmem W) :
    Inclusion (In W) Vmem (fun a : ↥W => a.val) :=
  ⟨Subtype.val_injective,fun _ _ => Iff.rfl,fun {_ y} h => ⟨⟨_,tw _ y.property _ h⟩,h,rfl⟩⟩

theorem stageInclusion (tw : transSet Vmem W) (sub : W ⊆ Z) :
    Inclusion (In W) (In Z) (liftSet sub) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun x : ↥Z => x.val) h),fun _ _ => Iff.rfl,
    fun {x y} h => ⟨⟨x.val,tw _ y.property _ h⟩,h,rfl⟩⟩

omit [Nonempty A] in
theorem Inclusion.denseUp {D : Type w} {J : D → D → Prop} {j : A → D}
    (i : Inclusion E J j) {P R X : A} (h : dense E P R X) : dense J (j P) (j R) (j X) := by
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := i.lift hx
    exact (i.mem _ _).mpr (h.1 a ha)
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := i.lift hx
    obtain ⟨b,hb,p⟩ := h.2 a ha
    exact ⟨j b,(i.mem _ _).mpr hb,i.up p⟩

theorem filterInside (tz : transSet Vmem Z) {P R G : ↥Z}
    (h : isFilter Vmem P.val R.val G.val) : isFilter (In Z) P R G := by
  have i := ambientInclusion tz
  obtain ⟨sub,⟨x,hx⟩,up,dir⟩ := h
  refine ⟨fun a ha => sub a.val ha,⟨⟨x,tz _ G.property _ hx⟩,hx⟩,
    fun a ha b hb p => up _ ha _ hb (i.up p),?_⟩
  intro a ha b hb
  obtain ⟨c,hc,p,q⟩ := dir a.val ha b.val hb
  exact ⟨⟨c,tz _ G.property _ hc⟩,hc,i.reflect p,i.reflect q⟩

open Core.Reduction
theorem genericSolves (tw : transSet Vmem W) (tz : transSet Vmem Z) (sub : W ⊆ Z)
    {P R l z d : ↥W} {G : ↥Z} (h : indexed (In W) l z P R d)
    (gen : isGeneric Vmem W P.val R.val G.val) :
    solves (In Z) (liftSet sub P) (liftSet sub R) (liftSet sub d) G := by
  refine ⟨filterInside tz gen.1,?_⟩
  intro a X p
  obtain ⟨a',X',q,rfl,rfl⟩ := (stageInclusion tw sub).down p
  obtain ⟨y,hy,mem⟩ := gen.2 _ X'.property ((ambientInclusion tw).denseUp (h.2.2.2.2 _ _ q))
  exact ⟨⟨y,tz _ G.property _ hy⟩,hy,mem⟩

theorem scheduledSolution [Nonempty ↥W] [Nonempty ↥Z]
    (tw : transSet Vmem W) (tz : transSet Vmem Z) (sub : W ⊆ Z)
    (H : modelsZF (In W)) (ac : satisfies (In W) choiceAx default) (K : modelsZF (In Z))
    {P R o l z u d n q s : ↥W} {G : ↥Z}
    (ho : Omega.leastInductive (In W) o) (hl : isSuccessorCardinal (In W) o l)
    (wo : Omega.leastInductive (In Z) (liftSet sub o))
    (wl : isSuccessorCardinal (In Z) (liftSet sub o) (liftSet sub l)) (ne : z ≠ u)
    (h : indexed (In Z) (liftSet sub l) (liftSet sub z) (liftSet sub P) (liftSet sub R) (liftSet sub d))
    (code : ∀ t, (In Z) t (liftSet sub n) ↔ encoded (In Z) (liftSet sub z) (liftSet sub u)
      (liftSet sub P) (liftSet sub R) (liftSet sub d) t)
    (choice : branch (In W) ![n,l,z,u,q,s]) (gen : isGeneric Vmem W q.val s.val G.val) :
    solves (In Z) (liftSet sub P) (liftSet sub R) (liftSet sub d) G := by
  obtain ⟨good,rfl,rfl⟩ := (stageInclusion tw sub).branchChoice H ac K ho hl wo wl ne h code choice
  exact genericSolves tw tz sub good gen
end Generic

section Reconstruction
open Core.Reduction
open private Reduction.readRecord Reduction.recordExists Reduction.recordF
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "v4" => some (some (some (some none)))

def tagged (E : A → A → Prop) (n a b x y : A) :=
  ∃ t, E t n ∧ record E a b x y t

private def tagF (n a b x y : α) : Form α :=
  Core.bex n (Reduction.recordF (some a) (some b) (some x) (some y) v0)

private theorem tagReal (n a b x y : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (tagF n a b x y) s ↔
    tagged E (s n) (s a) (s b) (s x) (s y) := by
  let _ := interpret E
  simp only [tagF,Reduction.recordF,Core.bex,existClause,Formula.realize_inf,
    memReal,Hartogs.rp,Option.elim,tagged,record]

private theorem reconstruct (H : modelsZF E) (n l z u : A) :
    ∃ P R d, (∀ x, E x P ↔ E x l ∧ tagged E n z z x x) ∧
      (∀ t, E t R ↔ ∃ x y, E x l ∧ E y l ∧ kuratowski E x y t ∧ tagged E n z u x y) ∧
      graphOn E d l ∧ ∀ a B, graphValue E d a B →
        ∀ x, E x B ↔ E x l ∧ tagged E n u z a x := by
  let _ := interpret E
  obtain ⟨P,hp⟩ := cut H l (fun x => tagged E n z z x x)
    (tagF (some 0) (some 1) (some 1) v0 v0) ![n,z] (fun _ => tagReal _ _ _ _ _ _)
  obtain ⟨T,ht,_⟩ := existsProduct E H l l
  obtain ⟨R,hr⟩ := cut H T (fun t => ∃ x y, E x l ∧ E y l ∧ kuratowski E x y t ∧ tagged E n z u x y)
    (exist (exist (Core.mem v1 (↑₃ 0) ⊓ (Core.mem v0 (↑₃ 0) ⊓
      (Core.pair v1 v0 v2 ⊓ tagF (↑₃ 1) (↑₃ 2) (↑₃ 3) v1 v0))))) ![l,n,z,u] (by
        intro t
        simp only [Core.satisfies,existClause,Formula.realize_inf,memReal,Hartogs.rp,tagReal,Option.elim]
        try rfl)
  let p : Form (Option (Option (Fin 4))) :=
    univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ tagF (↑₃ 1) (↑₃ 2) (↑₃ 3) v2 v0))
  have real (a B) : instanceRel E p ![l,n,u,z] a B ↔
      ∀ x, E x B ↔ E x l ∧ tagged E n u z a x := by
    simp only [p,instanceRel,Core.satisfies,univClause,Formula.realize_inf,Formula.realize_iff,
      memReal,tagReal,Option.elim]
    try rfl
  have ex (a) (_ : E a l) : ∃! B, instanceRel E p ![l,n,u,z] a B := by
    obtain ⟨B,hB⟩ := cut H l (tagged E n u z a)
      (tagF (some 0) (some 1) (some 2) (some 3) v0) ![n,u,z,a] (fun _ => tagReal _ _ _ _ _ _)
    exact ⟨B,(real a B).mpr hB,fun C e => extSet H fun x =>
      ((real a C).mp e x).trans (hB x).symm⟩
  obtain ⟨d,⟨hd,hd'⟩,_⟩ := exactGraph E H p ![l,n,u,z] l ex
  refine ⟨P,R,d,hp,fun t => (hr t).trans ⟨And.right,?_⟩,hd,
    fun a B h => (real a B).mp ((hd' a B).mp h).2⟩
  rintro e
  refine ⟨(ht t).mpr ?_,e⟩
  obtain ⟨x,y,hx,hy,p,_⟩ := e
  exact ⟨x,hx,y,hy,p⟩

variable {D : Type w} [Nonempty D] {J : D → D → Prop} {j : A → D}

theorem Inclusion.tags (i : Inclusion E J j) (H : modelsZF E) (K : modelsZF J)
    (n a b x y : A) : tagged J (j n) (j a) (j b) (j x) (j y) ↔ tagged E n a b x y := by
  constructor
  · rintro ⟨t,ht,r⟩
    obtain ⟨s,hs,rfl⟩ := i.lift ht
    exact ⟨s,hs,(i.recordIff H K).mp r⟩
  · rintro ⟨t,ht,r⟩
    exact ⟨_,(i.mem _ _).mpr ht,(i.recordIff H K).mpr r⟩

/-- The single tagged subset suffices. No separate prior appearance of the
carrier, relation or sequence of dense subsets is required. -/
theorem Inclusion.recover (i : Inclusion E J j) (H : modelsZF E) (K : modelsZF J)
    {n l z u : A} {Q S d : D} (ne : z ≠ u)
    (h : indexed J (j l) (j z) Q S d)
    (code : ∀ t, J t (j n) ↔ encoded J (j z) (j u) Q S d t) :
    ∃ P R g, j P = Q ∧ j R = S ∧ j g = d := by
  have diff := i.inj.ne ne
  obtain ⟨P,R,g,hP,hR,hg,rows⟩ := reconstruct H n l z u
  have tag := i.tags H K
  refine ⟨P,R,g,extSet K ?_,extSet K ?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := i.lift hx
      obtain ⟨t,ht,r⟩ := (tag _ _ _ _ _).mpr ((hP _).mp ha).2
      rcases (code t).mp ht with ⟨b,hb,s⟩|⟨_,_,_,s⟩|⟨_,_,_,_,_,s⟩
      · exact (Reduction.readRecord K r s).2.1.symm ▸ hb
      · exact (diff (Reduction.readRecord K r s).1.2).elim
      · exact (diff (Reduction.readRecord K r s).1.1).elim
    · intro hx
      obtain ⟨a,ha,rfl⟩ := i.lift (h.1 x hx)
      obtain ⟨t,r⟩ := Reduction.recordExists K (j z) (j z) (j a) (j a)
      exact (i.mem _ _).mpr ((hP _).mpr ⟨ha,(tag _ _ _ _ _).mp
        ⟨t,(code t).mpr (.inl ⟨_,hx,r⟩),r⟩⟩)
  · intro t
    constructor
    · intro ht
      obtain ⟨v,hv,rfl⟩ := i.lift ht
      obtain ⟨x,y,_,_,p,r⟩ := (hR v).mp hv
      obtain ⟨s,hs,r'⟩ := (tag _ _ _ _ _).mpr r
      rcases (code s).mp hs with ⟨_,_,a⟩|⟨b,c,g',a⟩|⟨_,_,_,_,_,a⟩
      · exact (diff (Reduction.readRecord K a r').1.2).elim
      · obtain ⟨rfl,rfl⟩ := (Reduction.readRecord K r' a).2
        obtain ⟨w,hw,p'⟩ := g'
        exact (pairEquality J K _ _ _ _ _ _ p' (i.pair p)).mpr ⟨rfl,rfl⟩ ▸ hw
      · exact (diff (Reduction.readRecord K r' a).1.1).elim
    · intro ht
      obtain ⟨x,hx,y,hy,p⟩ := h.2.1.1.1.2.1 t ht
      obtain ⟨a,ha,rfl⟩ := i.lift (h.1 _ hx)
      obtain ⟨b,hb,rfl⟩ := i.lift (h.1 _ hy)
      obtain ⟨v,hv,_⟩ := pairExists E H a b
      obtain ⟨s,r⟩ := Reduction.recordExists K (j z) (j u) (j a) (j b)
      have tv := (pairEquality J K _ _ _ _ _ _ p (i.pair hv)).mpr ⟨rfl,rfl⟩
      rw [tv,i.mem,hR]
      exact ⟨a,b,ha,hb,hv,(tag _ _ _ _ _).mp
        ⟨s,(code s).mpr (.inr (.inl ⟨_,_,⟨_,ht,p⟩,r⟩)),r⟩⟩
  · have hd := h.2.2.2.1
    have row (a B : A) (p : graphValue E g a B) : graphValue J d (j a) (j B) := by
      have al := (hg.1.1 a).mpr ⟨_,p⟩
      obtain ⟨Y,hY,uniq⟩ := hd.1.2 _ ((i.mem _ _).mpr al)
      suffices j B = Y by rwa [this]
      apply extSet K
      intro x
      constructor
      · intro hx
        obtain ⟨b,hb,rfl⟩ := i.lift hx
        obtain ⟨s,hs,r⟩ := (tag _ _ _ _ _).mpr ((rows _ _ p b).mp hb).2
        rcases (code s).mp hs with ⟨_,_,m⟩|⟨_,_,_,m⟩|⟨c,U,y,e,hy,m⟩
        · exact (diff (Reduction.readRecord K m r).1.1).elim
        · exact (diff (Reduction.readRecord K m r).1.1).elim
        · obtain ⟨rfl,rfl⟩ := (Reduction.readRecord K r m).2
          exact uniq U e ▸ hy
      · intro hx
        obtain ⟨b,hb,rfl⟩ := i.lift (h.1 _ ((h.2.2.2.2 _ _ hY).1 _ hx))
        obtain ⟨s,r⟩ := Reduction.recordExists K (j u) (j z) (j a) (j b)
        exact (i.mem _ _).mpr ((rows _ _ p _).mpr ⟨hb,(tag _ _ _ _ _).mp
          ⟨s,(code s).mpr (.inr (.inr ⟨_,_,_,hY,hx,r⟩)),r⟩⟩)
    apply graphExt K (i.graph hg) hd
    intro x y
    constructor
    · intro p
      obtain ⟨a,B,q,rfl,rfl⟩ := i.down p
      exact row _ _ q
    · intro p
      obtain ⟨a,ha,rfl⟩ := i.lift ((hd.1.1 x).mpr ⟨_,p⟩)
      obtain ⟨B,q⟩ := (hg.1.1 a).mp ha
      exact (hd.1.2 _ ((i.mem _ _).mpr ha)).unique (row _ _ q) p ▸ i.up q
end Reconstruction

section Actual
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W
open Iterations.Verification
open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private NameProof.nameAbs from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
variable {M : ZFSet.{u}} [Nonempty ↥M] {G Z : ZFSet.{u}}
  {o l k f r z u X Ls Q S T F P R B : ↥M}

def restrictionGeneric (M : ZFSet.{u}) (G H : ZFSet.{u}) (a : ↥M) :=
  ∀ x : ↥M, x.val ∈ H ↔ ∃ p : ↥M, p.val ∈ G ∧ isRestriction (In M) p a x

theorem projectGeneric (tr : transSet Vmem M) (g : Ground (In M) C N o l k)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) (gen : isGeneric Vmem M P.val R.val G)
    {a U V D : ↥M} (ha : (In M) a k) (sa : stage (In M) F a U V D) :
    ∃ H, isGeneric Vmem M U.val V.val H ∧ restrictionGeneric M G H a := by
  have res := diagram g h
  obtain ⟨i,j,proj,_,rest,_⟩ := res.project _ _ _ _ _ _ _ _ sa s (.inl ha)
  obtain ⟨_,_,_,act⟩ := Iterations.actual.{u}
  obtain ⟨H,gh,eq,_⟩ := (act M tr g.zf U V P R i j (res.pre _ _ _ _ sa).1
    (res.pre _ _ _ _ s).1 proj).2 G gen
  refine ⟨H,gh,fun x => (Set.ext_iff.mp eq x).trans ?_⟩
  constructor
  · rintro ⟨p,hp,hj⟩
    exact ⟨p,hp,((rest p x).mp hj).2⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨p,hp,(rest p x).mpr ⟨gen.1.1 _ hp,hx⟩⟩

theorem sameProjection (tr : transSet Vmem M) (H : modelsZF (In M))
    {a b U V : ↥M} {I J K : ZFSet.{u}} (ab : setIncl (In M) a b)
    (gi : isGeneric Vmem M U.val V.val I) (gj : isGeneric Vmem M U.val V.val J)
    (ri : restrictionGeneric M G I a) (rj : restrictionGeneric M K J a)
    (rk : restrictionGeneric M G K b) : I = J := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    let y : ↥M := ⟨x,tr _ U.property _ (gi.1.1 _ hx)⟩
    obtain ⟨p,hp,pr⟩ := (ri y).mp hx
    obtain ⟨v,hv,_⟩ := existsRestriction _ H p b
    exact (rj y).mpr ⟨v,(rk v).mpr ⟨p,hp,hv⟩,nested H ab hv pr⟩
  · intro hx
    let y : ↥M := ⟨x,tr _ U.property _ (gj.1.1 _ hx)⟩
    obtain ⟨v,hv,vr⟩ := (rj y).mp hx
    obtain ⟨p,hp,pr⟩ := (rk v).mp hv
    exact (ri y).mpr ⟨p,hp,through H ab pr vr⟩

theorem scheduledCode
    (codes : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (act : Specs.JointFoundations.FND02.MAIteration.actual_type.{u})
    (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (g : Ground (In M) C N o l k) (correct : Specs.JointFoundations.FND02.MAIteration.correct.{u+1} φ)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Core.TwoStep.extension N M P G Z) {n : ZFSet.{u}} (nz : n ∈ Z) (nx : n ⊆ X.val) :
    ∃ b U V D q d, (In M) b k ∧ stage (In M) F b U V D ∧ graphValue (In M) Q b q ∧
      graphValue (In M) S b d ∧ ∃ I W, isGeneric Vmem M U.val V.val I ∧
      restrictionGeneric M G I b ∧ Core.TwoStep.extension N M U I W ∧
      ∃ m l' z' u' y e : ↥W, m.val = n ∧ l'.val = l.val ∧ z'.val = z.val ∧ u'.val = u.val ∧
        val Vmem N I q.val y.val ∧ val Vmem N I d.val e.val ∧ branch (In W) ![m,l',z',u',y,e] := by
  let E := In M
  obtain ⟨τ,hτ,nt,vt⟩ := (ext n).mp nz
  let t : ↥M := ⟨τ,hτ⟩
  have nt' := (g.names.1 P t).mp ((NameProof.nameAbs ExtensionProof.ambient tr law g.names P t).mpr nt)
  have cc := preserve E C N o l k g Q S T F h.system h.forced
  obtain ⟨_,_,_,a,U,V,D,m,ha,sa,_,hm,_,J,gj,rj,vj⟩ :=
    codes N law M tr C o l k g Q S T F h.system P R B s (cc _ _ _ _ s) G gen X t
      (codeBound g h) nt' n vt nx
  obtain ⟨i,b,j,U',V',D',_,q,d,_,bk,ab,slot,hj,hi,sb,_,_,hq,hd,_⟩ := locate g h ha sa hm
  obtain ⟨I,gi,ri⟩ := projectGeneric tr g h s gen bk sb
  obtain ⟨W,ew,y,e,l',z',u',vy,ve,el,ez,eu,_,_,_,_,_,sched⟩ :=
    act N law M tr C o l k g φ correct f r z u X Ls Q S T F h b U' V' D' q d sb hq hd I gi
  obtain ⟨J',gj',rj',m',vm',br⟩ := sched a i j m U V D slot hj hi sa
  have sub : setIncl E a b := fun x hx =>
    h.system.1.2.2.2.2 x (h.system.1.1 a ha x hx) a ha b bk ⟨hx,ab⟩
  have eq := sameProjection tr g.zf sub gj gj' rj rj' ri
  subst J'
  exact ⟨b,U',V',D',q,d,bk,sb,hq,hd,I,W,gi,ri,ew,m',l',z',u',y,e,
    ((law.2.2.2.2.1 J).1 m.val).unique vm' vj,el,ez,eu,vy,ve,br⟩

theorem Inclusion.product {D : Type w} [Nonempty D] {J : D → D → Prop} {j : A → D}
    (i : Inclusion E J j) (H : modelsZF E) (K : modelsZF J)
    {a b t : A} (h : isProduct E a b t) : isProduct J (j a) (j b) (j t) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := i.lift hy
    obtain ⟨s,hs,r,hr,p⟩ := (h x).mp hx
    exact ⟨_,(i.mem _ _).mpr hs,_,(i.mem _ _).mpr hr,i.pair p⟩
  · rintro ⟨s,hs,r,hr,p⟩
    obtain ⟨m,hm,rfl⟩ := i.lift hs
    obtain ⟨n,hn,rfl⟩ := i.lift hr
    obtain ⟨x,hx,_⟩ := pairExists E H m n
    rw [(pairEquality J K _ _ _ _ _ _ p (i.pair hx)).mpr ⟨rfl,rfl⟩,i.mem,h]
    exact ⟨m,hm,n,hn,hx⟩

structure StageFacts (M W : ZFSet.{u}) [Nonempty ↥M] (o l : ↥M) : Prop where
  tr : transSet Vmem W
  sub : M ⊆ W
  zf : @modelsZF ↥W (In W) ⟨liftSet sub o⟩
  ac : letI : Nonempty ↥W := ⟨liftSet sub o⟩
       satisfies (In W) choiceAx default
  omega : Omega.leastInductive (In W) (liftSet sub o)
  first : isSuccessorCardinal (In W) (liftSet sub o) (liftSet sub l)

def SecondFilters (N : Names.Codes) (M Z G : ZFSet.{u}) (k F Q S : ↥M) :=
  ∀ b U V D q d, (In M) b k → stage (In M) F b U V D → graphValue (In M) Q b q →
    graphValue (In M) S b d → ∀ I W, isGeneric Vmem M U.val V.val I →
      restrictionGeneric M G I b → Core.TwoStep.extension N M U I W →
      ∀ y e : ↥W, val Vmem N I q.val y.val → val Vmem N I d.val e.val →
        W ⊆ Z ∧ ∃ H : ↥Z, isGeneric Vmem W y.val e.val H.val

open Core.Reduction
theorem maFromProjections
    (codes : Specs.JointFoundations.FND02.MACodes.actual_type.{u})
    (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (act : Specs.JointFoundations.FND02.MAIteration.actual_type.{u})
    (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (g : Ground (In M) C N o l k) (correct : Specs.JointFoundations.FND02.MAIteration.correct.{u+1} φ)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Core.TwoStep.extension N M P G Z)
    (facts : ∀ b U V D I W, stage (In M) F b U V D → isGeneric Vmem M U.val V.val I →
      Core.TwoStep.extension N M U I W → StageFacts M W o l)
    (filters : SecondFilters N M Z G k F Q S) :
    ∃ a b : ↥Z, a.val = o.val ∧ b.val = l.val ∧
      Omega.leastInductive (In Z) a ∧ isSuccessorCardinal (In Z) a b ∧ @Core.MAAt ↥Z ⟨a⟩ (In Z) b := by
  have fin := facts _ _ _ _ _ _ s gen ext
  let j := liftSet fin.sub
  have : Nonempty ↥Z := ⟨j o⟩
  have inc := stageInclusion tr fin.sub
  have hz : Omega.voidSet (In Z) (j z) := by
    intro x hx
    obtain ⟨y,hy,_⟩ := inc.lift hx
    exact h.zero y hy
  have nu : Omega.nextSet (In Z) (j z) (j u) := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := inc.lift hx
      exact ((h.one y).mp hy).imp (inc.mem _ _).mpr (congrArg j)
    · rintro (hx|rfl)
      · obtain ⟨y,hy,rfl⟩ := inc.lift hx
        exact (inc.mem _ _).mpr ((h.one _).mpr (.inl hy))
      · exact (inc.mem _ _).mpr ((h.one _).mpr (.inr rfl))
  refine ⟨j o,j l,rfl,rfl,fin.omega,fin.first,
    (Reduction.equivalence _ fin.zf fin.ac _ _ _ fin.omega fin.first hz).mpr ?_⟩
  intro Y D d prob
  obtain ⟨A',T',ha,ht,_,encode⟩ := Reduction.coding _ fin.zf fin.ac _ _ _ _ fin.omega fin.first hz nu
  obtain ⟨n,small,code,_⟩ := encode Y D d prob
  obtain ⟨A₀,hA,hX,_⟩ := h.codes
  have ea : A' = j A₀ := (existsProduct _ fin.zf _ _).unique ha (inc.product g.zf fin.zf hA)
  subst A'
  have et : T' = j X := (existsProduct _ fin.zf _ _).unique ht (inc.product g.zf fin.zf hX)
  subst T'
  have bound : n.val ⊆ X.val := fun {x} hx => small ⟨x,fin.tr _ n.property _ hx⟩ hx
  obtain ⟨b,U,V,B',q,d',bk,sb,hq,hd,I,W,gi,ri,ew,m,l',z',u',y,e,em,el,ez,eu,vy,ve,br⟩ :=
    scheduledCode codes preserve act law tr g correct h s gen ext n.property bound
  obtain ⟨wz,H,gh⟩ := filters b U V B' q d' bk sb hq hd I W gi ri ew y e vy ve
  have mid := facts _ _ _ _ _ _ sb gi ew
  have : Nonempty ↥W := ⟨m⟩
  have ne : z' ≠ u' := by
    intro eq
    have zu : z = u := Subtype.ext (ez.symm.trans ((congrArg Subtype.val eq).trans eu))
    apply h.zero z
    exact (congrArg ((In M) z) zu).mpr ((h.one z).mpr (.inr rfl))
  have el' : l' = liftSet mid.sub l := Subtype.ext el
  subst l'
  have en : n = liftSet wz m := Subtype.ext em.symm
  rw [en,show j z = liftSet wz z' from Subtype.ext ez.symm,
    show j u = liftSet wz u' from Subtype.ext eu.symm] at code
  rw [show j z = liftSet wz z' from Subtype.ext ez.symm] at prob
  obtain ⟨Y',D',g',rfl,rfl,rfl⟩ := (stageInclusion mid.tr wz).recover mid.zf fin.zf ne
    (l := liftSet mid.sub l) prob code
  exact ⟨H,scheduledSolution mid.tr fin.tr wz mid.zf mid.ac fin.zf mid.omega mid.first
    fin.omega fin.first ne prob code br gh⟩
end Actual

section Preservation
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private Successor.omegaUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccSuccessor

theorem quotientCcc (H : modelsZF E) (ac : satisfies E choiceAx default)
    (proj : Core.Reduction.Projection E P R Q S f) (cc : ccc E P R) :
    ccc E Q S := by
  intro X hx
  obtain ⟨s,hs,sel⟩ := Arithmetic.uniform H ac X P (fun a x => graphValue E f x a)
    (Core.eval (↑₂ (0 : Fin 1)) v0 v1) (fun _ => f) (fun _ _ => realEval _ _ _ _)
    (by
      intro a ha
      obtain ⟨x,p⟩ := (proj.onto a).mp (hx.1 a ha)
      exact ⟨x,(proj.fn.1.1 x).mpr ⟨_,p⟩,p⟩)
  obtain ⟨Y,hy,_⟩ := existsRange E H s
  have anti : antichain E P R Y := by
    constructor
    · intro x h
      obtain ⟨a,p⟩ := (hy x).mp h
      exact (sel a x p).1
    · intro x y ex ey ne
      obtain ⟨a,p⟩ := (hy x).mp ex
      obtain ⟨b,q⟩ := (hy y).mp ey
      have ha := (hs.1.1 a).mpr ⟨_,p⟩
      have hb := (hs.1.1 b).mpr ⟨_,q⟩
      rintro ⟨v,hv,r,t⟩
      obtain ⟨c,m⟩ := (proj.fn.1.1 v).mp hv
      exact hx.2 a b ha hb (fun e => ne ((hs.1.2 a ha).unique p (e.symm ▸ q)))
        ⟨c,(proj.onto _).mpr ⟨_,m⟩,(proj.order m (sel _ _ p).2).mp r,
          (proj.order m (sel _ _ q).2).mp t⟩
  obtain ⟨a,ha,small⟩ := cc _ anti
  have emb : injectsInto E X Y := by
    refine ⟨s,hs,fun x y p => (hy y).mpr ⟨x,p⟩,?_⟩
    intro x y z p q
    exact (proj.fn.1.2 z (sel x z p).1).unique (sel _ _ p).2 (sel _ _ q).2
  exact ⟨a,ha,injectionTrans H emb small⟩

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W

theorem valuationUnique {N' : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (law' : laws (M := ZFSet.{u}) Vmem N') (G x y : ZFSet.{u}) :
    val Vmem N G x y ↔ val Vmem N' G x y := by
  have l := law.2.2.2.2.1 G
  have m := law'.2.2.2.2.1 G
  have eq (v : ZFSet.{u}) : ∀ a b, val Vmem N G a v → val Vmem N' G a b → v = b := by
    induction v using ZFSet.inductionOn with
    | _ v ih =>
      intro a b hv hb
      apply ZFSet.ext
      intro t
      constructor
      · intro ht
        obtain ⟨s,p,w⟩ := (l.2 _ _ hv t).mp ht
        obtain ⟨u,hu,_⟩ := m.1 s
        exact (m.2 _ _ hb t).mpr ⟨s,p,(ih t ht s u w hu).symm ▸ hu⟩
      · intro ht
        obtain ⟨s,p,w⟩ := (m.2 _ _ hb t).mp ht
        obtain ⟨u,hu,_⟩ := l.1 s
        have mem := (l.2 _ _ hv u).mpr ⟨s,p,hu⟩
        exact ih u mem s t hu w ▸ mem
  obtain ⟨v,hv,_⟩ := l.1 x
  obtain ⟨b,hb,_⟩ := m.1 x
  exact ⟨fun h => (eq y x b h hb).symm ▸ hb,fun h => eq v x y hv h ▸ hv⟩

variable {M W G : ZFSet.{u}} [Nonempty ↥M] {P R t o l : ↥M}

omit [Nonempty ↥M] in
theorem changeCodes {N' : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (law' : laws (M := ZFSet.{u}) Vmem N') (ext : Core.TwoStep.extension N M P G W) :
    Core.TwoStep.extension N' M P G W := by
  intro y
  rw [ext y]
  simp only [law.1,law'.1,valuationUnique law law']

theorem posetFacts (tr : transSet Vmem M) (H : modelsZF (In M))
    (ac : satisfies (In M) choiceAx default) (ho : Omega.leastInductive (In M) o)
    (hl : isSuccessorCardinal (In M) o l)
    (law : laws (M := ZFSet.{u}) Vmem N) (pos : isForcing (In M) P R t)
    (cc : ccc (In M) P R) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Core.TwoStep.extension N M P G W) : StageFacts M W o l := by
  obtain ⟨N',law',full,_⟩ := extensionTheorem.{u}
  have pr := full M tr H
  have po := (ExternalGround.groundPoset M tr P R t).mp pos
  obtain ⟨V,hv,tw,inc,_⟩ := pr.1 _ _ _ _ P.property R.property po gen.1
  have ext' := changeCodes law law' ext
  have eq : V = W := ZFSet.ext fun y => (hv y).trans (ext' y).symm
  subst V
  have : Nonempty ↥W := ⟨liftSet inc o⟩
  obtain ⟨zf,choice⟩ := pr.2 P R t.val G po gen W ext'
  obtain ⟨_,_,N'',law'',_,_,_,⟨T,sub,ok⟩,_⟩ := cccPreservation.{u}
  have ag := (ok M tr (fun σ h => H σ (sub h))).2.2.2.2 ac P R t pos cc G gen W
    (changeCodes law law'' ext)
  have init (a : ↥M) := (ag a a (liftSet inc a) (liftSet inc a) rfl rfl).1
  refine ⟨tw,inc,zf,choice ac,Successor.omegaUp tr tw inc H o ho,
    (init o).mp hl.1,(init l).mp hl.2.1,hl.2.2.1,?_⟩
  intro b hb bad
  let a : ↥M := ⟨b.val,tr _ l.property _ hb⟩
  exact hl.2.2.2 a hb ⟨(init a).mpr bad.1,bad.2⟩

theorem preorderExtension (tr : transSet Vmem M) (H : modelsZF (In M))
    (ac : satisfies (In M) choiceAx default) (ho : Omega.leastInductive (In M) o)
    (hl : isSuccessorCardinal (In M) o l)
    (law : laws (M := ZFSet.{u}) Vmem N) (pre : isPreorder (In M) P R)
    (top : greatest (In M) P R t) (cc : ccc (In M) P R)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∃ W, Core.TwoStep.extension N M P G W ∧ StageFacts M W o l := by
  let E := In M
  obtain ⟨Q,S,f,j,pos,_⟩ := Reduction.quotientOrder E H P R t pre top
  obtain ⟨a,ha⟩ := (j.fn.1.1 t).mp top.1
  obtain ⟨c,d,maps⟩ := Reduction.transport.{u+1}
  obtain ⟨mp,inv⟩ := maps E H P R Q S f pre j
  obtain ⟨_,N',law',act⟩ := Reduction.actual.{u}
  obtain ⟨_,_,_,_,transfer⟩ := act (initialOrdinal (0 : Fin 1))
  obtain ⟨K,gk,_,_,_,eq,_⟩ := transfer M tr H P R t Q S f pre top j c d mp inv G gen
  obtain ⟨N'',law'',full,_⟩ := extensionTheorem.{u}
  obtain ⟨W,ext,_⟩ := (full M tr H).1 _ _ _ _ Q.property S.property
    ((ExternalGround.groundPoset M tr Q S a).mp (pos a ha)) gk.1
  have extQ : Core.TwoStep.extension N'' M Q K W := ext
  have extP : Core.TwoStep.extension N' M P G W :=
    fun y => (changeCodes law'' law' extQ y).trans (eq y).symm
  exact ⟨W,changeCodes law' law extP,
    posetFacts tr H ac ho hl law'' (pos a ha) (quotientCcc H ac j cc) gk extQ⟩
end Preservation

open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private ExtensionProof.ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
section Projection
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W
open private NameProof.checkFacts NameProof.imageVal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private TwoStep.absoluteName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
variable {M W G Z : ZFSet.{u}} [Nonempty ↥M] {P R t : ↥M}

theorem genericInside (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (H : modelsZF (In M)) (top : greatest (In M) P R t)
    (gen : isGeneric Vmem M P.val R.val G) (ext : Core.TwoStep.extension N M P G W) :
    G ∈ W := by
  obtain ⟨N',_,ok⟩ := names.{u+1}
  obtain ⟨l,ev,abs⟩ := (ok Vmem).2 ExtensionProof.ambient
  have m := ((ok (In M)).2 H).1
  have ab := abs M tr ((ok (In M)).1.mpr ⟨m,fun a b => (pairExists _ H a b).exists⟩)
  obtain ⟨y,hy,_⟩ := (m.2.2.2.1 t).1 P
  have g := (ab.2.2.1 t P y).mp hy
  obtain ⟨x,hx⟩ := gen.1.2.1
  have tg := gen.1.2.2.1 x hx t.val top.1 ((ambientInclusion tr).up
    (top.2 ⟨x,tr _ P.property _ (gen.1.1 _ hx)⟩ (gen.1.1 _ hx)))
  apply (changeCodes law l ext G).mpr
  exact ⟨_,y.property,ev.2.1 P.val t.val top.1 y.val g,
    NameProof.imageVal ExtensionProof.ambient l t.val G y.val P.val G id
      ((l.2.2.2.1 t.val).2 _ _ g) (fun i => ⟨fun h => ⟨gen.1.1 _ h,h⟩,And.right⟩)
      (fun i _ s h => (NameProof.checkFacts ExtensionProof.ambient l P.val t.val G top.1 tg i s h).2)⟩

theorem stageSubset (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    {o l k f r z u X Ls Q S T F B : ↥M} (g : Ground (In M) C N o l k)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Core.TwoStep.extension N M P G Z)
    {a U V D : ↥M} (ha : (In M) a k ∨ a = k) (sa : stage (In M) F a U V D)
    {I : ZFSet.{u}} (gi : isGeneric Vmem M U.val V.val I) (ri : restrictionGeneric M G I a)
    (ew : Core.TwoStep.extension N M U I W) : W ⊆ Z := by
  have res := diagram g h
  obtain ⟨i,j,proj,_,rest,_⟩ := res.project _ _ _ _ _ _ _ _ sa s ha
  obtain ⟨N',_,l',act⟩ := Iterations.actual.{u}
  obtain ⟨push,actual⟩ := act M tr g.zf U V P R i j (res.pre _ _ _ _ sa).1
    (res.pre _ _ _ _ s).1 proj
  obtain ⟨I',gi',eq,agree⟩ := actual G gen
  have e : I = I' := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      let y : ↥M := ⟨x,tr _ U.property _ (gi.1.1 _ hx)⟩
      obtain ⟨p,hp,hx⟩ := (ri y).mp hx
      exact (Set.ext_iff.mp eq y).mpr ⟨p,hp,(rest p y).mpr ⟨gen.1.1 _ hp,hx⟩⟩
    · intro hx
      let y : ↥M := ⟨x,tr _ U.property _ (gi'.1.1 _ hx)⟩
      obtain ⟨p,hp,hx⟩ := (Set.ext_iff.mp eq y).mp hx
      exact (ri y).mpr ⟨p,hp,((rest p y).mp hx).2⟩
  subst I'
  intro y hy
  obtain ⟨x,hx,n,v⟩ := (changeCodes law l' ew y).mp hy
  let b : ↥M := ⟨x,hx⟩
  have nb := (TwoStep.absoluteName l' tr g.zf U b).mpr n
  obtain ⟨c,hc,_⟩ := push.1 b
  exact (changeCodes law l' ext y).mpr ⟨_,c.property,
    (TwoStep.absoluteName l' tr g.zf P c).mp (push.2 b c nb hc).1,(agree b c nb hc y).mp v⟩

open private TruthProof.smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open Core.Atomic
variable {C' : Atomic.Codes}
theorem equalCodes (tr : transSet Vmem M) (c : clauses (In M) C P R)
    (d : clauses (In M) C' P R) (x : ↥M) :
    ∀ y p, (In M) p P → (test (In M) C.equal P R x y p ↔ test (In M) C'.equal P R x y p) := by
  let E := In M
  have wf := InvImage.wf (fun x : ↥M => x.val.rank) (wellFounded_lt)
  induction x using wf.induction with
  | h x ih =>
    intro y p hp
    have sub {a b : ↥M}
        (step : ∀ t s v r, graphValue E a t s → graphValue E b v r →
          ∀ q, E q P → (test E C.equal P R t v q ↔ test E C'.equal P R t v q)) :
        test E C.inclusion P R a b p ↔ test E C'.inclusion P R a b p := by
      rw [c.2.1,d.2.1]
      unfold subStep
      refine forall_congr' fun t => forall_congr' fun s => forall_congr' fun g =>
        forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
      rw [c.1,d.1]
      unfold memberStep denseAt
      refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ =>
        exists_congr fun v => exists_congr fun r => and_congr_right fun h =>
        and_congr_right fun _ => step t s v r g h u hu
    rw [c.2.2 _ _ _ hp,d.2.2 _ _ _ hp]
    apply and_congr
    · exact sub fun t _ v _ g _ q hq => ih t (TruthProof.smaller tr g) v q hq
    · apply sub
      intro t s v r _ g q hq
      have l := ih v (TruthProof.smaller tr g) t q hq
      rw [c.2.2 _ _ _ hq,d.2.2 _ _ _ hq] at l ⊢
      unfold both at *
      exact and_comm.trans (l.trans and_comm)

theorem memberCodes (tr : transSet Vmem M) (c : clauses (In M) C P R)
    (d : clauses (In M) C' P R) (x y p : ↥M) :
    test (In M) C.member P R x y p ↔ test (In M) C'.member P R x y p := by
  rw [c.1,d.1]
  unfold memberStep denseAt
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ =>
    exists_congr fun t => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => equalCodes tr c d x t r hr

theorem treeCodes (tr : transSet Vmem M) (c : clauses (In M) C P R)
    (d : clauses (In M) C' P R) (v : α → ↥M) {n} (t : Tree α n) :
    ∀ a p, (In M) p P →
      (forces (In M) C P R Set.univ v t a p ↔ forces (In M) C' P R Set.univ v t a p) := by
  induction t with
  | bot => intro a p _; simp only [forces]
  | equal => intro a p hp; simp only [forces]; exact equalCodes tr c d _ _ p hp
  | member => intro a p _; simp only [forces]; exact memberCodes tr c d _ _ p
  | conj _ _ i j => intro a p hp; simp only [forces]; exact and_congr (i a p hp) (j a p hp)
  | neg _ i =>
    intro a p _
    simp only [forces,negative]
    exact forall_congr' fun q => forall_congr' fun h => forall_congr' fun _ => not_congr (i a q h)
  | ex _ i =>
    intro a p _
    simp only [forces,denseAt]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => i _ r hr

open Core.TwoStep
theorem transferIteration (H : modelsZF (In M)) (tr : transSet Vmem M) (c : clauses (In M) C P R)
    (d : clauses (In M) C' P R) {Q S B I J : ↥M}
    (f : Factor (In M) C P R Q S t) (i : Iteration (In M) C P R Q S B I J) :
    Factor (In M) C' P R Q S t ∧ Iteration (In M) C' P R Q S B I J := by
  have m := memberCodes tr c d
  have le (x y p) (hp : (In M) p P) :
      below (In M) C P R Q S x y p ↔ below (In M) C' P R Q S x y p :=
    treeCodes tr c d _ _ _ p hp
  refine ⟨⟨f.carrier,f.order,f.top,fun p h => (m _ _ _).mp (f.mem p h),
    fun p x h n e => (le _ _ _ h).mp (f.greatest p x h n ((m _ _ _).mpr e)),
    fun p x h n e => (le _ _ _ h).mp (f.refl p x h n ((m _ _ _).mpr e)),?_⟩,
    i.names,?_,?_,?_,i.pre,i.one⟩
  · intro p x y z h a b e u v w l k
    exact (le _ _ _ h).mp (f.trans p x y z h a b e ((m _ _ _).mpr u) ((m _ _ _).mpr v)
      ((m _ _ _).mpr w) ((le _ _ _ h).mpr l) ((le _ _ _ h).mpr k))
  · intro p x h n e
    obtain ⟨y,hy,l⟩ := i.cover p x h n ((m _ _ _).mpr e)
    exact ⟨y,hy,(equalCodes tr c d _ _ _ h).mp l⟩
  · intro a
    simp only [i.cond,m]
  · intro a b p x q y ha hb ka kb
    obtain ⟨p',x',k,hp,_⟩ := (i.cond _).mp ha
    have eq := ((pairEquality _ H _ _ _ _ _ _ ka k).mp rfl).1
    exact (i.rel a b p x q y ha hb ka kb).trans (and_congr_right' (le _ _ _ (eq.symm ▸ hp)))

open private NameProof.useOne NameProof.oneReal NameProof.pairDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
omit [Nonempty ↥M] in
theorem secondInside [Nonempty ↥Z] (tr : transSet Vmem M) (tz : transSet Vmem Z)
    (zf : modelsZF (In Z)) (law : laws (M := ZFSet.{u}) Vmem N)
    {I K Y D H : ZFSet.{u}} (ik : I ∈ Z) (kk : K ∈ Z) (yz : Y ∈ Z) (dz : D ∈ Z)
    (km : K ⊆ M) (desc : ∀ y, y ∈ H ↔ y ∈ Y ∧
      ∃ a : ↥M, a.val ∈ K ∧ ∃ p x : ↥M, kuratowski (In M) p x a ∧
      ∃ z, val Vmem N I x.val z ∧ stronger Vmem D z y) : H ∈ Z := by
  obtain ⟨N',_,ok⟩ := names.{u+1}
  obtain ⟨l,_,abs⟩ := (ok Vmem).2 ExtensionProof.ambient
  have m := ((ok (In Z)).2 zf).1
  have ab := abs Z tz ((ok (In Z)).1.mpr ⟨m,fun a b => (pairExists _ zf a b).exists⟩)
  let i : ↥Z := ⟨I,ik⟩
  let k : ↥Z := ⟨K,kk⟩
  let d : ↥Z := ⟨D,dz⟩
  let P (y : ↥Z) := ∃ p x z, graphValue (In Z) k p x ∧
    val (In Z) N' i x z ∧ graphValue (In Z) d z y
  let F : Form (Option (Fin 3)) := exist (exist (exist
    (Core.eval (↑₄ 0) v2 v1 ⊓ (NameProof.useOne N'.valF (↑₄ 1) v1 v0 ⊓
      Core.eval (↑₄ 2) v0 v3))))
  obtain ⟨A,hA⟩ := cut zf ⟨Y,yz⟩ P F ![k,i,d] (by
    intro y
    let _ := interpret (In Z)
    simp only [Core.satisfies,F,existClause,Formula.realize_inf,realEval,NameProof.oneReal,Option.elim]
    rfl)
  have j := ambientInclusion tz
  suffices A.val = H by exact this ▸ A.property
  apply ZFSet.ext
  intro y
  rw [desc]
  constructor
  · intro hy
    let b : ↥Z := ⟨y,tz _ A.property _ hy⟩
    obtain ⟨ey,p,x,z,g,v,h⟩ := (hA b).mp hy
    obtain ⟨a,ak,r⟩ := j.up g
    let c : ↥M := ⟨a,km ak⟩
    obtain ⟨pm,xm,q⟩ := NameProof.pairDown tr (z := c) r
    exact ⟨ey,c,ak,_,_,q,z.val,(valuationUnique l law _ _ _).mp
      ((ab.2.2.2.1 _ _ _).mp v),j.up h⟩
  · rintro ⟨hy,a,ak,p,x,q,z,v,h⟩
    let b : ↥Z := ⟨y,tz _ yz _ hy⟩
    obtain ⟨p',x',g,hp,hx⟩ := j.down (f := k) (x := p.val) (y := x.val)
      ⟨_,ak,(ambientInclusion tr).pair q⟩
    obtain ⟨z',b',g',hz,hb⟩ := j.down (f := d) (x := z) (y := y) h
    have bb : b' = b := Subtype.ext hb
    subst b'
    refine (hA b).mpr ⟨hy,p',x',z',g,(ab.2.2.2.1 _ _ _).mpr ?_,g'⟩
    change x'.val = x.val at hx
    change z'.val = z at hz
    rw [hx,hz]
    exact (valuationUnique law l _ _ _).mp v
end Projection

section Successor
open Core.TwoStep Iterations.Verification
open private HierarchyProof.successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
def appends (E : A → A → Prop) (i a b : A) :=
  ∃ p x, kuratowski E p x a ∧ Omega.appended E p i x b

theorem appendEmbedding (H : modelsZF E) {q s i U V : A}
    (pre : isPreorder E U V) (step : Core.Iterations.successor E C P R B q s i U V) :
    ∃ I J m, Iteration E C P R q s B I J ∧ Core.Dense.Emb E I J U V m ∧
      (∀ a b, graphValue E m a b ↔ E a I ∧ E b U ∧ appends E i a b) ∧ isRange E m U := by
  obtain ⟨I,J,it,forward,back,ord⟩ := step
  let F : Form (Option (Option (Fin 2))) := Core.mem v0 (↑₂ 0) ⊓
    exist (exist (Core.pair v1 v0 v3 ⊓ univ ((Core.mem v0 v3).iff
      (Core.mem v0 v2 ⊔ Core.pair (some (↑₄ 1)) v1 v0))))
  have real (a b) : instanceRel E F ![U,i] a b ↔ E b U ∧ appends E i a b := by
    let _ := interpret E
    simp only [F,instanceRel,Core.satisfies,Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,
      memReal,Hartogs.rp,existClause,univClause,Option.elim]
    rfl
  obtain ⟨m,⟨hm,e⟩,_⟩ := exactGraph E H F ![U,i] I (by
    intro a ha
    simp_rw [real]
    exact forward a ha)
  simp_rw [real] at e
  have onto : isRange E m U := by
    intro b
    constructor
    · intro hb
      obtain ⟨a,⟨ha,l⟩,_⟩ := back b hb
      exact ⟨a,(e a b).mpr ⟨ha,hb,l⟩⟩
    · rintro ⟨a,k⟩
      exact ((e a b).mp k).2.1
  refine ⟨I,J,m,it,⟨it.pre,pre,hm,fun k => ((e _ _).mp k).2.1,?_,?_⟩,e,onto⟩
  · intro a b c d l k
    obtain ⟨ha,hb,x⟩ := (e _ _).mp l
    obtain ⟨hc,hd,y⟩ := (e _ _).mp k
    exact ord a b c d ha hb hc hd x y
  · intro b hb
    obtain ⟨a,ha⟩ := (onto b).mp hb
    exact ⟨a,b,ha,pre.2.2.1 b hb⟩

theorem nextIndex (g : Ground E C N o l k) {i : A} (hi : E i k) :
    ∃ j, E j k ∧ Omega.nextSet E i j := by
  have ok := g.second.2.1.1
  obtain ⟨j,oj,nj⟩ := HierarchyProof.successorOrd g.zf (ordMember ok hi)
  have lj := (ordinalComparison E g.zf j k oj ok).2.2.2.1.mp (by
    intro t ht
    rcases (nj t).mp ht with h|rfl
    · exact ok.1 i hi t h
    · exact hi)
  rcases lj with h|rfl
  · exact ⟨j,h,nj⟩
  have sub := ok.1 l g.second.2.2.1 o g.first.2.2.1
  exact ((infiniteInitialLimit E g.zf j o g.second.2.1 g.omega (ok.1 o sub)).2 ⟨i,nj⟩).elim
end Successor

section Steps
open Core.TwoStep Iterations.Verification
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W
variable {M W G Z : ZFSet.{u}} [Nonempty ↥M] {P R B U V D I J m b j q d : ↥M}
    {o l k f r z u X Ls Q S T F : ↥M}

theorem firstStage (tr : transSet Vmem M) (H : modelsZF (In M))
    {P₀ R₀ : ↥M}
    (sys : System (In M) C false k Q S T F)
    (pre : isPreorder (In M) P R)
    (sb : stage (In M) F b P R B) (_gen : isGeneric Vmem M P₀.val R₀.val G)
    (step : Omega.nextSet (In M) b j)
    (it : Iteration (In M) C P R q d B I J)
    (map : ∀ a c, graphValue (In M) m a c ↔ (In M) a I ∧ (In M) c U ∧ appends (In M) b a c)
    (onto : isRange (In M) m U)
    {L K A A' : ZFSet.{u}} (gl : isGeneric Vmem M U.val V.val L)
    (rl : restrictionGeneric M G L j)
    (_gk : isGeneric Vmem M I.val J.val K)
    (back : {a : ↥M | a.val ∈ K} = Core.Reduction.back (In M) m {c | c.val ∈ L})
    (ga : isGeneric Vmem M P.val R.val A) (ra : restrictionGeneric M G A b)
    (ga' : isGeneric Vmem M P.val R.val A')
    (proj : {p : ↥M | p.val ∈ A'} = first (In M) P R I {a | a.val ∈ K}) : A = A' := by
  have bj : setIncl (In M) b j := fun x hx => (step x).mpr (.inl hx)
  have rest {a c p x} (e : graphValue (In M) m a c) (w : kuratowski (In M) p x a) :
      isRestriction (In M) c b p := by
    obtain ⟨ha,_,v,y,hv,ap⟩ := (map a c).mp e
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ w hv).mp rfl
    obtain ⟨p',x',w',hp,_⟩ := (it.cond a).mp ha
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ w w').mp rfl
    exact (splitAppend H ((sys.carrier _ _ _ _ sb p).mp hp).1 ap).1
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    let p : ↥M := ⟨x,tr _ P.property _ (ga.1.1 _ hx)⟩
    obtain ⟨v,hv,rp⟩ := (ra p).mp hx
    obtain ⟨c,hc,_⟩ := existsRestriction _ H v j
    have cl := (rl c).mpr ⟨v,hv,hc⟩
    obtain ⟨a,e⟩ := (onto c).mp (gl.1.1 _ cl)
    have ha := ((map _ _).mp e).1
    obtain ⟨y,t,w,hy,_⟩ := (it.cond a).mp ha
    have ey := (existsRestriction _ H c b).unique (rest e w) (nested H bj hc rp)
    subst y
    refine (Set.ext_iff.mp proj p).mpr ⟨hy,a,(Set.ext_iff.mp back a).mpr ⟨c,cl,e⟩,ha,p,t,w,?_⟩
    exact pre.2.2.1 _ hy
  · intro hx
    let p : ↥M := ⟨x,tr _ P.property _ (ga'.1.1 _ hx)⟩
    obtain ⟨hp,a,ak,_,y,t,w,le⟩ := (Set.ext_iff.mp proj p).mp hx
    obtain ⟨c,cl,e⟩ := (Set.ext_iff.mp back a).mp ak
    obtain ⟨v,hv,hc⟩ := (rl c).mp cl
    have ya := (ra y).mpr ⟨v,hv,through H bj hc (rest e w)⟩
    exact ga.1.2.2.1 _ ya _ hp ((ambientInclusion tr).up le)

theorem filtersExist (law : laws (M := ZFSet.{u}) Vmem N) (tr : transSet Vmem M)
    (g : Ground (In M) C N o l k)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Core.TwoStep.extension N M P G Z) (fin : StageFacts M Z o l)
    (cc : allCcc (In M) F) : SecondFilters N M Z G k F Q S := by
  intro b P' R' B' q d bk sb hq hd A W ga ra ew y e vy ve
  let E := In M
  have : Nonempty ↥Z := ⟨liftSet fin.sub o⟩
  have wz := stageSubset law tr g h s gen ext (.inl bk) sb ga ra ew
  refine ⟨wz,?_⟩
  have res := diagram g h
  obtain ⟨pre,t,top,_⟩ := res.pre _ _ _ _ sb
  obtain ⟨v,hv⟩ := (h.system.2.1.2.2.1.1 b).mp bk
  have fac := h.system.2.2.2.1 _ _ _ _ _ _ _ sb hq hd hv pre ⟨t,top⟩
  obtain ⟨j,jk,nj⟩ := nextIndex g bk
  obtain ⟨U,V,D,sj⟩ := h.system.2.2.1.full j (.inl jk)
  obtain ⟨I,J,m,it,emb,map,onto⟩ := appendEmbedding g.zf (res.pre _ _ _ _ sj).1
    (res.step _ _ _ _ _ _ _ _ _ _ sb sj nj hq hd)
  obtain ⟨L,gl,rl⟩ := projectGeneric tr g h s gen jk sj
  obtain ⟨_,N₁,l₁,_,dense⟩ := Dense.actual.{u}
  obtain ⟨K,gk,_,_,back,eq,_⟩ := (dense M tr g.zf I J U V m emb).2 L gl
  obtain ⟨Z',ez',_⟩ := preorderExtension tr g.zf g.ac g.omega g.first l₁ emb.right
    (res.pre _ _ _ _ sj).2.choose_spec.1 (cc _ _ _ _ sj) gl
  have sub := stageSubset law tr g h s gen ext (.inl jk) sj gl rl (changeCodes l₁ law ez')
  have ek : extension N₁ M I K Z' := fun x => (ez' x).trans (eq x).symm
  obtain ⟨_,ti⟩ := it.one
  have kz := sub (genericInside l₁ tr g.zf ti gk ek)
  have az := wz (genericInside law tr g.zf top ga ew)
  obtain ⟨C',N₂,l₂,actual⟩ := TwoStep.actualPreorder.{u}
  obtain ⟨valid,act⟩ := actual M tr g.zf g.ac P' R' t q d v pre top
  obtain ⟨fac',it'⟩ := transferIteration g.zf tr (g.valid _ _ pre).1 valid.1 fac it
  obtain ⟨A',W',Y,D',H,ga',proj,ew',vY,vD,gh,desc⟩ := (act fac' B' I J it').2 K gk
  have aa := firstStage tr g.zf h.system.2.2.1 pre sb gen nj it map onto gl rl gk back ga ra ga' proj
  subst A'
  have ww : W' = W := ZFSet.ext fun x => (ew' x).trans (changeCodes law l₂ ew x).symm
  subst W'
  have valA := (l₂.2.2.2.2.1 A).1
  have yy := (valA q.val).unique vY ((valuationUnique law l₂ _ _ _).mp vy)
  have dd := (valA d.val).unique vD ((valuationUnique law l₂ _ _ _).mp ve)
  subst Y
  subst D'
  have km : K ⊆ M := fun {_} hx => tr _ I.property _ (gk.1.1 _ hx)
  have hz := secondInside tr fin.tr fin.zf l₂ az kz (wz y.property) (wz e.property) km desc
  exact ⟨⟨H,hz⟩,gh⟩

theorem actual_conditional :
    Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1} →
    Specs.JointFoundations.FND02.MAIteration.actual_type.{u} →
    Specs.JointFoundations.FND02.MAForcing.actual_type.{u} := by
  intro preserve act N law M _ tr E C o l k g φ correct f r z u X Ls Q S T F h P R B s G gen
  have cc := preserve E C N o l k g Q S T F h.system h.forced
  have res := diagram g h
  obtain ⟨pre,_,top,_⟩ := res.pre _ _ _ _ s
  obtain ⟨Z,ext,fin⟩ := preorderExtension tr g.zf g.ac g.omega g.first law pre top (cc _ _ _ _ s) gen
  refine ⟨Z,ext,maFromProjections MACodes.actual preserve act law tr g correct h s gen ext ?_
    (filtersExist law tr g h s gen ext fin cc)⟩
  intro b U V D I W sb gi ew
  obtain ⟨pr,_,tt,_⟩ := res.pre _ _ _ _ sb
  obtain ⟨W',ew',mid⟩ := preorderExtension tr g.zf g.ac g.omega g.first law pr tt (cc _ _ _ _ sb) gi
  have eq : W' = W := ZFSet.ext fun x => (ew' x).trans (ew x).symm
  exact eq ▸ mid
end Steps
section CountableTest
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "In" W:max => inner Vmem W
open private TwoStep.pack from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private NameProof.checkAbs NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

set_option maxHeartbeats 600000 in
theorem countableGround
    (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{u+1})
    (act : Specs.JointFoundations.FND02.MAIteration.actual_type.{u})
    (law : laws (M := ZFSet.{u}) Vmem N)
    {M : ZFSet.{u}} [Nonempty ↥M] [Countable ↥M] (tr : transSet Vmem M)
    {o l k f r z u X Ls Q S T F P R B : ↥M}
    (g : Ground (In M) C N o l k) (correct : Specs.JointFoundations.FND02.MAIteration.correct.{u+1} φ)
    (h : Construction (In M) C N φ o l k f r z u X Ls Q S T F)
    (s : stage (In M) F k P R B) :
    ∃ t c, greatest (In M) P R t ∧ isRestriction (In M) T k t ∧ check (In M) N t l c ∧
      forces (In M) C P R Set.univ ![c] (parse (axiomF (0 : Fin 1))) Fin.elim0 t := by
  let E := In M
  have H := g.zf
  obtain ⟨pre,t,top,rt⟩ := (diagram g h).pre _ _ _ _ s
  obtain ⟨c,ck,_⟩ := (g.names.2.2.1 t).1 l
  refine ⟨t,c,top,rt,ck,?_⟩
  have ca := (NameProof.checkAbs ExtensionProof.ambient tr law g.names
    (fun a b => (pairExists _ H a b).exists) t l c).mp ck
  have nc := (g.names.1 _ _).mp (NameProof.checkFacts H g.names P t P top.1 top.1 l c ck).1
  obtain ⟨U,V,m,j,pos,corr⟩ := Reduction.quotientOrder E H P R t pre top
  obtain ⟨a,ma⟩ := (j.fn.1.1 t).mp top.1
  obtain ⟨i,d,maps⟩ := Reduction.transport.{u+1}
  obtain ⟨mp,inv⟩ := maps E H P R U V m pre j
  obtain ⟨y,cy,_⟩ := mp.1.1 c
  have ny := (mp.1.2 c y nc cy).1
  have pair (b : Fin 1) : isName E P (![c] b) ∧ Core.Reduction.trName E i m (![c] b) (![y] b) := by
    fin_cases b
    exact ⟨nc,cy⟩
  apply (inv C (g.valid P R pre).1 (g.valid U V j.pos.1).1 (axiomF (0 : Fin 1)) _ _ pair t a ma).mpr
  obtain ⟨C',N',law',truth⟩ := forcingTheorem.{u}
  obtain ⟨_,_,_,facts⟩ := truth (axiomF (0 : Fin 1))
  obtain ⟨cl,na,_,test⟩ := (facts M tr).1 H
  apply (treeCodes tr (g.valid U V j.pos.1).1 (cl U V) _ _ _ _ (pos a ma).2.1).mpr
  have nn (b : Fin 1) : name Vmem N' U.val (![y] b).val := by
    fin_cases b
    exact (na _ _).mp ny
  have po := (ExternalGround.groundPoset M tr U V a).mp (pos a ma)
  apply ((test U V a.val po ![y] nn).2.2.2 (by infer_instance) a (pos a ma).2.1).mpr
  intro K gk _
  have kg := (ExternalGround.groundGeneric M tr U V K gk.1.1).mpr gk
  obtain ⟨_,dir,back⟩ := corr.2.2.2.2.1 _ kg.1
  obtain ⟨G,gg,ge⟩ := TwoStep.pack tr P R _ (back.mp kg)
  obtain ⟨_,N'',law'',res⟩ := Reduction.actual.{u}
  obtain ⟨_,_,_,_,transfer⟩ := res (axiomF (0 : Fin 1))
  obtain ⟨K',gk',ke,ve,_,ext,_⟩ := transfer M tr H P R t U V m pre top j i d mp inv G gg
  rw [ge,dir] at ke
  have same : K' = K := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      exact (Set.ext_iff.mp ke ⟨x,tr _ U.property _ (gk'.1.1 _ hx)⟩).mp hx
    · intro hx
      exact (Set.ext_iff.mp ke ⟨x,tr _ U.property _ (gk.1.1 _ hx)⟩).mpr hx
  subst K'
  obtain ⟨W,ew,o',l',_,el,_,_,ma'⟩ := actual_conditional preserve act N law M tr C o l k g
    φ correct f r z u X Ls Q S T F h P R B s G gg
  have ew' : Core.TwoStep.extension N'' M U K W := fun x =>
    (changeCodes law law'' ew x).trans (ext x)
  have : Nonempty ↥W := ⟨o'⟩
  refine ⟨W,changeCodes law'' law' ew',![l'],?_,(axiomReal (In W) l').mpr ma'⟩
  intro b
  fin_cases b
  change val Vmem N' K y.val l'.val
  rw [el,valuationUnique law' law'',← ve c y nc cy l.val,valuationUnique law'' law]
  obtain ⟨p,hp⟩ := gg.1.2.1
  have tg := gg.1.2.2.1 _ hp _ top.1 ((ambientInclusion tr).up
    (top.2 ⟨p,tr _ P.property _ (gg.1.1 _ hp)⟩ (gg.1.1 _ hp)))
  exact (NameProof.checkFacts ExtensionProof.ambient law P.val t.val G top.1 tg l.val c.val ca).2
end CountableTest

section AbstractExtension
open Core.Atomic
open private Mixing.Context Mixing.Context.compose Mixing.Context.transport from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private TruthProof.hitM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private AtomicProof.conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions

variable {G : Set A}

def holds (G : Set A) (F : A → Prop) := ∃ p ∈ G, F p

omit [Nonempty A] in
theorem holdsAnd (g : genericOver E P R G) {F T : A → Prop}
    (a : good E P R F) (b : good E P R T) :
    holds G (fun p => F p ∧ T p) ↔ holds G F ∧ holds G T := by
  constructor
  · rintro ⟨p,hp,u,v⟩
    exact ⟨⟨p,hp,u⟩,p,hp,v⟩
  · rintro ⟨⟨p,hp,u⟩,q,hq,v⟩
    obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
    exact ⟨r,hr,a.1 p r (g.1.1 p hp) (g.1.1 r hr) rp u,
      b.1 q r (g.1.1 q hq) (g.1.1 r hr) rq v⟩

theorem holdsNot (data : TwoStep.Data E C P R) (g : genericOver E P R G)
    {n} (a : α → A) (b : Fin n → A) (t : Tree α n) :
    holds G (negative E P R (forces E C P R Set.univ a t b)) ↔
      ¬ holds G (forces E C P R Set.univ a t b) := by
  have good := data.goodF a t b
  constructor
  · rintro ⟨p,hp,np⟩ ⟨q,hq,v⟩
    obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
    exact np r (g.1.1 _ hr) rp (good.1 q r (g.1.1 _ hq) (g.1.1 _ hr) rq v)
  · intro h
    let D : ClassCode A := ⟨0,Core.eq none none,Fin.elim0⟩
    have e : Core.classSet E D = Set.univ := Set.eq_univ_of_forall fun x => (show x = x from rfl)
    have rep := (forcingSets E data.H P R C D a t b).2.1
    rw [e] at rep
    obtain ⟨Y,hy⟩ := rep
    obtain ⟨p,hp,ey⟩ := g.2 Y ⟨fun x hx => ((hy x).mp hx).1,fun x hx => by
      obtain ⟨q,hq,k,m⟩ := good.2.2 x hx
      exact ⟨q,(hy q).mpr ⟨hq,m⟩,k⟩⟩
    exact ⟨p,hp,((hy p).mp ey).2.resolve_left (fun m => h ⟨p,hp,m⟩)⟩

theorem holdsEx (data : TwoStep.Data E C P R) (g : genericOver E P R G)
    {n} (a : α → A) (b : Fin n → A) (t : Tree α (n+1)) :
    holds G (forces E C P R Set.univ a (.ex t) b) ↔
      ∃ x, isName E P x ∧ holds G (forces E C P R Set.univ a t (Fin.snoc b x)) := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨x,hx,f⟩ := (Mixing.ground E data.H data.ac C P R data.ord data.V).2.1
      a b t p (g.1.1 _ hp) h
    exact ⟨x,hx,p,hp,f⟩
  · rintro ⟨x,hx,p,hp,f⟩
    refine ⟨p,hp,?_⟩
    rw [forces]
    intro q hq l
    exact ⟨q,hq,data.refl hq,x,hx,Set.mem_univ _,(data.goodF _ _ _).1 p q (g.1.1 _ hp) hq l f⟩

variable {D : Type w} {J : D → D → Prop} {v : A → D}
theorem quotientTruth (data : TwoStep.Data E C P R) (g : genericOver E P R G)
    (onto : ∀ y, ∃ x, isName E P x ∧ v x = y)
    (eq : ∀ x y, isName E P x → isName E P y →
      (v x = v y ↔ holds G (test E C.equal P R x y)))
    (mem : ∀ x y, isName E P x → isName E P y →
      (J (v x) (v y) ↔ holds G (test E C.member P R x y)))
    {n} (t : Tree α n) (a : α → A) (na : ∀ i, isName E P (a i)) :
    ∀ b : Fin n → A, (∀ i, isName E P (b i)) →
      (ForcingSyntax.truth J (v ∘ a) t (v ∘ b) ↔ holds G (forces E C P R Set.univ a t b)) := by
  induction t with
  | bot => intro b _; simp [ForcingSyntax.truth,holds,forces]
  | equal x y =>
    intro b nb
    cases x <;> cases y <;> exact eq _ _ (by first | apply na | apply nb) (by first | apply na | apply nb)
  | member x y =>
    intro b nb
    cases x <;> cases y <;> exact mem _ _ (by first | apply na | apply nb) (by first | apply na | apply nb)
  | neg t ih =>
    intro b nb
    rw [ForcingSyntax.truth]
    simp only [forces]
    exact (not_congr (ih b nb)).trans (holdsNot data g _ _ _).symm
  | conj t s ih jh =>
    intro b nb
    rw [ForcingSyntax.truth]
    exact (and_congr (ih b nb) (jh b nb)).trans
      (holdsAnd g (data.goodF a t b) (data.goodF a s b)).symm
  | ex t ih =>
    intro b nb
    rw [ForcingSyntax.truth,holdsEx data g]
    have step (x : A) (hx : isName E P x) := ih (Fin.snoc b x) (by
      intro i
      cases i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using nb i)
    have e (x : A) : v ∘ Fin.snoc b x = Fin.snoc (v ∘ b) (v x) := by
      funext i
      cases i using Fin.lastCases <;> simp
    simp_rw [e] at step
    constructor
    · rintro ⟨y,h⟩
      obtain ⟨x,hx,rfl⟩ := onto y
      exact ⟨x,hx,(step x hx).mp h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨v x,(step x hx).mpr h⟩

def related (E : A → A → Prop) (C : Atomic.Codes) (P R : A) (G : Set A) (x y : A) :=
  holds G (test E C.equal P R x y)

theorem joint (data : TwoStep.Data E C P R) (g : genericOver E P R G) {x y a b : A}
    (e : related E C P R G x a) (f : related E C P R G y b) :
    ∃ p ∈ G, test E C.equal P R x a p ∧ test E C.equal P R y b p := by
  obtain ⟨p,hp,i⟩ := e
  obtain ⟨q,hq,j⟩ := f
  obtain ⟨r,hr,u,v⟩ := g.1.2.2.2 p hp q hq
  exact ⟨r,hr,(data.V.2.2 _ _).2.1 _ _ (g.1.1 _ hp) (g.1.1 _ hr) u i,
    (data.V.2.2 _ _).2.1 _ _ (g.1.1 _ hq) (g.1.1 _ hr) v j⟩

def nameSetoid (data : TwoStep.Data E C P R) (g : genericOver E P R G) : Setoid A where
  r := related E C P R G
  iseqv := by
    constructor
    · intro x
      obtain ⟨p,hp⟩ := g.1.2.1
      exact ⟨p,hp,data.selfEq (g.1.1 _ hp) x⟩
    · rintro x y ⟨p,hp,h⟩
      exact ⟨p,hp,data.symEq (g.1.1 _ hp) h⟩
    · intro x y z e f
      obtain ⟨p,hp,u,v⟩ := joint data g e f
      exact ⟨p,hp,Mixing.Context.compose (TwoStep.Data.ctx data) y x z p (g.1.1 _ hp) u v⟩

theorem memRespect (data : TwoStep.Data E C P R) (g : genericOver E P R G) {x y a b : A}
    (e : related E C P R G x a) (f : related E C P R G y b)
    (h : holds G (test E C.member P R x y)) : holds G (test E C.member P R a b) := by
  obtain ⟨p,hp,u,v⟩ := joint data g e f
  obtain ⟨q,hq,m⟩ := h
  obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p hp q hq
  exact ⟨r,hr,Mixing.Context.transport (TwoStep.Data.ctx data) (g.1.1 _ hr)
    ((data.V.2.2 _ _).2.1 _ _ (g.1.1 _ hp) (g.1.1 _ hr) rp u)
    ((data.V.2.2 _ _).2.1 _ _ (g.1.1 _ hp) (g.1.1 _ hr) rp v)
    (data.down (g.1.1 _ hq) (g.1.1 _ hr) rq m)⟩

theorem quotientView (data : TwoStep.Data E C P R) (g : genericOver E P R G)
    {t : A} (nt : isName E P t) :
    ∃ (D : Type w) (_ : Nonempty D) (J : D → D → Prop) (v : A → D),
      TwoStep.View E C P R G J v := by
  classical
  let s := nameSetoid data g
  let mk := Quotient.mk s
  let D := {y : Quotient s // ∃ x, isName E P x ∧ mk x = y}
  let base : D := ⟨mk t,t,nt,rfl⟩
  let v (a : A) : D := if h : isName E P a then ⟨mk a,a,h,rfl⟩ else base
  have vv (a) (h : isName E P a) : (v a).val = mk a := by simp [v,h]
  let Dmem : Quotient s → Quotient s → Prop :=
    Quotient.lift₂ (fun x y => holds G (test E C.member P R x y)) (by
      intro x y a b p q
      exact propext ⟨memRespect data g p q,memRespect data g (s.symm p) (s.symm q)⟩)
  let J (x y : D) := Dmem x.val y.val
  have eq (x y) (nx : isName E P x) (ny : isName E P y) :
      v x = v y ↔ holds G (test E C.equal P R x y) := by
    rw [Subtype.ext_iff,vv x nx,vv y ny]
    exact ⟨Quotient.exact,@Quotient.sound A s x y⟩
  have mem (x y) (nx : isName E P x) (ny : isName E P y) :
      J (v x) (v y) ↔ holds G (test E C.member P R x y) := by
    unfold J
    rw [vv x nx,vv y ny]
    rfl
  have onto (y : D) : ∃ x, isName E P x ∧ v x = y := by
    obtain ⟨x,nx,h⟩ := y.property
    exact ⟨x,nx,Subtype.ext ((vv x nx).trans h)⟩
  refine ⟨D,⟨base⟩,J,v,g,onto,?_,fun a b na nb t => quotientTruth data g onto eq mem t a na b nb⟩
  intro x nx y
  obtain ⟨b,nb,rfl⟩ := onto y
  have h := TruthProof.hitM (C := C) ⟨data.V.1,AtomicProof.conditionSet data.H _ P R,
    AtomicProof.conditionSet data.H _ P R⟩ data.ord.2.2 g b x
    (fun _ _ p => (Reduction.childName data.H nx p).2)
  refine (mem b x nb nx).trans (h.trans ?_)
  constructor
  · rintro ⟨z,p,k,hp,m⟩
    exact ⟨p,hp,z,k,((eq b z nb (Reduction.childName data.H nx k).1).mpr m).symm⟩
  · rintro ⟨p,hp,z,k,e⟩
    exact ⟨z,p,k,hp,(eq b z nb (Reduction.childName data.H nx k).1).mp e.symm⟩
end AbstractExtension

section AbstractTest

theorem viewFormula {G : Set A} {D : Type w} [Nonempty D] {J : D → D → Prop} {v : A → D}
    (view : TwoStep.View E C P R G J v)
    {c : A} (n : isName E P c) :
    Core.MAAt J (v c) ↔ holds G
      (forces E C P R Set.univ ![c] (parse (axiomF (0 : Fin 1))) Fin.elim0) := by
  have e := view.sound ![c] Fin.elim0 (by intro i; fin_cases i; exact n)
    (fun i => Fin.elim0 i) (parse (axiomF (0 : Fin 1)))
  rw [show v ∘ ![c] = ![v c] by funext i; fin_cases i; rfl,
    show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext i; exact Fin.elim0 i] at e
  exact (axiomReal J (v c)).symm.trans ((parseCorrect J _ _ _).symm.trans e)

theorem abstractTest [Countable A] (data : TwoStep.Data E C P R) {t c : A}
    (top : greatest E P R t) (n : isName E P c) :
    forces E C P R Set.univ ![c] (parse (axiomF (0 : Fin 1))) Fin.elim0 t ↔
      ∀ G : Set A, ∀ (D : Type w) [Nonempty D] (J : D → D → Prop) (v : A → D),
        TwoStep.View E C P R G J v → Core.MAAt J (v c) := by
  constructor
  · intro ht G D _ J v view
    obtain ⟨p,hp⟩ := view.gen.1.2.1
    have tg := view.gen.1.2.2.1 p hp t top.1 (top.2 p (view.gen.1.1 _ hp))
    exact (viewFormula view n).mpr ⟨t,tg,ht⟩
  · intro all
    have good := data.goodF ![c] (parse (axiomF (0 : Fin 1))) Fin.elim0
    apply (good.2.1 t top.1).mp
    intro p hp _
    obtain ⟨U,V,f,j,pos,corr⟩ := Reduction.quotientOrder E data.H P R t data.ord top
    obtain ⟨a,ta⟩ := (j.fn.1.1 t).mp top.1
    obtain ⟨b,pb⟩ := (j.fn.1.1 p).mp hp
    obtain ⟨K,gk,bk⟩ := Forcing.existsGenericThrough E U V a b (pos a ta) ((j.onto b).mpr ⟨p,pb⟩)
    let G := Core.Reduction.back E f K
    have pg : p ∈ G := ⟨b,bk,pb⟩
    have g := (corr.2.2.2.2.1 _ gk.1).2.2.mp gk
    obtain ⟨D,ne,J,v,view⟩ := quotientView data g n
    obtain ⟨q,hq,fq⟩ := (viewFormula view n).mp (all G D J v view)
    obtain ⟨r,hr,rp,rq⟩ := g.1.2.2.2 p pg q hq
    exact ⟨r,g.1.1 _ hr,rp,good.1 q r (g.1.1 _ hq) (g.1.1 _ hr) rq fq⟩
end AbstractTest

section ViewSets
open Core.Atomic
open private TruthProof.hitS TruthProof.hitE from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private AtomicProof.conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
variable {D : Type w} [Nonempty D] {J : D → D → Prop} {v : A → D} {G : Set A}

theorem viewSubset (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    {a b : A} (na : isName E P a) (nb : isName E P b) :
    setIncl J (v a) (v b) ↔ holds G (test E C.inclusion P R a b) := by
  have sub := TruthProof.hitS (C := C) ⟨data.V.1,AtomicProof.conditionSet data.H _ P R,
    AtomicProof.conditionSet data.H _ P R⟩ data.ord.2.2 h.gen a b
    (fun _ _ p => (Reduction.childName data.H na p).2)
  refine Iff.trans ?_ sub.symm
  constructor
  · intro incl x p k pg
    exact (h.memIff (Reduction.childName data.H na k).1 nb).mp
      (incl _ ((h.eval a na _).mpr ⟨p,pg,x,k,rfl⟩))
  · intro m y hy
    obtain ⟨p,pg,x,k,rfl⟩ := (h.eval _ na _).mp hy
    exact (h.memIff (Reduction.childName data.H na k).1 nb).mpr (m x p k pg)

theorem viewExt (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (x y : D) (agree : ∀ z, J z x ↔ J z y) : x = y := by
  obtain ⟨a,na,rfl⟩ := h.onto x
  obtain ⟨b,nb,rfl⟩ := h.onto y
  exact (h.eqIff na nb).mpr ((TruthProof.hitE data.V.1 data.ord.2.2 h.gen a b).mpr
    ⟨(viewSubset data h na nb).mp (fun z => (agree z).mp),
     (viewSubset data h nb na).mp (fun z => (agree z).mpr)⟩)

open private NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
omit [Nonempty D] in
theorem viewCheck (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) {t : A} (top : greatest E P R t) {x y : A} (ck : check E N t x y)
    (z : D) : J z (v y) ↔ ∃ a b, E a x ∧ check E N t a b ∧ v b = z := by
  have ny := (law.1 _ _).mp (NameProof.checkFacts data.H law P t P top.1 top.1 x y ck).1
  obtain ⟨p,hp⟩ := h.gen.1.2.1
  have tg := h.gen.1.2.2.1 _ hp t top.1 (top.2 _ (h.gen.1.1 _ hp))
  rw [h.eval _ ny]
  constructor
  · rintro ⟨q,_,b,⟨c,hc,r⟩,e⟩
    obtain ⟨a,ha,b',k,r'⟩ := ((law.2.2.1 t).2 _ _ ck c).mp hc
    obtain ⟨rfl,rfl⟩ := (pairEquality _ data.H _ _ _ _ _ _ r r').mp rfl
    exact ⟨a,b,ha,k,e⟩
  · rintro ⟨a,b,ha,k,e⟩
    obtain ⟨c,r,_⟩ := pairExists E data.H b t
    exact ⟨t,tg,b,⟨c,((law.2.2.1 t).2 _ _ ck c).mpr ⟨a,ha,b,k,r⟩,r⟩,e⟩

open private NameProof.unfoldName NameProof.pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private separate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private eqReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

omit [Nonempty D] in
theorem viewBuild (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    {β : Type} (f : Form (Option (Option β))) (w : β → A) (F : A → A → Prop)
    (hf : ∀ x p, Core.satisfies E f (fun i => i.elim p (fun j => j.elim x w)) ↔ F x p)
    (a : A) (bd : ∀ x p, F x p → E x a ∧ isName E P x ∧ E p P) :
    ∃ y, ∀ t, J t y ↔ ∃ x p, F x p ∧ p ∈ G ∧ v x = t := by
  obtain ⟨b,hb,_⟩ := existsProduct E data.H a P
  let g : Form (Option β) := exist (exist (Core.pair v1 v0 v2 ⊓
    Formula.relabel (Option.map (Option.map some)) f))
  let _ := interpret E
  obtain ⟨c,hc⟩ := separate data.H b w g (fun z => ∃ x p, kuratowski E x p z ∧ F x p) (by
    intro z
    simp only [g,Core.satisfies,existClause,Formula.realize_inf,NameProof.pairReal,
      Formula.realize_relabel,Option.elim]
    refine exists_congr fun x => exists_congr fun p => and_congr_right' (Iff.trans ?_ (hf x p))
    unfold Core.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl)
  have nc : isName E P c := by
    apply (NameProof.unfoldName data.H P c).mpr
    intro z hz
    obtain ⟨_,x,p,k,m⟩ := (hc z).mp hz
    exact ⟨x,(bd x p m).2.1,p,(bd x p m).2.2,k⟩
  refine ⟨v c,fun t => (h.eval c nc t).trans ?_⟩
  constructor
  · rintro ⟨p,hp,x,⟨z,hz,k⟩,e⟩
    obtain ⟨_,i,j,l,m⟩ := (hc z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E data.H _ _ _ _ _ _ k l).mp rfl
    exact ⟨_,_,m,hp,e⟩
  rintro ⟨x,p,m,hp,e⟩
  obtain ⟨z,k,_⟩ := pairExists E data.H x p
  exact ⟨p,hp,x,⟨z,(hc z).mpr ⟨(hb z).mpr ⟨x,(bd x p m).1,p,(bd x p m).2.2,k⟩,
    x,p,k,m⟩,k⟩,e⟩

theorem viewSeparation (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    {n : ℕ} (ψ : Form (Option (Fin n))) :
    Core.satisfies J (Core.separation ψ) default := by
  apply (separationSemantics J ψ).mpr
  intro a w
  obtain ⟨τ,nt,rfl⟩ := h.onto a
  choose b nb eb using fun i => h.onto (w i)
  let u := fun (x : A) (i : Option (Fin n)) => i.elim x b
  let F := fun x => forces E C P R Set.univ (u x) (parse ψ) Fin.elim0
  let K := fun x q => E q P ∧ (∃ p, graphValue E τ x p ∧ stronger E R q p) ∧ F x q
  let β := Option (Option (Option (Fin n)))
  let s : β → A := fun i => i.elim τ fun j => j.elim P fun k => k.elim R b
  let r : Option (Fin n) → Option (Option β) := fun i => i.elim v1 (fun j => some (↑₄ j))
  let d : Form (Option (Option (Option β))) := Core.eq none none
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse ψ) v3 (some v3) v0 d r Fin.elim0
  let g : Form (Option (Option β)) := Core.mem v0 v3 ⊓
    ((exist (Core.eval v3 v2 v0 ⊓ Core.eval (some (some v3)) v1 v0)) ⊓ f)
  obtain ⟨B,hB,_⟩ := existsDomain E data.H τ
  let _ := interpret E
  obtain ⟨y,hy⟩ := viewBuild data h g s K (by
    intro x q
    let e : Option (Option β) → A := fun i => i.elim q (fun j => j.elim x s)
    have hf' := hf E e
    have eu : e ∘ r = u x := by funext i; cases i <;> rfl
    have ez : e ∘ (Fin.elim0 : Fin 0 → Option (Option β)) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    have ed : {z | Core.satisfies E d (fun i => i.elim z e)} = Set.univ :=
      Set.eq_univ_of_forall fun z => (show z = z from rfl)
    rw [eu,ez,ed] at hf'
    simp only [g,Core.satisfies,Formula.realize_inf,memReal,existClause,realEval,Option.elim]
    exact and_congr_right' (and_congr_right' hf')) B (by
      rintro x q ⟨hq,⟨p,k,_⟩,_⟩
      exact ⟨(hB x).mpr ⟨p,k⟩,(Reduction.childName data.H nt k).1,hq⟩)
  have tr (x) (nx : isName E P x) :
      Core.satisfies J ψ (fun i => i.elim (v x) w) ↔ holds G (F x) := by
    have e := h.sound (u x) Fin.elim0 (by
      rintro (_|i)
      · exact nx
      · exact nb i) (fun i => Fin.elim0 i) (parse ψ)
    rw [parseCorrect,show v ∘ u x = (fun i : Option (Fin n) => i.elim (v x) w) by
      funext i; cases i with
      | none => rfl
      | some i => exact eb i] at e
    rw [show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext i; exact Fin.elim0 i] at e
    exact e
  refine ⟨y,fun t => (hy t).trans ?_⟩
  constructor
  · rintro ⟨x,q,⟨_,⟨p,k,qp⟩,fq⟩,qg,rfl⟩
    obtain ⟨nx,hp⟩ := Reduction.childName data.H nt k
    exact ⟨(h.eval τ nt _).mpr ⟨p,h.gen.1.2.2.1 q qg p hp qp,x,k,rfl⟩,
      (tr x nx).mpr ⟨q,qg,fq⟩⟩
  rintro ⟨m,l⟩
  obtain ⟨p,pg,x,k,rfl⟩ := (h.eval τ nt _).mp m
  obtain ⟨q,qg,fq⟩ := (tr x (Reduction.childName data.H nt k).1).mp l
  obtain ⟨a,ag,ap,aq⟩ := h.gen.1.2.2.2 p pg q qg
  exact ⟨x,a,⟨h.gen.1.1 _ ag,⟨p,k,ap⟩,(data.goodF (u x) (parse ψ) Fin.elim0).1
    q a (h.gen.1.1 _ qg) (h.gen.1.1 _ ag) aq fq⟩,ag,rfl⟩

open private two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private SyntaxProof.atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax

omit [Nonempty D] in
theorem viewImage (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (a : A) (names : ∀ x, E x a → isName E P x) :
    ∃ y, ∀ t, J t y ↔ ∃ x, E x a ∧ v x = t := by
  let _ := interpret E
  obtain ⟨y,hy⟩ := viewBuild data h (Core.mem v1 (↑₂ 0) ⊓ Core.mem v0 (↑₂ 1)) ![a,P]
    (fun x p => E x a ∧ E p P) (by
      intro x p
      simp only [Core.satisfies,Formula.realize_inf,memReal,Option.elim]
      rfl) a (fun x _ k => ⟨k.1,names x k.1,k.2⟩)
  obtain ⟨q,hq⟩ := h.gen.1.2.1
  refine ⟨y,fun t => (hy t).trans ?_⟩
  exact ⟨fun ⟨x,_,m,_,e⟩ => ⟨x,m.1,e⟩,
    fun ⟨x,m,e⟩ => ⟨x,q,⟨m,h.gen.1.1 _ hq⟩,hq,e⟩⟩

theorem viewPairing (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v) :
    Core.satisfies J pairingAx default := by
  apply (pairingSemantics J).mpr
  intro a b
  obtain ⟨x,nx,rfl⟩ := h.onto a
  obtain ⟨y,ny,rfl⟩ := h.onto b
  obtain ⟨c,hc⟩ := two data.H x y
  obtain ⟨z,hz⟩ := viewImage data h c (by
    intro i hi
    rcases (hc i).mp hi with rfl | rfl
    · exact nx
    · exact ny)
  refine ⟨z,fun t => (hz t).trans ?_⟩
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ((hc i).mp hi).imp (congrArg v) (congrArg v)
  · rintro (rfl|rfl)
    · exact ⟨x,(hc x).mpr (.inl rfl),rfl⟩
    · exact ⟨y,(hc y).mpr (.inr rfl),rfl⟩

theorem viewUnion (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v) :
    Core.satisfies J unionAx default := by
  apply (unionSemantics J).mpr
  intro a
  obtain ⟨x,nx,rfl⟩ := h.onto a
  obtain ⟨c,hc,cl⟩ := nx
  let F := fun i r => E r P ∧ ∃ s p q, graphValue E x s p ∧ graphValue E s i q ∧
    stronger E R r p ∧ stronger E R r q
  let _ := interpret E
  obtain ⟨y,hy⟩ := viewBuild data h BasicProof.unionCode
    (fun i => i.elim x fun j => j.elim P fun k => k.elim R Empty.elim) F (by
      intro i r
      simp only [BasicProof.unionCode,Core.satisfies,Formula.realize_inf,memReal,existClause,
        realEval,Option.elim,F,stronger,and_assoc]) c (by
      rintro i r ⟨hr,s,p,q,⟨z,hz,k⟩,⟨w,hw,l⟩,_⟩
      obtain ⟨b,hb,_,_,e⟩ := cl x hc z hz
      obtain ⟨rfl,_⟩ := (pairEquality E data.H _ _ _ _ _ _ k e).mp rfl
      obtain ⟨d,hd,_,_,e'⟩ := cl s hb w hw
      obtain ⟨rfl,_⟩ := (pairEquality E data.H _ _ _ _ _ _ l e').mp rfl
      exact ⟨hd,⟨c,hd,cl⟩,hr⟩)
  have nx : isName E P x := ⟨c,hc,cl⟩
  refine ⟨y,fun t => (hy t).trans ?_⟩
  constructor
  · rintro ⟨i,r,⟨_,s,p,q,k,l,rp,rq⟩,rg,rfl⟩
    obtain ⟨ns,hp⟩ := Reduction.childName data.H nx k
    exact ⟨v s,(h.eval x nx _).mpr ⟨p,h.gen.1.2.2.1 r rg p hp rp,s,k,rfl⟩,
      (h.eval s ns _).mpr ⟨q,h.gen.1.2.2.1 r rg q (Reduction.childName data.H ns l).2 rq,i,l,rfl⟩⟩
  rintro ⟨u,m,n⟩
  obtain ⟨p,pg,s,k,rfl⟩ := (h.eval x nx _).mp m
  obtain ⟨q,qg,i,l,e⟩ := (h.eval s (Reduction.childName data.H nx k).1 _).mp n
  obtain ⟨r,rg,rp,rq⟩ := h.gen.1.2.2.2 p pg q qg
  exact ⟨i,r,⟨h.gen.1.1 _ rg,s,p,q,k,l,rp,rq⟩,rg,e⟩

theorem viewPower (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v) :
    Core.satisfies J powerSetAx default := by
  apply (powerSetSemantics J).mpr
  intro a
  obtain ⟨x,nx,rfl⟩ := h.onto a
  obtain ⟨d,hd,_⟩ := existsDomain E data.H x
  obtain ⟨z,hz,_⟩ := existsProduct E data.H d P
  obtain ⟨B,hB⟩ := power data.H z
  have nd (b) (hb : E b B) : isName E P b := by
    apply (NameProof.unfoldName data.H P b).mpr
    intro i hi
    obtain ⟨s,hs,q,hq,k⟩ := (hz i).mp ((hB b).mp hb i hi)
    obtain ⟨p,l⟩ := (hd s).mp hs
    exact ⟨s,(Reduction.childName data.H nx l).1,q,hq,k⟩
  obtain ⟨c,hc⟩ := viewImage data h B nd
  have covers (t) (sub : ∀ u, J u t → J u (v x)) : J t c := by
    obtain ⟨r,nr,rfl⟩ := h.onto t
    let _ := interpret E
    let f : Form (Option (Fin 3)) := exist (exist (Core.pair v1 v0 v2 ⊓
      Formula.relabel ![↑₃ 0,↑₃ 1,v1,↑₃ 2,v0] C.member))
    obtain ⟨b,hb⟩ := separate data.H z ![P,R,r] f
      (fun i => ∃ s q, kuratowski E s q i ∧ test E C.member P R s r q) (by
        intro i
        simp only [f,Core.satisfies,existClause,Formula.realize_inf,NameProof.pairReal,
          SyntaxProof.atomAt,Option.elim]
        try rfl)
    have bb := (hB b).mpr (fun i hi => ((hb i).mp hi).1)
    refine (hc _).mpr ⟨b,bb,viewExt data h _ _ ?_⟩
    intro u
    rw [h.eval b (nd b bb)]
    constructor
    · rintro ⟨q,hq,s,⟨i,hi,k⟩,rfl⟩
      obtain ⟨iz,s',q',l,m⟩ := (hb i).mp hi
      obtain ⟨rfl,rfl⟩ := (pairEquality E data.H _ _ _ _ _ _ k l).mp rfl
      have ns := (Reduction.childName data.H (nd b bb) (show graphValue E b s q from ⟨i,hi,k⟩)).1
      exact (h.memIff ns nr).mpr ⟨q,hq,m⟩
    intro hu
    obtain ⟨p,_,s,k,rfl⟩ := (h.eval x nx _).mp (sub u hu)
    obtain ⟨q,hq,m⟩ := (h.memIff (Reduction.childName data.H nx k).1 nr).mp hu
    obtain ⟨i,l,_⟩ := pairExists E data.H s q
    exact ⟨q,hq,s,⟨i,(hb i).mpr ⟨(hz i).mpr ⟨s,(hd s).mpr ⟨p,k⟩,q,h.gen.1.1 _ hq,l⟩,
      s,q,l,m⟩,l⟩,rfl⟩
  obtain ⟨y,hy⟩ := (separationSemantics J _).mp
    (viewSeparation data h BasicProof.subsetTest) c (fun _ => v x)
  let _ := interpret J
  refine ⟨y,fun t => (hy t).trans ?_⟩
  simp only [Core.satisfies,BasicProof.subsetTest,Core.subset,Core.ball,univClause,
    Formula.realize_imp,memReal,Option.elim]
  exact ⟨And.right,fun sub => ⟨covers t sub,sub⟩⟩

open private NameProof.leastRank from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

def possibleMember (E : A → A → Prop) (C : Atomic.Codes) (P R a p x : A) :=
  ∃ q, E q P ∧ stronger E R q p ∧ test E C.member P R x a q

def possibleF (C : Atomic.Codes) (P R a p x : α) : Form α :=
  exist (Core.mem v0 (some P) ⊓ (Core.eval (some R) v0 (some p) ⊓
    Formula.relabel ![some P,some R,some x,some a,v0] C.member))

theorem possibleReal (P R a p x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (possibleF C P R a p x) s ↔
      possibleMember E C (s P) (s R) (s a) (s p) (s x) := by
  let _ := interpret E
  simp only [possibleF,existClause,Formula.realize_inf,memReal,realEval,
    SyntaxProof.atomAt,Option.elim]
  rfl

theorem viewFoundation (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v) :
    Core.satisfies J foundationAx default := by
  apply (foundationSemantics J).mpr
  intro t ht
  obtain ⟨a,⟨d,ad,cl⟩,rfl⟩ := h.onto t
  have nd (x) (hx : E x d) : isName E P x := ⟨d,hx,cl⟩
  have child {x y p} (hx : E x d) (m : graphValue E x y p) : E y d := by
    obtain ⟨z,hz,k⟩ := m
    obtain ⟨b,hb,_,_,l⟩ := cl x hx z hz
    obtain ⟨rfl,_⟩ := (pairEquality E data.H _ _ _ _ _ _ k l).mp rfl
    exact hb
  let F := possibleMember E C P R a
  let K := fun p => (¬ ∃ x, E x d ∧ F p x) ∨
    ∃ x, E x d ∧ test E C.member P R x a p ∧
      ¬ ∃ y, subname E y x ∧ F p y
  let f : Form (Option (Fin 4)) :=
    (Core.bex (some 3) (possibleF C (↑₂ 0) (↑₂ 1) (↑₂ 2) v1 v0)).not ⊔
    Core.bex (some 3) (Formula.relabel ![↑₂ 0,↑₂ 1,v0,↑₂ 2,v1] C.member ⊓
      (exist ((exist (Core.eval v2 v1 v0)) ⊓
        possibleF C (↑₃ 0) (↑₃ 1) (↑₃ 2) v2 v0)).not)
  let _ := interpret E
  obtain ⟨B,hB⟩ := separate data.H P ![P,R,a,d] f K (by
    intro p
    simp only [f,Core.satisfies,Core.bex,existClause,Formula.realize_sup,Formula.realize_not,
      Formula.realize_inf,memReal,realEval,SyntaxProof.atomAt,possibleReal,Option.elim]
    rfl)
  have denseB : dense E P R B := by
    refine ⟨fun p hp => ((hB p).mp hp).1,?_⟩
    intro p hp
    by_cases k : ∃ x, E x d ∧ F p x
    · obtain ⟨b,hb⟩ := separate data.H d ![P,R,a,p]
        (possibleF C (some 0) (some 1) (some 2) (some 3) v0) (F p)
        (fun _ => possibleReal _ _ _ _ _ _)
      obtain ⟨x,xd,m⟩ := k
      obtain ⟨y,hy,minimal⟩ := NameProof.leastRank data.H b ⟨x,(hb x).mpr ⟨xd,m⟩⟩
      obtain ⟨yd,q,hq,qp,fq⟩ := (hb y).mp hy
      refine ⟨q,(hB q).mpr ⟨hq,.inr ⟨y,yd,fq,?_⟩⟩,qp⟩
      rintro ⟨z,⟨s,l⟩,r,hr,rq,fr⟩
      exact minimal z ((hb z).mpr ⟨child yd l,r,hr,data.tr hr hq hp rq qp,fr⟩) (.inr ⟨s,l⟩)
    exact ⟨p,(hB p).mpr ⟨hp,.inl k⟩,data.refl hp⟩
  obtain ⟨p,pg,hp⟩ := h.gen.2 B denseB
  have poss (x) (xd : E x d) (hx : J (v x) (v a)) : F p x := by
    obtain ⟨q,qg,fq⟩ := (h.memIff (nd _ xd) (nd _ ad)).mp hx
    obtain ⟨r,rg,rp,rq⟩ := h.gen.1.2.2.2 p pg q qg
    exact ⟨r,h.gen.1.1 _ rg,rp,data.down (h.gen.1.1 _ qg) (h.gen.1.1 _ rg) rq fq⟩
  rcases ((hB p).mp hp).2 with no | ⟨x,xd,m,minimal⟩
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨q,_,x,l,rfl⟩ := (h.eval a (nd _ ad) _).mp hu
    exact (no ⟨x,child ad l,poss x (child ad l) hu⟩).elim
  refine ⟨v x,(h.memIff (nd _ xd) (nd _ ad)).mpr ⟨p,pg,m⟩,?_⟩
  intro u hu
  obtain ⟨q,_,y,l,rfl⟩ := (h.eval x (nd _ xd) _).mp hu
  exact fun k => minimal ⟨y,⟨q,l⟩,poss y (child xd l) k⟩

theorem viewInfinity (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) {t : A} (top : greatest E P R t) :
    Core.satisfies J emptySetAx default ∧ Core.satisfies J infinityAx default := by
  have inf := data.H infinityAx ((memZF _).mpr (by simp))
  obtain ⟨a,⟨e,ea,empty⟩,step⟩ := (infinitySemantics E).mp inf
  choose c hc using fun x => ((law.2.2.1 t).1 x).exists
  have ev (x : A) (y : D) : J y (v (c x)) ↔ ∃ i, E i x ∧ v (c i) = y := by
    rw [viewCheck data h law top (hc x)]
    constructor
    · rintro ⟨i,b,ix,k,rfl⟩
      exact ⟨i,ix,congrArg v (((law.2.2.1 t).1 i).unique (hc i) k)⟩
    rintro ⟨i,ix,rfl⟩
    exact ⟨i,c i,ix,hc i,rfl⟩
  have emp (y : D) (m : J y (v (c e))) : False := by
    obtain ⟨i,hi,_⟩ := (ev e y).mp m
    exact empty i hi
  refine ⟨(emptySetSemantics J).mpr ⟨_,emp⟩,
    (infinitySemantics J).mpr ⟨v (c a),⟨_,(ev a _).mpr ⟨e,ea,rfl⟩,emp⟩,?_⟩⟩
  intro y m
  obtain ⟨x,hx,rfl⟩ := (ev a y).mp m
  obtain ⟨u,ua,k⟩ := step x hx
  refine ⟨_,(ev a _).mpr ⟨u,ua,rfl⟩,fun s => ?_⟩
  rw [ev,ev]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases (k i).mp hi with ix|rfl
    · exact .inl ⟨i,ix,rfl⟩
    · exact .inr rfl
  rintro (⟨i,ix,rfl⟩|rfl)
  · exact ⟨i,(k i).mpr (.inl ix),rfl⟩
  exact ⟨x,(k x).mpr (.inr rfl),rfl⟩

open Core.ClassRec ReplacementProof
open private ReplacementProof.witness ReplacementProof.witnessReal ReplacementProof.validName
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement
open private HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private NameProof.nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem groundCollection (H : modelsZF E) {n} (ψ : Rel n) : Collect E ψ := by
  intro a w
  obtain ⟨d,hd⟩ := cut H a (fun x => ∃ y, instanceRel E ψ w x y) (exist ψ) w (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies,existClause,instanceRel])
  obtain ⟨b,hb⟩ := collectionScheme E H ψ w d (fun x hx => ((hd x).mp hx).2)
  exact ⟨b,fun x hx k => hb x ((hd x).mpr ⟨hx,k⟩)⟩

theorem viewReplacement (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    {n} (ψ : Rel n) : Core.satisfies J (Core.replacement ψ) default := by
  apply replaceOfCollect J ψ (viewSeparation data h _)
  intro w a total
  obtain ⟨τ,nt,rfl⟩ := h.onto a
  choose b nb eb using fun i => h.onto (w i)
  let β := Option (Option (Option (Args₂ n)))
  let guardF : Form (Option β) := Core.eq none none
  obtain ⟨f,hf⟩ := forcingFormula.{w} C (parse ψ) v1 v2 v0 guardF
    (fun i => ↑₃ i) Fin.elim0
  obtain ⟨d,hd,_⟩ := existsDomain E data.H τ
  obtain ⟨e,he,_⟩ := existsProduct E data.H d P
  obtain ⟨B,hB⟩ := groundCollection data.H (ReplacementProof.witness f) e (Fin.cons P (Fin.cons R b))
  let _ := interpret E
  obtain ⟨c,hc⟩ := separate data.H B (fun i => i.elim P Empty.elim) ReplacementProof.validName (isName E P)
    (by intro x; simp only [ReplacementProof.validName,Core.satisfies,HierarchyProof.closedReal,NameProof.nameReal,Option.elim])
  obtain ⟨u,hu⟩ := viewImage data h c (fun x hx => ((hc x).mp hx).2)
  refine ⟨u,?_⟩
  intro x hx
  obtain ⟨q,_,s,k,rfl⟩ := (h.eval τ nt _).mp hx
  have ns := (Reduction.childName data.H nt k).1
  have tr (r : A) (nr : isName E P r) :
      instanceRel J ψ w (v s) (v r) ↔
        ∃ p ∈ G, Core.satisfies E f (slots P R p (assign b s r)) := by
    have m := h.sound (assign b s r) Fin.elim0 (by
      rintro (_|(_|i))
      · exact nr
      · exact ns
      · exact nb i) (fun i => Fin.elim0 i) (parse ψ)
    rw [parseCorrect,show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext i; exact Fin.elim0 i,
      show v ∘ assign b s r = assign w (v s) (v r) by
        funext i
        rcases i with _|(_|i)
        · rfl
        · rfl
        · exact eb i] at m
    refine Iff.trans m (exists_congr fun p => and_congr_right' ?_)
    let e' := slots P R p (assign b s r)
    have m' := hf E e'
    have eg : {x | Core.satisfies E guardF (fun i => i.elim x e')} = Set.univ :=
      Set.eq_univ_of_forall fun x => (show x = x from rfl)
    rw [eg,show e' ∘ (Fin.elim0 : Fin 0 → β) = Fin.elim0 by funext i; exact Fin.elim0 i] at m'
    exact m'.symm
  obtain ⟨y,hy⟩ := total _ hx
  obtain ⟨r,nr,rfl⟩ := h.onto y
  obtain ⟨p,pg,hp⟩ := (tr r nr).mp hy
  obtain ⟨z,hz,_⟩ := pairExists E data.H s p
  have ze := (he z).mpr ⟨s,(hd s).mpr ⟨q,k⟩,p,h.gen.1.1 _ pg,hz⟩
  obtain ⟨t,tb,ht⟩ := hB z ze ⟨r,(ReplacementProof.witnessReal E f P R b z r).mpr ⟨s,p,hz,nr,hp⟩⟩
  obtain ⟨i,j,hij,tn,tf⟩ := (ReplacementProof.witnessReal E f P R b z t).mp ht
  obtain ⟨rfl,rfl⟩ := (pairEquality E data.H _ _ _ _ _ _ hz hij).mp rfl
  exact ⟨v t,(hu _).mpr ⟨t,(hc t).mpr ⟨tb,tn⟩,rfl⟩,(tr t tn).mpr ⟨p,pg,tf⟩⟩

theorem viewZF (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) {t : A} (top : greatest E P R t) : modelsZF J := by
  intro σ hσ
  rcases (memZF σ).mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨n,ψ,rfl⟩|⟨n,ψ,rfl⟩
  · exact (extensionalitySemantics J).mpr (viewExt data h)
  · exact (viewInfinity data h law top).1
  · exact viewPairing data h
  · exact viewUnion data h
  · exact viewPower data h
  · exact (viewInfinity data h law top).2
  · exact viewFoundation data h
  · exact viewSeparation data h ψ
  · exact viewReplacement data h ψ

open private NameProof.inductionOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private HierarchyProof.app HierarchyProof.appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem checkMatch (data : TwoStep.Data E C P R) (law : laws E N)
    {t : A} (top : greatest E P R t) {x y a b p : A}
    (cx : check E N t x a) (cy : check E N t y b)
    (hp : E p P) (sub : test E C.inclusion P R a b p)
    {i : A} (ix : E i x) :
    ∃ j u v q, E j y ∧ check E N t i u ∧ check E N t j v ∧ E q P ∧
      test E C.equal P R u v q := by
  obtain ⟨u,cu,_⟩ := (law.2.2.1 t).1 i
  obtain ⟨z,k,_⟩ := pairExists E data.H u t
  have ua : graphValue E a u t :=
    ⟨z,((law.2.2.1 t).2 _ _ cx z).mpr ⟨i,ix,u,cu,k⟩,k⟩
  have m := (data.V.1.2.1 _ _ _).mp sub u t ua p hp (data.refl hp) (top.2 p hp)
  obtain ⟨q,hq,_,v,s,⟨w,hw,l⟩,_,eq⟩ := (data.V.1.1 _ _ _).mp m p hp (data.refl hp)
  obtain ⟨j,jy,v',cv,k'⟩ := ((law.2.2.1 t).2 _ _ cy w).mp hw
  obtain ⟨rfl,_⟩ := (pairEquality E data.H _ _ _ _ _ _ l k').mp rfl
  exact ⟨j,u,v,q,jy,cu,cv,hq,eq⟩

theorem checkReflect (data : TwoStep.Data E C P R) (law : laws E N)
    {t : A} (top : greatest E P R t) (x : A) :
    ∀ y a b p, check E N t x a → check E N t y b → E p P →
      test E C.equal P R a b p → x = y := by
  let K := fun x => ∀ y a b p, check E N t x a → check E N t y b → E p P →
    test E C.equal P R a b p → x = y
  let f : Form (Option (Fin 3)) :=
    univ (univ (univ (univ (
      (HierarchyProof.app N.checkF (fun _ => some (↑₄ 2)) (some v3) v2).imp
      ((HierarchyProof.app N.checkF (fun _ => some (↑₄ 2)) v3 v1).imp
      ((Core.mem v0 (some (↑₄ 0))).imp
      ((Formula.relabel ![some (↑₄ 0),some (↑₄ 1),v2,v1,v0] C.equal).imp
        (Core.eq (some v3) v3))))))))
  let _ := interpret E
  apply NameProof.inductionOn data.H K f ![P,R,t] _ _ x
  · intro z
    simp only [point,Core.satisfies,f,univClause,Formula.realize_imp,HierarchyProof.appReal,
      memReal,eqReal,SyntaxProof.atomAt,Option.elim]
    rfl
  intro z ih y a b p ca cb hp eq
  obtain ⟨ab,ba⟩ := (data.V.1.2.2 a b p hp).mp eq
  apply extSet data.H
  intro i
  constructor
  · intro iz
    obtain ⟨j,u,v,q,jy,cu,cv,hq,e⟩ := checkMatch data law top ca cb hp ab iz
    exact (ih i (.inl iz) j u v q cu cv hq e).symm ▸ jy
  intro iy
  obtain ⟨j,u,v,q,jz,cu,cv,hq,e⟩ := checkMatch data law top cb ca hp ba iy
  exact (ih j (.inl jz) i v u q cv cu hq (data.symEq hq e)) ▸ jz

theorem viewGround (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) {t : A} (top : greatest E P R t) :
    ∃ j, Inclusion E J j ∧ ∀ x a, check E N t x a → v a = j x := by
  choose c hc using fun x => ((law.2.2.1 t).1 x).exists
  let j := v ∘ c
  have valC (x a) (k : check E N t x a) : v a = j x :=
    congrArg v (((law.2.2.1 t).1 x).unique k (hc x))
  have nc (x) := (law.1 _ _).mp
    (NameProof.checkFacts data.H law P t P top.1 top.1 x (c x) (hc x)).1
  have inj : Function.Injective j := by
    intro x y e
    obtain ⟨p,hp,f⟩ := (h.eqIff (nc x) (nc y)).mp e
    exact checkReflect data law top x y _ _ p (hc x) (hc y) (h.gen.1.1 _ hp) f
  have lift {x y} (m : J x (j y)) : ∃ i, E i y ∧ j i = x := by
    obtain ⟨i,a,iy,k,rfl⟩ := (viewCheck data h law top (hc y) x).mp m
    exact ⟨i,iy,(valC i a k).symm⟩
  refine ⟨j,⟨inj,?_,lift⟩,valC⟩
  intro x y
  constructor
  · intro m
    obtain ⟨i,iy,e⟩ := lift m
    exact inj e ▸ iy
  exact fun xy => (viewCheck data h law top (hc y) _).mpr ⟨x,c x,xy,hc x,rfl⟩

theorem viewCapture (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{w})
    (g : Ground E C N o l k) (h : Construction E C N φ o l k f r z u X Ls Q S T F)
    (s : stage E F k P R B) (view : TwoStep.View E C P R G J v)
    {t y : A} (top : greatest E P R t) (rt : isRestriction E T k t) (cy : check E N t X y)
    {c : D} (sub : setIncl J c (v y)) :
    ∃ n a U V D' m, nice E N T l k P R X n ∧ v n = c ∧ E a k ∧ stage E F a U V D' ∧
      nice E N T l a U V X m ∧ descent E N T k a X n m ∧
      ∃ i b j, E b k ∧ E a b ∧ assigned E f a i b ∧ graphValue E Ls a j ∧ graphValue E j i m := by
  have pre := ((diagram g h).pre _ _ _ _ s).1
  have data : TwoStep.Data E C P R := ⟨g.zf,g.ac,pre,g.valid P R pre⟩
  obtain ⟨τ,nt,rfl⟩ := view.onto c
  have ny := (g.names.1 _ _).mp
    (NameProof.checkFacts g.zf g.names P t P top.1 top.1 X y cy).1
  obtain ⟨p,hp,m⟩ := (viewSubset data view nt ny).mp sub
  obtain ⟨n,a,U,V,D',b,⟨nn,eq⟩,rest⟩ :=
    capture MACodes.bounded preserve g h s (view.gen.1.1 _ hp) nt rt cy m
  exact ⟨n,a,U,V,D',b,nn,((view.eqIff nt nn.1).mpr ⟨p,hp,eq⟩).symm,rest⟩

omit [Nonempty D] in
theorem viewGeneric (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) {t : A} (top : greatest E P R t)
    {j : A → D} (cj : ∀ x a, check E N t x a → v a = j x) :
    ∃ H, ∀ y, J y H ↔ ∃ p ∈ G, j p = y := by
  obtain ⟨a,ga,_⟩ := (law.2.2.2.1 t).1 P
  have desc := (law.2.2.2.1 t).2 P a ga
  have na : isName E P a := by
    apply (NameProof.unfoldName data.H P a).mpr
    intro z hz
    obtain ⟨p,hp,b,k,l⟩ := (desc z).mp hz
    exact ⟨b,(law.1 _ _).mp (NameProof.checkFacts data.H law P t P top.1 top.1 p b k).1,p,hp,l⟩
  refine ⟨v a,fun y => (h.eval a na _).trans ?_⟩
  constructor
  · rintro ⟨p,hp,b,⟨z,hz,l⟩,rfl⟩
    obtain ⟨q,_,c,k,m⟩ := (desc z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E data.H _ _ _ _ _ _ l m).mp rfl
    exact ⟨p,hp,(cj p b k).symm⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨b,k,_⟩ := (law.2.2.1 t).1 p
  obtain ⟨z,l,_⟩ := pairExists E data.H b p
  exact ⟨p,hp,b,⟨z,(desc z).mpr ⟨p,h.gen.1.1 _ hp,b,k,l⟩,l⟩,cj p b k⟩
end ViewSets

section ViewChoice
open private Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private two extSet eqReal unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private NameProof.pairReal NameProof.useOne NameProof.oneReal NameProof.unfoldName
  NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
variable {D : Type w} [Nonempty D] {J : D → D → Prop} {v j : A → D} {G : Set A}
  {t : A}

/-- A name with two entries, both at the greatest condition. -/
def twoAt (E : A → A → Prop) (t x y z : A) :=
  ∃ a b, kuratowski E x t a ∧ kuratowski E y t b ∧ twoSet E a b z

def twoAtF (t x y z : α) : Form α :=
  exist (exist (Core.pair (↑₂ x) (↑₂ t) v1 ⊓ (Core.pair (↑₂ y) (↑₂ t) v0 ⊓
    Core.unordered v1 v0 (↑₂ z))))

theorem twoAtReal (t x y z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (twoAtF t x y z) s ↔
      twoAt E (s t) (s x) (s y) (s z) := by
  let _ := interpret E
  simp only [twoAtF,existClause,Formula.realize_inf,NameProof.pairReal,Core.unordered,
    univClause,Formula.realize_iff,Formula.realize_sup,memReal,eqReal,Option.elim]
  rfl

theorem twoAtExists (H : modelsZF E) (t x y : A) : ∃! z, twoAt E t x y z := by
  obtain ⟨a,ha,ua⟩ := pairExists E H x t
  obtain ⟨b,hb,ub⟩ := pairExists E H y t
  obtain ⟨z,hz⟩ := two H a b
  refine ⟨z,⟨a,b,ha,hb,hz⟩,?_⟩
  rintro z' ⟨a',b',ha',hb',hz'⟩
  obtain rfl := ua a' ha'
  obtain rfl := ub b' hb'
  exact extSet H fun i => (hz' i).trans (hz i).symm

omit [Nonempty D] in
theorem twoAtValue (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (top : greatest E P R t) {x y z : A} (nx : isName E P x) (ny : isName E P y)
    (m : twoAt E t x y z) : isName E P z ∧ twoSet J (v x) (v y) (v z) := by
  obtain ⟨a,b,ha,hb,hz⟩ := m
  have nz : isName E P z := by
    apply (NameProof.unfoldName data.H P z).mpr
    intro i hi
    rcases (hz i).mp hi with rfl|rfl
    · exact ⟨x,nx,t,top.1,ha⟩
    · exact ⟨y,ny,t,top.1,hb⟩
  obtain ⟨p,hp⟩ := h.gen.1.2.1
  have tg := h.gen.1.2.2.1 _ hp t top.1 (top.2 _ (h.gen.1.1 _ hp))
  refine ⟨nz,fun u => (h.eval z nz u).trans ?_⟩
  constructor
  · rintro ⟨q,_,i,⟨l,hl,k⟩,rfl⟩
    rcases (hz l).mp hl with rfl|rfl
    · exact .inl (congrArg v ((pairEquality E data.H _ _ _ _ _ _ k ha).mp rfl).1)
    · exact .inr (congrArg v ((pairEquality E data.H _ _ _ _ _ _ k hb).mp rfl).1)
  rintro (rfl|rfl)
  · exact ⟨t,tg,x,⟨a,(hz a).mpr (.inl rfl),ha⟩,rfl⟩
  · exact ⟨t,tg,y,⟨b,(hz b).mpr (.inr rfl),hb⟩,rfl⟩

def pairAt (E : A → A → Prop) (t x y z : A) :=
  ∃ a b, twoAt E t x x a ∧ twoAt E t x y b ∧ twoAt E t a b z

def pairAtF (t x y z : α) : Form α :=
  exist (exist (twoAtF (↑₂ t) (↑₂ x) (↑₂ x) v1 ⊓
    (twoAtF (↑₂ t) (↑₂ x) (↑₂ y) v0 ⊓ twoAtF (↑₂ t) v1 v0 (↑₂ z))))

theorem pairAtReal (t x y z : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (pairAtF t x y z) s ↔
      pairAt E (s t) (s x) (s y) (s z) := by
  let _ := interpret E
  simp only [pairAtF,existClause,Formula.realize_inf,twoAtReal,Option.elim]
  rfl

theorem pairAtExists (H : modelsZF E) (t x y : A) : ∃! z, pairAt E t x y z := by
  obtain ⟨a,ha,ua⟩ := twoAtExists H t x x
  obtain ⟨b,hb,ub⟩ := twoAtExists H t x y
  obtain ⟨z,hz,uz⟩ := twoAtExists H t a b
  refine ⟨z,⟨a,b,ha,hb,hz⟩,?_⟩
  rintro z' ⟨a',b',ha',hb',hz'⟩
  obtain rfl := ua a' ha'
  obtain rfl := ub b' hb'
  exact uz z' hz'

omit [Nonempty D] in
theorem pairAtValue (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (top : greatest E P R t) {x y z : A} (nx : isName E P x) (ny : isName E P y)
    (m : pairAt E t x y z) : isName E P z ∧ kuratowski J (v x) (v y) (v z) := by
  obtain ⟨a,b,ha,hb,hz⟩ := m
  obtain ⟨na,ka⟩ := twoAtValue data h top nx nx ha
  obtain ⟨nb,kb⟩ := twoAtValue data h top nx ny hb
  obtain ⟨nz,kz⟩ := twoAtValue data h top na nb hz
  exact ⟨nz,v a,ka,v b,kb,kz⟩

/-- Collect the evaluated values of a set of names, with ground labels. -/
theorem viewLabels (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) (top : greatest E P R t)
    (cj : ∀ x a, check E N t x a → v a = j x)
    {d f : A} (names : ∀ x, E x d → isName E P x) (gf : graphOn E f d) :
    ∃ B, ∀ i y, graphValue J B i y ↔ ∃ x a, graphValue E f x a ∧ j a = i ∧ v x = y := by
  let r : Form (Option (Option (Fin 2))) :=
    exist (exist (Core.eval (↑₄ 0) v3 v1 ⊓ (NameProof.useOne N.checkF (↑₄ 1) v1 v0 ⊓
      pairAtF (↑₄ 1) v0 v3 v2)))
  let _ := interpret E
  have spec (x z) : instanceRel E r ![f,t] x z ↔
      ∃ a b, graphValue E f x a ∧ check E N t a b ∧ pairAt E t b x z := by
    simp only [instanceRel,Core.satisfies,r,existClause,Formula.realize_inf,realEval,
      NameProof.oneReal,pairAtReal,Option.elim]
    rfl
  obtain ⟨b,hb,_⟩ := exactImage E data.H r ![f,t] d (by
    intro x hx
    obtain ⟨a,ha,ua⟩ := gf.1.2 x hx
    obtain ⟨c,hc,uc⟩ := (law.2.2.1 t).1 a
    obtain ⟨z,hz,uz⟩ := pairAtExists data.H t c x
    refine ⟨z,(spec x z).mpr ⟨a,c,ha,hc,hz⟩,?_⟩
    intro z' k
    obtain ⟨a',c',ha',hc',hz'⟩ := (spec x z').mp k
    obtain rfl := ua a' ha'
    obtain rfl := uc c' hc'
    exact uz z' hz')
  have ev {x z} (hx : E x d) (hz : instanceRel E r ![f,t] x z) :
      isName E P z ∧ ∃ a, graphValue E f x a ∧ kuratowski J (j a) (v x) (v z) := by
    obtain ⟨a,c,ha,hc,k⟩ := (spec x z).mp hz
    have nc := (law.1 _ _).mp (NameProof.checkFacts data.H law P t P top.1 top.1 a c hc).1
    obtain ⟨nz,m⟩ := pairAtValue data h top nc (names x hx) k
    rw [cj a c hc] at m
    exact ⟨nz,a,ha,m⟩
  obtain ⟨B,hB⟩ := viewImage data h b (by
    intro z hz
    obtain ⟨x,hx,l⟩ := (hb z).mp hz
    exact (ev hx l).1)
  refine ⟨B,fun i y => ?_⟩
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨z,hz,rfl⟩ := (hB p).mp hp
    obtain ⟨x,hx,l⟩ := (hb z).mp hz
    obtain ⟨_,a,ha,m⟩ := ev hx l
    exact ⟨x,a,ha,(pairEquality J (viewZF data h law top) _ _ _ _ _ _ m k).mp rfl⟩
  rintro ⟨x,a,ha,rfl,rfl⟩
  obtain ⟨c,hc,_⟩ := (law.2.2.1 t).1 a
  obtain ⟨z,hz,_⟩ := pairAtExists data.H t c x
  have hx := (gf.1.1 x).mpr ⟨a,ha⟩
  have l := (spec x z).mpr ⟨a,c,ha,hc,hz⟩
  obtain ⟨_,a',ha',m⟩ := ev hx l
  obtain rfl := (gf.1.2 x hx).unique ha ha'
  exact ⟨v z,(hB _).mpr ⟨z,(hb z).mpr ⟨x,hx,l⟩,rfl⟩,m⟩

omit [Nonempty A] [Nonempty D] in
theorem Inclusion.transitive (inc : Inclusion E J j) {a : A} (ta : transSet E a) :
    transSet J (j a) := by
  intro x hx y hy
  obtain ⟨b,hb,rfl⟩ := inc.lift hx
  obtain ⟨c,hc,rfl⟩ := inc.lift hy
  exact (inc.mem _ _).mpr (ta b hb c hc)

omit [Nonempty A] in
theorem Inclusion.ordinal (inc : Inclusion E J j) (K : modelsZF J)
    {a : A} (oa : isOrdSet E a) : isOrdSet J (j a) := by
  apply ordOfTransitiveMembers K (inc.transitive oa.1)
  intro x hx
  obtain ⟨b,hb,rfl⟩ := inc.lift hx
  exact inc.transitive (ordMember oa hb).1

def firstHit (E : A → A → Prop) (B c y x : A) :=
  E x y ∧ ∃ i, E i c ∧ graphValue E B i x ∧
    ∀ k, E k i → ¬ ∃ z, E z y ∧ graphValue E B k z

def firstHitF (B c y x : α) : Form α :=
  Core.mem x y ⊓ Core.bex c (Core.eval (some B) v0 (some x) ⊓
    Core.ball v0 (Core.bex (↑₂ y) (Core.eval (↑₃ B) v1 v0)).not)

theorem firstHitReal (B c y x : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (firstHitF B c y x) s ↔
      firstHit E (s B) (s c) (s y) (s x) := by
  let _ := interpret E
  simp only [firstHitF,Core.bex,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,memReal,realEval,Option.elim]
  rfl

theorem chooseFirst (H : modelsZF E) {B c y : A} (oc : isOrdSet E c)
    (fn : ∀ i x z, graphValue E B i x → graphValue E B i z → x = z)
    (hit : ∃ i, E i c ∧ ∃ x, E x y ∧ graphValue E B i x) :
    ∃! x, firstHit E B c y x := by
  let _ := interpret E
  obtain ⟨d,hd⟩ := cut H c (fun i => ∃ x, E x y ∧ graphValue E B i x)
    (Core.bex (some 0) (Core.eval (↑₂ 1) v1 v0)) ![y,B] (by
      intro i
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  obtain ⟨i,hi,m⟩ := minimalMember H d ⟨hit.choose,(hd _).mpr hit.choose_spec⟩
  obtain ⟨ic,x,xy,ix⟩ := (hd i).mp hi
  refine ⟨x,⟨xy,i,ic,ix,fun k ki h => m k ((hd k).mpr ⟨oc.1 _ ic _ ki,h⟩) ki⟩,?_⟩
  rintro z ⟨zy,k,kc,kz,l⟩
  rcases oc.2.2.2.1 i ic k kc with rfl|ik|ki
  · exact fn _ _ _ kz ix
  · exact (l i ik ⟨x,xy,ix⟩).elim
  exact (m k ((hd k).mpr ⟨kc,z,zy,kz⟩) ki).elim

theorem choiceFromLabels (H : modelsZF E)
    (labels : ∀ b, ∃ B c, isOrdSet E c ∧
      (∀ i x z, graphValue E B i x → graphValue E B i z → x = z) ∧
      ∀ x, E x b → ∃ i, E i c ∧ graphValue E B i x) :
    Core.satisfies E choiceAx default := by
  apply (choiceSemantics E).mpr
  rintro I a ⟨fam,ne⟩
  obtain ⟨r,hr,_⟩ := existsRange E H a
  obtain ⟨b,hb⟩ := unionSet H r
  obtain ⟨B,c,oc,fn,sur⟩ := labels b
  let f : Form (Option (Option (Fin 3))) :=
    exist (Core.eval (↑₃ 0) v2 v0 ⊓ firstHitF (↑₃ 1) (↑₃ 2) v0 v1)
  let _ := interpret E
  have spec (i x) : instanceRel E f ![a,B,c] i x ↔
      ∃ y, graphValue E a i y ∧ firstHit E B c y x := by
    simp only [instanceRel,Core.satisfies,f,existClause,Formula.realize_inf,realEval,
      firstHitReal,Option.elim]
    rfl
  obtain ⟨g,⟨hg,ev⟩,_⟩ := exactGraph E H f ![a,B,c] I (by
    intro i hi
    obtain ⟨y,hy,uy⟩ := fam.1.2 i hi
    obtain ⟨u,hu⟩ := ne i hi y hy
    obtain ⟨k,kc,ku⟩ := sur u ((hb u).mpr ⟨y,(hr y).mpr ⟨i,hy⟩,hu⟩)
    obtain ⟨x,hx,ux⟩ := chooseFirst H oc fn ⟨k,kc,u,hu,ku⟩ (y := y)
    refine ⟨x,(spec i x).mpr ⟨y,hy,hx⟩,?_⟩
    intro z hz
    obtain ⟨w,hw,l⟩ := (spec i z).mp hz
    exact ux z (uy w hw ▸ l))
  refine ⟨g,hg,?_⟩
  intro i hi y hy
  obtain ⟨x,hx⟩ := (hg.1.1 i).mp hi
  obtain ⟨z,hz,l⟩ := (spec i x).mp ((ev i x).mp hx).2
  exact ⟨x,(fam.1.2 i hi).unique hz hy ▸ l.1,hx⟩

theorem viewChoice (data : TwoStep.Data E C P R) (h : TwoStep.View E C P R G J v)
    (law : laws E N) (top : greatest E P R t) : Core.satisfies J choiceAx default := by
  have K := viewZF data h law top
  obtain ⟨j,inc,cj⟩ := viewGround data h law top
  apply choiceFromLabels K
  intro b
  obtain ⟨a,na,rfl⟩ := h.onto b
  obtain ⟨d,hd,_⟩ := existsDomain E data.H a
  obtain ⟨c,⟨⟨oc,⟨f,gf,ran,inj⟩,_⟩,_⟩,_⟩ := cardinalExists E data.H data.ac d
  obtain ⟨B,hB⟩ := viewLabels data h law top cj (d := d) (by
    intro x hx
    obtain ⟨p,k⟩ := (hd x).mp hx
    exact (Reduction.childName data.H na k).1) gf
  refine ⟨B,j c,inc.ordinal K oc,?_,?_⟩
  · intro i x y ix iy
    obtain ⟨s,m,sm,rfl,rfl⟩ := (hB i x).mp ix
    obtain ⟨r,n,rn,e,rfl⟩ := (hB _ y).mp iy
    exact congrArg v (inj s r m sm (inc.inj e ▸ rn))
  intro x hx
  obtain ⟨p,_,s,k,rfl⟩ := (h.eval a na _).mp hx
  obtain ⟨m,sm⟩ := (gf.1.1 s).mp ((hd s).mpr ⟨p,k⟩)
  exact ⟨j m,(inc.mem _ _).mpr ((ran m).mpr ⟨s,sm⟩),(hB _ _).mpr ⟨s,m,sm,rfl,rfl⟩⟩
end ViewChoice

section ViewCardinals
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private NameProof.checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private DecisionProof.code from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private CoverProof.collect from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open Specs.JointFoundations.FND02.Decisions
variable {D : Type w} [Nonempty D] {J : D → D → Prop} {v j : A → D} {G : Set A}
  {t : A}

omit [Nonempty A] [Nonempty D] in
theorem Inclusion.void (inc : Inclusion E J j) {a : A} (e : Omega.voidSet E a) :
    Omega.voidSet J (j a) := by
  intro x hx
  obtain ⟨b,hb,_⟩ := inc.lift hx
  exact e b hb

omit [Nonempty A] [Nonempty D] in
theorem Inclusion.next (inc : Inclusion E J j) {a b : A} (k : Omega.nextSet E a b) :
    Omega.nextSet J (j a) (j b) := by
  intro x
  constructor
  · intro hx
    obtain ⟨c,hc,rfl⟩ := inc.lift hx
    exact ((k c).mp hc).imp (inc.mem _ _).mpr (congrArg j)
  rintro (hx|rfl)
  · obtain ⟨c,hc,rfl⟩ := inc.lift hx
    exact (inc.mem _ _).mpr ((k c).mpr (.inl hc))
  exact (inc.mem _ _).mpr ((k a).mpr (.inr rfl))

theorem Inclusion.omega (inc : Inclusion E J j) (H : modelsZF E) (K : modelsZF J)
    (ho : Omega.leastInductive E o) : Omega.leastInductive J (j o) := by
  obtain ⟨z,hz,zero⟩ := ho.1.1
  refine ⟨⟨⟨j z,(inc.mem _ _).mpr hz,inc.void zero⟩,?_⟩,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := inc.lift hx
    obtain ⟨b,hb,k⟩ := ho.1.2 a ha
    exact ⟨j b,(inc.mem _ _).mpr hb,inc.next k⟩
  intro Y hy x hx
  by_contra n
  let _ := interpret J
  obtain ⟨d,hd⟩ := cut K (j o) (fun y => ¬ J y Y)
    (Core.mem v0 (some 0)).not ![Y] (by
      intro y
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]
      rfl)
  obtain ⟨a,ha,m⟩ := minimalMember K d ⟨x,(hd x).mpr ⟨hx,n⟩⟩
  obtain ⟨ao,bad⟩ := (hd a).mp ha
  obtain ⟨i,io,rfl⟩ := inc.lift ao
  apply bad
  rcases ((omegaOrder E H o ho).2 i io).2.2.1 with e | ⟨b,hb,k⟩
  · obtain ⟨u,hu,eu⟩ := hy.1
    rwa [extSet K (a := j i) (b := u) (fun y => iff_of_false (inc.void e y) (eu y))]
  have by' : J (j b) Y := by
    by_contra n'
    exact m _ ((hd _).mpr ⟨(inc.mem _ _).mpr hb,n'⟩) ((inc.next k _).mpr (.inr rfl))
  obtain ⟨u,hu,eu⟩ := hy.2 _ by'
  rwa [extSet K (a := j i) (b := u) (fun y => (inc.next k y).trans (eu y).symm)]

theorem viewThrough [Countable A] (data : TwoStep.Data E C P R)
    (top : greatest E P R t) {p a : A} (hp : E p P) (na : isName E P a) :
    ∃ (G : Set A) (D : Type w) (_ : Nonempty D) (J : D → D → Prop) (v : A → D),
      TwoStep.View E C P R G J v ∧ p ∈ G := by
  obtain ⟨U,V,f,j,pos,corr⟩ := Reduction.quotientOrder E data.H P R t data.ord top
  obtain ⟨u,tu⟩ := (j.fn.1.1 t).mp top.1
  obtain ⟨b,pb⟩ := (j.fn.1.1 p).mp hp
  obtain ⟨K,gk,bk⟩ := Forcing.existsGenericThrough E U V u b (pos u tu) ((j.onto b).mpr ⟨p,pb⟩)
  have g := (corr.2.2.2.2.1 _ gk.1).2.2.mp gk
  obtain ⟨D,ne,J,v,h⟩ := quotientView data g na
  exact ⟨_,D,ne,J,v,h,b,bk,pb⟩

def reverseValue : TupleForm 3 := Core.eval 0 2 1

def singlePreimage : TupleForm 3 :=
  univ (univ (univ ((Core.eval (↑₃ 0) v2 v0).imp
    ((Core.eval (↑₃ 0) v1 v0).imp (Core.eq v2 v1)))))

theorem viewTriple (h : TwoStep.View E C P R G J v) {f x y : A}
    (nf : isName E P f) (nx : isName E P x) (ny : isName E P y) (ψ : TupleForm 3) :
    Core.satisfies J ψ ![v f,v x,v y] ↔ holds G (forced E C ψ P R f x y) := by
  have e := h.sound ![f,x,y] Fin.elim0 (by
    intro i; fin_cases i
    · exact nf
    · exact nx
    · exact ny) (fun i => Fin.elim0 i) (parse ψ)
  rw [parseCorrect,show v ∘ ![f,x,y] = ![v f,v x,v y] by funext i; fin_cases i <;> rfl,
    show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext i; exact Fin.elim0 i] at e
  exact e

theorem viewSingle (h : TwoStep.View E C P R G J v) {f : A} (nf : isName E P f) :
    (∀ x y z, graphValue J (v f) x z → graphValue J (v f) y z → x = y) ↔
      holds G (forced E C singlePreimage P R f f f) := by
  refine Iff.trans ?_ (viewTriple h nf nf nf singlePreimage)
  let _ := interpret J
  simp only [Core.satisfies,singlePreimage,univClause,Formula.realize_imp,realEval,eqReal,Option.elim]
  rfl

theorem viewReverse (h : TwoStep.View E C P R G J v) {f x y : A}
    (nf : isName E P f) (nx : isName E P x) (ny : isName E P y) :
    graphValue J (v f) (v y) (v x) ↔ holds G (forced E C reverseValue P R f x y) :=
  Iff.trans (realEval (E := J) 0 2 1 ![v f,v x,v y]).symm (viewTriple h nf nx ny reverseValue)

theorem viewNoCollapse [Countable A] (data : TwoStep.Data E C P R)
    (h : TwoStep.View E C P R G J v) (law : laws E N) (top : greatest E P R t)
    (cc : ccc E P R) (inc : Inclusion E J j)
    (cj : ∀ x a, check E N t x a → v a = j x)
    (ho : Omega.leastInductive E o) (hl : isSuccessorCardinal E o l) :
    ¬ injectsInto J (j l) (j o) := by
  rintro ⟨a,ga,into,inj⟩
  obtain ⟨f,nf,rfl⟩ := h.onto a
  obtain ⟨p,pg,fp⟩ := (viewSingle h nf).mp inj
  have nc {x b} (cb : check E N t x b) : isName E P b :=
    (law.1 _ _).mp (NameProof.checkFacts data.H law P t P top.1 top.1 x b cb).1
  obtain ⟨L,code⟩ := DecisionProof.code.{w} C reverseValue
  obtain ⟨d,u,gd,fiber,un,bnd⟩ := CoverProof.collect (N := N) data.H data.ac code
    P R t p f o l ⟨data.ord,top⟩ cc (by
      rintro x y z q r _ _ _ ⟨hq,qp,cx,cy,ex,ey,fq⟩ ⟨hr,_,dx,dz,ex',ez,fr⟩
        ⟨s,hs,sq,sr⟩
      obtain rfl := ((law.2.2.1 t).1 x).unique ex ex'
      obtain ⟨I,W,ne,K,w,h',sg⟩ := viewThrough data top hs nf
      have qg := h'.gen.1.2.2.1 _ sg q hq sq
      have rg := h'.gen.1.2.2.1 _ sg r hr sr
      have pg' := h'.gen.1.2.2.1 _ qg p (h.gen.1.1 _ pg) qp
      have inj' := (viewSingle h' nf).mpr ⟨p,pg',fp⟩
      have m := (viewReverse h' nf (nc ex) (nc ey)).mpr ⟨q,qg,fq⟩
      have n := (viewReverse h' nf (nc ex) (nc ez)).mpr ⟨r,rg,fr⟩
      obtain ⟨b,hb,e⟩ := (h'.eqIff (nc ey) (nc ez)).mp (inj' _ _ _ m n)
      exact checkReflect data law top y z _ _ b ey ez (h'.gen.1.1 _ hb) e)
  have sub : setIncl E l u := by
    intro y hy
    obtain ⟨b,hb⟩ := (ga.1.1 _).mp ((inc.mem _ _).mpr hy)
    obtain ⟨x,hx,rfl⟩ := inc.lift (into _ _ hb)
    obtain ⟨cx,ex,_⟩ := (law.2.2.1 t).1 x
    obtain ⟨cy,ey,_⟩ := (law.2.2.1 t).1 y
    rw [← cj x cx ex,← cj y cy ey] at hb
    obtain ⟨q,qg,fq⟩ := (viewReverse h nf (nc ex) (nc ey)).mp hb
    obtain ⟨r,rg,rp,rq⟩ := h.gen.1.2.2.2 p pg q qg
    obtain ⟨s,xs⟩ := (gd.1.1 x).mp hx
    have fr := (data.goodF ![f,cx,cy] (parse reverseValue) Fin.elim0).1
      q r (h.gen.1.1 _ qg) (h.gen.1.1 _ rg) rq fq
    exact (un y).mpr ⟨x,s,xs,((fiber x s xs).2 y).mpr
      ⟨hy,r,h.gen.1.1 _ rg,rp,cx,cy,ex,ey,fr⟩⟩
  have oo : injectsInto E o o := inclusionInjection data.H (fun _ => id)
  obtain ⟨b,hb,small⟩ := bnd.1 ⟨o,ho,oo⟩
  exact (successorBounds E data.H _ _ hl).1
    (injectionTrans data.H (inclusionInjection data.H sub)
      (injectionTrans data.H (show injectsInto E u b from small)
        (inclusionInjection data.H (hb.2 _ ho.1))))

theorem viewFirst [Countable A] (data : TwoStep.Data E C P R)
    (h : TwoStep.View E C P R G J v) (law : laws E N) (top : greatest E P R t)
    (cc : ccc E P R) (inc : Inclusion E J j)
    (cj : ∀ x a, check E N t x a → v a = j x)
    (ho : Omega.leastInductive E o) (hl : isSuccessorCardinal E o l) :
    Omega.leastInductive J (j o) ∧ isSuccessorCardinal J (j o) (j l) := by
  have K := viewZF data h law top
  have wo := inc.omega data.H K ho
  obtain ⟨_,a,b,ha,_⟩ := firstUncountables J K (viewChoice data h law top) _ wo
  have lt := (successorBounds J K _ _ ha).2.1 (j l) (inc.ordinal K hl.2.1.1)
    (viewNoCollapse data h law top cc inc cj ho hl)
  rcases lt with m|e
  · obtain ⟨x,hx,rfl⟩ := inc.lift m
    exact ((successorBounds J K _ _ ha).1
      (inc.injection (((successorBounds E data.H _ _ hl).2.2 x).mp hx).2)).elim
  exact ⟨wo,e ▸ ha⟩

end ViewCardinals

section ProjectedViews
open Core.Reduction Core.ClassRec Iterations.Verification
open private Reduction.namedF Reduction.namedReal Reduction.mapF Reduction.mapReal
  Reduction.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private NameProof.inductionOn NameProof.unfoldName NameProof.checkFacts
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {U V e : A} {c d : Rel 1} {G : Set A}
  {D Z : Type w} [Nonempty D] [Nonempty Z]
  {I : D → D → Prop} {J : Z → Z → Prop} {v : A → D} {w' : A → Z}

/-- A scheduled translation is specified only through its action on pairs.
It agrees on names with the translation for the canonical padding graph. -/
theorem sameTranslation (H : modelsZF E)
    (p : translates E P U (graphValue E e) (trName E c e))
    (q : translates E P U (graphValue E f) (trName E d f))
    (agree : ∀ x y, graphValue E e x y ↔ graphValue E f x y) (x : A) :
    isName E P x → ∀ y, trName E c e x y → trName E d f x y := by
  refine NameProof.inductionOn H
    (fun x => isName E P x → ∀ y, trName E c e x y → trName E d f x y)
    ((Reduction.namedF (some (0 : Fin 3)) v0).imp
      (univ ((Reduction.mapF c (↑₂ 1) v1 v0).imp (Reduction.mapF d (↑₂ 2) v1 v0))))
    ![P,e,f] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,Formula.realize_imp,univClause,Reduction.namedReal,
      Reduction.mapReal,Option.elim]
    rfl
  intro t ih nt y ty
  obtain ⟨z,tz,_⟩ := q.1 t
  obtain ⟨ny,hy⟩ := p.2 t y nt ty
  obtain ⟨nz,hz⟩ := q.2 t z nt tz
  have eq : y = z := by
    apply extSet H
    intro i
    constructor
    · intro h
      obtain ⟨b,_,a,_,m⟩ := (NameProof.unfoldName H U y).mp ny i h
      obtain ⟨s,k,g,l,r⟩ := (hy b a).mp ⟨i,h,m⟩
      obtain ⟨i',h',m'⟩ := (hz b a).mpr ⟨s,k,g,
        ih s (.inr ⟨k,g⟩) (Reduction.childName H nt g).1 b l,(agree _ _).mp r⟩
      exact (pairExists E H _ _).unique m' m ▸ h'
    intro h
    obtain ⟨b,_,a,_,m⟩ := (NameProof.unfoldName H U z).mp nz i h
    obtain ⟨s,k,g,l,r⟩ := (hz b a).mp ⟨i,h,m⟩
    obtain ⟨b',sb,_⟩ := p.1 s
    have eqb := (q.1 s).unique (ih s (.inr ⟨k,g⟩) (Reduction.childName H nt g).1 b' sb) l
    obtain ⟨i',h',m'⟩ := (hy b a).mpr ⟨s,k,g,eqb ▸ sb,(agree _ _).mpr r⟩
    exact (pairExists E H _ _).unique m' m ▸ h'
  exact eq.symm ▸ tz

omit [Nonempty A] in
theorem projectedWitness (proj : Core.Iterations.Projection E P R U V f r)
    (gen : genericOver E U V G) {L M : A → Prop}
    (iff : ∀ a p, graphValue E r a p → (L p ↔ M a)) :
    holds (direct E r G) L ↔ holds G M := by
  constructor
  · rintro ⟨p,⟨a,ha,ap⟩,hp⟩
    exact ⟨a,ha,(iff a p ap).mp hp⟩
  rintro ⟨a,ha,m⟩
  obtain ⟨p,ap⟩ := (proj.res.1.1 a).mp (gen.1.1 a ha)
  exact ⟨p,⟨a,ha,ap⟩,(iff a p ap).mpr m⟩

/-- Translation descends to the quotients by equality in the two filters.
Every member of a translated value is the image of a value in the earlier view. -/
theorem projectedInclusion
    (atomic : Specs.JointFoundations.FND02.MAProjection.atomicProjection.{w})
    (early : TwoStep.Data E C P R) (late : TwoStep.Data E C U V)
    (proj : Core.Iterations.Projection E P R U V f r)
    (tr : translates E P U (graphValue E f) (trName E c f))
    (mid : TwoStep.View E C P R (direct E r G) I v)
    (fin : TwoStep.View E C U V G J w') :
    ∃ j, Inclusion I J j ∧ ∀ x y, isName E P x → trName E c f x y → j (v x) = w' y := by
  have compare (x y a b) (nx : isName E P x) (ny : isName E P y)
      (xa : trName E c f x a) (yb : trName E c f y b) :
      (v x = v y ↔ w' a = w' b) ∧ (I (v x) (v y) ↔ J (w' a) (w' b)) := by
    have na := (tr.2 x a nx xa).1
    have nb := (tr.2 y b ny yb).1
    have t := atomic early.H early.ord late.ord proj early.V.1 late.V.1 tr x y a b nx ny xa yb
    rw [mid.eqIff nx ny,fin.eqIff na nb,mid.memIff nx ny,fin.memIff na nb]
    exact ⟨projectedWitness proj fin.gen (fun s p sp => (t s p sp).1),
      projectedWitness proj fin.gen (fun s p sp => (t s p sp).2.1)⟩
  choose nameOf hn ev using mid.onto
  choose liftName hl using fun a => (tr.1 a).exists
  let j (x : D) := w' (liftName (nameOf x))
  have map (x y) (nx : isName E P x) (xy : trName E c f x y) : j (v x) = w' y :=
    (compare _ _ _ _ (hn (v x)) nx (hl _) xy).1.mp (ev (v x))
  refine ⟨j,⟨?_,?_,?_⟩,map⟩
  · intro x y eq
    exact (ev x).symm.trans (((compare _ _ _ _ (hn x) (hn y) (hl _) (hl _)).1.mpr eq).trans (ev y))
  · intro x y
    have h := (compare _ _ _ _ (hn x) (hn y) (hl _) (hl _)).2
    rw [ev x,ev y] at h
    exact h.symm
  intro x y m
  obtain ⟨n,a⟩ := tr.2 _ _ (hn y) (hl _)
  obtain ⟨p,hp,b,k,rfl⟩ := (fin.eval _ n _).mp m
  obtain ⟨s,q,g,sb,qp⟩ := (a b p).mp k
  refine ⟨v s,?_,map s b (Reduction.childName early.H (hn y) g).1 sb⟩
  exact (ev y) ▸ (mid.eval _ (hn y) _).mpr ⟨q,⟨p,hp,proj.retract q p qp⟩,s,g,rfl⟩

theorem padTop {a b t s : A} (H : modelsZF E) (sub : setIncl E a b)
    (rt : isRestriction E T a t) (rs : isRestriction E T b s) : pad E T a b t s :=
  ⟨nested H sub rs rt,fun _ hb _ _ => (subValue H rs).trans (and_iff_right hb)⟩

theorem checkIsName (H : modelsZF E) (lawsN : laws E N)
    {t x y : A} (top : greatest E P R t) (ck : check E N t x y) : isName E P y :=
  (lawsN.1 _ _).mp (NameProof.checkFacts H lawsN P t P top.1 top.1 x y ck).1

theorem niceEntry {a t n y p : A} (H : modelsZF E) (rt : isRestriction E T a t)
    (hn : nice E N T l a P R X n) (k : graphValue E n y p) :
    ∃ x, E x X ∧ check E N t x y := by
  obtain ⟨_,t',rt',entries,_⟩ := hn
  obtain rfl := (existsRestriction E H T a).unique rt' rt
  obtain ⟨b,hb,m⟩ := k
  obtain ⟨x,y',p',hx,ck,_,_,m'⟩ := entries b hb
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ m m').mp rfl
  exact ⟨x,hx,ck⟩

/-- Restricting the final filter to a through b gives precisely the
inverse image under padding from a to b. -/
theorem nestedBack {a b : A} {K H : Set A} (zf : modelsZF E) (sub : setIncl E a b)
    (ha : ∀ p, p ∈ K ↔ ∃ q ∈ G, isRestriction E q a p)
    (hb : ∀ p, p ∈ H ↔ ∃ q ∈ G, isRestriction E q b p)
    (gen : genericOver E U V H)
    (restr : ∀ x y, graphValue E r x y ↔ E x U ∧ isRestriction E x a y)
    (eq : direct E r H = back E f H) : K = back E f H := by
  rw [← eq]
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨p,hp,rp⟩ := (ha x).mp hx
    obtain ⟨y,ry,_⟩ := existsRestriction _ zf p b
    have hy := (hb y).mpr ⟨p,hp,ry⟩
    exact ⟨y,hy,(restr _ _).mpr ⟨gen.1.1 _ hy,nested zf sub ry rp⟩⟩
  rintro ⟨y,hy,m⟩
  obtain ⟨p,hp,rp⟩ := (hb y).mp hy
  exact (ha x).mpr ⟨p,hp,through zf sub rp ((restr _ _).mp m).2⟩

omit [Nonempty D] in
/-- The final nice name and the scheduled translation of its bounded
restriction have the same value after inclusion. Only check entries
are needed for this comparison. -/
theorem codeAgreement
    (checks : Specs.JointFoundations.FND02.MAProjection.checkProjection.{w})
    (late : TwoStep.Data E C P R) (law : laws E N) (res : Results E C F Q S T)
    {a b M L' B₀ B₁ t s n m m' : A} {H : Set A} {j : D → Z}
    (ha : E a k) (hab : E a b) (sub : setIncl E a b)
    (sa : stage E F a M L' B₀) (sb : stage E F b U V B₁) (sk : stage E F k P R B)
    (rt : isRestriction E T k t) (top : greatest E U V s) (rs : isRestriction E T b s)
    (mid : TwoStep.View E C U V H I v) (fin : TwoStep.View E C P R G J w')
    (restr : ∀ p, p ∈ H ↔ ∃ q ∈ G, isRestriction E q b p)
    (inc : Inclusion I J j)
    (compat : ∀ x y z, check E N t x y → check E N s x z → j (v z) = w' y)
    (hn : nice E N T l k P R X n) (hm : nice E N T l a M L' X m)
    (desc : descent E N T k a X n m)
    (padE : ∀ x y, graphValue E e x y ↔ E x M ∧ E y U ∧ pad E T a b x y)
    (trE : translates E M U (graphValue E e) (trName E c e)) (trm : trName E c e m m') :
    j (v m') = w' n := by
  have zf := late.H
  obtain ⟨pre,h,gh,rh⟩ := res.pre _ _ _ _ sa
  obtain ⟨f',r',proj,padF,restrF,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sa sb (.inl hab)
  have ord := (res.pre _ _ _ _ sb).1
  obtain ⟨c',tr⟩ := Iterations.projection.{w}
  have tf := (tr _ zf _ _ _ _ _ _ pre ord proj).2
  have tm := sameTranslation zf trE tf (fun x y => (padE x y).trans (padF x y).symm) m hm.1 m' trm
  obtain ⟨nm',entries⟩ := tf.2 _ _ hm.1 tm
  have checkF := checks zf pre ord proj tf law h s gh top
    ((padF _ _).mpr ⟨gh.1,top.1,padTop zf sub rh rs⟩)
  obtain ⟨K,_,ka,hit⟩ := MACodes.readDescent zf res ha sa sk fin.gen hn desc rt rh
  have backEq := nestedBack zf sub ka restr mid.gen restrF (pres.2.2 _ mid.gen).2
  apply viewExt late fin
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := inc.lift hy
    obtain ⟨p,hp,x,kx,rfl⟩ := (mid.eval _ nm' _).mp hz
    obtain ⟨b',q,mq,trb,fp⟩ := (entries x p).mp kx
    obtain ⟨a',ha',cb⟩ := niceEntry zf rh hm mq
    obtain ⟨d',cd,_⟩ := (law.2.2.1 t).1 a'
    have qk : q ∈ K := by rw [backEq]; exact ⟨p,hp,fp⟩
    obtain ⟨p',hp',np'⟩ := (hit _ _ _ ha' cd cb).mpr ⟨q,qk,mq⟩
    exact (fin.eval _ hn.1 _).mpr ⟨p',hp',d',np',(compat _ _ _ cd ((checkF _ _ cb x).mp trb)).symm⟩
  intro hy
  obtain ⟨p,hp,x,kx,rfl⟩ := (fin.eval _ hn.1 _).mp hy
  obtain ⟨a',ha',cx⟩ := niceEntry zf rt hn kx
  obtain ⟨b',cb,_⟩ := (law.2.2.1 h).1 a'
  obtain ⟨q,qk,mq⟩ := (hit _ _ _ ha' cx cb).mp ⟨p,hp,kx⟩
  rw [backEq] at qk
  obtain ⟨p',hp',fp⟩ := qk
  obtain ⟨d',cd,_⟩ := (law.2.2.1 s).1 a'
  rw [← compat _ _ _ cx cd,inc.mem]
  exact (mid.eval _ nm' _).mpr ⟨p',hp',d',(entries d' p').mpr
    ⟨b',q,mq,(checkF _ _ cb d').mpr cd,fp⟩,rfl⟩

omit [Nonempty D] [Nonempty Z] in
/-- A represented generic still meets the dense sets from the smaller
model, and its filter properties transfer to the larger one. -/
theorem Inclusion.filterImage {j : D → Z} (inc : Inclusion I J j)
    {p s : D} {H : Set D} (gen : genericOver I p s H)
    {L : Z} (sub : setIncl J L (j p)) (mem : ∀ x, J (j x) L ↔ x ∈ H) :
    isFilter J (j p) (j s) L ∧ ∀ d, dense I p s d → ∃ y, J y L ∧ J y (j d) := by
  refine ⟨⟨sub,?_,?_,?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := gen.1.2.1
    exact ⟨j x,(mem x).mpr hx⟩
  · intro x hx y hy xy
    obtain ⟨a,_,rfl⟩ := inc.lift (sub _ hx)
    obtain ⟨b,hb,rfl⟩ := inc.lift hy
    exact (mem b).mpr (gen.1.2.2.1 a ((mem a).mp hx) b hb (inc.reflect xy))
  · intro x hx y hy
    obtain ⟨a,_,rfl⟩ := inc.lift (sub _ hx)
    obtain ⟨b,_,rfl⟩ := inc.lift (sub _ hy)
    obtain ⟨c,hc,ca,cb⟩ := gen.1.2.2.2 a ((mem a).mp hx) b ((mem b).mp hy)
    exact ⟨j c,(mem c).mpr hc,inc.up ca,inc.up cb⟩
  intro d hd
  obtain ⟨x,hx,xd⟩ := gen.2 d hd
  exact ⟨j x,(mem x).mpr hx,(inc.mem x d).mpr xd⟩

open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Evaluate the name of the second coordinates and take their upward
closure by Separation in the final view. -/
theorem viewSecond {j : D → Z} {q s t A' R' n : A} {K : Set A}
    (early : TwoStep.Data E C P R) (zf : modelsZF J)
    (fac : Core.TwoStep.Factor E C P R q s t)
    (it : Core.TwoStep.Iteration E C P R q s B A' R')
    (mid : TwoStep.View E C P R (direct E r G) I v)
    (fin : TwoStep.View E C U V G J w') (inc : Inclusion I J j)
    (tr : translates E P U (graphValue E f) (trName E c f))
    (map : ∀ x y, isName E P x → trName E c f x y → j (v x) = w' y)
    (nn : isName E U n) (gen : genericOver E A' R' K)
    (fst : Core.TwoStep.first E P R A' K = direct E r G)
    (hits : ∀ y, (∃ p ∈ G, graphValue E n y p) ↔
      ∃ a ∈ K, ∃ p x, kuratowski E p x a ∧ trName E c f x y) :
    ∃ L, isFilter J (j (v q)) (j (v s)) L ∧
      ∀ d, dense I (v q) (v s) d → ∃ y, J y L ∧ J y (j d) := by
  have second := mid.secondGeneric early fac it gen fst.symm
  have eq {a p x y} (ak : a ∈ K) (pair : kuratowski E p x a) (xy : trName E c f x y) :=
    map x y (it.names x (early.info it (gen.1.1 a ak) pair).2.1) xy
  obtain ⟨L,hL⟩ := cut zf (j (v q))
    (fun y => ∃ z, J z (w' n) ∧ stronger J (j (v s)) z y)
    (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![w' n,j (v s)] (by
      intro y
      let _ := interpret J
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,
        Option.elim,stronger]
      rfl)
  refine ⟨L,inc.filterImage second (fun _ h => ((hL _).mp h).1) ?_⟩
  intro x
  rw [hL,inc.mem]
  constructor
  · rintro ⟨hx,z,hz,zx⟩
    obtain ⟨p,hp,y,yp,rfl⟩ := (fin.eval n nn _).mp hz
    obtain ⟨a,ak,b,u,pair,uy⟩ := (hits y).mp ⟨p,hp,yp⟩
    rw [← eq ak pair uy] at zx
    exact ⟨hx,a,ak,b,u,pair,inc.reflect zx⟩
  rintro ⟨hx,a,ak,b,u,pair,ux⟩
  obtain ⟨y,uy,_⟩ := tr.1 u
  obtain ⟨p,hp,yp⟩ := (hits y).mpr ⟨a,ak,b,u,pair,uy⟩
  exact ⟨hx,j (v u),(fin.eval n nn _).mpr ⟨p,hp,y,yp,(eq ak pair uy).symm⟩,inc.up ux⟩

theorem viewBranch {H : Set A} {t q s m cl cz cu : A} (view : TwoStep.View E C P R H I v)
    (correct : Specs.JointFoundations.FND02.MAIteration.correct.{w} φ)
    (top : greatest E P R t)
    (nm : isName E P m) (nl : isName E P cl) (nz : isName E P cz) (nu : isName E P cu)
    (nq : isName E P q) (ns : isName E P s)
    (force : forces E C P R Set.univ ![m,cl,cz,cu,q,s] (parse φ) Fin.elim0 t) :
    branch I ![v m,v cl,v cz,v cu,v q,v s] := by
  have truthBranch := view.sound ![m,cl,cz,cu,q,s] Fin.elim0 (by
    intro i
    fin_cases i
    · exact nm
    · exact nl
    · exact nz
    · exact nu
    · exact nq
    · exact ns) (fun i => Fin.elim0 i) (parse φ)
  rw [parseCorrect,show v ∘ ![m,cl,cz,cu,q,s] = ![v m,v cl,v cz,v cu,v q,v s] by
    funext i; fin_cases i <;> rfl,
    show v ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 by funext i; exact Fin.elim0 i] at truthBranch
  obtain ⟨p,hp⟩ := view.gen.1.2.1
  have ht := view.gen.1.2.2.1 p hp t top.1 (top.2 _ (view.gen.1.1 _ hp))
  exact (correct I _).mp (truthBranch.mpr ⟨t,ht,force⟩)

/-- The recovered problem was already valid at its scheduled stage.
Hence the branch cannot be the default and the second generic solves
the entire coded family. -/
theorem Inclusion.projectedSolution {j : D → Z} (inc : Inclusion I J j)
    (H : modelsZF I) (ac : satisfies I choiceAx default) (K : modelsZF J)
    {o l z u n q s : D} {P R d : Z}
    (ho : Omega.leastInductive I o) (hl : isSuccessorCardinal I o l)
    (wo : Omega.leastInductive J (j o)) (wl : isSuccessorCardinal J (j o) (j l))
    (ne : z ≠ u) (prob : indexed J (j l) (j z) P R d)
    (code : ∀ t, J t (j n) ↔ encoded J (j z) (j u) P R d t)
    (choice : branch I ![n,l,z,u,q,s])
    (filter : ∃ L, isFilter J (j q) (j s) L ∧
      ∀ b, dense I q s b → ∃ y, J y L ∧ J y (j b)) :
    ∃ L, solves J P R d L := by
  obtain ⟨Q,S,d',rfl,rfl,rfl⟩ := inc.recover H K ne prob code
  obtain ⟨good,rfl,rfl⟩ := inc.branchChoice H ac K ho hl wo wl ne prob code choice
  obtain ⟨L,fl,meet⟩ := filter
  refine ⟨L,fl,?_⟩
  intro x b g
  obtain ⟨i,b',ib,rfl,rfl⟩ := inc.down g
  exact meet b' (good.2.2.2.2 i b' ib)

set_option maxHeartbeats 600000 in
theorem solveCaptured [Countable A]
    (atomic : Specs.JointFoundations.FND02.MAProjection.atomicProjection.{w})
    (checks : Specs.JointFoundations.FND02.MAProjection.checkProjection.{w})
    (generators : Specs.JointFoundations.FND02.MASecondNames.generators_type.{w})
    (g : Ground E C N o l k) (correct : Specs.JointFoundations.FND02.MAIteration.correct.{w} φ)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F) (cc : allCcc E F)
    (sk : stage E F k P R B) (late : TwoStep.Data E C P R)
    {t : A} (top : greatest E P R t) (rt : isRestriction E T k t)
    (fin : TwoStep.View E C P R G J w') (zf : modelsZF J)
    {j₀ : A → Z} (ev : ∀ x y, check E N t x y → w' y = j₀ x)
    (wo : Omega.leastInductive J (j₀ o)) (wl : isSuccessorCardinal J (j₀ o) (j₀ l))
    {a B₀ n m : A} (ha : E a k) (sa : stage E F a U V B₀)
    (hn : nice E N T l k P R X n) (hm : nice E N T l a U V X m)
    (desc : descent E N T k a X n m)
    {Y W d' : Z} (prob : indexed J (j₀ l) (j₀ z) Y W d')
    (code : ∀ x, J x (w' n) ↔ encoded J (j₀ z) (j₀ u) Y W d' x) :
    ∃ L, solves J Y W d' L := by
  obtain ⟨_,b,_,P',R',B',s,q,d,_,bk,ab,_,_,_,sb,gs,rs,hq,hd,
    e,c,m',cl,cz,cu,padE,trE,trm,hl,hz,hu,force⟩ := locate g h ha sa hm
  have res := diagram g h
  have pre := (res.pre _ _ _ _ sb).1
  have early : TwoStep.Data E C P' R' := ⟨g.zf,g.ac,pre,g.valid P' R' pre⟩
  obtain ⟨topName,ht⟩ := (h.system.2.1.2.2.1.1 b).mp bk
  have fac := h.system.2.2.2.1 _ _ _ _ _ _ _ sb hq hd ht pre ⟨s,gs⟩
  -- Form the intermediate extension by the actual restriction of this generic.
  obtain ⟨f',r',proj,padF,restrF,_,pres⟩ := res.project _ _ _ _ _ _ _ _ sb sk (.inl bk)
  obtain ⟨c',tr⟩ := Iterations.projection.{w}
  have tf := (tr _ g.zf _ _ _ _ _ _ pre late.ord proj).2
  obtain ⟨D,ne,I,v,mid⟩ := quotientView early (pres.2.2 G fin.gen).1 fac.carrier
  obtain ⟨i,gi,ei⟩ := viewGround early mid g.names gs
  obtain ⟨j,inc,map⟩ := projectedInclusion atomic early late proj tf mid fin
  have cf := checks g.zf pre late.ord proj tf g.names s t gs top
    ((padF _ _).mpr ⟨gs.1,top.1,padTop g.zf (h.system.1.1 b bk) rs rt⟩)
  have compat (x y z) (cy : check E N t x y) (cz : check E N s x z) : j (v z) = w' y :=
    map _ _ (checkIsName g.zf g.names gs cz) ((cf _ _ cz y).mpr cy)
  have agree (x) : j (i x) = j₀ x := by
    obtain ⟨y,cy,_⟩ := (g.names.2.2.1 t).1 x
    obtain ⟨z,cz,_⟩ := (g.names.2.2.1 s).1 x
    rw [← ei _ _ cz,compat _ _ _ cy cz,ev _ _ cy]
  have restr (x) : x ∈ direct E r' G ↔ ∃ p ∈ G, isRestriction E p b x :=
    ⟨fun ⟨p,hp,rp⟩ => ⟨p,hp,((restrF _ _).mp rp).2⟩,
      fun ⟨p,hp,rp⟩ => ⟨p,hp,(restrF _ _).mpr ⟨fin.gen.1.1 p hp,rp⟩⟩⟩
  have en := codeAgreement checks late g.names res ha ab ((ordMember h.system.1 bk).1 a ab)
    sa sb sk rt gs rs mid fin restr inc compat hn hm desc padE trE trm
  have br := viewBranch mid correct gs (trE.2 _ _ hm.1 trm).1
    (checkIsName g.zf g.names gs hl) (checkIsName g.zf g.names gs hz)
    (checkIsName g.zf g.names gs hu) fac.carrier fac.order force
  rw [ei _ _ hl,ei _ _ hz,ei _ _ hu] at br
  -- The generic for the two-step stage gives a set in the final extension.
  obtain ⟨b',bk',next⟩ := nextIndex g bk
  obtain ⟨A',R'',n',it,nn,project⟩ := generators E g.zf g.ac C g.valid k Q S T F
    h.system.1 h.system.2.1 h.system.2.2.1 h.system.2.2.2.1 res
    b b' P' R' B' P R B q d bk next (.inl bk') sb sk hq hd f' r' proj padF restrF c' tf
  obtain ⟨K,gK,fst,hits⟩ := project G fin.gen
  have filter := viewSecond early zf fac it mid fin inc tf map nn gK fst hits
  have zfm := viewZF early mid g.names gs
  have acm := viewChoice early mid g.names gs
  obtain ⟨om,lm⟩ := viewFirst early mid g.names gs (cc _ _ _ _ sb) gi ei g.omega g.first
  have diff : i z ≠ i u := gi.inj.ne fun e =>
    h.zero z ((congrArg (E z) e).mpr ((h.one z).mpr (.inr rfl)))
  refine inc.projectedSolution zfm acm zf om lm ?_ ?_ diff ?_ ?_ br filter
  · rwa [agree]
  · rwa [agree,agree]
  · rwa [agree,agree]
  · rwa [en,agree,agree]

/-- Reduce an arbitrary problem in the final view, code it by a subset
of the ground product, and solve it at its scheduled stage. -/
theorem viewMA [Countable A]
    (preserve : Specs.JointFoundations.FND02.MAIteration.preservation_type.{w})
    (atomic : Specs.JointFoundations.FND02.MAProjection.atomicProjection.{w})
    (checks : Specs.JointFoundations.FND02.MAProjection.checkProjection.{w})
    (generators : Specs.JointFoundations.FND02.MASecondNames.generators_type.{w})
    (g : Ground E C N o l k) (correct : Specs.JointFoundations.FND02.MAIteration.correct.{w} φ)
    (h : Construction E C N φ o l k f r z u X Ls Q S T F)
    (sk : stage E F k P R B) (data : TwoStep.Data E C P R)
    {t y : A} (top : greatest E P R t) (rt : isRestriction E T k t)
    (cy : check E N t l y) (fin : TwoStep.View E C P R G J w') :
    MAAt J (w' y) := by
  have cc := preserve E C N o l k g Q S T F h.system h.forced
  have zf := viewZF data fin g.names top
  have ac := viewChoice data fin g.names top
  obtain ⟨j,inc,ev⟩ := viewGround data fin g.names top
  obtain ⟨wo,wl⟩ := viewFirst data fin g.names top (cc _ _ _ _ sk) inc ev g.omega g.first
  have hz := inc.void h.zero
  rw [ev _ _ cy]
  apply (Reduction.equivalence J zf ac _ _ _ wo wl hz).mpr
  intro Y W d' prob
  obtain ⟨A',T',ha,ht,_,encode⟩ := Reduction.coding J zf ac _ _ _ _ wo wl hz (inc.next h.one)
  obtain ⟨a₀,hA,hX,_⟩ := h.codes
  obtain rfl := (existsProduct J zf _ _).unique (inc.product g.zf zf hA) ha
  obtain rfl := (existsProduct J zf _ _).unique (inc.product g.zf zf hX) ht
  obtain ⟨b,small,code,_⟩ := encode Y W d' prob
  obtain ⟨x,cx,_⟩ := (g.names.2.2.1 t).1 X
  have sub : setIncl J b (w' x) := by rw [ev _ _ cx]; exact small
  obtain ⟨n,a,U,V,B₀,m,hn,rfl,ak,sa,hm,desc,_⟩ := viewCapture preserve g h sk fin top rt cx sub
  exact solveCaptured atomic checks generators g correct h cc sk data top rt fin zf ev wo wl
    ak sa hn hm desc prob code
end ProjectedViews

/-- The countable test for the fixed formula is discharged in all quotient
views. Transfer removes the external countability restriction. -/
theorem ground_conditional :
    Specs.JointFoundations.FND02.MACountableTransfer.transfer_type.{w} →
    Specs.JointFoundations.FND02.MAIteration.preservation_type.{w} →
    Specs.JointFoundations.FND02.MAProjection.atomicProjection.{w} →
    Specs.JointFoundations.FND02.MAProjection.checkProjection.{w} →
    Specs.JointFoundations.FND02.MASecondNames.generators_type.{w} →
    Specs.JointFoundations.FND02.MAForcing.ground_type.{w} := by
  intro transfer preserve atomic checks generators
  refine ⟨axiomF 0,axiomReal,transfer (axiomF 0) axiomReal ?_⟩
  intro A _ _ E C N o l k g φ correct f r z u X Ls Q S T F h P R B sk
  obtain ⟨pre,t,top,rt⟩ := (diagram g h).pre _ _ _ _ sk
  have data : TwoStep.Data E C P R := ⟨g.zf,g.ac,pre,g.valid _ _ pre⟩
  obtain ⟨c,ck,_⟩ := (g.names.2.2.1 t).1 l
  refine ⟨t,c,top,rt,ck,(abstractTest data top (checkIsName g.zf g.names top ck)).mpr ?_⟩
  intro G D _ J v view
  exact viewMA preserve atomic checks generators g correct h sk data top rt ck view

end JointFoundations.FND02.MAForcing

universe v8_closure_a50bcb25cc851000_u0
theorem _root_.«JointFoundations».«FND02».«MAForcing».«actual» : _root_.«Specs».«JointFoundations».«FND02».«MAForcing».«actual_type».{v8_closure_a50bcb25cc851000_u0} :=
  @_root_.«JointFoundations».«FND02».«MAForcing».«actual_conditional».{v8_closure_a50bcb25cc851000_u0} (@_root_.«JointFoundations».«FND02».«MAIteration».«preservation».{(v8_closure_a50bcb25cc851000_u0 + 1)}) (@_root_.«JointFoundations».«FND02».«MAIteration».«actual».{v8_closure_a50bcb25cc851000_u0})
theorem _root_.«JointFoundations».«FND02».«MAForcing».«ground» : _root_.«Specs».«JointFoundations».«FND02».«MAForcing».«ground_type».{v8_closure_a50bcb25cc851000_u0} :=
  @_root_.«JointFoundations».«FND02».«MAForcing».«ground_conditional».{v8_closure_a50bcb25cc851000_u0} (@_root_.«JointFoundations».«FND02».«MACountableTransfer».«transfer».{v8_closure_a50bcb25cc851000_u0}) (@_root_.«JointFoundations».«FND02».«MAIteration».«preservation».{v8_closure_a50bcb25cc851000_u0}) (@_root_.«JointFoundations».«FND02».«MAProjection».«atomicProjection».{v8_closure_a50bcb25cc851000_u0}) (@_root_.«JointFoundations».«FND02».«MAProjection».«checkProjection».{v8_closure_a50bcb25cc851000_u0}) (@_root_.«JointFoundations».«FND02».«MASecondNames».«generators».{v8_closure_a50bcb25cc851000_u0})
theorem _root_.«JointFoundations».«FND02».«MAForcing».«localTests» : _root_.«Specs».«JointFoundations».«FND02».«MAForcing».«local_type».{v8_closure_a50bcb25cc851000_u0} :=
  @_root_.«JointFoundations».«FND02».«MAForcing».«localTests_conditional».{v8_closure_a50bcb25cc851000_u0}
