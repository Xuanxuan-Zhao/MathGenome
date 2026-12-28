import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Martin
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Generics
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Forcing Core.Collapse
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realEval realGraph nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf graphOf dcReal realPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private rangeInj higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {P R F o f t r h x y a b : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

private def entry (g n x : α) :=
  exist (Core.eval (some g) (some n) v0 ⊓ Core.pair (some n) (some x) v0)

private def Entry (E : M → M → Prop) (g n x : M) :=
  ∃ p, graphValue E g n p ∧ kuratowski E n x p

private theorem entryReal (g n x : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (entry g n x) s ↔ Entry E (s g) (s n) (s x) := by
  let _ := interpret E
  simp only [entry,existClause,Formula.realize_inf,realEval,realPair,Option.elim,Entry]

private theorem downPath (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (pr : isPreorder E P R)
    (ds : ∀ D, E D F → dense E P R D)
    (inj : ∀ D D' i, graphValue E f D i → graphValue E f D' i → D = D')
    (dom : graphOn E f F) :
    ∃ g, graphOn E g o ∧ ∀ n, E n o → ∃ x, Entry E g n x ∧ E x P ∧
      (∀ D, graphValue E f D n → E x D) ∧
      ∀ i, E i n → ∀ y, Entry E g i y → stronger E R x y := by
  let good (n x : M) := ∀ D, graphValue E f D n → E x D
  have gs (n x) : instanceRel E
      (univ ((Core.eval (↑₃ 0) v0 v2).imp (Core.mem v1 v0)) :
        Form (Option (Option (Fin 1)))) (fun _ => f) n x ↔ good n x := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,Formula.realize_imp,memReal,realEval,
      Option.elim,good]
  obtain ⟨X,hX,val⟩ := relationOf H o P good _ _ gs
  have choose (n x) (hx : E x P) : ∃ y, E y P ∧ good n y ∧ stronger E R y x := by
    by_cases h : ∃ D, graphValue E f D n
    · obtain ⟨D,hD⟩ := h
      have d := ds D ((dom.1.1 D).mpr ⟨n,hD⟩)
      obtain ⟨y,hy,l⟩ := d.2 x hx
      exact ⟨y,d.1 y hy,fun B hb => inj D B n hD hb ▸ hy,l⟩
    · exact ⟨x,hx,fun D hD => (h ⟨D,hD⟩).elim,pr.2.2.1 x hx⟩
  let step (p q : M) := ∃ i x j y, kuratowski E i x p ∧ kuratowski E j y q ∧
    nextSet E i j ∧ stronger E R y x
  have ss (p q) : instanceRel E
      (exist (exist (exist (exist (Core.pair v3 v2 v5 ⊓ (Core.pair v1 v0 v4 ⊓
        (Core.successor v3 v1 ⊓ Core.eval (↑₆ 0) v0 v2)))))) :
        Form (Option (Option (Fin 1)))) (fun _ => R) p q ↔ step p q := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,Core.successor,existClause,univClause,
      Formula.realize_iff,Formula.realize_sup,Formula.realize_inf,memReal,eqReal,realEval,
      realPair,Option.elim,step,nextSet,stronger]
  obtain ⟨S,hS,sv⟩ := relationOf H X X step _ _ ss
  have ser (p) (hp : E p X) : ∃ q, E q X ∧ graphValue E S p q := by
    obtain ⟨i,hi,x,hx,k⟩ := hX p hp
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    obtain ⟨y,hy,g,l⟩ := choose j x hx
    obtain ⟨q,hq,u⟩ := (val j y).mpr ⟨hj,hy,g⟩
    exact ⟨q,hq,(sv p q).mpr ⟨hp,hq,i,x,j,y,k,u,s,l⟩⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨b,hb⟩ := pr.1
  obtain ⟨c,hc,gc,_⟩ := choose z b hb
  obtain ⟨a,ha,pa⟩ := (val z c).mpr ⟨hz,hc,gc⟩
  obtain ⟨g,hg,⟨u,_,vu,fu⟩,steps⟩ := dcReal.mp (acImpliesDC E H ac) o ho X S
    ⟨⟨a,ha⟩,hS,ser⟩ a ha
  rw [voidEq H vu vz] at fu
  let A (n : M) := ∃ x, Entry E g n x ∧ ∀ i, E i n → ∀ y, Entry E g i y → stronger E R x y
  have spec (n) : satisfies E
      (exist (entry (↑₂ 0) v1 v0 ⊓ Core.ball v1 (univ ((entry (↑₄ 0) v1 v0).imp
        (Core.eval (↑₄ 1) v2 v0)))) : Form (Option (Fin 2)))
      (fun i => i.elim n ![g,R]) ↔ A n := by
    let _ := interpret E
    simp only [Core.satisfies,Core.ball,existClause,univClause,Formula.realize_inf,
      Formula.realize_imp,entryReal,memReal,realEval,Option.elim,A,stronger]
    rfl
  have all := indBy H ho A _ _ spec (by
    intro i vi
    rw [voidEq H vi vz]
    exact ⟨c,⟨a,fu,pa⟩,fun j hj => (vz j hj).elim⟩) (by
    rintro n m hn s ⟨x,⟨p,fp,k⟩,prev⟩
    obtain ⟨l,_,sl,d,hd,q,_,fd,fq,v⟩ := steps n hn
    rw [← nextEq H s sl] at fq
    obtain ⟨i,w,j,y,kd,kq,sj,le⟩ := ((sv d q).mp v).2.2
    rw [(hg.1.2 n hn).unique fd fp] at kd hd
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k kd).mp rfl
    rw [← nextEq H s sj] at kq
    refine ⟨y,⟨q,fq,kq⟩,?_⟩
    rintro i hi t ⟨e,fe,ke⟩
    rcases (s i).mp hi with lt|rfl
    · obtain ⟨_,_,_,_,he,_,_,ff,_⟩ := steps i ((omegaOrder E H o ho).1 _ hn _ lt)
      rw [(hg.1.2 i ((omegaOrder E H o ho).1 _ hn _ lt)).unique ff fe] at he
      exact pr.2.2.2 y _ t ((val m y).mp ⟨q,((sv d q).mp v).2.1,kq⟩).2.1
        ((val _ _).mp ⟨p,hd,k⟩).2.1 ((val _ _).mp ⟨e,he,ke⟩).2.1 le (prev i lt t ⟨e,fe,ke⟩)
    · rw [(hg.1.2 _ hn).unique fe fp] at ke
      rw [((pairEquality E H _ _ _ _ _ _ ke k).mp rfl).2]
      exact le)
  refine ⟨g,hg,fun n hn => ?_⟩
  obtain ⟨x,⟨p,fp,k⟩,prev⟩ := all n hn
  obtain ⟨_,_,_,d,hd,_,_,fd,_⟩ := steps n hn
  rw [(hg.1.2 n hn).unique fd fp] at hd
  have h := (val n x).mp ⟨p,hd,k⟩
  exact ⟨x,⟨p,fp,k⟩,h.2.1,h.2.2,prev⟩

theorem countableMA : Specs.JointFoundations.FND02.countableMA_type.{w} := by
  intro M _ E H ac o ho
  refine ⟨(sizeRealize E ![o] 0 0).2.2.1.mpr (omegaInitial H ac ho),?_⟩
  rintro P R one pos _ F ds ⟨f,hf,into,inj⟩
  have pr := pos.1.1
  obtain ⟨g,hg,path⟩ := downPath H ac ho pr ds inj hf
  have uniq {n x y} (hn : E n o) (u : Entry E g n x) (v : Entry E g n y) : x = y := by
    obtain ⟨p,hp,k⟩ := u
    obtain ⟨q,hq,l⟩ := v
    rw [(hg.1.2 n hn).unique hq hp] at l
    exact ((pairEquality E H _ _ _ _ _ _ k l).mp rfl).2
  let U (p : M) := ∃ n, E n o ∧ ∃ x, Entry E g n x ∧ stronger E R x p
  have us (p) : satisfies E
      (Core.bex (some 0) (exist (entry (↑₃ 1) v1 v0 ⊓ Core.eval (↑₃ 2) v0 v2)) :
        Form (Option (Fin 3))) (fun i => i.elim p ![o,g,R]) ↔ U p := by
    let _ := interpret E
    simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,entryReal,
      memReal,realEval,Option.elim,U,stronger]
    rfl
  obtain ⟨G,hG⟩ := cut H P U _ _ us
  have memG {n x} (hn : E n o) (e : Entry E g n x) : E x G := by
    obtain ⟨y,ey,hy,_⟩ := path n hn
    rw [uniq hn e ey]
    exact (hG y).mpr ⟨hy,n,hn,y,ey,pr.2.2.1 y hy⟩
  have sub : incl E G P := fun p hp => ((hG p).mp hp).1
  have trans := pr.2.2.2
  have lower {n m x y} (hn : E n o) (e : Entry E g n x) (d : Entry E g m y)
      (lt : E m n) : stronger E R x y := by
    obtain ⟨z,ez,_,_,l⟩ := path n hn
    rw [uniq hn e ez]
    exact l m lt y d
  refine ⟨G,⟨sub,?_,?_,?_⟩,?_⟩
  · obtain ⟨z,hz,_⟩ := ho.1.1
    obtain ⟨x,e,_⟩ := path z hz
    exact ⟨x,memG hz e⟩
  · intro p hp q hq l
    obtain ⟨a,n,hn,x,e,k⟩ := (hG p).mp hp
    exact (hG q).mpr ⟨hq,n,hn,x,e,trans x p q (sub x (memG hn e)) a hq k l⟩
  · intro p hp q hq
    obtain ⟨a,n,hn,x,e,k⟩ := (hG p).mp hp
    obtain ⟨b,m,hm,y,d,l⟩ := (hG q).mp hq
    have gx := memG hn e
    have gy := memG hm d
    rcases (omegaOrder E H o ho).2 n hn |>.2.2.2.1 m hm with lt|rfl|lt
    · exact ⟨x,gx,k,trans x y q (sub x gx) (sub y gy) b (lower hn e d lt) l⟩
    · exact ⟨x,gx,k,by rwa [uniq hn e d]⟩
    · exact ⟨y,gy,trans y x p (sub y gy) (sub x gx) a (lower hm d e lt) k,l⟩
  · intro D hd
    obtain ⟨n,v⟩ := (hf.1.1 D).mp hd
    obtain ⟨x,e,_,good,_⟩ := path n (into D n v)
    exact ⟨x,memG (into D n v) e,good D v⟩

private def WO (E : M → M → Prop) (p r : M) :=
  Recursion.minimalProperty E p r ∧
  (∀ x, E x p → ¬ graphValue E r x x) ∧
  (∀ x, E x p → ∀ y, E y p → x = y ∨ graphValue E r x y ∨ graphValue E r y x) ∧
  ∀ x, E x p → ∀ y, E y p → ∀ z, E z p →
    graphValue E r x y → graphValue E r y z → graphValue E r x z

private def Tree (E : M → M → Prop) (t r : M) :=
  (∀ x, E x t → ¬ graphValue E r x x) ∧
  (∀ x, E x t → ∀ y, E y t → ∀ z, E z t →
    graphValue E r x y → graphValue E r y z → graphValue E r x z) ∧
  ∀ x, E x t → ∃ p, Recursion.predecessors E t r x p ∧ WO E p r

private theorem treeReal (ht : satisfies E (Core.isTree (0 : Fin 2) 1) ![t,r]) :
    Tree E t r := by
  let _ := interpret E
  simp only [Core.satisfies,Core.isTree,Core.treeOrder,Core.treePredecessors,
    Core.strictWellOrderOn,Core.wellFoundedOn,Core.graphRel,Core.relAt,Core.empty,Core.subset,
    Core.ball,Core.bex,univClause,existClause,Formula.realize_imp,Formula.realize_relabel,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_not,Formula.realize_iff,
    memReal,eqReal,realEval,Function.comp_def,Option.elim,not_forall,Classical.not_not,
    and_assoc,or_assoc,and_imp] at ht
  exact ⟨ht.2.1,ht.2.2.1,fun x hx => by
    obtain ⟨p,_,hp,w⟩ := ht.2.2.2 x hx
    exact ⟨p,hp,w⟩⟩

private def Level (E : M → M → Prop) (t r x a : M) :=
  isOrdSet E a ∧ E x t ∧ ∃ p, Recursion.predecessors E t r x p ∧ ∃ f, setIso E p r a f

private theorem levelReal (t r x a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.nodeLevel t r x a) s ↔
      Level E (s t) (s r) (s x) (s a) := by
  let _ := interpret E
  simp only [Core.nodeLevel,Core.treePredecessors,Core.relIso,Core.bijectionOn,Core.graphRel,
    Core.memRel,Core.relAt,Core.ball,Core.bex,univClause,existClause,Formula.realize_imp,
    Formula.realize_relabel,Formula.realize_inf,Formula.realize_iff,memReal,eqReal,realEval,
    realGraph,Hartogs.ro,Function.comp_def,Option.elim,and_assoc,Level]
  apply and_congr_right
  intro ord
  constructor
  · rintro ⟨p,hx,hp,f,g,ran,inj,rel⟩
    have dom {x y} (v : graphValue E f x y) := (g.1.1 x).mpr ⟨y,v⟩
    have into {x y} (v : graphValue E f x y) := (ran y).mpr ⟨x,dom v,v⟩
    exact ⟨hx,p,hp,f,g,ord.1,fun _ _ v => dom v,g.1.2,
      fun z => (ran z).trans (exists_congr fun _ => ⟨And.right,fun v => ⟨dom v,v⟩⟩),
      fun x y z v w => inj z (into v) x (dom v) y (dom w) ⟨v,w⟩,
      fun x y a b v w => rel x (dom v) y (dom w) a (into v) b (into w) ⟨v,w⟩⟩
  · rintro ⟨hx,p,hp,f,g,_,dom,_,ran,inj,rel⟩
    exact ⟨p,hx,hp,f,g,fun z => (ran z).trans (exists_congr fun x =>
      ⟨fun v => ⟨dom x z v,v⟩,And.right⟩),
      fun z _ x _ y _ v => inj x y z v.1 v.2,
      fun x _ y _ a _ b _ v => rel x y a b v.1 v.2⟩

private theorem uniqueLevel (H : modelsZF E) (T : Tree E t r) (hx : E x t) :
    ∃! a, Level E t r x a := by
  obtain ⟨p,hp,w⟩ := T.2.2 x hx
  obtain ⟨a,f,oa,i,u⟩ := ordinalOrderType E H p r w.1 w.2.1 w.2.2.1 w.2.2.2
  refine ⟨a,⟨oa,hx,p,hp,f,i⟩,?_⟩
  rintro b ⟨ob,_,q,hq,g,j⟩
  have e : q = p := extSet H fun y => (hq y).trans (hp y).symm
  subst q
  exact (u b g ob j).1

-- Restrict the predecessor isomorphism at a node in its domain.
private theorem belowLevel (H : modelsZF E) (T : Tree E t r)
    (l : Level E t r x a) :
    (∀ y, E y t → graphValue E r y x → ∃ b, E b a ∧ Level E t r y b) ∧
    (∀ b, E b a → ∃ y, graphValue E r y x ∧ Level E t r y b) := by
  obtain ⟨oa,hx,p,hp,f,g,_,dom,fn,ran,inj,rel⟩ := l
  have lower {y b} (v : graphValue E f y b) : Level E t r y b := by
    have hb := (ran b).mpr ⟨y,v⟩
    have ob := ordMember oa hb
    obtain ⟨hy,yx⟩ := (hp y).mp (dom y b v)
    obtain ⟨q,hq,_⟩ := T.2.2 y hy
    have sub (z) (hz : E z q) : E z p := by
      obtain ⟨zt,zy⟩ := (hq z).mp hz
      exact (hp z).mpr ⟨zt,T.2.1 z zt y hy x hx zy yx⟩
    have spec (z c) : instanceRel E (Core.eval (↑₂ 0) v1 v0 :
        Form (Option (Option (Fin 1)))) (fun _ => f) z c ↔ graphValue E f z c :=
      realEval _ _ _ _
    obtain ⟨d,gd,e⟩ := graphOf H q _ _ _ spec (fun z hz => fn z (sub z hz))
    refine ⟨ob,hy,q,hq,d,gd,ob.1,fun z c u => ((e z c).mp u).1,gd.1.2,?_,?_,?_⟩
    · intro c
      constructor
      · intro hc
        obtain ⟨z,w⟩ := (ran c).mp (oa.1 b hb c hc)
        exact ⟨z,(e z c).mpr ⟨(hq z).mpr ⟨((hp z).mp (dom z c w)).1,
          (rel z y c b w v).mpr hc⟩,w⟩⟩
      · rintro ⟨z,w⟩
        obtain ⟨hz,u⟩ := (e z c).mp w
        exact (rel z y c b u v).mp ((hq z).mp hz).2
    · exact fun z w c l m => inj z w c ((e z c).mp l).2 ((e w c).mp m).2
    · exact fun z w c d l m => rel z w c d ((e z c).mp l).2 ((e w d).mp m).2
  constructor
  · intro y hy yx
    obtain ⟨b,v,_⟩ := fn y ((hp y).mpr ⟨hy,yx⟩)
    exact ⟨b,(ran b).mpr ⟨y,v⟩,lower v⟩
  · intro b hb
    obtain ⟨y,v⟩ := (ran b).mp hb
    exact ⟨y,((hp y).mp (dom y b v)).2,lower v⟩

private def Extends (E : M → M → Prop) (r x y : M) := x = y ∨ graphValue E r y x

omit [Nonempty M] in
private theorem composeExt (T : Tree E t r) {z : M} (hx : E x t) (hy : E y t)
    (hz : E z t) (xy : Extends E r x y) (yz : Extends E r y z) : Extends E r x z := by
  rcases xy with rfl|xy
  · exact yz
  rcases yz with rfl|yz
  · exact .inr xy
  exact .inr (T.2.1 z hz y hy x hx yz xy)

omit [Nonempty M] in
private theorem comparableBelow (T : Tree E t r) {z : M} (hx : E x t) (hy : E y t)
    (hz : E z t) (zx : Extends E r z x) (zy : Extends E r z y) :
    x = y ∨ graphValue E r x y ∨ graphValue E r y x := by
  rcases zx with rfl|zx
  · exact zy.imp_right Or.inr
  rcases zy with rfl|zy
  · exact .inr (.inl zx)
  obtain ⟨p,hp,w⟩ := T.2.2 z hz
  exact w.2.2.1 x ((hp x).mpr ⟨hx,zx⟩) y ((hp y).mpr ⟨hy,zy⟩)

private theorem levelLt (H : modelsZF E) (T : Tree E t r)
    (lx : Level E t r x a) (ly : Level E t r y b) (xy : graphValue E r x y) : E a b := by
  obtain ⟨c,hc,k⟩ := (belowLevel H T ly).1 x lx.2.1 xy
  rwa [(uniqueLevel H T lx.2.1).unique lx k]

private theorem betweenLevels (H : modelsZF E) (T : Tree E t r)
    (lx : Level E t r x a) (ly : Level E t r y b) (yx : Extends E r y x)
    {i : M} (ai : E a i ∨ a = i) (ib : E i b ∨ i = b) :
    ∃ z, Level E t r z i ∧ Extends E r z x ∧ Extends E r y z := by
  rcases ib with ib|rfl
  · obtain ⟨z,zy,lz⟩ := (belowLevel H T ly).2 i ib
    refine ⟨z,lz,?_,.inr zy⟩
    rcases comparableBelow T lx.2.1 lz.2.1 ly.2.1 yx (.inr zy) with e|e|e
    · exact .inl e.symm
    · exact .inr e
    · have ia := levelLt H T lz lx e
      rcases ai with ai|rfl
      · exact (noSelf H i (lz.1.1 a ai i ia)).elim
      · exact (noSelf H _ ia).elim
  · exact ⟨y,ly,yx,.inl rfl⟩

private theorem smallUnion (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (sh : isSuccessorCardinal E o h)
    {A : M} (sm : atMostCountable E A) (g : graphOn E f A)
    (cover : ∀ i, E i h → ∃ x b, graphValue E f x b ∧ E i b) :
    ∃ x b, graphValue E f x b ∧ ¬ injectsInto E b o := by
  obtain ⟨u,hu,k⟩ := sm
  have e : u = o := extSet H fun i => ⟨hu.2 o ho.1 i,ho.2 u hu.1 i⟩
  subst u
  by_contra bad
  obtain ⟨s,hs,inj⟩ := boundedUnion E H ac o o sh.1 ho (fun _ h => h) A f g k
    (fun x b v => Classical.byContradiction fun n => bad ⟨x,b,v,n⟩)
  exact (successorBounds E H o h sh).1 (injectionTrans H
    (inclusionInjection H (fun i hi => (hs i).mpr (cover i hi))) inj)

private theorem fibers (H : modelsZF E) (A B S : M) :
    ∃ f, graphOn E f A ∧ ∀ x b, graphValue E f x b ↔
      E x A ∧ ∀ i, E i b ↔ E i B ∧ graphValue E S x i := by
  let U (x b : M) := ∀ i, E i b ↔ E i B ∧ graphValue E S x i
  have spec (x b) : instanceRel E
      (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ Core.eval (↑₃ 1) v2 v0)) :
        Form (Option (Option (Fin 2)))) ![B,S] x b ↔ U x b := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
      memReal,realEval,Option.elim,U]
    rfl
  apply graphOf H A U _ _ spec
  intro x _
  obtain ⟨b,hb⟩ := cut H B (graphValue E S x)
    (Core.eval (some (0 : Fin 2)) (some 1) v0) ![S,x] (fun _ => realEval _ _ _ _)
  exact ⟨b,hb,fun c hc => extSet H fun i => (hc i).trans (hb i).symm⟩

private def Reach (E : M → M → Prop) (t r x i : M) :=
  ∃ y b, Level E t r y b ∧ Extends E r y x ∧ E i b

private def Tall (E : M → M → Prop) (t r h x : M) :=
  ∀ i, E i h → Reach E t r x i

private theorem reachGraph (H : modelsZF E) (t r h : M) :
    ∃ S, ∀ x i, graphValue E S x i ↔ E x t ∧ E i h ∧ Reach E t r x i := by
  have spec (x i) : instanceRel E
      (exist (exist (Core.nodeLevel (↑₄ 0) (↑₄ 1) v1 v0 ⊓
        ((Core.eq v1 v3 ⊔ Core.eval (↑₄ 1) v3 v1) ⊓ Core.mem v2 v0))) :
        Form (Option (Option (Fin 2)))) ![t,r] x i ↔ Reach E t r x i := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,Formula.realize_sup,
      levelReal,memReal,eqReal,realEval,Option.elim,Reach,Extends]
    rfl
  obtain ⟨S,_,s⟩ := relationOf H t h _ _ _ spec
  exact ⟨S,s⟩

private theorem pruneLevel (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (sh : isSuccessorCardinal E o h)
    {A : M} (sub : incl E A t) (sm : atMostCountable E A)
    (cover : ∀ i, E i h → ∃ x, E x A ∧ Reach E t r x i) :
    ∃ x, E x A ∧ Tall E t r h x := by
  obtain ⟨S,sv⟩ := reachGraph H t r h
  obtain ⟨f,g,v⟩ := fibers H A h S
  obtain ⟨x,b,w,big⟩ := smallUnion H ac ho sh sm g (by
    intro i hi
    obtain ⟨x,hx,u⟩ := cover i hi
    obtain ⟨b,w⟩ := (g.1.1 x).mp hx
    exact ⟨x,b,w,(((v x b).mp w).2 i).mpr ⟨hi,(sv x i).mpr ⟨sub x hx,hi,u⟩⟩⟩)
  obtain ⟨hx,hb⟩ := (v x b).mp w
  refine ⟨x,hx,fun i hi => ?_⟩
  by_contra bad
  apply big
  refine injectionTrans H (inclusionInjection H (b := i) ?_)
    (((successorBounds E H o h sh).2.2 i).mp hi).2
  intro j hj
  obtain ⟨jh,k⟩ := (hb j).mp hj
  obtain ⟨_,_,y,a,l,e,ja⟩ := (sv x j).mp k
  rcases sh.2.1.1.2.2.2.1 j jh i hi with eq|lt|gt
  · exact (bad ⟨y,a,l,e,eq ▸ ja⟩).elim
  · exact lt
  · exact (bad ⟨y,a,l,e,l.1.1 j ja i gt⟩).elim

private theorem slice (H : modelsZF E) (t r a : M) :
    ∃ A, ∀ x, E x A ↔ Level E t r x a := by
  obtain ⟨A,s⟩ := cut H t (fun x => Level E t r x a)
    (Core.nodeLevel (some (0 : Fin 3)) (some 1) v0 (some 2)) ![t,r,a]
    (fun _ => levelReal _ _ _ _ _)
  exact ⟨A,fun x => (s x).trans ⟨And.right,fun l => ⟨l.2.1,l⟩⟩⟩

private def Thin (E : M → M → Prop) (t r : M) :=
  ∀ A, incl E A t → (∀ x y, E x A → E y A → x ≠ y → ¬ graphValue E r x y) →
    atMostCountable E A

private theorem smallSlice (H : modelsZF E) (T : Tree E t r) (thin : Thin E t r)
    {A : M} (s : ∀ x, E x A → Level E t r x a) : atMostCountable E A :=
  thin A (fun x hx => (s x hx).2.1) fun x y hx hy _ xy =>
    noSelf H a (levelLt H T (s x hx) (s y hy) xy)

omit [Nonempty M] in
private theorem maxIndex (oh : isOrdSet E h) {i j : M} (hi : E i h) (hj : E j h) :
    ∃ k, E k h ∧ (E i k ∨ i = k) ∧ (E j k ∨ j = k) := by
  rcases oh.2.2.2.1 i hi j hj with e|e|e
  · exact ⟨j,hj,.inr e,.inr rfl⟩
  · exact ⟨j,hj,.inl e,.inr rfl⟩
  · exact ⟨i,hi,.inr rfl,.inl e⟩

private theorem extendTall (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (sh : isSuccessorCardinal E o h)
    (T : Tree E t r) (thin : Thin E t r) (lx : Level E t r x a)
    (tx : Tall E t r h x) (hb : E b h) (ab : E a b) :
    ∃ z, Level E t r z b ∧ Extends E r z x ∧ Tall E t r h z := by
  obtain ⟨A,s⟩ := slice H t r b
  have spec (z) : satisfies E
      (Core.eq v0 (some 0) ⊔ Core.eval (some 1) (some 0) v0 : Form (Option (Fin 2)))
      (fun i => i.elim z ![x,r]) ↔ Extends E r z x := by
    let _ := interpret E
    simp only [Core.satisfies,Formula.realize_sup,realEval,eqReal,Option.elim,Extends]
    rfl
  obtain ⟨B,u⟩ := cut H A _ _ _ spec
  have l (z) (hz : E z B) := (s z).mp ((u z).mp hz).1
  obtain ⟨z,hz,k⟩ := pruneLevel (r := r) H ac ho sh (fun z hz => (l z hz).2.1)
    (smallSlice H T thin l) (by
      intro i hi
      obtain ⟨j,hj,bj,ij⟩ := maxIndex sh.2.1.1 hb hi
      obtain ⟨y,c,ly,yx,jc⟩ := tx j hj
      have lt {d} (e : E d j ∨ d = j) : E d c :=
        e.elim (ly.1.1 j jc d) (fun eq => eq.symm ▸ jc)
      obtain ⟨z,lz,zx,yz⟩ := betweenLevels H T lx ly yx (.inl ab) (.inl (lt bj))
      exact ⟨z,(u z).mpr ⟨(s z).mpr lz,zx⟩,y,c,ly,yz,lt ij⟩)
  exact ⟨z,l z hz,((u z).mp hz).2,k⟩

open private Top.inter Top.old Top.ends from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TopConvention

-- Apply MA to an indexed family even if indices repeat dense sets.
private theorem indexedMA (H : modelsZF E) (oh : isOrdSet E h)
    (ma : Core.MAAt E h) (pos : isPoset E P R) (cc : ccc E P R)
    (g : graphOn E f h) (ds : ∀ i D, graphValue E f i D → dense E P R D) :
    ∃ B, incl E B P ∧ (∀ x y, E x B → E y B → compatible E P R x y) ∧
      ∀ i D, graphValue E f i D → ∃ x, E x B ∧ E x D := by
  obtain ⟨Q,S,u,e,force⟩ := Top.adjoin E H P R pos.1
  obtain ⟨_,up,_,_,_,_,_,_,_,equiv⟩ := Top.transfer E H P R Q S u pos.1 e
  obtain ⟨F,ran,_⟩ := existsRange E H f
  have den (D) (hd : E D F) : dense E Q S D := by
    obtain ⟨i,v⟩ := (ran D).mp hd
    exact up D (ds i D v)
  obtain ⟨G,hG,meets⟩ := ma.2 Q S u (force pos) (equiv.mp cc) F den (rangeInj H oh g ran)
  obtain ⟨B,s⟩ := Top.inter H G P
  refine ⟨B,fun x hx => ((s x).mp hx).2,?_,?_⟩
  · intro x y hx hy
    obtain ⟨gx,px⟩ := (s x).mp hx
    obtain ⟨gy,py⟩ := (s y).mp hy
    obtain ⟨z,_,zx,zy⟩ := hG.2.2.2 x gx y gy
    have k := Top.old e px zx
    exact ⟨z,(Top.ends H pos.1 k).1,k,Top.old e py zy⟩
  · intro i D v
    obtain ⟨x,hx,d⟩ := meets D ((ran D).mpr ⟨i,v⟩)
    exact ⟨x,(s x).mpr ⟨hx,(ds i D v).1 x d⟩,d⟩

private theorem treePoset (H : modelsZF E) (T : Tree E t r) (thin : Thin E t r)
    (sub : incl E P t) (ne : ∃ x, E x P) :
    ∃ R, isPoset E P R ∧ ccc E P R ∧
      (∀ x y, E x P → E y P → Extends E r x y → stronger E R x y) ∧
      ∀ x y, compatible E P R x y → x = y ∨ graphValue E r x y ∨ graphValue E r y x := by
  have spec (x y) : instanceRel E
      (Core.eq v1 v0 ⊔ Core.eval (↑₂ 0) v0 v1 : Form (Option (Option (Fin 1))))
      (fun _ => r) x y ↔ Extends E r x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,Formula.realize_sup,eqReal,realEval,Option.elim,Extends]
  obtain ⟨R,ends,v⟩ := relationOf H P P _ _ _ spec
  have le (x y) (hx : E x P) (hy : E y P) (e : Extends E r x y) : stronger E R x y :=
    (v x y).mpr ⟨hx,hy,e⟩
  have refl (x) (hx : E x P) := le x x hx hx (.inl rfl)
  refine ⟨R,⟨⟨ne,ends,refl,?_⟩,?_⟩,?_,le,?_⟩
  · intro x y z hx hy hz xy yz
    exact le x z hx hz (composeExt T (sub x hx) (sub y hy) (sub z hz)
      ((v x y).mp xy).2.2 ((v y z).mp yz).2.2)
  · intro x y hx hy xy yx
    rcases ((v x y).mp xy).2.2 with e|e
    · exact e
    rcases ((v y x).mp yx).2.2 with k|k
    · exact k.symm
    exact (T.1 x (sub x hx) (T.2.1 x (sub x hx) y (sub y hy) x (sub x hx) k e)).elim
  · rintro A ⟨s,anti⟩
    exact thin A (fun x hx => sub x (s x hx)) fun x y hx hy n xy =>
      anti x y hx hy n ⟨y,s y hy,le y x (s y hy) (s x hx) (.inr xy),refl y (s y hy)⟩
  · rintro x y ⟨z,hz,zx,zy⟩
    obtain ⟨_,hx,u⟩ := (v z x).mp zx
    obtain ⟨_,hy,w⟩ := (v z y).mp zy
    exact comparableBelow T (sub x hx) (sub y hy) (sub z hz) u w

private theorem heightReal (ht : satisfies E (Core.treeHeight (0 : Fin 3) 1 2) ![t,r,h]) :
    ∀ i, E i h ↔ ∃ x, E x t ∧ ∃ a, Level E t r x a ∧ (E i a ∨ i = a) := by
  let _ := interpret E
  simp only [Core.satisfies,Core.treeHeight,Core.ordinalLt,Core.bex,univClause,existClause,
    Formula.realize_iff,Formula.realize_inf,Formula.realize_sup,memReal,eqReal,levelReal,
    Option.elim] at ht
  exact ht.2

private theorem chainReal {B : M} (sub : incl E B t)
    (chain : ∀ x y, E x B → E y B → x = y ∨ graphValue E r x y ∨ graphValue E r y x) :
    satisfies E (Core.treeChain (0 : Fin 3) 1 2) ![t,r,B] := by
  let _ := interpret E
  simp only [Core.satisfies,Core.treeChain,Core.subset,Core.ball,univClause,
    Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,memReal,eqReal,realEval,
    Option.elim,or_assoc]
  exact ⟨sub,fun x hx y hy => chain x y hx hy⟩

private theorem levelMap (H : modelsZF E) (T : Tree E t r) {B : M} (sub : incl E B t) :
    ∃ f, graphOn E f B ∧ ∀ x a, graphValue E f x a ↔ E x B ∧ Level E t r x a := by
  have spec (x a) : instanceRel E
      (Core.nodeLevel (↑₂ 0) (↑₂ 1) v1 v0 : Form (Option (Option (Fin 2))))
      ![t,r] x a ↔ Level E t r x a := levelReal _ _ _ _ _
  exact graphOf H B _ _ _ spec fun x hx => uniqueLevel H T (sub x hx)

private theorem tails (H : modelsZF E) (t r h P : M) :
    ∃ f, graphOn E f h ∧ ∀ i D, graphValue E f i D →
      ∀ x, E x D ↔ E x P ∧ ∃ a, Level E t r x a ∧ E i a := by
  have spec (i x) : instanceRel E
      (exist (Core.nodeLevel (↑₃ 0) (↑₃ 1) v1 v0 ⊓ Core.mem v2 v0) :
        Form (Option (Option (Fin 2)))) ![t,r] i x ↔ ∃ a, Level E t r x a ∧ E i a := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,existClause,Formula.realize_inf,levelReal,
      memReal,Option.elim]
    rfl
  obtain ⟨S,_,sv⟩ := relationOf H h P _ _ _ spec
  obtain ⟨f,g,v⟩ := fibers H h P S
  refine ⟨f,g,fun i D w x => ?_⟩
  obtain ⟨hi,d⟩ := (v i D).mp w
  exact (d x).trans (and_congr_right fun hx =>
    (sv i x).trans ⟨fun u => u.2.2,fun u => ⟨hi,hx,u⟩⟩)

private theorem pruned (H : modelsZF E) (ac : satisfies E Core.choiceAx default)
    (ho : leastInductive E o) (sh : isSuccessorCardinal E o h)
    (T : Tree E t r) (thin : Thin E t r)
    (ht : ∀ i, E i h ↔ ∃ x, E x t ∧ ∃ a, Level E t r x a ∧ (E i a ∨ i = a)) :
    ∃ P, (∀ x, E x P ↔ E x t ∧ Tall E t r h x) ∧ (∃ x, E x P) ∧
      ∀ x, E x P → ∀ i, E i h → ∃ y, E y P ∧ Extends E r y x ∧
        ∃ b, Level E t r y b ∧ E i b := by
  have oh := sh.2.1.1
  have lim := infiniteInitialLimit E H h o sh.2.1 ho (oh.1 o sh.2.2.1)
  obtain ⟨S,sv⟩ := reachGraph H t r h
  have spec (x) : satisfies E
      (Core.ball (some 0) (Core.eval (↑₂ 1) v1 v0) : Form (Option (Fin 2)))
      (fun i => i.elim x ![h,S]) ↔ ∀ i, E i h → graphValue E S x i := by
    let _ := interpret E
    simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,realEval,Option.elim]
    rfl
  obtain ⟨P,p⟩ := cut H t _ _ _ spec
  have ps (x) : E x P ↔ E x t ∧ Tall E t r h x :=
    (p x).trans (and_congr_right fun hx =>
      ⟨fun u i hi => ((sv x i).mp (u i hi)).2.2,
       fun u i hi => (sv x i).mpr ⟨hx,hi,u i hi⟩⟩)
  refine ⟨P,ps,?_,?_⟩
  · obtain ⟨z,hz,vz⟩ := ho.1.1
    obtain ⟨A,s⟩ := slice H t r z
    have l (x) (hx : E x A) := (s x).mp hx
    obtain ⟨x,hx,u⟩ := pruneLevel (r := r) H ac ho sh (fun x hx => (l x hx).2.1)
      (smallSlice H T thin l) (by
        intro i hi
        obtain ⟨j,hj,ij⟩ := higher oh lim hi
        obtain ⟨y,_,b,ly,jb⟩ := (ht j).mp hj
        have ib : E i b := jb.elim (fun lt => ly.1.1 j lt i ij) (fun e => e ▸ ij)
        have bh := (ht b).mpr ⟨y,ly.2.1,b,ly,.inr rfl⟩
        have zb : E z b := by
          rcases oh.2.2.2.1 z (oh.1 o sh.2.2.1 z hz) b bh with e|e|e
          · exact (vz i (e.symm ▸ ib)).elim
          · exact e
          · exact (vz b e).elim
        obtain ⟨x,xy,lx⟩ := (belowLevel H T ly).2 z zb
        exact ⟨x,(s x).mpr lx,y,b,ly,.inr xy,ib⟩)
    exact ⟨x,(ps x).mpr ⟨(l x hx).2.1,u⟩⟩
  · intro x hx i hi
    obtain ⟨xt,tx⟩ := (ps x).mp hx
    obtain ⟨a,lx,_⟩ := uniqueLevel H T xt
    have ah := (ht a).mpr ⟨x,xt,a,lx,.inr rfl⟩
    obtain ⟨j,hj,aj,ij⟩ := maxIndex oh ah hi
    obtain ⟨b,hb,jb⟩ := higher oh lim hj
    have lt {d} (e : E d j ∨ d = j) : E d b :=
      e.elim ((ordMember oh hb).1 j jb d) (fun eq => eq.symm ▸ jb)
    obtain ⟨y,ly,yx,ty⟩ := extendTall H ac ho sh T thin lx tx hb (lt aj)
    exact ⟨y,(ps y).mpr ⟨ly.2.1,ty⟩,yx,b,ly,lt ij⟩

theorem noSuslinTree : Specs.JointFoundations.FND02.noSuslinTree_type.{w} := by
  intro M _ E H ac h one ma t r sus
  obtain ⟨tree,⟨k,ok,ht⟩,chains,thin⟩ := sus
  obtain ⟨o,ho,sh⟩ := (successorRealize E ![h] 0 0).2.1.mp one
  change isSuccessorCardinal E o h at sh
  obtain ⟨u,hu,sk⟩ := (successorRealize E ![k] 0 0).2.1.mp ok
  change isSuccessorCardinal E u k at sk
  have e : u = o := extSet H fun i => ⟨hu.2 o ho.1 i,ho.2 u hu.1 i⟩
  subst u
  have e := successorUnique H sk sh
  subst k
  have T := treeReal tree
  obtain ⟨P,ps,ne,up⟩ := pruned H ac ho sh T thin (heightReal ht)
  have sub : incl E P t := fun x hx => ((ps x).mp hx).1
  obtain ⟨R,pos,cc,le,comp⟩ := treePoset H T thin sub ne
  obtain ⟨f,g,s⟩ := tails H t r h P
  have ds (i D) (v : graphValue E f i D) : dense E P R D := by
    refine ⟨fun x hx => ((s i D v x).mp hx).1,?_⟩
    intro x hx
    obtain ⟨y,hy,yx,l⟩ := up x hx i ((g.1.1 i).mpr ⟨D,v⟩)
    exact ⟨y,(s i D v y).mpr ⟨hy,l⟩,le y x hy hx yx⟩
  obtain ⟨B,b,pairwise,meet⟩ := indexedMA H sh.2.1.1 ma pos cc g ds
  have bt : incl E B t := fun x hx => sub x (b x hx)
  have sm := chains B (chainReal bt (fun x y hx hy => comp x y (pairwise x y hx hy)))
  obtain ⟨L,gl,v⟩ := levelMap H T bt
  obtain ⟨x,a,w,big⟩ := smallUnion H ac ho sh sm gl (by
    intro i hi
    obtain ⟨D,d⟩ := (g.1.1 i).mp hi
    obtain ⟨y,hy,dy⟩ := meet i D d
    obtain ⟨_,a,ly,ia⟩ := (s i D d y).mp dy
    exact ⟨y,a,(v y a).mpr ⟨hy,ly⟩,ia⟩)
  have lx := ((v x a).mp w).2
  have ah := (heightReal ht a).mpr ⟨x,lx.2.1,a,lx,.inr rfl⟩
  exact big (((successorBounds E H o h sh).2.2 a).mp ah).2

end JointFoundations.FND02
