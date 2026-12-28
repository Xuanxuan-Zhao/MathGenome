import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Measures
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet graphExt power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private rangeInj selfCard selfCof realCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k U a b i f z o : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

-- If neither side belongs to U, adjoining a generates a larger proper filter.
private theorem decideSide (H : modelsZF E) (u : powerUltrafilter E k U)
    (sub : setIncl E a k) (na : ¬ E a U) :
    ∃ b, E b U ∧ ∀ x, E x b ↔ E x k ∧ ¬ E x a := by
  obtain ⟨b,hb⟩ := cut H k (fun x => ¬ E x a) (Core.mem v0 (some (0 : Fin 1))).not
    (fun _ => a) (by let _ := interpret E; intro; exact Formula.realize_not)
  refine ⟨b,?_,hb⟩
  by_contra nb
  obtain ⟨p,hp⟩ := power H k
  let R (c : M) := ∃ d, E d U ∧ ∀ x, E x d → E x a → E x c
  obtain ⟨F,hF⟩ := cut H p R (Core.bex (some (0 : Fin 2))
    (Core.ball v0 ((Core.mem v0 (↑₃ 1)).imp (Core.mem v0 v2)))) ![U,a]
    (by
      let _ := interpret E
      intro
      simp only [Core.satisfies,Core.bex,Core.ball,existClause,univClause,
        Formula.realize_imp,Formula.realize_inf,memReal,Option.elim,R]
      rfl)
  have fil := u.1.1
  have inc : boolSubset E U F :=
    fun c hc => (hF c).mpr ⟨(hp c).mpr (fil.1 c hc),c,hc,fun _ h _ => h⟩
  have fa : E a F := (hF a).mpr ⟨(hp a).mpr sub,k,fil.2.1,fun _ _ h => h⟩
  apply na
  suffices F = U by rwa [← this]
  refine u.2 F ⟨⟨fun c hc => (hp c).mp ((hF c).mp hc).1,inc k fil.2.1,?_,?_⟩,?_⟩ inc
  · intro c d hc hd cd
    obtain ⟨_,t,ht,h⟩ := (hF c).mp hc
    exact (hF d).mpr ⟨(hp d).mpr hd,t,ht,fun x hx ha => cd x (h x hx ha)⟩
  · intro c d hc hd
    obtain ⟨pc,t,ht,h⟩ := (hF c).mp hc
    obtain ⟨_,s,hs,g⟩ := (hF d).mp hd
    obtain ⟨r,hr,q⟩ := fil.2.2.2 t s ht hs
    obtain ⟨e,he⟩ := cut H c (fun x => E x d) (Core.mem v0 (some (0 : Fin 1)))
      (fun _ => d) (fun _ => Iff.rfl)
    exact ⟨e,(hF e).mpr ⟨(hp e).mpr (fun x hx => (hp c).mp pc x ((he x).mp hx).1),
      r,hr,fun x hx ha => (he x).mpr ⟨h x ((q x).mp hx).1 ha,g x ((q x).mp hx).2 ha⟩⟩,he⟩
  · intro c hc
    obtain ⟨_,t,ht,h⟩ := (hF c).mp hc
    by_contra empty
    exact nb (fil.2.2.1 t b ht (fun x hx => ((hb x).mp hx).1)
      fun x hx => (hb x).mpr ⟨fil.1 t ht x hx,fun ha => empty ⟨x,h x hx ha⟩⟩)

private theorem smaller (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (hi : E i k) (j : injectsInto E a i) : Core.sizeBelow E a k := by
  obtain ⟨t,⟨ht,_⟩,_⟩ := cardinalExists E H ac a
  refine ⟨t,?_,(sizeRealize E (fun b : Bool => if b then t else a) false true).2.1.mpr ht⟩
  have sub := hk.1.1 i hi
  rcases (cardinalComparison E H a k t k ht (selfCard H hk)).1.mp
    (injectionTrans H j (inclusionInjection H sub)) with lt|rfl
  · exact lt
  · exact (hk.2 i hi (cantorBernstein E H _ _
      (injectionTrans H (sizeInjections H ht.2.1).2 j) (inclusionInjection H sub))).elim

-- Replacement collects the unique positive sides of the tests. Their range injects
-- into the index ordinal by taking least preimages, so completeness applies.
private theorem homogeneous (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (u : Core.measureOn E k U) (hi : E i k)
    (f z : M) (P : M → M → Prop)
    (p : ∀ {β : Type}, β → β → β → β → Form β)
    (real : ∀ {β : Type} (s : β → M) (r t j x : β), s r = f → s t = z →
      (@Formula.Realize L M (interpret E) β (p r t j x) s ↔ P (s j) (s x))) :
    ∃ B, E B U ∧ ∀ j, E j i → ∀ x y, E x B → E y B → (P j x ↔ P j y) := by
  let _ := interpret E
  let R (j b : M) := E b U ∧ ((∀ x, E x b ↔ E x k ∧ P j x) ∨
      (∀ x, E x b ↔ E x k ∧ ¬ P j x))
  let q : Form (Option (Option (Fin 4))) :=
    Core.mem v0 (↑₂ 0) ⊓
      (univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 1) ⊓ p (↑₃ 2) (↑₃ 3) v2 v0)) ⊔
       univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 1) ⊓ (p (↑₃ 2) (↑₃ 3) v2 v0).not)))
  let v := ![U,k,f,z]
  have spec (j b) : instanceRel E q v j b ↔ R j b := by
    have h (x : M) := real (fun l : Option (Option (Option (Fin 4))) =>
      l.elim x (fun m => m.elim b (fun n => n.elim j v))) (↑₃ 2) (↑₃ 3) v2 v0 rfl rfl
    simp only [instanceRel,Core.satisfies,q,univClause,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_iff,Formula.realize_not,memReal,h,R]
    rfl
  have fn (j) (_ : E j i) : ∃! b, instanceRel E q v j b := by
    simp only [spec]
    obtain ⟨a,ha⟩ := cut H k (P j) (p (some (0 : Fin 3)) (some 1) (some 2) v0)
      ![f,z,j] (fun x => real (fun l : Option (Fin 3) => l.elim x ![f,z,j]) (some 0) (some 1) (some 2) v0 rfl rfl)
    have ex : ∃ b, R j b := by
      by_cases h : E a U
      · exact ⟨a,h,.inl ha⟩
      obtain ⟨b,hb,h⟩ := decideSide H u.1.1 (fun x hx => ((ha x).mp hx).1) h
      exact ⟨b,hb,.inr fun x => by rw [h,ha]; tauto⟩
    obtain ⟨b,hb,rb⟩ := ex
    refine ⟨b,⟨hb,rb⟩,?_⟩
    rintro c ⟨hc,rc⟩
    obtain ⟨d,hd,rd⟩ := u.1.1.1.1.2.2.2 c b hc hb
    obtain ⟨x,hx⟩ := u.1.1.1.2 d hd
    obtain ⟨xc,xb⟩ := (rd x).mp hx
    rcases rc with r|r <;> rcases rb with s|s
    · exact extSet H fun t => (r t).trans (s t).symm
    · exact (((s x).mp xb).2 ((r x).mp xc).2).elim
    · exact (((r x).mp xc).2 ((s x).mp xb).2).elim
    · exact extSet H fun t => (r t).trans (s t).symm
  obtain ⟨g,⟨hg,vg⟩,_⟩ := exactGraph E H q v i fn
  simp only [spec] at vg
  obtain ⟨A,hA,_⟩ := existsRange E H g
  have sub : boolSubset E A U := by
    intro b hb
    obtain ⟨j,h⟩ := (hA b).mp hb
    exact ((vg j b).mp h).2.1
  obtain ⟨B,hB,r⟩ := u.2 A sub (smaller H ac hk hi (rangeInj H (ordMember hk.1 hi) hg hA))
  refine ⟨B,hB,?_⟩
  intro j hj x y hx hy
  obtain ⟨b,hb⟩ := (hg.1.1 j).mp hj
  have ba := (hA b).mpr ⟨j,hb⟩
  have xb := ((r x).mp hx).2 b ba
  have yb := ((r y).mp hy).2 b ba
  rcases ((vg j b).mp hb).2.2 with h|h
  · exact iff_of_true ((h x).mp xb).2 ((h y).mp yb).2
  · exact iff_of_false ((h x).mp xb).2 ((h y).mp yb).2

private theorem twoPoints (u : Core.measureOn E k U) (ha : E a U) :
    ∃ x y, E x a ∧ E y a ∧ x ≠ y := by
  obtain ⟨x,hx⟩ := u.1.1.1.2 a ha
  by_contra n
  exact u.1.2 x (u.1.1.1.1.1 a ha x hx) a (fun y =>
    ⟨fun hy => Classical.byContradiction fun ne => n ⟨y,x,hy,hx,ne⟩,fun e => e.symm ▸ hx⟩) ha

theorem measureUniform : Specs.JointFoundations.FND02.measureUniform_type.{w} := by
  intro M _ E H ac k U hk u a small ha
  obtain ⟨i,hi,h⟩ := small
  have c : isCardOf E a i :=
    (sizeRealize E (fun b : Bool => if b then i else a) false true).2.1.mp h
  obtain ⟨f,g,r,j⟩ := c.2.1
  have ik := (sizeRealize E (fun _ => k) () ()).2.2.1.mp hk.1
  obtain ⟨B,hB,s⟩ := homogeneous H ac ik u hi f f (fun t x => graphValue E f x t)
    (fun r _ t x => Core.eval r x t) (by
      intro β v r z t x e _
      rw [realEval,e])
  obtain ⟨d,hd,q⟩ := u.1.1.1.1.2.2.2 a B ha hB
  obtain ⟨x,y,hx,hy,ne⟩ := twoPoints u hd
  obtain ⟨xa,xb⟩ := (q x).mp hx
  obtain ⟨t,v⟩ := (g.1.1 x).mp xa
  exact ne (j x y t v ((s t ((r t).mpr ⟨x,v⟩) x y xb ((q y).mp hy).2).mp v))

-- Agreement on membership in the cofinal ordinals bounds the positive set
-- by any such ordinal strictly above one of its points.
private theorem measureRegular (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (unc : Core.uncountableInitialOrdinal E k) (lim : OrdinalRec.limitAt E k) (u : Core.measureOn E k U) :
    isCofinality E k k := by
  refine ⟨⟨k,selfCof hk.1,selfCard H hk⟩,?_⟩
  rintro i hi ⟨a,co,c⟩
  obtain ⟨f,g,r,j⟩ := c.2.1
  obtain ⟨B,hB,s⟩ := homogeneous H ac hk u hi f f
    (fun l x => ∃ t, graphValue E f t l ∧ E x t)
    (fun r _ l x => exist (Core.eval (some r) v0 (some l) ⊓ Core.mem (some x) v0))
    (by
      intro β v r z t x e _
      let _ := interpret E
      simp only [existClause,Formula.realize_inf,realEval,memReal,Option.elim,e])
  obtain ⟨x,hx⟩ := u.1.1.1.2 B hB
  obtain ⟨y,hy,xy⟩ := higher hk.1 lim (u.1.1.1.1.1 B hB x hx)
  obtain ⟨t,ht,yt⟩ := co.2.2 y hy
  have tk := co.2.1 t ht
  have xt : E x t := by
    rcases yt with e|rfl
    · exact (ordMember hk.1 tk).1 y e x xy
    · exact xy
  obtain ⟨l,v⟩ := (g.1.1 t).mp ht
  have sub : setIncl E B t := by
    intro w hw
    obtain ⟨b,hb,wb⟩ := (s l ((r l).mpr ⟨t,v⟩) x w hx hw).mp ⟨t,v,xt⟩
    rwa [j b t l hb v] at wb
  exact measureUniform E H ac k U unc u B (smaller H ac hk tk (inclusionInjection H sub)) hB

private def mapsTo (E : M → M → Prop) (a b f : M) :=
  graphOn E f a ∧ ∀ x, E x a → ∃ y, E y b ∧ graphValue E f x y

private theorem allMaps (H : modelsZF E) (a b : M) :
    ∃ s, ∀ f, E f s ↔ mapsTo E a b f := by
  obtain ⟨s,hs,_⟩ := existsMaps E H a b
  refine ⟨s,fun f => (hs f).trans ?_⟩
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g,fun x hx => ?_⟩
    obtain ⟨y,p,hp,q⟩ := (g.1.1 x).mp hx
    obtain ⟨t,_,w,hw,r⟩ := h p hp
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ q r).mp rfl
    exact ⟨_,hw,p,hp,q⟩
  · rintro ⟨g,h⟩
    refine ⟨g,fun p hp => ?_⟩
    obtain ⟨x,hx,y,q⟩ := g.2 p hp
    obtain ⟨w,hw,r⟩ := h x hx
    obtain rfl := (g.1.2 x hx).unique (show graphValue E f x y from ⟨p,hp,q⟩) r
    exact ⟨x,hx,y,hw,q⟩

-- The formula for exponentiation uses graphs into two. Testing for value zero
-- at each coordinate determines the entire graph.
private theorem binaryBound (H : modelsZF E) (hk : isInitial E k)
    (ac : satisfies E choiceAx default) (u : Core.measureOn E k U) (hi : E i k)
    {t S : M} (ht : twoSet E z o t) (hs : ∀ f, E f S ↔ mapsTo E i t f) :
    ¬ injectsInto E k S := by
  rintro ⟨f,g,r,j⟩
  obtain ⟨B,hB,s⟩ := homogeneous H ac hk u hi f z
    (fun l x => ∃ b, graphValue E f x b ∧ graphValue E b l z)
    (fun r t l x => exist (Core.eval (some r) (some x) v0 ⊓ Core.eval v0 (some l) (some t)))
    (by
      intro β v r t l x e d
      let _ := interpret E
      simp only [existClause,Formula.realize_inf,realEval,Option.elim,e,d])
  obtain ⟨x,y,hx,hy,ne⟩ := twoPoints u hB
  have sub := u.1.1.1.1.1 B hB
  obtain ⟨a,va,ua⟩ := g.1.2 x (sub x hx)
  obtain ⟨b,vb,ub⟩ := g.1.2 y (sub y hy)
  obtain ⟨ga,ma⟩ := (hs a).mp (r x a va)
  obtain ⟨gb,mb⟩ := (hs b).mp (r y b vb)
  apply ne
  suffices a = b by exact j x y a va (this.symm ▸ vb)
  apply graphExt H ga gb
  intro l w
  by_cases hl : E l i
  · have eqz : graphValue E a l z ↔ graphValue E b l z := by
      constructor
      · intro v
        obtain ⟨c,hc,h⟩ := (s l hl x y hx hy).mp ⟨a,va,v⟩
        rwa [ub c hc] at h
      · intro v
        obtain ⟨c,hc,h⟩ := (s l hl x y hx hy).mpr ⟨b,vb,v⟩
        rwa [ua c hc] at h
    obtain ⟨m,hm,vm⟩ := ma l hl
    obtain ⟨n,hn,vn⟩ := mb l hl
    have e : m = n := by
      rcases (ht m).mp hm with rfl|e
      · exact (gb.1.2 l hl).unique (eqz.mp vm) vn
      rcases (ht n).mp hn with rfl|d
      · exact (ga.1.2 l hl).unique vm (eqz.mpr vn)
      exact e.trans d.symm
    subst n
    exact ⟨fun v => (ga.1.2 l hl).unique vm v ▸ vn,
      fun v => (gb.1.2 l hl).unique vn v ▸ vm⟩
  · exact iff_of_false (fun v => hl ((ga.1.1 l).mpr ⟨w,v⟩))
      (fun v => hl ((gb.1.1 l).mpr ⟨w,v⟩))

private theorem initialTwo (H : modelsZF E) {t : M} (ot : isOrdSet E t)
    (hz : Omega.voidSet E z) (ho : Omega.nextSet E z o) (ht : twoSet E z o t) :
    isInitial E t := by
  refine ⟨ot,?_⟩
  rintro a ha ⟨f,g,r,j⟩
  obtain ⟨x,hx⟩ := (g.1.1 z).mp ((ht z).mpr (.inl rfl))
  obtain ⟨y,hy⟩ := (g.1.1 o).mp ((ht o).mpr (.inr rfl))
  have xa := (r x).mpr ⟨z,hx⟩
  have ya := (r y).mpr ⟨o,hy⟩
  rcases (ht a).mp ha with rfl|rfl
  · exact hz x xa
  have ex := ((ho x).mp xa).resolve_left (hz x)
  have ey := ((ho y).mp ya).resolve_left (hz y)
  subst x
  subst y
  exact noSelf H _ (by have e := j z a z hx hy; exact e.symm ▸ (ho z).mpr (.inr rfl) : E z z)

private theorem realInitial (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.initialOrdinal a) s ↔ isInitial E (s a) :=
  (sizeRealize E s a a).2.2.1

omit [Nonempty M] in
private theorem realOmegaSet (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.omegaSet a) s ↔ Omega.leastInductive E (s a) := by
  let _ := interpret E
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,Formula.realize_sup,
    Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim,
    Omega.leastInductive,Omega.inductiveSet,Omega.voidSet,Omega.nextSet,Omega.incl]

omit [Nonempty M] in
private theorem realTwo (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.numeral 2 a) s ↔
    ∃ o, (∃ z, Omega.voidSet E z ∧ Omega.nextSet E z o) ∧ Omega.nextSet E o (s a) := by
  let _ := interpret E
  simp only [Core.numeral,Core.empty,Core.successor,existClause,univClause,
    Formula.realize_inf,Formula.realize_not,Formula.realize_sup,Formula.realize_iff,
    memReal,eqReal,Option.elim,Omega.voidSet,Omega.nextSet]

private theorem realMaps (a b t : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.functionSet a b t) s ↔
    ∀ f, E f (s t) ↔ mapsTo E (s a) (s b) f := by
  let _ := interpret E
  simp only [Core.functionSet,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_iff,Formula.realize_imp,Formula.realize_inf,memReal,realGraph,
    realEval,Option.elim,mapsTo]

private theorem realRegular (a : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.regularCardinal a) s ↔
    (isInitial E (s a) ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o (s a)) ∧
    isCofinality E (s a) (s a) :=
  (cofinalRealize E s a a).2.2.trans (and_congr_left' (sizeRealize E s a a).2.2.2)

theorem measurableInaccessible : Specs.JointFoundations.FND02.measurableInaccessible_type.{w} := by
  intro M _ E H ac k h
  obtain ⟨unc,U,u⟩ := h
  have hk : isInitial E k := (realInitial () (fun _ => k)).mp unc.1
  obtain ⟨w,hw,wk⟩ := unc.2
  have ow : Omega.leastInductive E w := (realOmegaSet () (fun _ => w)).mp hw
  have sub := hk.1.1 w wk
  have lim := infiniteInitialLimit E H k w hk ow sub
  have reg := measureRegular H ac hk unc lim u
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,Core.strongLimit,
    Core.twoPower,Core.cardinalPow,Core.bex,Core.ball,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realRegular,realOmegaSet,realInitial,
    realTwo,realMaps,realCard,Option.elim,and_assoc]
  refine ⟨hk,⟨w,ow,sub⟩,reg,⟨w,wk,ow⟩,hk,?_⟩
  intro i hi ii
  obtain ⟨z,zw,hz⟩ := ow.1.1
  obtain ⟨o,wo,ho⟩ := ow.1.2 z zw
  obtain ⟨t,wt,ht⟩ := ow.1.2 o wo
  have two : twoSet E z o t := by
    intro x
    rw [ht,ho,or_iff_right (hz x)]
  have it := initialTwo H (ordMember hk.1 (sub t wt)) hz ho two
  obtain ⟨S,hs⟩ := allMaps H i t
  obtain ⟨m,⟨cm,_⟩,_⟩ := cardinalExists E H ac S
  have lt : E m k := by
    rcases (ordinalComparison E H m k cm.1 hk.1).1 with e|e|e
    · exact e
    · exact (binaryBound H hk ac u hi two hs
        ((cardinalComparison E H k S k m (selfCard H hk) cm).1.mpr (.inr e.symm))).elim
    · exact (binaryBound H hk ac u hi two hs
        ((cardinalComparison E H k S k m (selfCard H hk) cm).1.mpr (.inl e))).elim
  exact ⟨m,lt,t,⟨o,⟨z,hz,ho⟩,ht⟩,it,ii,S,hs,cm⟩

end JointFoundations.FND02
