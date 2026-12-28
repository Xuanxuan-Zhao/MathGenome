import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CofinalSequences
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.OrdinalRec Core.Recursion
open private extSet two memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.inverse Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {a b k l s f i j x y : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem realCard (a k : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.cardinalOf a k) s ↔ isCardOf E (s a) (s k) :=
  (sizeRealize E s a k).2.1

private theorem realCS (a k : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.cofinalSize a k) s ↔
    hasCofinalSize E (s a) (s k) := by
  let _ := interpret E
  simp only [Core.cofinalSize,Core.cofinalSubset,Core.ordinalLt,Core.subset,Core.ball,
    Core.bex,existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,
    realCard,Hartogs.ro,memReal,eqReal,Option.elim,hasCofinalSize,isCofinalIn,setIncl,and_assoc]

theorem cofinalRealize : Specs.JointFoundations.FND02.cofinalRealize_type.{w} := by
  intro M _ E α s a k
  let _ := interpret E
  simp only [Core.satisfies,Core.cofinality,Core.regularCardinal,Core.cofinalSubset,
    Core.ordinalLt,Core.subset,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_not,realCS,Hartogs.ro,memReal,
    eqReal,Option.elim,isCofinality,isCofinalIn,setIncl,and_assoc,iff_self,and_self]

private theorem cfInit (H : modelsZF E) (c : isCofinality E a k) : isInitial E k := by
  obtain ⟨_,_,h⟩ := c.1
  exact cardInitial H h

omit [Nonempty M] in
private theorem selfCof (ha : isOrdSet E a) : isCofinalIn E a a :=
  ⟨ha,fun _ h => h,fun x hx => ⟨x,hx,.inr rfl⟩⟩

private theorem selfCard (H : modelsZF E) (h : isInitial E k) : isCardOf E k k := by
  have i : injectsInto E k k := inclusionInjection H fun _ u => u
  exact ⟨h.1,cantorBernstein E H k k i i,h.2⟩

private theorem cfExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : isOrdSet E a) : ∃! k, isCofinality E a k := by
  obtain ⟨b,⟨hb,_⟩,_⟩ := cardinalExists E H ac a
  obtain ⟨d,hd⟩ := cut H b (hasCofinalSize E a) (Core.cofinalSize (some (0 : Fin 1)) v0)
    (fun _ => a) (fun _ => realCS _ _ _)
  have ex : ∃ k, isCofinality E a k := by
    by_cases ne : ∃ x, E x d
    · obtain ⟨k,hk,m⟩ := hb.1.2.1 d (fun x hx => ((hd x).mp hx).1) ne
      obtain ⟨lt,e⟩ := (hd k).mp hk
      exact ⟨k,e,fun t ht u => m t ((hd t).mpr ⟨hb.1.1 k lt t ht,u⟩) ht⟩
    · exact ⟨b,⟨a,selfCof ha,hb⟩,fun t ht u => ne ⟨t,(hd t).mpr ⟨ht,u⟩⟩⟩
  obtain ⟨k,hk⟩ := ex
  refine ⟨k,hk,fun l hl => ?_⟩
  rcases (ordinalComparison E H l k (cfInit H hl).1 (cfInit H hk).1).1 with e|e|e
  · exact (hk.2 l e hl.1).elim
  · exact e
  · exact (hl.2 k e hk.1).elim

private theorem bounds (H : modelsZF E) (ha : isOrdSet E a) (c : isCofinality E a k)
    (hl : isOrdSet E l) : setIncl E l k ↔
      ∀ s t, setIncl E s a → isCardOf E s t → E t l → ∃ b, E b a ∧ setIncl E s b := by
  constructor
  · intro sub s t sa st lt
    by_contra bad
    refine c.2 t (sub t lt) ⟨s,⟨ha,sa,?_⟩,st⟩
    intro x hx
    by_contra none
    refine bad ⟨x,hx,fun y hy => ?_⟩
    rcases ha.2.2.2.1 x hx y (sa y hy) with e|e|e
    · exact (none ⟨y,hy,.inr e⟩).elim
    · exact (none ⟨y,hy,.inl e⟩).elim
    · exact e
  · intro h
    have cmp := ordinalComparison E H l k hl (cfInit H c).1
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with e|e|e
    · exact .inl e
    · exact .inr e
    obtain ⟨s,hs,st⟩ := c.1
    obtain ⟨b,hb,sub⟩ := h s k hs.2.1 st e
    obtain ⟨y,hy,r⟩ := hs.2.2 b hb
    apply False.elim
    apply noSelf H b
    rcases r with r|r
    · exact (ordMember ha hb).1 y (sub y hy) b r
    · subst y; exact sub b hy

private theorem tooSmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    (c : isCofinality E a k) (hi : E i k) (co : isCofinalIn E a s)
    (inj : injectsInto E s i) : False := by
  obtain ⟨t,⟨h,_⟩,_⟩ := cardinalExists E H ac s
  have ik := (cfInit H c).1.1 i hi
  rcases (ordinalComparison E H t k h.1 (cfInit H c).1).1 with e|e|e
  · exact c.2 t e ⟨s,co,h⟩
  · subst t
    exact (cfInit H c).2 i hi (cantorBernstein E H k i
      (injectionTrans H (sizeInjections H h.2.1).2 inj) (inclusionInjection H ik))
  · exact (cardInitial H h).2 i (h.1.1 k e i hi) (cantorBernstein E H t i
      (injectionTrans H (sizeInjections H h.2.1).2 inj) (inclusionInjection H
        (h.1.1 i (h.1.1 k e i hi))))


private theorem rangeInj (H : modelsZF E) (oi : isOrdSet E i) (hf : graphOn E f i)
    (r : isRange E f s) : injectsInto E s i := by
  let R (x y : M) := graphValue E f y x ∧ ∀ z, E z y → ¬ graphValue E f z x
  let p : Form (Option (Option (Fin 1))) :=
    Core.eval (↑₂ 0) v0 v1 ⊓ Core.ball v0 (Core.eval (↑₃ 0) v0 v2).not
  have spec (x y) : instanceRel E p (fun _ => f) x y ↔ R x y := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,R,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_inf,Formula.realize_not,memReal,realEval,Option.elim]
  have dom {x y} (h : graphValue E f y x) := (hf.1.1 y).mpr ⟨x,h⟩
  refine (buildInjection H s i R p (fun _ => f) spec ?_ (fun _ _ _ h => dom h.1) ?_).1
  · intro x hx
    obtain ⟨d,hd⟩ := cut H i (fun y => graphValue E f y x)
      (Core.eval (some (0 : Fin 2)) v0 (some 1)) ![f,x] (fun _ => realEval _ _ _ _)
    obtain ⟨y,hy⟩ := (r x).mp hx
    obtain ⟨z,hz,m⟩ := oi.2.1 d (fun t ht => ((hd t).mp ht).1)
      ⟨y,(hd y).mpr ⟨dom hy,hy⟩⟩
    obtain ⟨zi,v⟩ := (hd z).mp hz
    refine ⟨z,⟨v,fun t ht u => m t ((hd t).mpr ⟨dom u,u⟩) ht⟩,?_⟩
    rintro t ⟨u,n⟩
    rcases oi.2.2.2.1 t (dom u) z zi with e|e|e
    · exact e
    · exact (m t ((hd t).mpr ⟨dom u,u⟩) e).elim
    · exact (n z e v).elim
  · exact fun _ _ z _ _ h g => (hf.1.2 z (dom h.1)).unique h.1 g.1


omit [Nonempty M] in
private theorem higher (ha : isOrdSet E a) (lim : limitAt E a) (hx : E x a) :
    ∃ y, E y a ∧ E x y := by
  by_contra bad
  refine lim.2 ⟨x,fun t => ⟨fun ht => ?_,?_⟩⟩
  · rcases ha.2.2.2.1 t ht x hx with e|e|e
    · exact .inr e
    · exact .inl e
    · exact (bad ⟨t,ht,e⟩).elim
  · rintro (e|rfl)
    · exact ha.1 x hx t e
    · exact hx

private def above (E : M → M → Prop) (h i g y : M) :=
  (∀ j z, graphValue E g j z → E z y) ∧ ∀ z, graphValue E h i z → E z y

private def aboveF (h i g y : α) : Form α :=
  univ (univ ((Core.eval (↑₂ g) v1 v0).imp (Core.mem v0 (↑₂ y)))) ⊓
  univ ((Core.eval (some h) (some i) v0).imp (Core.mem v0 (some y)))

private theorem aboveReal (h i g y : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (aboveF h i g y) s ↔
      above E (s h) (s i) (s g) (s y) := by
  let _ := interpret E
  simp only [aboveF,above,univClause,Formula.realize_inf,Formula.realize_imp,
    memReal,realEval,Option.elim]

-- A default value makes the operation total even on arbitrary histories.
private def climbF (a h d i g y : α) : Form α :=
  (Core.mem y a ⊓ aboveF h i g y ⊓
    Core.ball y (aboveF (some h) (some i) (some g) v0).not) ⊔
  (Core.eq y d ⊓ Core.ball a (aboveF (some h) (some i) (some g) v0).not)

private def climb : Rule 3 := climbF (↑₃ 0) (↑₃ 1) (↑₃ 2) v2 v1 v0

private theorem climbReal (a h d i g y : M) :
    ruleValue E climb ![a,h,d] i g y ↔
      (E y a ∧ above E h i g y ∧ ∀ z, E z y → ¬ above E h i g z) ∨
      (y = d ∧ ∀ z, E z a → ¬ above E h i g z) := by
  let _ := interpret E
  simp only [ruleValue,Core.satisfies,climb,climbF,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,Formula.realize_imp,memReal,eqReal,aboveReal,
    Option.elim,and_assoc]
  rfl

private theorem climbTotal (H : modelsZF E) (ha : isOrdSet E a) (h d : M) :
    total E climb ![a,h,d] := by
  intro i _ g _
  simp only [climbReal]
  by_cases ne : ∃ z, E z a ∧ above E h i g z
  · obtain ⟨s,hs⟩ := cut H a (above E h i g)
      (aboveF (some (0 : Fin 3)) (some 1) (some 2) v0) ![h,i,g] (fun _ => aboveReal _ _ _ _ _)
    obtain ⟨y,hy,m⟩ := ha.2.1 s (fun z hz => ((hs z).mp hz).1)
      (by obtain ⟨z,hz⟩ := ne; exact ⟨z,(hs z).mpr hz⟩)
    obtain ⟨ya,v⟩ := (hs y).mp hy
    refine ⟨y,.inl ⟨ya,v,fun z zy u => m z ((hs z).mpr ⟨ha.1 y ya z zy,u⟩) zy⟩,?_⟩
    rintro z (⟨za,u,n⟩|⟨_,n⟩)
    · rcases ha.2.2.2.1 z za y ya with e|e|e
      · exact e
      · exact (m z ((hs z).mpr ⟨za,u⟩) e).elim
      · exact (n y e v).elim
    · exact (n y ya v).elim
  · refine ⟨d,.inr ⟨rfl,fun z hz u => ne ⟨z,hz,u⟩⟩,?_⟩
    rintro z (⟨za,u,_⟩|⟨e,_⟩)
    · exact (ne ⟨z,za,u⟩).elim
    · exact e


open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem seqExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : isOrdSet E a) (c : isCofinality E a k) (lim : limitAt E a) :
    ∃ f, increasingCofinal E a k f := by
  have ok := (cfInit H c).1
  obtain ⟨s,co,_,⟨u,gu,ru,ju⟩,_⟩ := c.1
  obtain ⟨h,gh,vh⟩ := Hartogs.inverse H ru ju
  obtain ⟨d,hd⟩ : ∃ d, E d a := by
    by_contra n
    exact lim.1 fun z hz => n ⟨z,hz⟩
  obtain ⟨_,recH⟩ := transfiniteRecursion.{w} climb
  obtain ⟨f,⟨gf,steps⟩,_⟩ := (recH E H ![a,h,d] (climbTotal H ha h d)).2.1 k ok
  have dom {i y} (v : graphValue E f i y) := (gf.1.1 i).mpr ⟨y,v⟩
  have into {i y} (v : graphValue E f i y) : E y a := by
    obtain ⟨g,_,z,w,r⟩ := steps i (dom v)
    obtain rfl := (gf.1.2 i (dom v)).unique v w
    rcases (climbReal _ _ _ _ _ _).mp r with e|⟨rfl,_⟩
    · exact e.1
    · assumption
  have step {i y} (v : graphValue E f i y) :
      (∀ j x, E j i → graphValue E f j x → E x y) ∧
        ∀ x, graphValue E h i x → E x y := by
    have hi := dom v
    obtain ⟨g,rg,z,w,r⟩ := steps i hi
    obtain rfl := (gf.1.2 i hi).unique v w
    rcases (climbReal _ _ _ _ _ _).mp r with ⟨_,ab,_⟩|⟨_,n⟩
    · refine ⟨?_,ab.2⟩
      rintro j x ji ⟨p,hp,q⟩
      exact ab.1 j x ⟨p,(rg p).mpr ⟨hp,j,ji,x,q⟩,q⟩
    have gg := restrOn H gf (ok.1 i hi) rg
    obtain ⟨t,rt,_⟩ := existsRange E H g
    have ta : setIncl E t a := by
      intro x hx
      obtain ⟨j,p,hp,q⟩ := (rt x).mp hx
      exact into (i := j) ⟨p,((rg p).mp hp).1,q⟩
    have bd : ∃ b, E b a ∧ setIncl E t b := by
      by_contra bad
      refine tooSmall H ac c hi ⟨ha,ta,?_⟩ (rangeInj H (ordMember ok hi) gg rt)
      intro b hb
      by_contra no
      refine bad ⟨b,hb,fun x hx => ?_⟩
      rcases ha.2.2.2.1 b hb x (ta x hx) with e|e|e
      · exact (no ⟨x,hx,.inr e⟩).elim
      · exact (no ⟨x,hx,.inl e⟩).elim
      · exact e
    obtain ⟨b,hb,sub⟩ := bd
    obtain ⟨x,hx⟩ := (gh.1.1 i).mp hi
    have xa := co.2.1 x ((gu.1.1 x).mpr ⟨i,(vh i x).mp hx⟩)
    obtain ⟨p,hp,bp,xp⟩ : ∃ p, E p a ∧ setIncl E b p ∧ E x p := by
      obtain ⟨p,hp,xp⟩ := higher ha lim xa
      rcases ha.2.2.2.1 b hb p hp with e|e|e
      · subst b; exact ⟨p,hp,fun _ t => t,xp⟩
      · exact ⟨p,hp,(ordMember ha hp).1 b e,xp⟩
      · exact ⟨b,hb,fun _ t => t,(ordMember ha hb).1 p e x xp⟩
    apply False.elim
    refine n p hp ⟨fun j t u => bp t (sub t ((rt t).mpr ⟨j,u⟩)),fun t u => ?_⟩
    rwa [(gh.1.2 i hi).unique u hx]
  obtain ⟨t,rt,_⟩ := existsRange E H f
  refine ⟨f,gf,⟨t,rt,ha,?_,?_⟩,fun i j x y ij u v => (step v).1 i x ij u⟩
  · intro y hy
    obtain ⟨i,v⟩ := (rt y).mp hy
    exact into v
  · intro b hb
    obtain ⟨x,hx,bx⟩ := co.2.2 b hb
    obtain ⟨i,ui⟩ := (gu.1.1 x).mp hx
    obtain ⟨y,v⟩ := (gf.1.1 i).mp ((ru i).mpr ⟨x,ui⟩)
    have xy := (step v).2 x ((vh i x).mpr ui)
    refine ⟨y,(rt y).mpr ⟨i,v⟩,.inl ?_⟩
    rcases bx with e|rfl
    · exact (ordMember ha (into v)).1 x xy b e
    · exact xy


private theorem regular (H : modelsZF E) (ac : satisfies E choiceAx default)
    (c : isCofinality E a k) (seq : increasingCofinal E a k f) :
    isCofinality E k k := by
  have ok := (cfInit H c).1
  refine ⟨⟨k,selfCof ok,selfCard H (cfInit H c)⟩,?_⟩
  rintro i hi ⟨s,cs,si⟩
  obtain ⟨gf,⟨t,rt,ha,ta,ct⟩,inc⟩ := seq
  obtain ⟨g,rg,_⟩ := existsRestriction E H f s
  have gg := restrOn H gf cs.2.1 rg
  obtain ⟨u,ru,_⟩ := existsRange E H g
  have lift {j y} (h : graphValue E g j y) : graphValue E f j y := by
    obtain ⟨p,hp,q⟩ := h
    exact ⟨p,((rg p).mp hp).1,q⟩
  have bij : sameSize E s u := by
    refine ⟨g,gg,ru,fun x y z h v => ?_⟩
    have dx := cs.2.1 x ((gg.1.1 x).mpr ⟨z,h⟩)
    have dy := cs.2.1 y ((gg.1.1 y).mpr ⟨z,v⟩)
    rcases ok.2.2.2.1 x dx y dy with e|e|e
    · exact e
    · exact (noSelf H z (inc x y z z e (lift h) (lift v))).elim
    · exact (noSelf H z (inc y x z z e (lift v) (lift h))).elim
  refine tooSmall H ac c hi (s := u) ⟨ha,?_,?_⟩
    (injectionTrans H (sizeInjections H bij).2 (sizeInjections H si.2.1).1)
  · intro y hy
    obtain ⟨j,v⟩ := (ru y).mp hy
    exact ta y ((rt y).mpr ⟨j,lift v⟩)
  · intro b hb
    obtain ⟨x,hx,bx⟩ := ct b hb
    obtain ⟨j,v⟩ := (rt x).mp hx
    obtain ⟨l,hl,jl⟩ := cs.2.2 j ((gf.1.1 j).mpr ⟨x,v⟩)
    obtain ⟨y,w⟩ := (gg.1.1 l).mp hl
    refine ⟨y,(ru y).mpr ⟨l,w⟩,?_⟩
    rcases jl with e|rfl
    · have xy := inc j l x y e v (lift w)
      have oy := ordMember ha (ta y ((rt y).mpr ⟨l,lift w⟩))
      rcases bx with h|rfl
      · exact .inl (oy.1 x xy b h)
      · exact .inl xy
    · rwa [← (gf.1.2 j (cs.2.1 j hl)).unique v (lift w)]

omit [Nonempty M] in
private theorem cfNonempty (c : isCofinality E a k) (ne : ¬ Omega.voidSet E a) :
    ¬ Omega.voidSet E k := by
  obtain ⟨s,co,_,⟨f,g,r,_⟩,_⟩ := c.1
  intro z
  apply ne
  intro b hb
  obtain ⟨x,hx,_⟩ := co.2.2 b hb
  obtain ⟨y,v⟩ := (g.1.1 x).mp hx
  exact z y ((r y).mpr ⟨x,v⟩)

private theorem infiniteCf (H : modelsZF E) (c : isCofinality E a k)
    (lim : limitAt E a) (seq : increasingCofinal E a k f) :
    ∃ o, Omega.leastInductive E o ∧ setIncl E o k := by
  obtain ⟨gf,⟨s,r,ha,sa,co⟩,inc⟩ := seq
  have ok := (cfInit H c).1
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  have nat := omegaOrder E H o ho
  have oo := ordOfTransitiveMembers H (a := o) nat.1 (fun x hx => (nat.2 x hx).1)
  refine ⟨o,ho,?_⟩
  have cmp := ordinalComparison E H o k oo ok
  apply cmp.2.2.2.1.mpr
  rcases cmp.1 with e|e|e
  · exact .inl e
  · exact .inr e
  exfalso
  rcases (nat.2 k e).2.2.1 with z|⟨i,_,n⟩
  · exact cfNonempty c lim.1 z
  have hi := (n i).mpr (.inr rfl)
  obtain ⟨x,v⟩ := (gf.1.1 i).mp hi
  have xa := sa x ((r x).mpr ⟨i,v⟩)
  obtain ⟨b,hb,xb⟩ := higher ha lim xa
  obtain ⟨y,hy,by'⟩ := co b hb
  obtain ⟨j,w⟩ := (r y).mp hy
  have xy : E x y := by
    rcases by' with e|rfl
    · exact (ordMember ha (sa y hy)).1 b e x xb
    · exact xb
  rcases (n j).mp ((gf.1.1 j).mpr ⟨y,w⟩) with ji|rfl
  · exact noSelf H x ((ordMember ha xa).1 y (inc j i y x ji w v) x xy)
  · exact noSelf H x (by rw [← (gf.1.2 j hi).unique v w] at xy; exact xy)


private theorem succCf (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ha : isOrdSet E a) (c : isCofinality E a k) (n : Omega.nextSet E b a) :
    ∃ z, Omega.voidSet E z ∧ Omega.nextSet E z k := by
  have ba := (n b).mpr (.inr rfl)
  obtain ⟨s,p⟩ := two H b b
  have sb : E b s := (p b).mpr (.inl rfl)
  have eqb (x) (hx : E x s) : x = b := ((p x).mp hx).elim id id
  have co : isCofinalIn E a s :=
    ⟨ha,fun x hx => (eqb x hx).symm ▸ ba,fun x hx => ⟨b,sb,(n x).mp hx⟩⟩
  have empty (i) (hi : E i k) : Omega.voidSet E i := by
    intro t ht
    let q : Form (Option (Option (Fin 1))) := Core.eq v0 (↑₂ 0)
    exact tooSmall H ac c hi co (buildInjection H s i (fun _ y => y = t) q
      (fun _ => t) (fun _ _ => Iff.rfl) (fun _ _ => ⟨t,rfl,fun _ e => e⟩)
      (fun _ _ _ e => e.symm ▸ ht)
      (fun x y _ hx hy _ _ => (eqb x hx).trans (eqb y hy).symm)).1
  obtain ⟨z,hz⟩ : ∃ z, E z k := by
    by_contra bad
    exact cfNonempty c (fun h => h b ba) fun z hz => bad ⟨z,hz⟩
  refine ⟨z,empty z hz,fun x => ⟨fun hx => .inr (voidEq H (empty x hx) (empty z hz)),?_⟩⟩
  rintro (h|rfl)
  · exact (empty z hz x h).elim
  · exact hz

theorem cofinalSequences : Specs.JointFoundations.FND02.cofinalSequences_type.{w} := by
  intro M _ E H ac a ha
  refine ⟨cfExists H ac ha,fun k c => ⟨cfInit H c,?_,fun _ => succCf H ac ha c,?_,
    fun _ => bounds H ha c⟩⟩
  · intro z
    obtain ⟨s,co,_,⟨f,g,r,_⟩,_⟩ := c.1
    apply voidEq H _ z
    intro y hy
    obtain ⟨x,v⟩ := (r y).mp hy
    exact z x (co.2.1 x ((g.1.1 x).mpr ⟨y,v⟩))
  · intro lim
    obtain ⟨f,seq⟩ := seqExists H ac ha c lim
    exact ⟨infiniteCf H c lim seq,regular H ac c seq,f,seq⟩

end JointFoundations.FND02

