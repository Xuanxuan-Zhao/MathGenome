import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Recursion Core.OrdinalRec
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private higher tooSmall rangeInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private largerInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}

private theorem cfReal (i j : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.cofinality i j) s ↔ isCofinality E (s i) (s j) :=
  (cofinalRealize E s i j).2.1

theorem cofinalityFacts : Specs.JointFoundations.FND02.cofinalityFacts_type.{w} := by
  refine ⟨cofinalSequences,successorRegularity,hartogsSuccessor,?_⟩
  intro M _ E H ac α s k h
  have ik := ((sizeRealize E s k k).2.2.2.mp h).1
  have uniq := (cofinalSequences E H ac _ ik.1).1
  refine ⟨(cofinalRealize E s k k).2.2.trans (and_iff_right h),?_⟩
  let _ := interpret E
  unfold Core.satisfies at h
  simp only [Core.satisfies,Core.singularCardinal,Formula.realize_inf,existClause,
    cfReal,Formula.realize_not,eqReal,Option.elim]
  constructor
  · rintro ⟨_,t,ht,ne⟩ e
    exact ne (uniq.unique ht e)
  · intro n
    obtain ⟨t,ht,_⟩ := uniq
    exact ⟨h,t,ht,fun e => n (e ▸ ht)⟩

namespace Aleph
private def InfCard (E : M → M → Prop) (k : M) :=
  isInitial E k ∧ ∃ o, Omega.leastInductive E o ∧ setIncl E o k

private def fresh (E : M → M → Prop) (g k : M) :=
  InfCard E k ∧ ¬ ∃ j, graphValue E g j k

private def freshF (g k : α) := Core.infiniteCardinal k ⊓ (Core.rangeEntry g k).not

private theorem infReal (k : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (Core.infiniteCardinal k) s ↔ InfCard E (s k) :=
  (sizeRealize E s k k).2.2.2

private theorem freshReal (g k : α) (s : α → M) :
    @Formula.Realize L M (interpret E) α (freshF g k) s ↔ fresh E (s g) (s k) := by
  let _ := interpret E
  simp only [freshF,Core.rangeEntry,Formula.realize_inf,infReal,Formula.realize_not,
    existClause,realEval,Option.elim,fresh]

private def step : Rule 0 :=
  freshF (some none) none ⊓ Core.ball none (freshF (some (some none)) none).not

private theorem stepReal (i g y : M) :
    ruleValue E step Fin.elim0 i g y ↔ fresh E g y ∧ ∀ z, E z y → ¬ fresh E g z := by
  let _ := interpret E
  simp only [ruleValue,Core.satisfies,step,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,freshReal,memReal,Option.elim]

private theorem stepTotal (H : modelsZF E) (ac : satisfies E choiceAx default) :
    total E step Fin.elim0 := by
  intro i _ g _
  simp only [stepReal]
  obtain ⟨r,hr,_⟩ := existsRange E H g
  obtain ⟨u,hu⟩ := unionSet H r
  obtain ⟨c,⟨hc,_⟩,_⟩ := cardinalExists E H ac u
  obtain ⟨b,cb,ib,ob,_⟩ := regularAbove E H ac c hc.1
  have fb : fresh E g b := by
    refine ⟨⟨ib,ob⟩,fun h => largerInitial H ib cb ?_⟩
    exact injectionTrans H (inclusionInjection H fun t ht =>
      (hu t).mpr ⟨b,(hr b).mpr h,ht⟩) (sizeInjections H hc.2.1).1
  obtain ⟨d,hd⟩ := cut H b (fresh E g) (freshF (some (0 : Fin 1)) none)
    (fun _ => g) (fun _ => freshReal _ _ _)
  have ex : ∃ y, fresh E g y ∧ ∀ z, E z y → ¬ fresh E g z := by
    by_cases ne : ∃ x, E x d
    · obtain ⟨y,hy,m⟩ := ib.1.2.1 d (fun x hx => ((hd x).mp hx).1) ne
      obtain ⟨yb,fy⟩ := (hd y).mp hy
      exact ⟨y,fy,fun z zy fz => m z ((hd z).mpr ⟨ib.1.1 y yb z zy,fz⟩) zy⟩
    · exact ⟨b,fb,fun z zb fz => ne ⟨z,(hd z).mpr ⟨zb,fz⟩⟩⟩
  obtain ⟨y,fy,m⟩ := ex
  refine ⟨y,⟨fy,m⟩,?_⟩
  rintro z ⟨fz,n⟩
  rcases (ordinalComparison E H z y fz.1.1.1 fy.1.1.1).1 with h|h|h
  · exact (m z h fz).elim
  · exact h
  · exact (n y h fy).elim

variable {A : M → M → Prop} {i j k l o : M}

private theorem stage (a : onOrd E step Fin.elim0 A) (v : A i k) :
    InfCard E k ∧ (∀ j, E j i → ¬ A j k) ∧
      ∀ t, E t k → InfCard E t → ∃ j, E j i ∧ A j t := by
  obtain ⟨uniq,g,hg,ev,y,vy,s⟩ := a.2 i (a.1 i k v)
  obtain rfl := uniq.unique v vy
  obtain ⟨⟨ik,n⟩,m⟩ := (stepReal _ _ _).mp s
  refine ⟨ik,fun j h w => n ⟨j,(ev j h k).mpr w⟩,?_⟩
  intro t ht it
  by_contra bad
  refine m t ht ⟨it,?_⟩
  rintro ⟨j,h⟩
  have ji := (hg.1.1 j).mpr ⟨t,h⟩
  exact bad ⟨j,ji,(ev j ji t).mp h⟩

private theorem mono (H : modelsZF E) (a : onOrd E step Fin.elim0 A)
    (v : A i k) (w : A j l) (ij : E i j) : E k l := by
  obtain ⟨ik,_,prior⟩ := stage a v
  obtain ⟨il,n,_⟩ := stage a w
  rcases (ordinalComparison E H k l ik.1.1 il.1.1).1 with h|rfl|h
  · exact h
  · exact (n i ij v).elim
  · obtain ⟨t,ti,u⟩ := prior l h il
    exact (n t ((a.1 j l w).1 i ij t ti) u).elim

private theorem inj (H : modelsZF E) (a : onOrd E step Fin.elim0 A)
    (v : A i k) (w : A j k) : i = j := by
  rcases (ordinalComparison E H i j (a.1 i k v) (a.1 j k w)).1 with h|h|h
  · exact ((stage a w).2.1 i h v).elim
  · exact h
  · exact ((stage a v).2.1 j h w).elim

private theorem onto (H : modelsZF E) (a : onOrd E step Fin.elim0 A)
    (ik : InfCard E k) : ∃! i, A i k := by
  suffices ∃ i, A i k by
    obtain ⟨i,h⟩ := this
    exact ⟨i,h,fun _ w => inj H a w h⟩
  by_contra bad
  obtain ⟨l,sl,_⟩ := hartogsSuccessor E H k ik.1
  obtain ⟨_,g,hg,ev,_⟩ := a.2 l sl.2.1.1
  have val {t y} (h : graphValue E g t y) : A t y :=
    (ev t ((hg.1.1 t).mpr ⟨y,h⟩) y).mp h
  refine (successorBounds E H k l sl).1 ⟨g,hg,?_,fun _ _ _ v w => inj H a (val v) (val w)⟩
  intro t y h
  obtain ⟨iy,_,m⟩ := stage a (val h)
  rcases (ordinalComparison E H y k iy.1.1 ik.1.1).1 with e|rfl|e
  · exact e
  · exact (bad ⟨t,val h⟩).elim
  · obtain ⟨j,_,w⟩ := m k e ik
    exact (bad ⟨j,w⟩).elim

private theorem succ (H : modelsZF E) (a : onOrd E step Fin.elim0 A)
    (v : A i k) (w : A j l) (n : Omega.nextSet E i j) : isSuccessorCardinal E k l := by
  obtain ⟨⟨ik,o,ho,ok⟩,_,_⟩ := stage a v
  obtain ⟨il,_,m⟩ := stage a w
  refine ⟨ik,il.1,mono H a v w ((n i).mpr (.inr rfl)),?_⟩
  rintro t ht ⟨it,kt⟩
  obtain ⟨u,hu,r⟩ := m t ht ⟨it,o,ho,fun x h => it.1.1 k kt x (ok x h)⟩
  apply noSelf H k
  rcases (n u).mp hu with e|rfl
  · exact ik.1.1 t (mono H a r v e) k kt
  · obtain rfl := (a.2 u (a.1 u k v)).1.unique v r
    exact kt

private theorem continuous (H : modelsZF E) (a : onOrd E step Fin.elim0 A)
    (v : A i k) (lim : limitAt E i) :
    ∀ x, E x k ↔ ∃ j l, E j i ∧ A j l ∧ E x l := by
  have oi := a.1 i k v
  obtain ⟨ik,_,m⟩ := stage a v
  obtain ⟨_,g,hg,ev,_⟩ := a.2 i oi
  obtain ⟨r,hr,_⟩ := existsRange E H g
  have range (l) : E l r ↔ ∃ j, E j i ∧ A j l := by
    rw [hr]
    constructor
    · rintro ⟨j,h⟩
      have ji := (hg.1.1 j).mpr ⟨l,h⟩
      exact ⟨j,ji,(ev j ji l).mp h⟩
    · rintro ⟨j,h,w⟩
      exact ⟨j,(ev j h l).mpr w⟩
  have init (l) (h : E l r) : InfCard E l := by
    obtain ⟨j,_,w⟩ := (range l).mp h
    exact (stage a w).1
  obtain ⟨_,u,hu,ou,_⟩ := ordinalFamily E H r (fun l h => (init l h).1.1)
  have sub (l) (h : E l r) : setIncl E l u := fun x hx => (hu x).mpr ⟨l,h,hx⟩
  have iu : isInitial E u := by
    refine ⟨ou,?_⟩
    intro t ht eq
    obtain ⟨l,hl,tl⟩ := (hu t).mp ht
    exact largerInitial H (init l hl).1 tl
      (injectionTrans H (inclusionInjection H (sub l hl)) (sizeInjections H eq).1)
  have fu : InfCard E u := by
    obtain ⟨j,hj⟩ : ∃ j, E j i := by
      by_contra n
      exact lim.1 fun j hj => n ⟨j,hj⟩
    obtain ⟨l,w,_⟩ := (a.2 j (ordMember oi hj)).1
    obtain ⟨_,o,ho,ol⟩ := (stage a w).1
    exact ⟨iu,o,ho,fun x hx => sub l ((range l).mpr ⟨j,hj,w⟩) x (ol x hx)⟩
  have ku : setIncl E k u := by
    apply (ordinalComparison E H k u ik.1.1 ou).2.2.2.1.mpr
    rcases (ordinalComparison E H k u ik.1.1 ou).1 with e|e|e
    · exact .inl e
    · exact .inr e
    obtain ⟨j,hj,w⟩ := m u e fu
    obtain ⟨t,ht,jt⟩ := higher oi lim hj
    obtain ⟨l,p,_⟩ := (a.2 t (ordMember oi ht)).1
    exact (noSelf H u (sub l ((range l).mpr ⟨t,ht,p⟩) u (mono H a w p jt))).elim
  intro x
  constructor
  · intro hx
    obtain ⟨l,hl,xl⟩ := (hu x).mp (ku x hx)
    obtain ⟨j,hj,w⟩ := (range l).mp hl
    exact ⟨j,l,hj,w,xl⟩
  · rintro ⟨j,l,hj,w,xl⟩
    exact ik.1.1.1 l (mono H a w v hj) x xl

private theorem omegaCase (H : modelsZF E) (ac : satisfies E choiceAx default)
    (a : onOrd E step Fin.elim0 A) (ho : Omega.leastInductive E o) (v : A o k) :
    isCofinality E k o ∧
      ∃ f, increasingCofinal E k o f ∧ ∀ i l, graphValue E f i l ↔ E i o ∧ A i l := by
  have io := omegaInitial H ac ho
  have lim := infiniteInitialLimit E H o o io ho (fun _ h => h)
  obtain ⟨ik,p,hp,pk⟩ := (stage a v).1
  obtain ⟨_,f,hf,ev,_⟩ := a.2 o io.1
  obtain ⟨s,hs,_⟩ := existsRange E H f
  have val (i l) : graphValue E f i l ↔ E i o ∧ A i l := by
    constructor
    · intro h
      have hi := (hf.1.1 i).mpr ⟨l,h⟩
      exact ⟨hi,(ev i hi l).mp h⟩
    · exact fun h => (ev i h.1 l).mpr h.2
  have co : isCofinalIn E k s := by
    refine ⟨ik.1,?_,?_⟩
    · intro l hl
      obtain ⟨i,h⟩ := (hs l).mp hl
      obtain ⟨hi,w⟩ := (val i l).mp h
      exact mono H a w v hi
    · intro x hx
      obtain ⟨i,l,hi,w,xl⟩ := (continuous H a v lim x).mp hx
      exact ⟨l,(hs l).mpr ⟨i,(ev i hi l).mpr w⟩,.inl xl⟩
  refine ⟨?_,f,⟨hf,⟨s,hs,co⟩,fun i j x y ij u w =>
    mono H a ((val i x).mp u).2 ((val j y).mp w).2 ij⟩,val⟩
  obtain ⟨⟨c,hc,_⟩,facts⟩ := cofinalSequences E H ac k ik.1
  obtain ⟨ic,_,_,limitFacts,_⟩ := facts c hc
  obtain ⟨⟨b,hb,bc⟩,_⟩ := limitFacts (infiniteInitialLimit E H k p ik hp pk)
  have oc : setIncl E o c := fun x h => bc x (ho.2 b hb.1 x h)
  rcases (ordinalComparison E H o c io.1 ic.1).2.2.2.1.mp oc with e|e
  · exact (tooSmall H ac hc e co (rangeInj H io.1 hf hs)).elim
  · exact e.symm ▸ hc

end Aleph

theorem alephEnumeration : Specs.JointFoundations.FND02.alephEnumeration_type.{w} := by
  obtain ⟨q,r⟩ := transfiniteRecursion.{w} Aleph.step
  refine ⟨q,?_⟩
  intro M _ E H ac
  let A := instanceRel E q Fin.elim0
  have a : onOrd E Aleph.step Fin.elim0 A := (r E H Fin.elim0 (Aleph.stepTotal H ac)).1
  refine ⟨fun i hi => (a.2 i hi).1,fun i k v => ⟨a.1 i k v,(Aleph.stage a v).1⟩,
    fun k o ik ho ok => Aleph.onto H a ⟨ik,o,ho,ok⟩,
    fun _ _ _ _ => Aleph.mono H a,fun _ _ _ _ => Aleph.succ H a,
    fun _ _ v lim => ⟨(Aleph.stage a v).1.1,Aleph.continuous H a v lim⟩,?_⟩
  intro o ho
  refine ⟨?_,fun _ => Aleph.omegaCase H ac a ho⟩
  have io := omegaInitial H ac ho
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨u,hu,one⟩ := ho.1.2 z hz
  obtain ⟨v,hv,two⟩ := ho.1.2 u hu
  obtain ⟨k,w,_⟩ := (a.2 z (ordMember io.1 hz)).1
  obtain ⟨⟨ik,p,hp,pk⟩,_,m⟩ := Aleph.stage a w
  have ok : setIncl E o k := fun x h => pk x (ho.2 p hp.1 x h)
  have e : o = k := by
    rcases (ordinalComparison E H o k io.1 ik.1).2.2.2.1.mp ok with h|h
    · obtain ⟨j,hj,_⟩ := m o h ⟨io,o,ho,fun _ t => t⟩
      exact (zero j hj).elim
    · exact h
  subst k
  obtain ⟨b,t,_⟩ := (a.2 u (ordMember io.1 hu)).1
  obtain ⟨c,s,_⟩ := (a.2 v (ordMember io.1 hv)).1
  exact ⟨z,u,v,b,c,zero,one,two,w,t,s,Aleph.succ H a w t one,Aleph.succ H a t s two⟩

end JointFoundations.FND02
