import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core
open private extSet unionSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.rp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private buildInjection from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private rangeInj tooSmall selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {k s i f g a l : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private theorem subsetBound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (reg : isCofinality E k k)
    (sub : setIncl E s k) (hi : E i k) (inj : injectsInto E s i) :
    ∃ b, E b k ∧ setIncl E s b := by
  by_contra bad
  refine tooSmall H ac reg hi ⟨ok,sub,?_⟩ inj
  intro b hb
  by_contra no
  refine bad ⟨b,hb,fun x hx => ?_⟩
  rcases ok.2.2.2.1 b hb x (sub x hx) with e|e|e
  · exact (no ⟨x,hx,.inr e⟩).elim
  · exact (no ⟨x,hx,.inl e⟩).elim
  · exact e

theorem shortSequenceBound_conditional :
    Specs.JointFoundations.FND02.shortSequenceBound_type.{w} := by
  intro M _ E H ac k o hk _ _ reg i f hi hf into
  obtain ⟨r,hr,_⟩ := existsRange E H f
  have sub : setIncl E r k := by
    intro y hy
    obtain ⟨x,h⟩ := (hr y).mp hy
    exact into x y h
  obtain ⟨b,hb,u⟩ := subsetBound H ac hk.1 reg sub hi (rangeInj H (ordMember hk.1 hi) hf hr)
  exact ⟨b,hb,fun x y h => u y ((hr y).mpr ⟨x,h⟩)⟩

private def coversPre (E : M → M → Prop) (g a b : M) :=
  ∀ x y, graphValue E g x y → E y a → E x b

private def coverF (g a b : α) : Form α :=
  univ (univ ((Core.eval (↑₂ g) v1 v0).imp
    ((Core.mem v0 (↑₂ a)).imp (Core.mem v1 (↑₂ b)))))

private theorem coverReal (g a b : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (coverF g a b) v ↔
    coversPre E (v g) (v a) (v b) := by
  let _ := interpret E
  simp only [coverF,coversPre,univClause,Formula.realize_imp,realEval,memReal,Option.elim]

private def firstCover (E : M → M → Prop) (k g a b : M) :=
  E b k ∧ coversPre E g a b ∧ ∀ t, E t b → ¬ coversPre E g a t

private theorem coverExists (H : modelsZF E) (ac : satisfies E choiceAx default)
    (ok : isOrdSet E k) (reg : isCofinality E k k) (hg : graphOn E g k)
    (ig : ∀ x y z, graphValue E g x z → graphValue E g y z → x = y)
    (small : ∃ l, isCardOf E a l ∧ E l k) : ∃! b, firstCover E k g a b := by
  let P (x : M) := ∃ y, graphValue E g x y ∧ E y a
  obtain ⟨s,hs⟩ := cut H k P
    (exist (Core.eval (↑₂ (0 : Fin 2)) v1 v0 ⊓ Core.mem v0 (↑₂ 1))) ![g,a] (by
      intro x
      let _ := interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,memReal,Option.elim]
      rfl)
  have inj : injectsInto E s a := by
    refine (buildInjection H s a (graphValue E g) (Core.eval (↑₂ (0 : Fin 1)) v1 v0)
      (fun _ => g) (fun _ _ => realEval _ _ _ _)
      (fun x hx => hg.1.2 x ((hs x).mp hx).1) ?_ (fun x y z _ _ => ig x y z)).1
    intro x y hx h
    obtain ⟨hk,z,hz,ha⟩ := (hs x).mp hx
    exact (hg.1.2 x hk).unique hz h ▸ ha
  obtain ⟨l,hl,lt⟩ := small
  obtain ⟨b,hb,ub⟩ := subsetBound H ac ok reg (s := s) (fun x hx => ((hs x).mp hx).1)
    lt (injectionTrans H inj (sizeInjections H hl.2.1).1)
  have cb : coversPre E g a b := fun x y h u =>
    ub x ((hs x).mpr ⟨(hg.1.1 x).mpr ⟨y,h⟩,y,h,u⟩)
  obtain ⟨d,hd⟩ := cut H k (coversPre E g a)
    (coverF (some (0 : Fin 2)) (some 1) v0) ![g,a] (fun _ => coverReal _ _ _ _)
  obtain ⟨c,hc,m⟩ := ok.2.1 d (fun x hx => ((hd x).mp hx).1) ⟨b,(hd b).mpr ⟨hb,cb⟩⟩
  obtain ⟨ck,cc⟩ := (hd c).mp hc
  refine ⟨c,⟨ck,cc,fun t ht ct => m t ((hd t).mpr ⟨ok.1 c ck t ht,ct⟩) ht⟩,?_⟩
  rintro t ⟨tk,ct,n⟩
  rcases ok.2.2.2.1 t tk c ck with e|e|e
  · exact e
  · exact (m t ((hd t).mpr ⟨tk,ct⟩) e).elim
  · exact (n c e cc).elim

private def boundF (k g f e t b : α) : Form α :=
  exist (exist (Core.eval (↑₂ e) v1 (↑₂ t) ⊓ Core.eval (↑₂ f) v1 v0 ⊓
    Core.mem (↑₂ b) (↑₂ k) ⊓ coverF (↑₂ g) v0 (↑₂ b) ⊓
    Core.ball (↑₂ b) (coverF (↑₃ g) v1 v0).not))

private def SmallAt (E : M → M → Prop) (k a : M) := ∃ l, isCardOf E a l ∧ E l k

-- An injection of k into the union would cover k by bounded preimages.
-- Enumerate their least bounds using the internal cardinal of the index set.
private theorem ordinarySmall (H : modelsZF E) (ac : satisfies E choiceAx default)
    {o : M} (hk : isInitial E k) (ho : Omega.leastInductive E o) (sub : setIncl E o k)
    (reg : isCofinality E k k) (hf : graphOn E f i) (hi : SmallAt E k i)
    (pieces : ∀ j a, graphValue E f j a → SmallAt E k a) :
    ∃ u, (∀ x, E x u ↔ ∃ j a, graphValue E f j a ∧ E x a) ∧ SmallAt E k u := by
  obtain ⟨r,hr,_⟩ := existsRange E H f
  obtain ⟨u,hu⟩ := unionSet H r
  have un (x) : E x u ↔ ∃ j a, graphValue E f j a ∧ E x a := by
    rw [hu]
    constructor
    · rintro ⟨a,ha,hx⟩
      obtain ⟨j,h⟩ := (hr a).mp ha
      exact ⟨j,a,h,hx⟩
    · rintro ⟨j,a,h,hx⟩
      exact ⟨a,(hr a).mpr ⟨j,h⟩,hx⟩
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E H ac u
  refine ⟨u,un,m,hm,?_⟩
  by_contra bad
  have ge : E k m ∨ k = m := by
    rcases (ordinalComparison E H k m hk.1 hm.1).1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (bad h).elim
  obtain ⟨g,hg,rg,ig⟩ := (cardinalComparison E H k u k m (selfCard H hk) hm).1.mpr ge
  obtain ⟨l,⟨_,⟨e,he,re,ie⟩,_⟩,lk⟩ := hi
  let R (t b : M) := ∃ j a, graphValue E e j t ∧ graphValue E f j a ∧ firstCover E k g a b
  let p : Form (Option (Option (Fin 4))) :=
    boundF (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0
  let v : Fin 4 → M := ![k,g,f,e]
  have spec (t b) : instanceRel E p v t b ↔ R t b := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,boundF,existClause,Formula.realize_inf,realEval,
      memReal,coverReal,Core.ball,univClause,Formula.realize_imp,Formula.realize_not,Option.elim,and_assoc]
    rfl
  have total (t) (ht : E t l) : ∃! b, instanceRel E p v t b := by
    simp only [spec]
    obtain ⟨j,hj⟩ := (re t).mp ht
    have ji := (he.1.1 j).mpr ⟨t,hj⟩
    obtain ⟨a,ha,_⟩ := hf.1.2 j ji
    obtain ⟨b,hb,unique⟩ := coverExists H ac hk.1 reg hg ig (pieces j a ha)
    refine ⟨b,⟨j,a,hj,ha,hb⟩,?_⟩
    rintro c ⟨j',a',hj',ha',hc⟩
    obtain rfl := ie j j' t hj hj'
    obtain rfl := (hf.1.2 j ji).unique ha ha'
    exact unique c hc
  obtain ⟨d,⟨hd,vals⟩,_⟩ := exactGraph E H p v l total
  simp only [spec] at vals
  have into (t b) (h : graphValue E d t b) : E b k := by
    obtain ⟨_,j,a,_,_,hb⟩ := (vals t b).mp h
    exact hb.1
  obtain ⟨z,hz,top⟩ := shortSequenceBound_conditional E H ac k o hk ho sub reg l d lk hd into
  obtain ⟨x,hx,_⟩ := hg.1.2 z hz
  obtain ⟨j,a,ha,xa⟩ := (un x).mp (rg z x hx)
  obtain ⟨t,ht,_⟩ := he.1.2 j ((hf.1.1 j).mpr ⟨a,ha⟩)
  obtain ⟨b,hb,_⟩ := coverExists H ac hk.1 reg hg ig (pieces j a ha)
  have bz := top t b ((vals t b).mpr ⟨(re t).mpr ⟨j,ht⟩,j,a,ht,ha,hb⟩)
  exact hk.1.2.2.1 z hz ((ordMember hk.1 hz).1 b bz z (hb.2.1 z x hx xa))

private def tagSet (E : M → M → Prop) (j a s : M) :=
  ∀ p, E p s ↔ ∃ x, E x a ∧ kuratowski E j x p

private theorem makeTags (H : modelsZF E) (j a : M) :
    ∃ s, tagSet E j a s ∧ sameSize E a s := by
  let p : Form (Option (Option (Fin 1))) := Core.pair (↑₂ 0) v1 v0
  have spec (x y) : instanceRel E p (fun _ => j) x y ↔ kuratowski E j x y :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) =>
      i.elim y (fun t => t.elim x (fun _ => j))) (↑₂ 0) v1 v0).1
  have total (x) (_ : E x a) : ∃! y, instanceRel E p (fun _ => j) x y := by
    simp only [spec]
    exact pairExists E H j x
  obtain ⟨f,⟨hf,vals⟩,_⟩ := exactGraph E H p (fun _ => j) a total
  simp only [spec] at vals
  obtain ⟨s,hs,_⟩ := existsRange E H f
  refine ⟨s,fun y => (hs y).trans (exists_congr fun x => vals x y),f,hf,hs,?_⟩
  intro x y z hx hy
  exact ((pairEquality E H j x j y z z ((vals x z).mp hx).2
    ((vals y z).mp hy).2).mp rfl).2

private def tagF (f j s : α) : Form α :=
  exist (Core.eval (some f) (some j) v0 ⊓
    univ ((Core.mem v0 (↑₂ s)).iff (Core.bex v1 (Core.pair (↑₃ j) v0 v1))))

theorem smallUnions_conditional : Specs.JointFoundations.FND02.smallUnions_type.{w} := by
  intro M _ E H ac k o hk ho sub reg i f hf hi pieces
  refine ⟨?_,ordinarySmall H ac hk ho sub reg hf hi pieces⟩
  let p : Form (Option (Option (Fin 1))) := tagF (↑₂ 0) v1 v0
  have spec (j s) : instanceRel E p (fun _ => f) j s ↔
      ∃ a, graphValue E f j a ∧ tagSet E j a s := by
    let _ := interpret E
    simp only [instanceRel,Core.satisfies,p,tagF,tagSet,existClause,univClause,
      Core.bex,Formula.realize_inf,Formula.realize_iff,memReal,realEval,Hartogs.rp,Option.elim]
  have total (j) (hj : E j i) : ∃! s, instanceRel E p (fun _ => f) j s := by
    simp only [spec]
    obtain ⟨a,ha,_⟩ := hf.1.2 j hj
    obtain ⟨s,hs,_⟩ := makeTags H j a
    refine ⟨s,⟨a,ha,hs⟩,?_⟩
    rintro t ⟨b,hb,ht⟩
    obtain rfl := (hf.1.2 j hj).unique ha hb
    exact extSet H fun x => (ht x).trans (hs x).symm
  obtain ⟨d,⟨hd,vals⟩,_⟩ := exactGraph E H p (fun _ => f) i total
  simp only [spec] at vals
  have small (j s) (h : graphValue E d j s) : SmallAt E k s := by
    obtain ⟨_,a,ha,hs⟩ := (vals j s).mp h
    obtain ⟨t,ht,eq⟩ := makeTags H j a
    obtain rfl : s = t := extSet H fun x => (hs x).trans (ht x).symm
    obtain ⟨l,hl,lt⟩ := pieces j a ha
    obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E H ac s
    obtain rfl := (cardinalComparison E H a s l m hl hm).2.mp eq
    exact ⟨l,hm,lt⟩
  obtain ⟨u,hu,sm⟩ := ordinarySmall H ac hk ho sub reg hd hi small
  refine ⟨u,fun y => (hu y).trans ?_,sm⟩
  constructor
  · rintro ⟨j,s,h,hy⟩
    obtain ⟨_,a,ha,hs⟩ := (vals j s).mp h
    obtain ⟨x,hx,q⟩ := (hs y).mp hy
    exact ⟨j,a,x,ha,hx,q⟩
  · rintro ⟨j,a,x,ha,hx,q⟩
    obtain ⟨s,hs,_⟩ := makeTags H j a
    exact ⟨j,s,(vals j s).mpr ⟨(hf.1.1 j).mpr ⟨a,ha⟩,a,ha,hs⟩,(hs y).mpr ⟨x,hx,q⟩⟩

end JointFoundations.FND02

universe v8_closure_2a1319e2a57943b2_u0
theorem _root_.«JointFoundations».«FND02».«shortSequenceBound» : _root_.«Specs».«JointFoundations».«FND02».«shortSequenceBound_type».{v8_closure_2a1319e2a57943b2_u0} :=
  @_root_.«JointFoundations».«FND02».«shortSequenceBound_conditional».{v8_closure_2a1319e2a57943b2_u0}
theorem _root_.«JointFoundations».«FND02».«smallUnions» : _root_.«Specs».«JointFoundations».«FND02».«smallUnions_type».{v8_closure_2a1319e2a57943b2_u0} :=
  @_root_.«JointFoundations».«FND02».«smallUnions_conditional».{v8_closure_2a1319e2a57943b2_u0}
