import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewChoice
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.MAViewChoice
open Core Core.Names Core.Forcing NameProof
open private extSet two memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal useOne oneReal checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private Enumeration.fromChoice Enumeration.enumerate Enumeration.eligible from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

variable {A Y : Type w} [Nonempty A] [Nonempty Y]
  {E : A → A → Prop} {J : Y → Y → Prop} {N : Names.Codes} {C : Atomic.Codes}
  {P R t a b c x y z : A} {G : Set A} {v j : A → Y}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))

private def doubleton (E : A → A → Prop) (t a b c : A) :=
  ∀ z, E z c ↔ kuratowski E a t z ∨ kuratowski E b t z

private def ordered (E : A → A → Prop) (t a b c : A) :=
  ∃ u r, doubleton E t a a u ∧ doubleton E t a b r ∧ doubleton E t u r c

private theorem doubleEx (H : modelsZF E) (t a b : A) : ∃! c, doubleton E t a b c := by
  obtain ⟨x,hx,ux⟩ := pairExists E H a t
  obtain ⟨y,hy,uy⟩ := pairExists E H b t
  obtain ⟨c,hc⟩ := two H x y
  have h : doubleton E t a b c := by
    intro z
    rw [hc]
    exact or_congr ⟨fun e => e.symm ▸ hx,ux z⟩ ⟨fun e => e.symm ▸ hy,uy z⟩
  exact ⟨c,h,fun d hd => extSet H fun z => (hd z).trans (h z).symm⟩

private theorem orderedEx (H : modelsZF E) (t a b : A) : ∃! c, ordered E t a b c := by
  obtain ⟨u,hu,uu⟩ := doubleEx H t a a
  obtain ⟨r,hr,ur⟩ := doubleEx H t a b
  obtain ⟨c,hc,uc⟩ := doubleEx H t u r
  refine ⟨c,⟨u,r,hu,hr,hc⟩,?_⟩
  rintro d ⟨m,n,hm,hn,hd⟩
  rw [uu m hm,ur n hn] at hd
  exact uc d hd

omit [Nonempty Y] in
private theorem doubleEval (H : modelsZF E) (lawsN : laws E N)
    (s : TwoStep.View E C P R G J v) (ht : E t P) (tg : t ∈ G)
    (na : isName E P a) (nb : isName E P b) (h : doubleton E t a b c) :
    isName E P c ∧ twoSet J (v a) (v b) (v c) := by
  have nc : isName E P c := by
    apply (lawsN.1 P c).mp
    apply (lawsN.2.1 P c).mpr
    intro z hz
    rcases (h z).mp hz with k|k
    · exact ⟨a,(lawsN.1 P a).mpr na,t,ht,k⟩
    exact ⟨b,(lawsN.1 P b).mpr nb,t,ht,k⟩
  refine ⟨nc,fun y => (s.eval c nc y).trans ?_⟩
  constructor
  · rintro ⟨p,_,x,⟨z,hz,k⟩,rfl⟩
    rcases (h z).mp hz with m|m
    · exact .inl (congrArg v (TwoStep.Data.unique H k m).1)
    exact .inr (congrArg v (TwoStep.Data.unique H k m).1)
  rintro (rfl|rfl)
  · obtain ⟨z,k,_⟩ := pairExists E H a t
    exact ⟨t,tg,a,⟨z,(h z).mpr (.inl k),k⟩,rfl⟩
  obtain ⟨z,k,_⟩ := pairExists E H b t
  exact ⟨t,tg,b,⟨z,(h z).mpr (.inr k),k⟩,rfl⟩

omit [Nonempty Y] in
private theorem orderedEval (H : modelsZF E) (lawsN : laws E N)
    (s : TwoStep.View E C P R G J v) (ht : E t P) (tg : t ∈ G)
    (na : isName E P a) (nb : isName E P b) (h : ordered E t a b c) :
    isName E P c ∧ kuratowski J (v a) (v b) (v c) := by
  obtain ⟨u,r,hu,hr,hc⟩ := h
  obtain ⟨nu,du⟩ := doubleEval H lawsN s ht tg na na hu
  obtain ⟨nr,dr⟩ := doubleEval H lawsN s ht tg na nb hr
  obtain ⟨nc,dc⟩ := doubleEval H lawsN s ht tg nu nr hc
  exact ⟨nc,v u,du,v r,dr,dc⟩

private def doubleF {α : Type} (t a b c : α) : Form α :=
  exactSet (Core.pair (some a) (some t) v0 ⊔ Core.pair (some b) (some t) v0) c

private def orderedF {α : Type} (t a b c : α) : Form α :=
  exist (exist (doubleF (s₂ t) (s₂ a) (s₂ a) v1 ⊓
    doubleF (s₂ t) (s₂ a) (s₂ b) v0 ⊓ doubleF (s₂ t) v1 v0 (s₂ c)))

private theorem orderedReal {α : Type} (t a b c : α) (u : α → A) :
    @Formula.Realize L A (interpret E) α (orderedF t a b c) u ↔
    ordered E (u t) (u a) (u b) (u c) := by
  let _ := interpret E
  simp only [orderedF,doubleF,exactSet,existClause,univClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_iff,memReal,pairReal,Option.elim,ordered,doubleton,and_assoc]

private def entry (E : A → A → Prop) (N : Names.Codes) (t g i z : A) :=
  ∃ a b c, check E N t i a ∧ graphValue E g i b ∧ ordered E t a b c ∧ kuratowski E c t z

private def entryF (N : Names.Codes) : ClassRec.Rel 2 :=
  let t := s₃ (s₂ (0 : Fin 2))
  exist (exist (exist (useOne N.checkF t (s₃ v1) v2 ⊓
    Core.eval (s₃ (s₂ 1)) (s₃ v1) v1 ⊓ orderedF t v2 v1 v0 ⊓ Core.pair v0 t v3)))

private theorem entryReal (N : Names.Codes) (t g i z : A) :
    instanceRel E (entryF N) ![t,g] i z ↔ entry E N t g i z := by
  let _ := interpret E
  unfold instanceRel Core.satisfies
  simp only [entryF,existClause,Formula.realize_inf,oneReal,realEval,orderedReal,pairReal,
    Option.elim,and_assoc]
  rfl

open private Enumeration.selector Enumeration.subsets Enumeration.transport Enumeration.wellIff
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

private theorem listOfSelector (H : modelsZF E) {d c : A} (sel : Enumeration.selector E d c) :
    ∃ r g, isOrdSet E r ∧ graphOn E g r ∧ isRange E g d ∧
      ∀ i j x, graphValue E g i x → graphValue E g j x → i = j := by
  obtain ⟨p,hp,_⟩ := existsProduct E H d d
  obtain ⟨r,g,hr,hg,into,inc,stop⟩ := Enumeration.enumerate H sel p
  have onto (y) (hy : E y d) : ∃ i, graphValue E g i y := by
    by_contra miss
    apply stop y hy
    intro i x hx
    obtain ⟨z,k,_⟩ := pairExists E H x y
    exact ⟨into i x hx,fun e => miss ⟨i,e ▸ hx⟩,z,
      (hp z).mpr ⟨x,into i x hx,y,hy,k⟩,k⟩
  refine ⟨r,g,hr,hg,fun y => ⟨onto y,fun ⟨i,h⟩ => into i y h⟩,?_⟩
  intro i j x u v
  rcases hr.2.2.2.1 i ((hg.1.1 i).mpr ⟨x,u⟩) j ((hg.1.1 j).mpr ⟨x,v⟩) with e|l|l
  · exact e
  · exact ((inc i j x x l u v).1 rfl).elim
  exact ((inc j i x x l v u).1 rfl).elim

omit [Nonempty A] in
private theorem checkedOrdinal (H : modelsZF J)
    (el : ∀ x y, J y (j x) ↔ ∃ z, E z x ∧ j z = y)
    (o : isOrdSet E a) : isOrdSet J (j a) := by
  have tr (b) (hb : transSet E b) : transSet J (j b) := by
    intro x hx y hy
    obtain ⟨m,hm,rfl⟩ := (el b x).mp hx
    obtain ⟨n,hn,rfl⟩ := (el m y).mp hy
    exact (el b _).mpr ⟨n,hb m hm n hn,rfl⟩
  apply ordOfTransitiveMembers H (tr a o.1)
  intro x hx
  obtain ⟨m,hm,rfl⟩ := (el a x).mp hx
  exact tr m (ordMember o hm).1

private theorem makeName (H : modelsZF E) (l : laws E N) (t : A) {g r : A}
    (hg : graphOn E g r) :
    ∃ f, ∀ z, E z f ↔ ∃ i, E i r ∧ entry E N t g i z := by
  have unique (i) (hi : E i r) : ∃! z, entry E N t g i z := by
    obtain ⟨a,ha,ua⟩ := (l.2.2.1 t).1 i
    obtain ⟨b,hb,ub⟩ := hg.1.2 i hi
    obtain ⟨c,hc,uc⟩ := orderedEx H t a b
    obtain ⟨z,hz,uz⟩ := pairExists E H c t
    refine ⟨z,⟨a,b,c,ha,hb,hc,hz⟩,?_⟩
    rintro w ⟨m,n,q,hm,hn,hq,hw⟩
    rw [ua m hm,ub n hn] at hq
    rw [uc q hq] at hw
    exact uz w hw
  obtain ⟨f,hf,_⟩ := exactImage E H (entryF N) ![t,g] r (by
    intro i hi
    simp_rw [entryReal]
    exact unique i hi)
  simp_rw [entryReal] at hf
  exact ⟨f,hf⟩

open private TwoStep.child from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep

private def covers (J : Y → Y → Prop) (B r f : Y) :=
  isOrdSet J r ∧ (∀ x, J x B → ∃ i, J i r ∧ graphValue J f i x) ∧
    ∀ i x y, graphValue J f i x → graphValue J f i y → x = y

private theorem cover (d : TwoStep.Data E C P R) (l : laws E N)
    (top : greatest E P R t) (s : TwoStep.View E C P R G J v)
    (inj : Function.Injective j) (el : ∀ x y, J y (j x) ↔ ∃ z, E z x ∧ j z = y)
    (read : ∀ x a, check E N t x a → v a = j x) (H : modelsZF J) (B : Y) :
    ∃ r f, covers J B r f := by
  obtain ⟨τ,nτ,rfl⟩ := s.onto B
  obtain ⟨D,hd,_⟩ := existsDomain E d.H τ
  obtain ⟨u,sel⟩ := Enumeration.fromChoice d.H D d.ac
  obtain ⟨r,g,hr,hg,ran,_⟩ := listOfSelector d.H sel
  obtain ⟨f,hf⟩ := makeName d.H l t hg
  obtain ⟨p,hp⟩ := s.gen.1.2.1
  have tg := s.gen.1.2.2.1 p hp t top.1 (top.2 p (s.gen.1.1 p hp))
  have pairVal {i a b c} (ha : check E N t i a) (hb : graphValue E g i b)
      (hc : ordered E t a b c) : isName E P c ∧ kuratowski J (j i) (v b) (v c) := by
    obtain ⟨q,hq⟩ := (hd b).mp ((ran b).mpr ⟨i,hb⟩)
    have na := (l.1 P a).mp (checkFacts d.H l P t P top.1 top.1 i a ha).1
    rw [← read i a ha]
    exact orderedEval d.H l s top.1 tg na (TwoStep.child d.H nτ hq) hc
  have nf : isName E P f := by
    apply (l.1 P f).mp
    apply (l.2.1 P f).mpr
    intro z hz
    obtain ⟨i,_,a,b,c,ha,hb,hc,k⟩ := (hf z).mp hz
    exact ⟨c,(l.1 P c).mpr (pairVal ha hb hc).1,t,top.1,k⟩
  have decode {m x} (e : graphValue J (v f) m x) :
      ∃ i b, graphValue E g i b ∧ m = j i ∧ x = v b := by
    obtain ⟨y,hy,k⟩ := e
    obtain ⟨q,_,w,⟨z,hz,kz⟩,rfl⟩ := (s.eval f nf y).mp hy
    obtain ⟨i,_,a,b,c,ha,hb,hc,kc⟩ := (hf z).mp hz
    obtain ⟨rfl,rfl⟩ := TwoStep.Data.unique d.H kz kc
    exact ⟨i,b,hb,TwoStep.Data.unique H k (pairVal ha hb hc).2⟩
  refine ⟨j r,v f,checkedOrdinal H el hr,?_,?_⟩
  · intro x hx
    obtain ⟨q,_,b,hb,rfl⟩ := (s.eval τ nτ x).mp hx
    obtain ⟨i,hi⟩ := (ran b).mp ((hd b).mpr ⟨q,hb⟩)
    have ir := (hg.1.1 i).mpr ⟨b,hi⟩
    obtain ⟨a,ha,_⟩ := (l.2.2.1 t).1 i
    obtain ⟨c,hc,_⟩ := orderedEx d.H t a b
    obtain ⟨z,k,_⟩ := pairExists E d.H c t
    have hz := (hf z).mpr ⟨i,ir,a,b,c,ha,hi,hc,k⟩
    exact ⟨j i,(el r _).mpr ⟨i,ir,rfl⟩,v c,
      (s.eval f nf _).mpr ⟨t,tg,c,⟨z,hz,k⟩,rfl⟩,(pairVal ha hi hc).2⟩
  intro m x y hx hy
  obtain ⟨i,b,hb,rfl,rfl⟩ := decode hx
  obtain ⟨k,c,hc,e,rfl⟩ := decode hy
  obtain rfl := inj e
  exact congrArg v ((hg.1.2 i ((hg.1.1 i).mpr ⟨b,hb⟩)).unique hb hc)

private def firstValue (J : Y → Y → Prop) (r f S x : Y) :=
  J x S ∧ ∃ i, J i r ∧ graphValue J f i x ∧
    ∀ k, J k i → ¬ ∃ y, J y S ∧ graphValue J f k y

private def firstF : ClassRec.Rel 2 :=
  Core.mem v0 v1 ⊓ Core.bex (s₂ 0) (Core.eval (s₃ 1) v0 v1 ⊓
    Core.ball v0 (Core.bex v3 (Core.eval (s₂ (s₃ 1)) v1 v0)).not)

private theorem firstReal (r f S x : Y) :
    instanceRel J firstF ![r,f] S x ↔ firstValue J r f S x := by
  let _ := interpret J
  unfold instanceRel Core.satisfies
  simp only [firstF,Core.bex,Core.ball,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_not,memReal,realEval,Option.elim]
  rfl

private theorem leastValue (H : modelsZF J) {B r f S : Y} (h : covers J B r f)
    (sub : setIncl J S B) (ne : ∃ x, J x S) : ∃! x, firstValue J r f S x := by
  obtain ⟨D,hd⟩ := cut H r (fun i => ∃ y, J y S ∧ graphValue J f i y)
    (k := 2) (Core.bex (some 0) (Core.eval (s₂ 1) v1 v0)) ![S,f] (by
      intro i
      let _ := interpret J
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi,vi⟩ := h.2.1 x (sub x hx)
  obtain ⟨m,hm,minimal⟩ := h.1.2.1 D (fun k hk => ((hd k).mp hk).1)
    ⟨i,(hd i).mpr ⟨hi,x,hx,vi⟩⟩
  obtain ⟨mr,y,hy,vy⟩ := (hd m).mp hm
  refine ⟨y,⟨hy,m,mr,vy,fun k km hit =>
    minimal k ((hd k).mpr ⟨h.1.1 m mr k km,hit⟩) km⟩,?_⟩
  rintro z ⟨hz,n,nr,vz,least⟩
  rcases h.1.2.2.2.1 n nr m mr with e|lt|gt
  · subst n
    exact h.2.2 m z y vz vy
  · exact (minimal n ((hd n).mpr ⟨nr,z,hz,vz⟩) lt).elim
  exact (least m gt ⟨y,hy,vy⟩).elim

private theorem wellOrder (H : modelsZF J) {B r f : Y} (h : covers J B r f) :
    ∃ R, wellOrdersSet J B R := by
  obtain ⟨D,hd⟩ := Enumeration.subsets H B
  obtain ⟨c,⟨hc,ev⟩,_⟩ := exactGraph J H firstF ![r,f] D (by
    intro S hs
    simp_rw [firstReal]
    exact leastValue H h ((hd S).mp hs).1 ((hd S).mp hs).2)
  have sel : Enumeration.selector J B c := by
    intro S sub ne
    refine ⟨hc.1.2 S ((hd S).mpr ⟨sub,ne⟩),fun x hx => ?_⟩
    exact ((firstReal r f S x).mp ((ev S x).mp hx).2).1
  obtain ⟨o,g,ho,hg,ran,inj⟩ := listOfSelector H sel
  exact Enumeration.transport H ho hg ran inj

theorem choice : Specs.JointFoundations.FND02.MAViewChoice.choice_type.{w} := by
  intro A Y _ _ _ E J C N o l k ground P R t pre top _ G v j gen onto ev sound inj el read H
  have d : TwoStep.Data E C P R := ⟨ground.zf,ground.ac,pre,ground.valid P R pre⟩
  have s : TwoStep.View E C P R G J v := ⟨gen,onto,ev,sound⟩
  apply (choiceEquivalences J H).1.mpr
  apply Enumeration.wellIff.mpr
  intro B
  obtain ⟨r,f,h⟩ := cover d ground.names top s inj el read H B
  exact wellOrder H h

end JointFoundations.FND02.MAViewChoice
