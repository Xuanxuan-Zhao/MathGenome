import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Names
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Relativize
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.Recursion Core.Names
open private extSet two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
open private rankStepFormula rankStepReal stepTotal stepOrdinal realOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Rank
open HierarchyProof
open private app appReal closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
namespace NameProof
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {α : Type} {k : ℕ}
  {C : Core.Names.Codes} {a b x y z s t p g o W : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

private theorem pairReal (i j l : α) (u : α → M) :
    @Formula.Realize L M (interpret E) α (Core.pair i j l) u ↔
      kuratowski E (u i) (u j) (u l) := (graphFormulas E u i j l).1

private def nameCode : Rel 0 :=
  exist (mem v1 v0 ⊓ ball v0 (ball v0 (bex v2 (bex v5 (Core.pair v1 v0 v2)))))

private theorem nameReal (P x : M) :
    instanceRel E nameCode Fin.elim0 P x ↔ isName E P x := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, nameCode, Core.ball, Core.bex, univClause,
    existClause, Formula.realize_imp, Formula.realize_inf, memReal, pairReal, Option.elim, isName]

omit [Nonempty M] in
private theorem coords (h : transSet E W) (hx : E x W) (hp : kuratowski E s p x) :
    E s W ∧ E p W := by
  obtain ⟨i,_,j,hj,hi⟩ := hp
  have hjw := h x hx j ((hi j).mpr (.inr rfl))
  exact ⟨h j hjw s ((hj s).mpr (.inl rfl)), h j hjw p ((hj p).mpr (.inr rfl))⟩

private theorem unfoldName (H : modelsZF E) (P x : M) :
    isName E P x ↔ ∀ z, E z x → ∃ s, isName E P s ∧ ∃ p, E p P ∧ kuratowski E s p z := by
  constructor
  · rintro ⟨d,hx,hd⟩ z hz
    obtain ⟨s,hs,hp⟩ := hd x hx z hz
    exact ⟨s,⟨d,hs,hd⟩,hp⟩
  intro h
  obtain ⟨_,W,_,_,tr,hx,_⟩ := singletonClosure E H x
  obtain ⟨d,hd⟩ := cut H W (fun t => t = x ∨ isName E P t)
    (Core.eq none (some (0 : Fin 2)) ⊔ closedApp nameCode (some 1) none) ![x,P] (by
      intro t
      let _ := interpret E
      simp only [Core.satisfies, Formula.realize_sup, eqReal, closedReal, nameReal, Option.elim]
      rfl)
  refine ⟨d,(hd x).mpr ⟨hx,.inl rfl⟩,?_⟩
  intro t ht z hz
  obtain ⟨htw,ht'⟩ := (hd t).mp ht
  have k : ∃ s, isName E P s ∧ ∃ p, E p P ∧ kuratowski E s p z := by
    rcases ht' with rfl | ⟨c,hc,cl⟩
    · exact h z hz
    · obtain ⟨s,hs,hp⟩ := cl t hc z hz
      exact ⟨s,⟨c,hs,cl⟩,hp⟩
  obtain ⟨s,hs,p,hp,hz'⟩ := k
  exact ⟨s,(hd s).mpr ⟨(coords tr (tr t htw z hz) hz').1,.inr hs⟩,p,hp,hz'⟩

omit [Nonempty M] in
private theorem lower {F : M → M → Prop} (r : Rank.ranks E F)
    {i j : M} (hx : F x i) (hy : F y j) (h : E x y) : E i j :=
  ((r.2 y j hy).2.1 i).mpr ⟨x,h,i,hx,.inr rfl⟩

omit [Nonempty M] in
private theorem subLower {F : M → M → Prop} (r : Rank.ranks E F)
    {i j : M} (hx : F x i) (hy : F y j) (h : subname E x y) : E i j := by
  obtain ⟨p,z,hz,u,hu,v,_,hp⟩ := h
  obtain ⟨k,hk,_⟩ := r.1 u
  obtain ⟨l,hl,_⟩ := r.1 z
  have tr := (r.2 y j hy).1.1
  exact tr k (tr l (lower r hl hy hz) k (lower r hk hl ((hp u).mpr (.inl rfl))))
    i (lower r hx hk ((hu x).mpr (.inl rfl)))

private theorem leastRank (H : modelsZF E) (a : M) (ha : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y a → ¬ (E y x ∨ subname E y x) := by
  obtain ⟨_,q,hq⟩ := rankRecursion.{w}
  have r := (hq E H Fin.elim0).2.2.1
  obtain ⟨b,hb,_⟩ := exactImage E H q Fin.elim0 a (fun x _ => r.1 x)
  obtain ⟨t,ht⟩ := ha
  obtain ⟨u,hu,_⟩ := r.1 t
  obtain ⟨j,hj,m⟩ := minimalMember H b ⟨u,(hb u).mpr ⟨t,ht,hu⟩⟩
  obtain ⟨x,hx,hj'⟩ := (hb j).mp hj
  refine ⟨x,hx,fun y hy h => ?_⟩
  obtain ⟨i,hi,_⟩ := r.1 y
  exact m i ((hb i).mpr ⟨y,hy,hi⟩) (h.elim (lower r hi hj') (subLower r hi hj'))

private theorem inductionOn (H : modelsZF E) (P : M → Prop) (p : Dom k) (v : Fin k → M)
    (hp : ∀ x, point E p v x ↔ P x)
    (step : ∀ x, (∀ y, E y x ∨ subname E y x → P y) → P x) (x : M) : P x := by
  by_contra hn
  obtain ⟨_,W,_,_,tr,hx,_⟩ := singletonClosure E H x
  obtain ⟨a,ha⟩ := cut H W (fun y => ¬ P y) p.not v (by
    intro y
    exact (graphLogic E (fun i : Option (Fin k) => i.elim y v) id p p p none ⊥ ⊥).2.1.trans (not_congr (hp y)))
  obtain ⟨t,ht,m⟩ := leastRank H a ⟨x,(ha x).mpr ⟨hx,hn⟩⟩
  obtain ⟨tw,nt⟩ := (ha t).mp ht
  apply nt
  apply step
  intro y h
  by_contra hy
  apply m y _ h
  refine (ha y).mpr ⟨?_,hy⟩
  rcases h with h | ⟨_,z,hz,hp'⟩
  · exact tr t tw y h
  · exact (coords tr (tr t tw z hz) hp').1

private def predCode (k : ℕ) : Rel k := exist (Core.eval v1 v2 v0)

private theorem predReal (v : Fin k → M) (x y : M) :
    instanceRel E (predCode k) v x y ↔ subname E x y := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, predCode, existClause, realEval, Option.elim, subname]

private theorem recurse (R : Rel k) (D : M → M → Prop) (v : Fin k → M)
    (H : modelsZF E) (hr : ∀ x y, instanceRel E R v x y ↔ D x y)
    (bd : ∀ x y, D x y → E x y ∨ subname E x y)
    (sl : ∀ y, ∃ b, ∀ x, E x b ↔ D x y)
    (p : Rule k) (hp : ∀ x g, ∃! y, ruleValue E p v x g y)
    {F : M → M → Prop}
    (recH : setLikeRel E ⊤ R v → wellFoundedSets E ⊤ R v →
      classTotal E ⊤ R v p → solves E ⊤ R v p F) :
    total F ∧ ∀ x y, F x y → ∃ g, ruleValue E p v x g y ∧
      ∀ i z, graphValue E g i z ↔ D i x ∧ F i z := by
  have pt (x : M) : point E (⊤ : Dom k) v x := by
    let _ := interpret E
    simp [point, Core.satisfies]
  have e (i x : M) : edge E ⊤ R v i x ↔ D i x :=
    ⟨fun h => (hr i x).mp h.2,fun h => ⟨pt i,(hr i x).mpr h⟩⟩
  have sol := recH (by
    intro x _
    obtain ⟨b,hb⟩ := sl x
    exact ⟨b,fun i => (hb i).trans (e i x).symm⟩) (by
    intro a _ ha
    obtain ⟨x,hx,m⟩ := leastRank H a ha
    exact ⟨x,hx,fun i hi h => m i hi (bd i x ((e i x).mp h))⟩)
    (fun x _ _ _ g _ => hp x g)
  refine ⟨fun x => (sol.2 x (pt x)).1,?_⟩
  intro x y hy
  obtain ⟨u,b,hb,g,hg,ag,t,ht,r⟩ := sol.2 x (pt x)
  have et := u.unique ht hy
  subst t
  refine ⟨g,r,fun i z => ?_⟩
  have bi := (hb i).trans (e i x)
  constructor
  · intro h
    have hi := (hg.1.1 i).mpr ⟨z,h⟩
    exact ⟨bi.mp hi,(ag i hi z).mp h⟩
  · exact fun h => (ag i (bi.mpr h.1) z).mpr h.2

private theorem domain (H : modelsZF E) (x : M) : ∃ b, ∀ i, E i b ↔ subname E i x :=
  (existsDomain E H x).exists

private def checkStep : Rule 1 :=
  exactSet (exist (exist (Core.eval v4 v1 v0 ⊓ Core.pair v0 (some (some (some (some (some (some 0)))))) v2))) v0

private theorem checkReal (o x g y : M) :
    ruleValue E checkStep (fun _ => o) x g y ↔
    ∀ z, E z y ↔ ∃ i s, graphValue E g i s ∧ kuratowski E s o z := by
  let _ := interpret E
  simp only [ruleValue, Core.satisfies, checkStep, exactSet, univClause, existClause,
    Formula.realize_iff, Formula.realize_inf, memReal, realEval, pairReal, Option.elim]

private theorem checkTotal (H : modelsZF E) (o x g : M) :
    ∃! y, ruleValue E checkStep (fun _ => o) x g y := by
  obtain ⟨a,ha,_⟩ := existsRange E H g
  obtain ⟨b,hb⟩ := two H o o
  obtain ⟨y,hy,_⟩ := existsProduct E H a b
  have h : ruleValue E checkStep (fun _ => o) x g y := by
    apply (checkReal o x g y).mpr
    intro z
    rw [hy]
    constructor
    · rintro ⟨s,hs,p,hp,hz⟩
      obtain ⟨i,hi⟩ := (ha s).mp hs
      have ep := ((hb p).mp hp).elim id id
      subst p
      exact ⟨i,s,hi,hz⟩
    · rintro ⟨i,s,hi,hz⟩
      exact ⟨s,(ha s).mpr ⟨i,hi⟩,o,(hb o).mpr (.inl rfl),hz⟩
  exact ⟨y,h,fun t ht => extSet H fun z =>
    ((checkReal o x g t).mp ht z).trans ((checkReal o x g y).mp h z).symm⟩

private def valStep : Rule 1 :=
  exactSet (exist (bex (some (some (some (some (some 0))))) (Core.eval v5 v1 v0) ⊓
    Core.eval v3 v0 v1)) v0

private theorem valReal (G x g y : M) :
    ruleValue E valStep (fun _ => G) x g y ↔
    ∀ z, E z y ↔ ∃ i, (∃ p, E p G ∧ graphValue E x i p) ∧ graphValue E g i z := by
  let _ := interpret E
  simp only [ruleValue, Core.satisfies, valStep, exactSet, Core.bex, univClause, existClause,
    Formula.realize_iff, Formula.realize_inf, memReal, realEval, Option.elim]

private theorem valTotal (H : modelsZF E) (G x g : M) :
    ∃! y, ruleValue E valStep (fun _ => G) x g y := by
  obtain ⟨a,ha,_⟩ := existsRange E H g
  obtain ⟨y,hy⟩ := cut H a (fun z => ∃ i, (∃ p, E p G ∧ graphValue E x i p) ∧ graphValue E g i z)
    (exist (bex (some (some (0 : Fin 3))) (Core.eval (some (some (some 1))) v1 v0) ⊓
      Core.eval (some (some 2)) v0 v1)) ![G,x,g] (by
      intro t
      let _ := interpret E
      simp only [Core.satisfies, Core.bex, existClause, Formula.realize_inf, memReal, realEval, Option.elim]
      rfl)
  have h : ruleValue E valStep (fun _ => G) x g y :=
    (valReal G x g y).mpr fun z => (hy z).trans
      ⟨And.right,fun k => ⟨(ha z).mpr (k.imp fun _ e => e.2),k⟩⟩
  exact ⟨y,h,fun t ht => extSet H fun z =>
    ((valReal G x g t).mp ht z).trans ((valReal G x g y).mp h z).symm⟩

private def useOne (q : Rel 1) (u x y : α) := app q (fun _ => u) x y
private theorem oneReal (q : Rel 1) (u x y : α) (v : α → M) :
    @Formula.Realize L M (interpret E) α (useOne q u x y) v ↔
      instanceRel E q (fun _ => v u) (v x) (v y) :=
  appReal q (fun _ => u) x y v

private def genEntry (q : Rel 1) : Rel 1 :=
  exist (useOne q (some (some (some 0))) v2 v0 ⊓ Core.pair v0 v2 v1)
private def genCode (q : Rel 1) : Rel 1 :=
  exactSet (bex v2 (exist (useOne q (some (some (some (some (some 0))))) v1 v0 ⊓
    Core.pair v0 v1 v2))) v0

private theorem entryReal (q : Rel 1) (o p z : M) :
    instanceRel E (genEntry q) (fun _ => o) p z ↔
      ∃ s, instanceRel E q (fun _ => o) p s ∧ kuratowski E s p z := by
  let _ := interpret E
  unfold instanceRel Core.satisfies
  simp only [genEntry, existClause, Formula.realize_inf, oneReal, pairReal, Option.elim]
  rfl

private theorem genReal (q : Rel 1) (o P y : M) :
    instanceRel E (genCode q) (fun _ => o) P y ↔ ∀ z, E z y ↔ ∃ p, E p P ∧
      ∃ s, instanceRel E q (fun _ => o) p s ∧ kuratowski E s p z := by
  let _ := interpret E
  unfold instanceRel Core.satisfies
  simp only [genCode, exactSet, Core.bex, univClause, Formula.realize_iff, existClause,
    Formula.realize_inf, memReal, oneReal, pairReal, Option.elim]
  rfl

private theorem genTotal (H : modelsZF E) (q : Rel 1) (o : M)
    (ht : total (instanceRel E q (fun _ => o))) :
    total (instanceRel E (genCode q) (fun _ => o)) := by
  intro P
  obtain ⟨y,hy,_⟩ := exactImage E H (genEntry q) (fun _ => o) P (by
    intro p _
    obtain ⟨s,hs,us⟩ := ht p
    obtain ⟨z,hz,uz⟩ := pairExists E H s p
    refine ⟨z,(entryReal q o p z).mpr ⟨s,hs,hz⟩,fun t h => ?_⟩
    obtain ⟨b,hb,hbt⟩ := (entryReal q o p t).mp h
    exact uz t (us b hb ▸ hbt))
  have h := (genReal (E := E) q o P y).mpr fun z =>
    (hy z).trans (exists_congr fun p => and_congr_right' (entryReal q o p z))
  exact ⟨y,h,fun t ht => extSet H fun z =>
    ((genReal q o P t).mp ht z).trans ((genReal q o P y).mp h z).symm⟩

private theorem build : ∃ C : Core.Names.Codes, ∀ {M : Type w} [Nonempty M]
    (E : M → M → Prop), modelsZF E → laws E C := by
  let R : Rel 1 := mem v1 v0
  obtain ⟨c,hc⟩ := classRecursion.{w} ⊤ R checkStep
  obtain ⟨v,hv⟩ := classRecursion.{w} ⊤ (predCode 1) valStep
  obtain ⟨r,hr⟩ := classRecursion.{w} ⊤ (predCode 0) rankStepFormula
  refine ⟨⟨c,genCode c,v,r,nameCode⟩,?_⟩
  intro M _ E H
  have ck (o : M) := recurse R E (fun _ => o) H (fun _ _ => Iff.rfl)
    (fun _ _ => Or.inl) (fun x => ⟨x,fun _ => Iff.rfl⟩) checkStep (checkTotal H o)
    (fun a b d => (hc E H (fun _ => o) a b d).1)
  refine ⟨nameReal,?_,?_,?_,?_,?_⟩
  · intro P x
    change instanceRel E nameCode Fin.elim0 P x ↔
      ∀ z, E z x → ∃ s, instanceRel E nameCode Fin.elim0 P s ∧ ∃ p, E p P ∧ kuratowski E s p z
    simp only [nameReal]
    exact unfoldName H P x
  · intro o
    refine ⟨(ck o).1,fun x y hy z => ?_⟩
    obtain ⟨g,hg,ag⟩ := (ck o).2 x y hy
    rw [(checkReal o x g y).mp hg]
    constructor
    · rintro ⟨i,s,hi,hz⟩
      exact ⟨i,((ag i s).mp hi).1,s,((ag i s).mp hi).2,hz⟩
    · rintro ⟨i,hi,s,hs,hz⟩
      exact ⟨i,s,(ag i s).mpr ⟨hi,hs⟩,hz⟩
  · exact fun o => ⟨genTotal H c o (ck o).1,fun P y => (genReal c o P y).mp⟩
  · intro G
    have vl := recurse (predCode 1) (subname E) (fun _ => G) H (predReal _)
      (fun _ _ => Or.inr) (domain H) valStep (valTotal H G)
      (fun a b d => (hv E H (fun _ => G) a b d).1)
    refine ⟨vl.1,fun x y hy t => ?_⟩
    obtain ⟨g,hg,ag⟩ := vl.2 x y hy
    rw [(valReal G x g y).mp hg]
    constructor
    · rintro ⟨i,hi,ht⟩
      exact ⟨i,hi,((ag i t).mp ht).2⟩
    · rintro ⟨i,⟨p,hp,hi⟩,ht⟩
      exact ⟨i,⟨p,hp,hi⟩,(ag i t).mpr ⟨⟨p,hi⟩,ht⟩⟩
  · have rk := recurse (predCode 0) (subname E) Fin.elim0 H (predReal _)
      (fun _ _ => Or.inr) (domain H) rankStepFormula (stepTotal H)
      (fun a b d => (hr E H Fin.elim0 a b d).1)
    refine ⟨rk.1,fun x y hy => ?_⟩
    obtain ⟨g,hg,ag⟩ := rk.2 x y hy
    have st := (rankStepReal x g y).mp hg
    refine ⟨stepOrdinal H st,fun t => ?_⟩
    rw [st]
    constructor
    · rintro ⟨_,i,z,hi,ht⟩
      exact ⟨i,((ag i z).mp hi).1,z,((ag i z).mp hi).2,ht⟩
    · rintro ⟨i,hi,z,hz,ht⟩
      refine ⟨?_,i,z,(ag i z).mpr ⟨hi,hz⟩,ht⟩
      intro j u hj
      obtain ⟨f,hf,_⟩ := rk.2 j u ((ag j u).mp hj).2
      exact stepOrdinal H ((rankStepReal j f u).mp hf)

-- Each conjunct is a fixed sentence in the membership language.
private def totalOne (q : Rel 1) (o : α) : Form α :=
  univ (exist (useOne q (some (some o)) v1 v0 ⊓
    univ ((useOne q (some (some (some o))) v2 v0).imp (Core.eq v0 v1))))

private def support (C : Core.Names.Codes) : L.Sentence :=
  univ (univ ((closedApp C.nameF v1 v0).iff (closedApp nameCode v1 v0))) ⊓
  univ (univ ((closedApp C.nameF v1 v0).iff (ball v0 (exist
    (closedApp C.nameF v3 v0 ⊓ bex v3 (Core.pair v1 v0 v2)))))) ⊓
  univ (totalOne C.checkF v0 ⊓ univ (univ ((useOne C.checkF v2 v1 v0).imp
    (exactSet (bex v2 (exist (useOne C.checkF v5 v1 v0 ⊓ Core.pair v0 v5 v2))) v0)))) ⊓
  univ (totalOne C.genericF v0 ⊓ univ (univ ((useOne C.genericF v2 v1 v0).imp
    (exactSet (bex v2 (exist (useOne C.checkF v5 v1 v0 ⊓ Core.pair v0 v1 v2))) v0)))) ⊓
  univ (totalOne C.valF v0 ⊓ univ (univ ((useOne C.valF v2 v1 v0).imp
    (exactSet (exist (bex v4 (Core.eval v4 v1 v0) ⊓ useOne C.valF v4 v0 v1)) v0)))) ⊓
  (univ (exist (closedApp C.rankF v1 v0 ⊓ univ ((closedApp C.rankF v2 v0).imp (Core.eq v0 v1)))) ⊓
    univ (univ ((closedApp C.rankF v1 v0).imp (Core.ordinal v0 ⊓
      exactSet (exist (exist (Core.eval v4 v1 v0) ⊓
        exist (closedApp C.rankF v1 v0 ⊓ (mem v2 v0 ⊔ Core.eq v2 v0)))) v0))))

set_option maxHeartbeats 1000000 in
private theorem supportReal (C : Core.Names.Codes) :
    Core.satisfies E (support C) default ↔ laws E C := by
  let _ := interpret E
  unfold Core.satisfies
  simp only [support, totalOne, exactSet, Core.ball, Core.bex, univClause, existClause,
    Formula.realize_imp, Formula.realize_iff, Formula.realize_inf, Formula.realize_sup,
    eqReal, memReal, realEval, pairReal, realOrd, closedReal, oneReal, nameReal, Option.elim, and_assoc]
  rfl

private theorem imageVal (H : modelsZF E) (l : laws E C) (o G y a b : M) (f : M → M)
    (ha : ∀ z, E z y ↔ ∃ i, E i a ∧ ∃ s, check E C o i s ∧ kuratowski E s (f i) z)
    (hb : ∀ i, E i b ↔ E i a ∧ E (f i) G)
    (h : ∀ i, E i a → ∀ s, check E C o i s → val E C G s i) : val E C G y b := by
  obtain ⟨u,hu,_⟩ := (l.2.2.2.2.1 G).1 y
  suffices u = b from this ▸ hu
  apply extSet H
  intro t
  rw [(l.2.2.2.2.1 G).2 y u hu]
  constructor
  · rintro ⟨s,⟨p,hp,z,hz,hsp⟩,ht⟩
    obtain ⟨i,hi,v,hv,hvp⟩ := (ha z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ hsp hvp).mp rfl
    have e := ((l.2.2.2.2.1 G).1 s).unique ht (h i hi s hv)
    subst t
    exact (hb i).mpr ⟨hi,hp⟩
  · intro ht
    obtain ⟨hi,hf⟩ := (hb t).mp ht
    obtain ⟨s,hs,_⟩ := (l.2.2.1 o).1 t
    obtain ⟨z,hz,_⟩ := pairExists E H s (f t)
    exact ⟨s,⟨f t,hf,z,(ha z).mpr ⟨t,hi,s,hs,hz⟩,hz⟩,h t hi s hs⟩

private theorem checkFacts (H : modelsZF E) (l : laws E C) (P o G : M)
    (ho : E o P) (hg : E o G) (x : M) :
    ∀ y, check E C o x y → name E C P y ∧ val E C G y x := by
  refine inductionOn H (fun x => ∀ y, check E C o x y → name E C P y ∧ val E C G y x)
    (univ ((useOne C.checkF (some (some (0 : Fin 3))) v1 v0).imp
      (closedApp C.nameF (some (some 1)) v0 ⊓ useOne C.valF (some (some 2)) v0 v1))) ![o,P,G] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point, Core.satisfies, univClause, Formula.realize_inf, Formula.realize_imp,
      oneReal, closedReal, Option.elim]
    rfl
  intro t ih y hy
  have h := (l.2.2.1 o).2 t y hy
  constructor
  · apply (l.2.1 P y).mpr
    intro z hz
    obtain ⟨i,hi,s,hs,k⟩ := (h z).mp hz
    exact ⟨s,(ih i (.inl hi) s hs).1,o,ho,k⟩
  · exact imageVal H l o G y t t (fun _ => o) h
      (fun _ => ⟨fun e => ⟨e,hg⟩,And.left⟩) (fun i hi s hs => (ih i (.inl hi) s hs).2)

private theorem bounds (H : modelsZF E) (l : laws E C) (G : M) (q : Rel 0)
    (r : Rank.ranks E (instanceRel E q Fin.elim0)) (x : M) :
    ∀ y b, val E C G x y → nameRank E C x b →
      (∀ a, instanceRel E q Fin.elim0 y a → setIncl E a b) ∧
      ∀ d, instanceRel E q Fin.elim0 x d → setIncl E b d := by
  refine inductionOn H (fun x => ∀ y b, val E C G x y → nameRank E C x b →
      (∀ a, instanceRel E q Fin.elim0 y a → setIncl E a b) ∧
      ∀ d, instanceRel E q Fin.elim0 x d → setIncl E b d)
    (univ (univ ((useOne C.valF (some (some (some (0 : Fin 1)))) v2 v1).imp
      ((closedApp C.rankF v2 v0).imp
        (univ ((closedApp q v2 v0).imp (Core.subset v0 v1)) ⊓
         univ ((closedApp q v3 v0).imp (Core.subset v1 v0))))))) (fun _ => G) ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point, Core.satisfies, univClause, Formula.realize_inf, Formula.realize_imp,
      oneReal, closedReal, Core.subset, Core.ball, memReal, Option.elim]
    rfl
  intro t ih y b hy hb
  have nr := l.2.2.2.2.2
  obtain ⟨ob,eb⟩ := nr.2 t b hb
  constructor
  · intro a ha
    apply ((r.2 y a ha).2.2.2 b ob).mpr
    intro i hi u hu
    obtain ⟨s,⟨p,_,hp⟩,hs⟩ := ((l.2.2.2.2.1 G).2 t y hy i).mp hi
    have st : subname E s t := ⟨p,hp⟩
    obtain ⟨v,hv,_⟩ := nr.1 s
    have uv := (ih s (.inr st) i v hs hv).1 u hu
    exact (eb u).mpr ⟨s,st,v,hv,(ordinalComparison E H u v (r.2 i u hu).1
      (nr.2 s v hv).1).2.2.2.1.mp uv⟩
  · intro d hd i hi
    obtain ⟨s,st,v,hv,k⟩ := (eb i).mp hi
    obtain ⟨u,hu,_⟩ := r.1 s
    obtain ⟨w,hw,_⟩ := (l.2.2.2.2.1 G).1 s
    have vu := (ih s (.inr st) w v hw hv).2 u hu
    have ud := subLower r hu hd st
    have vd : E v d := by
      rcases (ordinalComparison E H v u (nr.2 s v hv).1 (r.2 s u hu).1).2.2.2.1.mp vu with e|e
      · exact (r.2 t d hd).1.1 u ud v e
      · exact e.symm ▸ ud
    rcases k with k|rfl
    · exact (r.2 t d hd).1.1 v vd i k
    · exact vd

private theorem evaluate (H : modelsZF E) (l : laws E C) : evaluations E C := by
  refine ⟨fun P o ho x y hy => (checkFacts H l P o P ho ho x y hy).1,?_,?_,?_⟩
  · intro P o ho y hy
    apply (l.2.1 P y).mpr
    intro z hz
    obtain ⟨p,hp,s,hs,k⟩ := ((l.2.2.2.1 o).2 P y hy z).mp hz
    exact ⟨s,(checkFacts H l P o P ho ho p s hs).1,p,hp,k⟩
  · intro P R o G hf hg
    obtain ⟨p,hp⟩ := hg.2.1
    have ho := hf.2.1
    have hgo : E o G := hg.2.2.1 p hp o ho (hf.2.2 p (hg.1 p hp))
    have h (x y : M) (hy : check E C o x y) := (checkFacts H l P o G ho hgo x y hy).2
    exact ⟨h,fun y hy => imageVal H l o G y P G id ((l.2.2.2.1 o).2 P y hy)
      (fun i => ⟨fun hi => ⟨hg.1 i hi,hi⟩,And.right⟩) (fun i _ => h i)⟩
  · intro G x y b hy hb q r a ha
    have h := bounds H l G q r x y b hy hb
    exact ⟨h.1 a ha,h.2⟩

section Transfer
variable [Nonempty (Elem E W)]
local notation "U" => Elem E W
local notation "B" => inner E W

private def compareCode (q : Rel 1) : Dom 2 :=
  (mem v0 (some 0)).imp (ball (some 0)
    ((translate (mem none (some (some (some (0 : Fin 2)))))
      (fun i => i.elim v0 (fun j => j.elim v1 (fun _ => some (some 1)))) q).iff
      (useOne q (some (some 1)) v1 v0)))

private theorem compareReal (q : Rel 1) (o : U) (x : M) :
    point E (compareCode q) ![W,o.val] x ↔
    ∀ hx : E x W, ∀ y : U,
      instanceRel B q (fun _ => o) ⟨x,hx⟩ y ↔ instanceRel E q (fun _ => o.val) x y.val := by
  let _ := interpret E
  simp only [point, Core.satisfies, compareCode, Core.ball, Formula.realize_imp, univClause,
    Formula.realize_iff, memReal, oneReal, Option.elim]
  apply forall_congr'
  intro hx
  rw [Subtype.forall]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  refine iff_congr ?_ Iff.rfl
  symm
  exact interpretation E {t | E t W}
    (mem none (some (some (some (0 : Fin 2)))))
    (fun i => i.elim v0 (fun j => j.elim v1 (fun _ => some (some 1)))) q
    (fun i => i.elim ⟨y,hy⟩ (fun j => j.elim ⟨x,hx⟩ (fun _ => o)))
    (fun i => i.elim y (fun j => j.elim x ![W,o.val]))
    (by rintro (_|_|i) <;> rfl) (fun _ => Iff.rfl)

private theorem compareInd (H : modelsZF E) (q : Rel 1) (o : U)
    (P : U → Prop)
    (spec : ∀ x : U, P x ↔ ∀ y : U, instanceRel B q (fun _ => o) x y ↔
      instanceRel E q (fun _ => o.val) x.val y.val)
    (step : ∀ x : U, (∀ s : U, E s.val x.val ∨ subname E s.val x.val → P s) → P x)
    (x : U) : P x := by
  have real (z : M) : point E (compareCode q) ![W,o.val] z ↔ ∀ h : E z W, P ⟨z,h⟩ :=
    (compareReal q o z).trans (forall_congr' fun h => (spec ⟨z,h⟩).symm)
  exact inductionOn H _ _ _ real
    (fun t ih ht => step ⟨t,ht⟩ fun s hs => ih s.val hs s.property) x.val x.property

omit [Nonempty M] [Nonempty U] in
private theorem pairUp (tr : transSet E W) {a b z : U} (h : kuratowski B a b z) :
    kuratowski E a.val b.val z.val := by
  have up {i j k : U} (hk : twoSet B i j k) : twoSet E i.val j.val k.val := by
    intro u
    constructor
    · intro h
      have e := (hk ⟨u,tr _ k.property _ h⟩).mp h
      exact e.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (hk i).mpr (.inl rfl)
      · exact (hk j).mpr (.inr rfl)
  obtain ⟨i,hi,j,hj,hz⟩ := h
  exact ⟨i.val,up hi,j.val,up hj,up hz⟩

omit [Nonempty M] [Nonempty U] in
private theorem pairDown (tr : transSet E W) {z : U} (hp : kuratowski E s p z.val) :
    ∃ hs : E s W, ∃ hq : E p W, kuratowski B ⟨s,hs⟩ ⟨p,hq⟩ z := by
  have down {i j k : U} (hk : twoSet E i.val j.val k.val) : twoSet B i j k :=
    fun u => (hk u.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)
  obtain ⟨hs,hq⟩ := coords tr z.property hp
  obtain ⟨i,hi,j,hj,hz⟩ := hp
  exact ⟨hs,hq,⟨i,tr _ z.property _ ((hz i).mpr (.inl rfl))⟩,down hi,
    ⟨j,tr _ z.property _ ((hz j).mpr (.inr rfl))⟩,down hj,down hz⟩

omit [Nonempty M] [Nonempty U] in
private theorem graphUp (tr : transSet E W) {x s p : U} (h : graphValue B x s p) :
    graphValue E x.val s.val p.val := by
  obtain ⟨z,hz,hp⟩ := h
  exact ⟨z.val,hz,pairUp tr hp⟩

omit [Nonempty M] [Nonempty U] in
private theorem graphDown (tr : transSet E W) {x : U} (h : graphValue E x.val s p) :
    ∃ hs : E s W, ∃ hp : E p W, graphValue B x ⟨s,hs⟩ ⟨p,hp⟩ := by
  obtain ⟨z,hz,hp⟩ := h
  let t : U := ⟨z,tr _ x.property _ hz⟩
  obtain ⟨hs,hq,k⟩ := pairDown tr (z := t) hp
  exact ⟨hs,hq,t,hz,k⟩

omit [Nonempty M] [Nonempty U] in
private theorem functionAgree {A : U → Prop} {D : M → Prop}
    (ha : ∃! y, A y) (hd : ∃! y, D y)
    (agree : ∀ y z, A y → D z → y.val = z) : ∀ y, A y ↔ D y.val := by
  obtain ⟨a,h₁,u⟩ := ha
  obtain ⟨b,h₂,v⟩ := hd
  have e := agree a b h₁ h₂
  intro y
  constructor
  · intro h
    rwa [u y h,e]
  · intro h
    rwa [show y = a from Subtype.ext ((v _ h).trans e.symm)]

private theorem nameAbs (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (P x : U) : name B C P x ↔ name E C P.val x.val := by
  refine compareInd H (closedApp C.nameF (some (some 0)) v1) P
    (fun t => name B C P t ↔ name E C P.val t.val) ?_ ?_ x
  · intro t
    have h {N : Type w} [Nonempty N] (D : N → N → Prop) (p t y : N) :
        instanceRel D (closedApp C.nameF (some (some (0 : Fin 1))) v1) (fun _ => p) t y ↔
        name D C p t := closedReal _ _ _ _
    simp only [h, forall_const]
  intro t ih
  rw [m.2.1,l.2.1]
  constructor
  · intro h z hz
    let u : U := ⟨z,tr _ t.property _ hz⟩
    obtain ⟨s,hs,p,hp,k⟩ := h u hz
    have k' := pairUp tr k
    exact ⟨s.val,(ih s (.inr ⟨p.val,z,hz,k'⟩)).mp hs,p.val,hp,k'⟩
  · intro h z hz
    obtain ⟨s,hs,p,hp,k⟩ := h z.val hz
    obtain ⟨sw,pw,hk⟩ := pairDown tr (z := z) k
    exact ⟨⟨s,sw⟩,(ih ⟨s,sw⟩ (.inr ⟨p,z.val,hz,k⟩)).mpr hs,⟨p,pw⟩,hp,hk⟩

private theorem imageAgree (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (pairs : ∀ a b, ∃ z, kuratowski B a b z)
    (o x y : U) (z : M) (f : U → U) (g : M → M)
    (fg : ∀ i : U, (f i).val = g i.val)
    (ih : ∀ i : U, B i x → ∀ s : U, check B C o i s ↔ check E C o.val i.val s.val)
    (hy : ∀ t, B t y ↔ ∃ i, B i x ∧ ∃ s, check B C o i s ∧ kuratowski B s (f i) t)
    (hz : ∀ t, E t z ↔ ∃ i, E i x.val ∧ ∃ s, check E C o.val i s ∧ kuratowski E s (g i) t) :
    y.val = z := by
  apply extSet H
  intro t
  constructor
  · intro ht
    let u : U := ⟨t,tr _ y.property _ ht⟩
    obtain ⟨i,hi,s,hs,k⟩ := (hy u).mp ht
    exact (hz t).mpr ⟨i.val,hi,s.val,(ih i hi s).mp hs,by rw [← fg i]; exact pairUp tr k⟩
  · intro ht
    obtain ⟨i,hi,s,hs,k⟩ := (hz t).mp ht
    let j : U := ⟨i,tr _ x.property _ hi⟩
    obtain ⟨a,ha,_⟩ := (m.2.2.1 o).1 j
    have e : s = a.val := ((l.2.2.1 o.val).1 i).unique hs ((ih j hi a).mp ha)
    obtain ⟨b,hb⟩ := pairs a (f j)
    have kb : kuratowski E a.val (f j).val t := by rw [fg j,← e]; exact k
    have et := (pairExists E H _ _).unique kb (pairUp tr hb)
    rw [et]
    exact (hy b).mpr ⟨j,hi,a,ha,hb⟩

private theorem checkAbs (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (pairs : ∀ a b, ∃ z, kuratowski B a b z) (o x : U) :
    ∀ y : U, check B C o x y ↔ check E C o.val x.val y.val := by
  refine compareInd H C.checkF o
    (fun t => ∀ y : U, check B C o t y ↔ check E C o.val t.val y.val)
    (fun _ => Iff.rfl) ?_ x
  intro t ih
  refine functionAgree ((m.2.2.1 o).1 t) ((l.2.2.1 o.val).1 t.val) ?_
  intro y z hy hz
  exact imageAgree H tr l m pairs o t y z (fun _ => o) (fun _ => o.val)
    (fun _ => rfl) (fun i hi => ih i (.inl hi))
    ((m.2.2.1 o).2 t y hy) ((l.2.2.1 o.val).2 t.val z hz)

private theorem valAbs (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (G x : U) : ∀ y : U, val B C G x y ↔ val E C G.val x.val y.val := by
  refine compareInd H C.valF G
    (fun t => ∀ y : U, val B C G t y ↔ val E C G.val t.val y.val)
    (fun _ => Iff.rfl) ?_ x
  intro t ih
  refine functionAgree ((m.2.2.2.2.1 G).1 t) ((l.2.2.2.2.1 G.val).1 t.val) ?_
  intro y z hy hz
  apply extSet H
  intro a
  have ey := (m.2.2.2.2.1 G).2 t y hy
  have ez := (l.2.2.2.2.1 G.val).2 t.val z hz
  constructor
  · intro ha
    let b : U := ⟨a,tr _ y.property _ ha⟩
    obtain ⟨s,⟨p,hp,k⟩,hs⟩ := (ey b).mp ha
    have k' := graphUp tr k
    exact (ez a).mpr ⟨s.val,⟨p.val,hp,k'⟩,(ih s (.inr ⟨p.val,k'⟩) b).mp hs⟩
  · intro ha
    obtain ⟨s,⟨p,hp,k⟩,hs⟩ := (ez a).mp ha
    obtain ⟨sw,pw,k'⟩ := graphDown tr (x := t) k
    let u : U := ⟨s,sw⟩
    obtain ⟨b,hb,_⟩ := (m.2.2.2.2.1 G).1 u
    have e := ((l.2.2.2.2.1 G.val).1 s).unique hs ((ih u (.inr ⟨p,k⟩) b).mp hb)
    rw [e]
    exact (ey b).mpr ⟨u,⟨⟨p,pw⟩,hp,k'⟩,hb⟩

private theorem rankAbs (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (x : U) : ∀ y : U, nameRank B C x y ↔ nameRank E C x.val y.val := by
  refine compareInd H (closedApp C.rankF v1 v0) x
    (fun t => ∀ y : U, nameRank B C t y ↔ nameRank E C t.val y.val) ?_ ?_ x
  · intro t
    have h {N : Type w} [Nonempty N] (D : N → N → Prop) (p t y : N) :
        instanceRel D (closedApp C.rankF v1 v0 : Rel 1) (fun _ => p) t y ↔
        nameRank D C t y := closedReal _ _ _ _
    simp only [h]
  intro t ih
  have r := l.2.2.2.2.2
  have d := m.2.2.2.2.2
  refine functionAgree (d.1 t) (r.1 t.val) ?_
  intro y z hy hz
  apply extSet H
  intro a
  have ey := (d.2 t y hy).2
  have ez := (r.2 t.val z hz).2
  constructor
  · intro ha
    let b : U := ⟨a,tr _ y.property _ ha⟩
    obtain ⟨s,⟨p,k⟩,v,hv,hb⟩ := (ey b).mp ha
    have st : subname E s.val t.val := ⟨p.val,graphUp tr k⟩
    exact (ez a).mpr ⟨s.val,st,v.val,(ih s (.inr st) v).mp hv,
      hb.imp (fun e => e) (congrArg Subtype.val)⟩
  · intro ha
    obtain ⟨s,⟨p,k⟩,v,hv,h⟩ := (ez a).mp ha
    obtain ⟨sw,pw,k'⟩ := graphDown tr (x := t) k
    let u : U := ⟨s,sw⟩
    obtain ⟨b,hb,_⟩ := d.1 u
    have e := (r.1 s).unique hv ((ih u (.inr ⟨p,k⟩) b).mp hb)
    subst v
    have aw : E a W := h.elim (tr _ b.property a) (fun e => e.symm ▸ b.property)
    exact (ey ⟨a,aw⟩).mpr ⟨u,⟨⟨p,pw⟩,k'⟩,b,hb,h.imp (fun e => e) Subtype.ext⟩

private theorem transfer (H : modelsZF E) (tr : transSet E W) (l : laws E C) (m : laws B C)
    (pairs : ∀ a b, ∃ z, kuratowski B a b z) : absolute E C W := by
  have c := checkAbs H tr l m pairs
  refine ⟨nameAbs H tr l m,c,?_,valAbs H tr l m,rankAbs H tr l m⟩
  intro o x
  refine functionAgree ((m.2.2.2.1 o).1 x) ((l.2.2.2.1 o.val).1 x.val) ?_
  intro y z hy hz
  exact imageAgree H tr l m pairs o x y z id id (fun _ => rfl) (fun i _ => c o i)
    ((m.2.2.2.1 o).2 x y hy) ((l.2.2.2.1 o.val).2 x.val z hz)
end Transfer

private def fragment (C : Core.Names.Codes) : L.Sentence :=
  support C ⊓ univ (univ (exist (Core.pair v2 v1 v0)))

private theorem fragmentReal (C : Core.Names.Codes) :
    Core.satisfies E (fragment C) default ↔ laws E C ∧ ∀ a b, ∃ z, kuratowski E a b z := by
  let _ := interpret E
  unfold Core.satisfies fragment
  rw [Formula.realize_inf]
  refine and_congr (supportReal C) ?_
  simp only [univClause, existClause, pairReal, Option.elim]

end NameProof
open NameProof

theorem names : Specs.JointFoundations.FND02.names_type.{w} := by
  obtain ⟨C,h⟩ := build.{w}
  refine ⟨C,fragment C,?_⟩
  intro M _ E
  refine ⟨fragmentReal C,fun H => ⟨h E H,evaluate H (h E H),?_⟩⟩
  intro W tr _ hs
  obtain ⟨m,pairs⟩ := (fragmentReal C).mp hs
  exact transfer H tr (h E H) m pairs

end JointFoundations.FND02
