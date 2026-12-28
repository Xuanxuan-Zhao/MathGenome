import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CountableChoiceInjection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega
open private extSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy realGraph realEval noLoop comparable naturalFacts valSub restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphOf ccReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o a n f r : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private def injF {α : Type} (f n a : α) : Form α :=
  (functionGraph f n ⊓ univ (univ ((eval (↑₂ f) v1 v0).imp (mem v0 (↑₂ a))))) ⊓
  univ (univ (univ ((eval (↑₃ f) v2 v0).imp ((eval (↑₃ f) v1 v0).imp (Core.eq v2 v1)))))

private theorem realInj {α : Type} (f n a : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (injF f n a) s ↔
      injectionInto E (s f) (s n) (s a) := by
  let _ := Core.interpret E
  simp only [injF, Formula.realize_inf, univClause, Formula.realize_imp, realGraph,
    realEval, memReal, eqReal, Option.elim, injectionInto, finiteSeq]

private theorem lists (H : modelsZF E) (ho : leastInductive E o) (ha : infiniteSet E o a) :
    ∀ n, E n o → ∃ f, injectionInto E f n a := by
  refine indBy H ho _ (k := 1) (exist (injF v0 v1 (↑₂ 0))) (fun _ => a) ?_ ?_ ?_
  · intro x
    let _ := Core.interpret E
    simp only [Core.satisfies, existClause, realInj, Option.elim]
  · intro z hz
    refine ⟨z,⟨⟨⟨?_,fun i hi => (hz i hi).elim⟩,fun t ht => (hz t ht).elim⟩,?_⟩,?_⟩
    · exact fun i => ⟨fun h => (hz i h).elim,fun ⟨_,t,h,_⟩ => (hz t h).elim⟩
    · exact fun _ _ ⟨t,h,_⟩ => (hz t h).elim
    · exact fun _ _ _ ⟨t,h,_⟩ => (hz t h).elim
  · rintro n s hn hs ⟨f,hf⟩
    have fresh : ∃ y, E y a ∧ ¬ ∃ i, graphValue E f i y := by
      by_contra h
      exact ha ⟨n,hn,f,hf,fun y => ⟨fun hy => Classical.byContradiction fun k => h ⟨y,hy,k⟩,
        fun ⟨i,hi⟩ => hf.1.2 i y hi⟩⟩
    obtain ⟨y,hy,k⟩ := fresh
    obtain ⟨g,⟨hg,l⟩,_⟩ := ((finiteSequences E H o ho a).2 n hn).2 f hf.1 |>.2.2 y hy s hs
    have val (i t : M) (h : graphValue E g i t) : graphValue E f i t ∨ i = n ∧ t = y := by
      obtain ⟨z,hz,p⟩ := h
      exact ((hg z).mp hz).imp (fun u => ⟨z,u,p⟩) fun q =>
        (pairEquality E H i t n y z z p q).mp rfl
    refine ⟨g,l,?_⟩
    intro i j t hi hj
    rcases val i t hi with u | ⟨u,rfl⟩ <;> rcases val j _ hj with w | ⟨w,e⟩
    · exact hf.2 i j t u w
    · exact (k ⟨i,e ▸ u⟩).elim
    · exact (k ⟨j,w⟩).elim
    · exact u.trans w.symm

private theorem chooseLists (H : modelsZF E) (ho : leastInductive E o) (ha : infiniteSet E o a)
    (cc : satisfies E Core.countableChoiceAx default) :
    ∃ c, graphOn E c o ∧ ∀ n, E n o → ∃ f, graphValue E c n f ∧ injectionInto E f n a := by
  let P := fun n b => ∀ f, E f b ↔ injectionInto E f n a
  have total (n : M) (hn : E n o) : ∃! b, P n b := by
    obtain ⟨B,hB,_⟩ := ((finiteSequences E H o ho a).2 n hn).1
    obtain ⟨b,hb⟩ := cut H B (fun f => injectionInto E f n a) (k := 2)
      (injF v0 (some 0) (some 1)) (fun i => if i = 0 then n else a)
      (fun f => realInj _ _ _ _)
    have k : P n b := fun f => (hb f).trans ⟨And.right,fun h => ⟨(hB f).mpr h.1,h⟩⟩
    exact ⟨b,k,fun d hd => extSet H fun f => (hd f).trans (k f).symm⟩
  obtain ⟨A,hA,k⟩ := graphOf H o P (k := 1)
    (univ ((mem v0 v1).iff (injF v0 v2 (↑₃ 0)))) (fun _ => a) (by
      intro n b
      let _ := Core.interpret E
      simp only [instanceRel, Core.satisfies, univClause, Formula.realize_iff,
        memReal, realInj, Option.elim, P]) total
  obtain ⟨c,hc,l⟩ := ccReal.mp cc o ho A ⟨hA,by
    intro n hn b hb
    obtain ⟨f,hf⟩ := lists H ho ha n hn
    exact ⟨f,(((k n b).mp hb).2 f).mpr hf⟩⟩
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨b,hb,_⟩ := hA.1.2 n hn
  obtain ⟨f,hf,u⟩ := l n hn b hb
  exact ⟨f,u,(((k n b).mp hb).2 f).mp hf⟩

private def Hit (E : M → M → Prop) (r y : M) := ∃ i, graphValue E r i y

private def hitF {α : Type} (r y : α) := exist (eval (some r) v0 (some y))

private theorem realHit {α : Type} (r y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (hitF r y) s ↔ Hit E (s r) (s y) := by
  let _ := Core.interpret E
  simp only [hitF, existClause, realEval, Option.elim, Hit]

-- Remove the final slot of r, replacing occurrences of b by its last value.
private theorem shorten (H : modelsZF E) {s : M} (hs : nextSet E n s)
    (hr : graphOn E r s) (b : M) (hb : Hit E r b) :
    ∃ g, graphOn E g n ∧ ∀ y, Hit E r y → y ≠ b → Hit E g y := by
  obtain ⟨t,ht,_⟩ := hr.1.2 n ((hs n).mpr (.inr rfl))
  let P := fun i y => (graphValue E r i b ∧ y = t) ∨
    (¬ graphValue E r i b ∧ graphValue E r i y)
  have total (i : M) (hi : E i n) : ∃! y, P i y := by
    unfold P
    by_cases h : graphValue E r i b
    · simp [h]
    · simpa [h] using hr.1.2 i ((hs i).mpr (.inl hi))
  obtain ⟨g,hg,k⟩ := graphOf H n P (k := 3)
    ((eval (↑₂ 0) v1 (↑₂ 1) ⊓ Core.eq v0 (↑₂ 2)) ⊔
      ((eval (↑₂ 0) v1 (↑₂ 1)).not ⊓ eval (↑₂ 0) v1 v0))
    (fun j => if j = 0 then r else if j = 1 then b else t) (by
      intro i y
      let _ := Core.interpret E
      simp only [instanceRel, Core.satisfies, Formula.realize_inf, Formula.realize_sup,
        Formula.realize_not, realEval, eqReal, Option.elim]
      exact Iff.rfl) total
  refine ⟨g,hg,?_⟩
  rintro y ⟨i,hi⟩ ne
  have u := (hr.1.1 i).mpr ⟨y,hi⟩
  have miss : ¬ graphValue E r i b := fun h => ne ((hr.1.2 i u).unique hi h)
  rcases (hs i).mp u with h | rfl
  · exact ⟨i,(k i y).mpr ⟨h,.inr ⟨miss,hi⟩⟩⟩
  obtain ⟨j,hj⟩ := hb
  rcases (hs j).mp ((hr.1.1 j).mpr ⟨b,hj⟩) with h | rfl
  · exact ⟨j,(k j y).mpr ⟨h,.inl ⟨hj,(hr.1.2 i u).unique hi ht⟩⟩⟩
  · exact (miss hj).elim


private theorem pigeon (H : modelsZF E) (ho : leastInductive E o) (a : M) :
    ∀ n, E n o → ∀ s, nextSet E n s → ∀ f, injectionInto E f s a →
      ∀ r, graphOn E r n → ¬ ∀ y, Hit E f y → Hit E r y := by
  refine indBy H ho _ (k := 1)
    (univ ((successor v1 v0).imp (univ ((injF v0 v1 (↑₃ 0)).imp
      (univ ((functionGraph v0 v3).imp
        (univ ((hitF v2 v0).imp (hitF v1 v0))).not)))))) (fun _ => a) ?_ ?_ ?_
  · intro x
    let _ := Core.interpret E
    simp only [Core.satisfies, Core.successor, univClause, Formula.realize_imp,
      Formula.realize_not, Formula.realize_sup, Formula.realize_iff, realInj, realGraph,
      realHit, memReal, eqReal, Option.elim, nextSet]
  · intro z hz s hs f hf r hr cover
    obtain ⟨y,hy,_⟩ := hf.1.1.1.2 z ((hs z).mpr (.inr rfl))
    obtain ⟨i,hi⟩ := cover y ⟨z,hy⟩
    exact hz i ((hr.1.1 i).mpr ⟨y,hi⟩)
  · intro n s _ hs ih t ht f hf r hr cover
    obtain ⟨b,hb,_⟩ := hf.1.1.1.2 s ((ht s).mpr (.inr rfl))
    obtain ⟨g,hg,k⟩ := shorten H hs hr b (cover b ⟨s,hb⟩)
    obtain ⟨d,hd,_⟩ := existsRestriction E H f s
    have sub : incl E d f := fun z h => ((hd z).mp h).1
    have gr := restrOn H hf.1.1 (fun i h => (ht i).mpr (.inl h)) hd
    have inj : injectionInto E d s a :=
      ⟨⟨gr,fun i y h => hf.1.2 i y (valSub sub h)⟩,
        fun i j y h l => hf.2 i j y (valSub sub h) (valSub sub l)⟩
    apply ih s hs d inj g hg
    rintro y ⟨i,hi⟩
    apply k y (cover y ⟨i,valSub sub hi⟩)
    rintro rfl
    have e := hf.2 i s y (valSub sub hi) hb
    exact noLoop H s (e ▸ (gr.1.1 i).mpr ⟨y,hi⟩)


private def Pick (E : M → M → Prop) (f r y : M) :=
  ∃ j, graphValue E f j y ∧ ¬ Hit E r y ∧
    ∀ i, E i j → ∀ z, graphValue E f i z → Hit E r z

private def pickF {α : Type} (f r y : α) :=
  exist (eval (some f) v0 (some y) ⊓ ((hitF (some r) (some y)).not ⊓
    ball v0 (univ ((eval (↑₃ f) v1 v0).imp (hitF (↑₃ r) v0)))))

private theorem realPick {α : Type} (f r y : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (pickF f r y) s ↔
      Pick E (s f) (s r) (s y) := by
  let _ := Core.interpret E
  simp only [pickF, existClause, Formula.realize_inf, realEval, realHit, Formula.realize_not,
    Core.ball, univClause, Formula.realize_imp, memReal, Option.elim, Pick]

private theorem pickUnique (H : modelsZF E) (ho : leastInductive E o) (hn : E n o)
    {s : M} (hs : nextSet E n s) (hs' : E s o) (hf : injectionInto E f s a)
    (hr : graphOn E r n) : ∃! y, Pick E f r y := by
  let bad := fun j => ∃ y, graphValue E f j y ∧ ¬ Hit E r y
  obtain ⟨B,hB⟩ := cut H s bad (k := 2)
    (exist (eval (↑₂ 0) v1 v0 ⊓ (hitF (↑₂ 1) v0).not))
    (fun i => if i = 0 then f else r) (by
      intro j
      let _ := Core.interpret E
      simp only [Core.satisfies, existClause, Formula.realize_inf, realEval,
        Formula.realize_not, realHit]
      exact Iff.rfl)
  have non : ∃ j, E j B := by
    by_contra h
    apply pigeon H ho a n hn s hs f hf r hr
    rintro y ⟨j,hj⟩
    exact Classical.byContradiction fun k =>
      h ⟨j,(hB j).mpr ⟨(hf.1.1.1.1 j).mpr ⟨y,hj⟩,y,hj,k⟩⟩
  obtain ⟨j,hj,l⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) B non
  obtain ⟨js,y,hy,miss⟩ := (hB j).mp hj
  obtain ⟨sub,tr,_⟩ := naturalFacts H ho s hs'
  have least : ∀ i, E i j → ∀ z, graphValue E f i z → Hit E r z :=
    fun i hi z hz => Classical.byContradiction fun k =>
      l i hi ((hB i).mpr ⟨tr j js i hi,z,hz,k⟩)
  refine ⟨y,⟨j,hy,miss,least⟩,?_⟩
  rintro z ⟨i,hi,m,u⟩
  have is' := (hf.1.1.1.1 i).mpr ⟨z,hi⟩
  rcases comparable H ho j (sub j js) i (sub i is') with h | rfl | h
  · exact (m (least i h z hi)).elim
  · exact (hf.1.1.1.2 i is').unique hi hy
  · exact (miss (u j h y hy)).elim

private def pickStep : Form (Option (Option (Fin 1))) :=
  exist (functionGraph v2 v0 ⊓ exist (successor v1 v0 ⊓
    exist (eval (↑₃ (↑₂ 0)) v1 v0 ⊓ pickF v0 (some v3) v3)))

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem pickStepReal (H : modelsZF E) {c s y : M} (hr : graphOn E r n)
    (hs : nextSet E n s) (hc : graphOn E c o) (hv : graphValue E c s f) :
    instanceRel E pickStep (fun _ => c) r y ↔ Pick E f r y := by
  let _ := Core.interpret E
  simp only [instanceRel, Core.satisfies, pickStep, existClause, Formula.realize_inf,
    realGraph, Core.successor, univClause, Formula.realize_iff, Formula.realize_sup,
    memReal, eqReal, realEval, realPick, Option.elim]
  constructor
  · rintro ⟨d,hd,t,ht,g,hg,k⟩
    have e : d = n := extSet H fun i => (hd.1.1 i).trans (hr.1.1 i).symm
    subst d
    have e := nextEq H hs (show nextSet E n t from ht)
    subst t
    rwa [← (hc.1.2 s ((hc.1.1 s).mpr ⟨f,hv⟩)).unique hg hv]
  · exact fun k => ⟨n,hr,s,hs,f,hv,k⟩


theorem countableChoiceInjection :
    Specs.JointFoundations.FND02.countableChoiceInjection_type.{w} := by
  intro M _ E H cc o ho a ha
  obtain ⟨c,hc,chosen⟩ := chooseLists H ho ha cc
  obtain ⟨z,hz,_⟩ := ho.1.1
  obtain ⟨one,h1,s1⟩ := ho.1.2 z hz
  obtain ⟨u,_,hu⟩ := chosen one h1
  obtain ⟨b,hb,_⟩ := hu.1.1.1.2 z ((s1 z).mpr (.inr rfl))
  have base := hu.1.2 z b hb
  have step (i : M) (hi : E i o) (_ : ¬ voidSet E i) (r : M) (hr : graphOn E r i) :
      ∃! y, instanceRel E pickStep (fun _ => c) r y := by
    obtain ⟨s,h,hs⟩ := ho.1.2 i hi
    obtain ⟨f,hv,hf⟩ := chosen s h
    simp only [pickStepReal H hr hs hc hv]
    exact pickUnique H ho hi hs h hf hr
  obtain ⟨F,hF,_⟩ := (omegaRecursion E H o ho pickStep (fun _ => c) b step).2.1
  have fresh (i y : M) (v : graphValue E F i y) :
      E y a ∧ ∀ j, E j i → ¬ graphValue E F j y := by
    have hi := (hF.1.1.1 i).mpr ⟨y,v⟩
    obtain ⟨t,ht,r,hr,l⟩ := hF.2 i hi
    have e := (hF.1.1.2 i hi).unique ht v
    subst t
    rcases l with ⟨h0,rfl⟩ | ⟨_,k⟩
    · exact ⟨base,fun j hj => (h0 j hj).elim⟩
    have gr := restrOn H hF.1 ((naturalFacts H ho i hi).1) hr
    obtain ⟨s,h,hs⟩ := ho.1.2 i hi
    obtain ⟨f,hv,hf⟩ := chosen s h
    obtain ⟨j,hj,miss,_⟩ := (pickStepReal H gr hs hc hv).mp k
    refine ⟨hf.1.2 j y hj,?_⟩
    rintro m hm ⟨p,hp,q⟩
    exact miss ⟨m,p,(hr p).mpr ⟨hp,m,hm,y,q⟩,q⟩
  refine ⟨F,⟨hF.1,fun i y h => (fresh i y h).1⟩,?_⟩
  intro i j y hi hj
  rcases comparable H ho i ((hF.1.1.1 i).mpr ⟨y,hi⟩) j
      ((hF.1.1.1 j).mpr ⟨y,hj⟩) with h | h | h
  · exact ((fresh i y hi).2 j h hj).elim
  · exact h.symm
  · exact ((fresh j y hj).2 i h hi).elim

end JointFoundations.FND02
