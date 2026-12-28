import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Rank Core.ClassRec Core.Recursion
open private extSet two unionSet memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {M : Type w} [Nonempty M] {E : M → M → Prop} {v : Fin 0 → M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v4" => some (some (some (some none)))

-- In either inner quantifier block the slots are z, i, t, y, g, x.
private def rankStepFormula : Rule 0 :=
  univ ((mem v0 v1).iff
    (univ (univ ((Core.eval v4 v1 v0).imp (Core.ordinal v0))) ⊓
     exist (exist (Core.eval v4 v1 v0 ⊓ (mem v2 v0 ⊔ Core.eq v2 v0)))))

private theorem realOrd {α : Type} (i : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret E) α (Core.ordinal i) s ↔ isOrdSet E (s i) :=
  (ordinalRealize E s i).2.1

private theorem rankStepReal (x g y : M) :
    ruleValue E rankStepFormula v x g y ↔ step E g y := by
  let _ := Core.interpret E
  simp only [ruleValue, Core.satisfies, rankStepFormula, univClause, existClause,
    Formula.realize_iff, Formula.realize_imp, Formula.realize_inf, Formula.realize_sup,
    realEval, realOrd, memReal, eqReal, Option.elim, step]

private theorem allPoints (x : M) : point E universeDom v x := by
  let _ := Core.interpret E
  simp [point, universeDom, Core.satisfies]

private theorem rankEdge (i x : M) : edge E universeDom membership v i x ↔ E i x :=
  ⟨And.right, fun h => ⟨allPoints i,h⟩⟩

-- For range r the union of successors is r ∪ ⋃r.
private theorem stepExists (H : modelsZF E) (g : M) : ∃ y, step E g y := by
  by_cases good : ∀ i z, graphValue E g i z → isOrdSet E z
  · obtain ⟨r,hr⟩ := (existsRange E H g).exists
    obtain ⟨u,hu⟩ := unionSet H r
    obtain ⟨p,hp⟩ := two H r u
    obtain ⟨y,hy⟩ := unionSet H p
    refine ⟨y,fun t => ?_⟩
    rw [hy]
    constructor
    · rintro ⟨a,ha,ht⟩
      refine ⟨good,?_⟩
      rcases (hp a).mp ha with rfl | rfl
      · obtain ⟨i,hi⟩ := (hr t).mp ht
        exact ⟨i,t,hi,.inr rfl⟩
      · obtain ⟨z,hz,htz⟩ := (hu t).mp ht
        obtain ⟨i,hi⟩ := (hr z).mp hz
        exact ⟨i,z,hi,.inl htz⟩
    · rintro ⟨_,i,z,hi,ht | rfl⟩
      · exact ⟨u,(hp u).mpr (.inr rfl),(hu t).mpr ⟨z,(hr z).mpr ⟨i,hi⟩,ht⟩⟩
      · exact ⟨r,(hp r).mpr (.inl rfl),(hr _).mpr ⟨i,hi⟩⟩
  · obtain ⟨y,hy⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
    exact ⟨y,fun t => iff_of_false (hy t) (fun h => good h.1)⟩

private theorem stepOrdinal (H : modelsZF E) {g y : M} (h : step E g y) :
    isOrdSet E y := by
  constructor
  · intro t ht s hs
    obtain ⟨ok,i,z,hi,htz⟩ := (h t).mp ht
    refine (h s).mpr ⟨ok,i,z,hi,.inl ?_⟩
    rcases htz with e | rfl
    · exact (ok i z hi).1 t e s hs
    · exact hs
  · apply ordinalsWellOrdered H
    intro t ht
    obtain ⟨ok,i,z,hi,htz⟩ := (h t).mp ht
    rcases htz with e | rfl
    · exact ordMember (ok i z hi) e
    · exact ok i _ hi

private theorem stepTotal (H : modelsZF E) (x g : M) :
    ∃! y, ruleValue E rankStepFormula v x g y := by
  obtain ⟨y,hy⟩ := stepExists H g
  refine ⟨y,(rankStepReal x g y).mpr hy,fun z hz => ?_⟩
  exact extSet H fun t => ((rankStepReal x g z).mp hz t).trans (hy t).symm

private theorem rankHistory {F : M → M → Prop}
    (sol : solves E universeDom membership v rankStepFormula F)
    {x y : M} (hy : F x y) :
    ∃ g, step E g y ∧ ∀ i z, graphValue E g i z ↔ E i x ∧ F i z := by
  obtain ⟨uniq,b,hb,g,hg,ag,w,hw,rule⟩ := sol.2 x (allPoints x)
  have e := uniq.unique hw hy
  subst w
  refine ⟨g,(rankStepReal x g y).mp rule,?_⟩
  intro i z
  have dom := (hb i).trans (rankEdge i x)
  constructor
  · intro val
    have hi := (hg.1.1 i).mpr ⟨z,val⟩
    exact ⟨dom.mp hi,(ag i hi z).mp val⟩
  · rintro ⟨hi,val⟩
    exact (ag i (dom.mpr hi) z).mpr val

private theorem solutionRanks (H : modelsZF E) {F : M → M → Prop}
    (sol : solves E universeDom membership v rankStepFormula F) : ranks E F := by
  have ord {x y : M} (hy : F x y) : isOrdSet E y := by
    obtain ⟨_,hs,_⟩ := rankHistory sol hy
    exact stepOrdinal H hs
  refine ⟨fun x => (sol.2 x (allPoints x)).1,?_⟩
  intro x y hy
  obtain ⟨g,hs,hg⟩ := rankHistory sol hy
  have good : ∀ i z, graphValue E g i z → isOrdSet E z :=
    fun i z h => ord ((hg i z).mp h).2
  have eqn (t : M) : E t y ↔ ∃ i, E i x ∧ ∃ z, F i z ∧ (E t z ∨ t = z) := by
    rw [hs]
    constructor
    · rintro ⟨_,i,z,h,hz⟩
      obtain ⟨hi,hiz⟩ := (hg i z).mp h
      exact ⟨i,hi,z,hiz,hz⟩
    · rintro ⟨i,hi,z,hiz,hz⟩
      exact ⟨good,i,z,(hg i z).mpr ⟨hi,hiz⟩,hz⟩
  refine ⟨ord hy,eqn,?_,?_⟩
  · intro empty t ht
    obtain ⟨i,hi,_⟩ := (eqn t).mp ht
    exact empty i hi
  · intro b hb
    constructor
    · exact fun sub i hi z hz => sub z ((eqn z).mpr ⟨i,hi,z,hz,.inr rfl⟩)
    · intro upper t ht
      obtain ⟨i,hi,z,hz,h⟩ := (eqn t).mp ht
      rcases h with e | rfl
      · exact hb.1 z (upper i hi z hz) t e
      · exact upper i hi _ hz

theorem rankRecursion : Specs.JointFoundations.FND02.rankRecursion_type.{w} := by
  obtain ⟨q,hq⟩ := classRecursion.{w} universeDom membership rankStepFormula
  refine ⟨rankStepFormula,q,?_⟩
  intro M _ E H v
  have sl : setLikeRel E universeDom membership v :=
    fun x _ => ⟨x,fun i => (rankEdge i x).symm⟩
  have wf : wellFoundedSets E universeDom membership v := by
    intro a _ ha
    obtain ⟨x,hx,minimal⟩ := minimalMember H a ha
    exact ⟨x,hx,fun i hi e => minimal i hi ((rankEdge i x).mp e)⟩
  obtain ⟨sol,loc,agree,unique⟩ := hq E H v sl wf (fun x _ _ _ g _ => stepTotal H x g)
  refine ⟨rankStepReal,fun x g => ⟨stepTotal H x g,fun y h =>
    stepOrdinal H ((rankStepReal x g y).mp h)⟩,solutionRanks H sol,?_,agree,unique⟩
  intro a ha
  exact loc a ⟨fun i _ => allPoints i,fun x hx i e => ha x hx i ((rankEdge i x).mp e)⟩

end JointFoundations.FND02
