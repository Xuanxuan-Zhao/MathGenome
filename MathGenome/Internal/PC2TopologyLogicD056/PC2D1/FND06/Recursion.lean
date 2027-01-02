import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Recursion
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Recursion
open private rankStepFormula rankStepReal stepTotal stepOrdinal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Rank
open private restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem setAndClosure : Expected.setAndClosure.{u} := closureAndSetRecursion
theorem classes : Expected.classes.{u} := classRecursion
theorem ordinals : Expected.ordinals.{u} := transfiniteRecursion
theorem casesRule : Expected.casesRule.{u} := ordinalCaseRule

theorem externalRank : Expected.externalRank.{u} := by
  intro α r h
  letI := h
  exact ⟨WellFounded.rank r, WellFounded.rank_eq r, fun _ _ e => WellFounded.rank_lt_of_rel e⟩

theorem treeRank : Expected.treeRank.{u} := by
  intro M _ E H A R wf
  have hz : modelsZF E := H
  let v : Fin 0 → M := Fin.elim0
  -- The rank rule returns the empty ordinal on malformed histories.
  have ht : totalRule E rankStepFormula v A R :=
    fun x _ _ _ g _ => stepTotal hz x g
  obtain ⟨f, sol, _⟩ := (closureAndSetRecursion E hz).2 rankStepFormula v A R wf ht
  have hf := sol.2.1
  have history (x : M) (hx : E x A) (y : M) (hy : graphValue E f x y) :
      ∃ g, Core.Rank.step E g y ∧ ∀ i z, graphValue E g i z ↔
        E i A ∧ graphValue E R i x ∧ graphValue E f i z := by
    obtain ⟨b,hb,g,hg,w,hw,rule⟩ := sol.2.2 x hx
    have eq := (hf.1.2 x hx).unique hw hy
    subst w
    have hg' := restrOn hz hf (fun i hi => ((hb i).mp hi).1) hg
    refine ⟨g,(rankStepReal x g y).mp rule,?_⟩
    intro i z
    constructor
    · intro h
      obtain ⟨hi,e⟩ := (hb i).mp ((hg'.1.1 i).mpr ⟨z,h⟩)
      exact ⟨hi,e,valSub (fun t ht => ((hg t).mp ht).1) h⟩
    · rintro ⟨hi,e,t,ht,p⟩
      exact ⟨t,(hg t).mpr ⟨ht,i,(hb i).mpr ⟨hi,e⟩,z,p⟩,p⟩
  have ord (x : M) (hx : E x A) (y : M) (hy : graphValue E f x y) : isOrdSet E y := by
    obtain ⟨g,s,_⟩ := history x hx y hy
    exact stepOrdinal hz s
  refine ⟨f,hf,?_⟩
  intro x hx y hy
  obtain ⟨g,s,values⟩ := history x hx y hy
  have good : ∀ i z, graphValue E g i z → isOrdSet E z := by
    intro i z h
    obtain ⟨hi,_,hz'⟩ := (values i z).mp h
    exact ord i hi z hz'
  refine ⟨ord x hx y hy,?_,?_⟩
  · intro t
    rw [s]
    constructor
    · rintro ⟨_,i,z,h,e⟩
      obtain ⟨hi,r,hz'⟩ := (values i z).mp h
      exact ⟨i,hi,r,z,hz',e⟩
    · rintro ⟨i,hi,r,z,h,e⟩
      exact ⟨good,i,z,(values i z).mpr ⟨hi,r,h⟩,e⟩
  · intro i hi r z h
    exact (s z).mpr ⟨good,i,z,(values i z).mpr ⟨hi,r,h⟩,.inr rfl⟩

end PC2D1.FND06.Recursion
