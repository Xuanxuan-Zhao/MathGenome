import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorCardinal
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core
open private selfCof selfCard higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

theorem successorRegularity : Specs.JointFoundations.FND02.successorRegularity_type.{w} := by
  intro M _ E H ac k l o h ho ok
  have il := h.2.1
  have ol : setIncl E o l := fun x hx => il.1.1 k h.2.2.1 x (ok x hx)
  have lim := infiniteInitialLimit E H l o il ho ol
  obtain ⟨big,_,small⟩ := successorBounds E H k l h
  refine ⟨ol,⟨l,selfCof il.1,selfCard H il⟩,?_⟩
  rintro t ht ⟨s,co,card⟩
  have sk := injectionTrans H (sizeInjections H card.2.1).1 ((small t).mp ht).2
  -- Index the family by s using an internal bijection onto s.
  have idInj : injectsInto E s s := inclusionInjection H fun _ hx => hx
  obtain ⟨f,hf,rg,_⟩ := cantorBernstein E H s s idInj idInj
  have each : ∀ j a, graphValue E f j a → injectsInto E a k :=
    fun j a v => ((small a).mp (co.2.1 a ((rg a).mpr ⟨j,v⟩))).2
  obtain ⟨u,hu,uk⟩ := boundedUnion E H ac k o h.1 ho ok s f hf sk each
  apply big
  refine injectionTrans H (inclusionInjection H ?_) uk
  intro x hx
  obtain ⟨y,hy,xy⟩ := higher il.1 lim hx
  obtain ⟨z,hz,yz⟩ := co.2.2 y hy
  obtain ⟨j,v⟩ := (rg z).mp hz
  refine (hu x).mpr ⟨j,z,v,?_⟩
  rcases yz with lt | rfl
  · exact (ordMember il.1 (co.2.1 z hz)).1 y lt x xy
  · exact xy

theorem regularAbove : Specs.JointFoundations.FND02.regularAbove_type.{w} := by
  intro M _ E H ac a ha
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨t,⟨ct,it⟩,_⟩ := cardinalExists E H ac a
  have io := omegaInitial H ac ho
  have upper : ∃ k, isInitial E k ∧ setIncl E o k ∧ setIncl E t k := by
    rcases (ordinalComparison E H o t io.1 it.1).1 with lt | rfl | gt
    · exact ⟨t,it,it.1.1 o lt,fun _ hx => hx⟩
    · exact ⟨o,io,fun _ hx => hx,fun _ hx => hx⟩
    · exact ⟨o,io,fun _ hx => hx,io.1.1 t gt⟩
  obtain ⟨k,ik,ok,tk⟩ := upper
  obtain ⟨l,h,_⟩ := hartogsSuccessor E H k ik
  have ak := injectionTrans H (sizeInjections H ct.2.1).1 (inclusionInjection H tk)
  obtain ⟨ol,reg⟩ := successorRegularity E H ac k l o h ho ok
  exact ⟨l,((successorBounds E H k l h).2.2 a).mpr ⟨ha,ak⟩,h.2.1,⟨o,ho,ol⟩,reg⟩

theorem firstRegularSuccessors : Specs.JointFoundations.FND02.firstRegularSuccessors_type.{w} := by
  intro M _ E H ac o ho
  obtain ⟨_,a,b,ha,hb,_⟩ := firstUncountables E H ac o ho
  obtain ⟨oa,ra⟩ := successorRegularity E H ac o a o ha ho (fun _ hx => hx)
  exact ⟨a,b,ha,hb,oa,ra,successorRegularity E H ac a b o hb ho oa⟩

end JointFoundations.FND02
