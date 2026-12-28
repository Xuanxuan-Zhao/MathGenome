import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.StrongCompactness
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SupercompactForward
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SupercompactReverse

open FirstOrder.Language
universe w
namespace JointFoundations.FND02.D02_05
open Core Specs.JointFoundations.FND02.D02_05

private theorem cardinalFacts {V : Type w} [Nonempty V] {E : V → V → Prop}
    (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default) {k : V}
    (hk : Core.satisfies E (Core.uncountableRegular ()) (fun _ => k)) :
    Core.uncountableInitialOrdinal E k ∧ Core.isCofinality E k k ∧
    Core.satisfies E (Core.regularCardinal ()) (fun _ => k) := by
  obtain ⟨o,ho,lt,ik,cf,_⟩ := SC.ctxOf Z ac hk
  let _ := Core.interpret E
  refine ⟨⟨(sizeRealize E (fun _ => k) () ()).2.2.1.mpr ik,
    o,(Truth.rOmega (E := E) () (fun _ => o)).mpr ho,lt⟩,cf,?_⟩
  simp only [Core.satisfies, Core.uncountableRegular, Formula.realize_inf] at hk
  exact hk.1

theorem strongEquivalences : strongEquivalences_type.{w} := by
  intro V _ E zfc k hk
  have Z : modelsZF E := fun σ h => zfc σ ((memZFC _).mpr (.inr h))
  have ac := zfc _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨unc,cf,_⟩ := cardinalFacts Z ac hk
  have ef := completeFilters E Z ac k unc cf
  have ec := strongCompactness E zfc k hk
  exact ⟨ef,ef.symm.trans ec,ec.symm⟩

theorem supercompactEquivalence : supercompactEquivalence_type.{w} := by
  intro V _ E zfc k hk l il sub
  have Z : modelsZF E := fun σ h => zfc σ ((memZFC _).mpr (.inr h))
  have ac := zfc _ ((memZFC _).mpr (.inl rfl))
  constructor
  · rintro ⟨P,U,fine,normal,complete⟩
    obtain ⟨unc,_,reg⟩ := cardinalFacts Z ac hk
    have ik := (sizeRealize E (fun _ => k) () ()).2.2.1.mp unc.1
    have hl := (sizeRealize E (fun _ => l) () ()).2.2.1.mpr il
    have kl := (ordinalComparison E Z k l ik.1 il.1).2.2.2.1.mp sub
    obtain ⟨M,j,defj,crit,lt,closed,_⟩ :=
      supercompactForward E zfc k l P U unc reg hl kl fine normal complete
    exact ⟨M,j,defj.1,crit,lt,closed⟩
  · rintro ⟨M,j,emb,crit,lt,closed⟩
    obtain ⟨P,_,U,_,_,_,_,_,fine,normal,complete⟩ :=
      supercompactReverse E M j k l Z ac emb crit lt closed
    exact ⟨P,U,fine,normal.2.2,complete⟩

theorem supercompactImpliesStrong : supercompactImpliesStrong_type.{w} := by
  intro V _ E zfc k hk allEmb
  have fine : fineMeasures E k := by
    intro l il sub
    obtain ⟨P,U,f,_,c⟩ := (supercompactEquivalence E zfc k hk l il sub).mpr (allEmb l il sub)
    exact ⟨P,U,f,c⟩
  obtain ⟨ef,fc,_⟩ := strongEquivalences E zfc k hk
  exact ⟨ef.mpr fine,fine,fc.mp fine⟩

end JointFoundations.FND02.D02_05
