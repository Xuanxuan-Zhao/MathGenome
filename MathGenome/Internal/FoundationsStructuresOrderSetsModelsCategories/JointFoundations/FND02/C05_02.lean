import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HierarchyAbsoluteness
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02
open Core Core.Omega Core.Constructible Codes Codes.Grid
open private singleSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

/-- FND02-C05-02. Use the same syntax programs for the recursion in ZF
and for its comparison with each transitive fragment model. -/
theorem constructibleLevels : Specs.JointFoundations.FND02.constructibleLevels_type.{w} := by
  obtain ⟨P,T,hT,agree⟩ := hierarchyAbsoluteness.{w}
  refine ⟨P,T,hT,?_⟩
  intro M _ E H
  obtain ⟨machines,absolute⟩ := agree E H
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨D,laws,rep,codes⟩ := machines o ho
  refine ⟨⟨o,ho,D,laws,rep,codes⟩,?_,absolute⟩
  intro a
  obtain ⟨op,_,levels,_⟩ := constructibleHierarchy E H o ho D P laws rep a
  refine ⟨op,levels,?_⟩
  intro m d
  change Core.satisfies E (Core.Constructible.defGraph P 1 2) ![a,m,d] ↔ _
  rw [Core.Constructible.defGraph,sat_or,sat_inf,sat_inf,sat_not,sat_empty,singleSpec]
  rfl

end JointFoundations.FND02
