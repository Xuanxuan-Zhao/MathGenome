import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_A03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EquivalenceSpan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IsoFactor

namespace JointFoundations.FND08
universe u

theorem D01_A03 : Specs.JointFoundations.FND08.D01_A03.{u} := by
  refine ⟨?_, spanEvaluations, spanNaturality, isoFactor⟩
  intro X Y _ _ F G H h T
  obtain ⟨h₀, h₁, components, triangles⟩ := spanSimultaneous F G H h
  refine ⟨h₀, h₁, components, fun x y => ⟨?_, triangles x y⟩⟩
  intro b
  exact (spanEvaluations (Y := Y) |>.2 _ _ (components x) (components y) b).2

end JointFoundations.FND08
