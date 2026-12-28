import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ProjectiveModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Models
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.Complexes.Projective

open DerivedFormalization.Model.Complexes

namespace JointFoundations.FND08

universe u

theorem projectiveModel : Specs.JointFoundations.FND08.projectiveModelType.{u} := by
  intro S _ C W P L
  obtain ⟨M⟩ := projectiveModelExists S
  constructor
  · exact (Models.axioms_iff_functorial C W L P).2
      ⟨M.model, M.weakEquivalences_eq, M.cofibrations_eq, M.fibrations_eq⟩
  · exact ⟨M.model, M.weakEquivalences_eq, M.fibrations_eq, M.cofibrations_eq,
      projectiveAllFibrant S M⟩

end JointFoundations.FND08
