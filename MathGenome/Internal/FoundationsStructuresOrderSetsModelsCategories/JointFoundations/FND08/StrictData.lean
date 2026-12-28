import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.StrictData
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.StrictModuleData
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.StrictComplexDescent

namespace JointFoundations.FND08

universe u v w

noncomputable section

open DerivedFormalization.Descent

/-- The normalized comparison from position 0 to 1, with the triple overlap
equation in the order (01) followed by (12) equals (02). -/
abbrev StrictModuleDatum := @StrictModuleDataSpec.Datum.{u,v,w}
abbrev StrictModuleHom := @StrictModuleDataSpec.Hom.{u,v,w}
abbrev strictModuleCategory := @StrictModuleDataSpec.category.{u,v,w}

/-- Strict chain comparisons before passing to any localization. -/
abbrev StrictComplexDatum := @StrictComplexDescentSpec.Datum.{u,v,w}
abbrev StrictComplexHom := @StrictComplexDescentSpec.Hom.{u,v,w}
abbrev DegreewiseDescent := @StrictComplexDescentSpec.Degreewise.{u,v,w}

/-- The diagonal multiplies. Skipping 2, 1, 0 inserts a unit on the right,
in the middle and on the left, respectively. -/
theorem strictOrderedPowers : StrictModuleDataSpec.OrderedPowers.{u,v} :=
  StrictModuleData.orderedPowers

/-- On N ⊗ B the first scalar acts on N, and on B ⊗ N the second does. -/
theorem strictBinaryModels : StrictModuleDataSpec.BinaryModuleModels.{u,v,w} :=
  StrictModuleData.binaryModuleModels

/-- Assembly of the degreewise comparisons and evaluation of the chain
comparison give mutually inverse presentations on unbounded cochains. -/
theorem strictDegreewisePresentation : StrictComplexDescentSpec.DegreewisePresentation.{u,v,w} :=
  StrictComplexDescent.degreewisePresentation

end

end JointFoundations.FND08
