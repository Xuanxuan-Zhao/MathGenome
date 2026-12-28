import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D03_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.StrictData
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.EffectiveModuleDescent
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.StrictComplexDescent

namespace JointFoundations.FND08

open DerivedFormalization.Descent

universe u v w

/-- FND08-D03-06 for modules, with the canonical unit and counit. -/
theorem faithfullyFlatModuleDescent : EffectiveModuleDescentSpec.Effective.{u,v,w} :=
  EffectiveModuleDescent.effective

/-- FND08-D03-06 for strict cochain data and the induced equivalence after localization. -/
theorem faithfullyFlatComplexDescent : StrictComplexDescentSpec.Effective.{u,v,w} :=
  StrictComplexDescent.effective

end JointFoundations.FND08
