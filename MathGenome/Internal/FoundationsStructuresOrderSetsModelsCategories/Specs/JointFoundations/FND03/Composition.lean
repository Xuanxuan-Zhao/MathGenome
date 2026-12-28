import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coarsening
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SumFormula

namespace JointFoundations.FND03.Valued.Laws
universe u v w t

def henselian_composite : Prop :=
  ∀ {K : Type u} [Field K] {A W : ValuationSubring K} {U : ValuationSubring (Residue W)},
    Composite A W U → (Henselian A ↔ Henselian W ∧ Henselian U)

def sumFormula_composite : Prop :=
  ∀ {K : Type u} [Field K] {A W : ValuationSubring K} {U : ValuationSubring (Residue W)},
    Composite A W U → SumFormula W → SumFormula U → SumFormula A

def defectless_composite_henselization : Prop :=
  ∀ {K H G F : Type u} [Field K] [Field H] [Field G] [Field F]
    [Algebra K H] [Algebra K G]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}
    [Algebra (Residue W) F] {B : ValuationSubring H} {T : ValuationSubring G}
    {V : ValuationSubring F},
    Composite A W U → IsHenselization.{u,u,v} A B → IsHenselization.{u,u,w} W T →
    IsHenselization.{u,u,t} U V → Defectless T → Defectless V → Defectless B
end JointFoundations.FND03.Valued.Laws
