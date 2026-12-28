import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Effective

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def effectiveHardcode_type : Prop :=
  ∃ f : Word → Word → Word, Primrec₂ f ∧
    ∀ T, deterministic_value T → ∀ w, ∃ M, deterministic_value M ∧
      machineCode_value M = f (machineCode_value T) w ∧
      (accepts_value M [] ↔ accepts_value T w)

def decidablePreimage_type : Prop :=
  ∀ (P : Word → Prop) (f : Word → Word), Primrec f →
    machineDecidable_value P → machineDecidable_value (fun w => P (f w))

def blankUndecidable_type : Prop :=
  ∀ P : Word → Prop, (∀ T, deterministic_value T →
    (P (machineCode_value T) ↔ accepts_value T [])) → ¬ machineDecidable_value P

def blankLanguageUndecidable_type : Prop :=
  ¬ machineDecidable_value (fun w => ∃ T, machineCode_value T = w ∧
    deterministic_value T ∧ accepts_value T [])

end Specs.JointFoundations.FND03
