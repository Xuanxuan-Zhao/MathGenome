import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefinable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Codes
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.ClassRec

namespace JointFoundations.FND02.Core
def hereditaryOD {M : Type w} [Nonempty M] (E : M → M → Prop) (A : M → Prop) : Set M :=
  {x | ∃ s b, (∀ t, E t s ↔ t = x) ∧ closureGraph E s b ∧ ∀ t, E t b → A t}
end JointFoundations.FND02.Core

namespace Specs.JointFoundations.FND02
def hereditaryOD_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → (M → Prop) → Set M

def hodModel_type : Prop :=
  ∃ (P Q : Truth.Programs) (rank V : Rel 0) (od : Dom 0) (lt : Rel 0)
    (decode : TupleForm 4) (hod : Dom 0),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  let A := point E od Fin.elim0
  let r := instanceRel E lt Fin.elim0
  let W := hereditaryOD E A
  hierarchy E (instanceRel E rank Fin.elim0) (instanceRel E V Fin.elim0) ∧
  (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧
    OD.presentation E D P (instanceRel E V Fin.elim0) A r decode) ∧
  W = classSet E ⟨0,hod,Fin.elim0⟩ ∧ innerModel E ZFC W ∧
  (∀ x ∈ W, ∃ b ∈ W, ∀ p, E p b ↔ ∃ y z, E y x ∧ E z x ∧ r y z ∧ kuratowski E y z p) ∧
  (∃ o, leastInductive E o ∧ ∃ D : Machine E o, D.Laws ∧ D.represents Q ∧ D.codeSets) ∧
  {x | satisfies E (Constructible.inL Q ()) (fun _ => x)} ⊆ W
end Specs.JointFoundations.FND02
