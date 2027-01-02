import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes

namespace PC2D1.FND06.D03_07
open FND05 Presented
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Analytic on pairs of canonical names, with no constraint off the valid codes. -/
def SigmaPair (z : Lightface.Base) (D : Data X) (E : Data Y) (P : X → Y → Prop) :=
  ∃ S : Lightface.Relation 0 2, Lightface.Sigma11 z S ∧
    ∀ x y, P x y ↔ S Fin.elim0 (Fin.cons (canonical D x) (fun _ => canonical E y))

def DeltaPair (z : Lightface.Base) (D : Data X) (E : Data Y) (P : X → Y → Prop) :=
  SigmaPair z D E P ∧ SigmaPair z D E (fun x y => ¬ P x y)

def Uniformizable (z : Lightface.Base) (D : Data X) (E : Data Y) (P : X → Y → Prop) :=
  ∃ G : X → Y → Prop, DeltaPair z D E G ∧ (∀ x y, G x y → P x y) ∧
    ∀ x, (∃ y, P x y) → ∃! y, G x y

def HasPoints (z : Lightface.Base) (D : Data X) (E : Data Y) (P : X → Y → Prop) :=
  ∀ x, (∃ y, P x y) → ∃ y, P x y ∧ PointHYP z D x E y

namespace Expected
def criterion : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (z : Lightface.Base) (D : Data X) (E : Data Y), FastCodes.Available z E →
    ∀ P : X → Y → Prop, DeltaPair z D E P →
      (Uniformizable z D E P ↔ HasPoints z D E P) ∧
      (HasPoints z D E P → Delta11 z D {x | ∃ y, P x y})
end Expected
end PC2D1.FND06.D03_07
