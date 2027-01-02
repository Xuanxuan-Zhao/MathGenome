import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_08

namespace PC2D1.FND06.ThinSections.Expected
open FND05 SequenceTrees Presented
universe u v

def countable : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (z : Lightface.Base) (D : Data X),
    FastCodes.Available z D → ∀ A : Set X, Sigma11 z D A → A.Countable →
      ∀ x ∈ A, canonical D x ∈ C05_05.HYP z

/-- The defining formula only needs to agree on valid pairs of codes. -/
def sections : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (z : Lightface.Base) (D : Data X) (E : Data Y), FastCodes.Available z E →
    ∀ R : X → Y → Prop, (∃ P : Lightface.Relation 0 2, Lightface.Sigma11 z P ∧
      ∀ x y, R x y ↔ P Fin.elim0 (Fin.cons (canonical D x) (fun _ => canonical E y))) →
      ∀ x, {y | R x y}.Countable → ∀ y, R x y → PointHYP z D x E y

def singleton : Prop :=
  ∀ (z : Lightface.Base) (x : Baire),
    Lightface.Arithmetic z (C05_02.reals {x}) → x ∈ C05_05.HYP z

end PC2D1.FND06.ThinSections.Expected
