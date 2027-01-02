import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PartialNames

namespace PC2D1.FND06.D03_06
open FND05 Lightface SequenceTrees
universe u v

/-- Uniform Π⁰₁ definition on the integer and the single real. -/
def Closed (z : Base) (S : ℕ → Set Baire) : Prop :=
  ∃ R : Lightface.Relation 2 1, RecursiveTest z R ∧
    ∀ n p, p ∈ S n ↔ ∀ i, R (Fin.cons i (fun _ => n)) (fun _ => p)

namespace Expected
def restricted : Prop := PartialNames.Expected.restricted

def presented : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (z : Base) (D : Presented.Data X) (E : Presented.Data Y), FastCodes.Available z E →
    ∀ Q : X → Y → Prop, (∃ P : Lightface.Relation 0 2, Pi11 z P ∧
      ∀ x y, Q x y ↔ P Fin.elim0
        (Fin.cons (Presented.canonical E y) (fun _ => Presented.canonical D x))) →
    Presented.Pi11 z D {x | ∃ y, Presented.PointHYP z D x E y ∧ Q x y}

def spectorGandy : Prop :=
  ∀ (z : Base) (A : Set ℕ), Pi11 z (C05_02.integers A) →
    ∃ S : ℕ → Set Baire, Closed z S ∧ ∀ n,
      (n ∈ A ↔ (S n ∩ C05_05.HYP z).Nonempty) ∧
      (n ∈ A ↔ ∃! p, p ∈ S n)
end Expected
end PC2D1.FND06.D03_06
