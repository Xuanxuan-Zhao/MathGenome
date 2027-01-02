import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProgramFamily
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02

namespace PC2D1.FND06.D03_11
open FND05 Lightface SequenceTrees
universe u

def UniformOn {X : Type u} (z : Base) (c : X → Baire) (B : ℕ → Set X) : Prop :=
  ∃ P : Lightface.Relation 1 1, Sigma11 z P ∧
    ∀ n x, x ∈ B n ↔ P (fun _ => n) (fun _ => c x)

namespace Expected

def universal : Prop :=
  ProgramFamily.Expected.universalFamily ∧ ProgramFamily.Expected.presented.{u} ∧
  ProgramFamily.Expected.specialization

def reflection : Prop :=
  ∀ {X : Type u} (z : Base) (c : X → Baire) (Φ : Set X → Prop),
    (∀ B, UniformOn z c B → Pi11 z (C05_02.integers {n | Φ (B n)})) →
    ∀ A, Presented.SigmaOn z c A → Φ A →
      ∃ D, A ⊆ D ∧ Presented.DeltaOn z c D ∧ Φ D

end Expected
end PC2D1.FND06.D03_11
