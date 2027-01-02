import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_05a

namespace PC2D1.FND06.ResidualCodes
open FND05 C05_05a
universe u
variable {Y : Type u} [TopologicalSpace Y]

def remainder (z : Lightface.Base) (D : Presented.Data Y) (B : Set Y) : Set Y :=
  {y ∈ B | ¬ ∃ c, Hyper z c ∧ y ∈ K D c ∧ K D c ⊆ B}

namespace Expected
def analytic : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (z : Lightface.Base) (D : Presented.Data Y),
    FastCodes.Available z D → ∀ B : Set Y, Presented.Delta11 z D B →
    Presented.Sigma11 z D (remainder z D B)

def escape : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (z : Lightface.Base) (D : Presented.Data Y),
    FastCodes.Available z D → ∀ B : Set Y, Presented.Delta11 z D B →
    ∀ Q : Set Y, Presented.Sigma11 z D Q → Q.Nonempty → Q ⊆ remainder z D B →
    ∀ L : Set Y, IsCompact L → L ⊆ B → ¬ Q ⊆ L
end Expected
end PC2D1.FND06.ResidualCodes
