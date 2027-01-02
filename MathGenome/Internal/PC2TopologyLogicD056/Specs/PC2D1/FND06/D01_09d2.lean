import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_02

namespace PC2D1.FND06.ProjectionGame
open InternalPlays.Meaning
universe u

def Expected.determined : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (ω X γ T η : M),
    Homogeneity.homogeneous E ω X γ T η →
    ∃ D B, fullTree E ω X D ∧ (∀ x, E x B ↔ Homogeneity.projects E ω X γ T x) ∧
      game E ω X D B ∧ InternalPlays.Meaning.determined E ω X D B

end PC2D1.FND06.ProjectionGame
