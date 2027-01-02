import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Woodin

open JointFoundations.FND02 PC2D1.FND06.PreExtender PC2D1.FND06.TypeRecords
universe u
namespace PC2D1.FND06.D01_09c3.Expected

def unbounded : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
    ∀ A, Hierarchy W A → ∀ δ η, Woodin.IsWoodin W.r δ →
    IsOrdinal W.r η → W.r δ η →
    ∀ {n : ℕ} (x : Fin n → M), (∀ i, inV W (x i) η) →
    ∀ β, W.r β δ → ∃ κ, W.r β κ ∧ W.r κ δ ∧ Inacc W κ ∧
      ∃ s b, Internal.Succ W η s ∧ Realizes W A s δ x ⟨κ,b⟩ ∧
        Elastic W (⟨κ,b⟩ : Fields M n)

end PC2D1.FND06.D01_09c3.Expected
