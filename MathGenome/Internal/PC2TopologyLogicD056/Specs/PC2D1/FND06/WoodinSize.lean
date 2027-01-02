import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Woodin
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Measure

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.WoodinSize.Expected

def size : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ δ, Woodin.IsWoodin r δ →
      Core.satisfies r (Core.stronglyInaccessible ()) (fun _ => δ) ∧
      ∀ β, r β δ → ∃ κ, r β κ ∧ r κ δ ∧ Measure.Expected.measurable r κ

end PC2D1.FND06.WoodinSize.Expected
