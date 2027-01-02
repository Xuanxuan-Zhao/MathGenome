import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Turbulent

namespace Specs.PC2D1.FND06
open Filter _root_.PC2D1.FND06.Turbulent
universe u v w z

def localValues : Prop :=
  ∀ {G : Type u} {X : Type v} {Y : Type w} {ι : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [PolishSpace Y] [Countable ι],
    IsTurbulent G X → ∀ t : ι → X → Y,
    (∀ i, @Measurable X Y (borel X) (borel Y) (t i)) →
    (∀ i, ∀ᶠ p : X × G in residual (X × G), ∃ j, t i p.1 = t j (p.2 • p.1)) →
    ∃ D ∈ residual X, ∀ i, (t i '' D).Countable

end Specs.PC2D1.FND06
