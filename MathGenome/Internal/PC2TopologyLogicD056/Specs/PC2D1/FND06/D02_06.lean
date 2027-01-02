import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericTypes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SummableAction

namespace PC2D1.FND06.Obstruction
open Filter Infinitary Turbulent
universe u v w z

def Expected.comeagerClass : Prop :=
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ∀ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M →
    (∀ x y, y ∈ MulAction.orbit G x → ∃ e, Iso e (M x) (M y)) →
    ∃ x, ∀ᶠ y in residual X, ∃ e, Iso e (M x) (M y)

def Expected.noReduction : Prop :=
  ∀ {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ} [Countable R] [Countable F]
    {X : Type w} {G : Type z}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    [MulAction G X] [ContinuousSMul G X],
    IsTurbulent G X → ¬ ∃ M : X → Model a b ℕ,
    @Measurable X _ (borel X) _ M ∧
    ∀ x y, y ∈ MulAction.orbit G x ↔ ∃ e, Iso e (M x) (M y)

def Expected.summableTranslation : Prop :=
  SummableAction.Expected.turbulent

end PC2D1.FND06.Obstruction
