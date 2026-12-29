import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GraphAtlas

open MeasureTheory Filter
open scoped ENNReal

namespace A056.RectifiableStructureSpec

/-- Simultaneous compact bi-Lipschitz and small-slope graph cover. -/
def parametrizations : Prop := GraphAtlasSpec.graphAtlas

def decomposition : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S : Set (E n)},
    NullMeasurableSet S (H m) → H m S < ⊤ →
    ∃ R U : Set (E n), NullMeasurableSet R (H m) ∧ NullMeasurableSet U (H m) ∧
      Disjoint R U ∧ R ∪ U = S ∧ CountablyRectifiable m R ∧ PurelyUnrectifiable m U

def uniqueness : Prop :=
  ∀ {m n : ℕ} {R U R' U' : Set (E n)},
    CountablyRectifiable m R → PurelyUnrectifiable m U →
    CountablyRectifiable m R' → PurelyUnrectifiable m U' →
    (R ∪ U) =ᵐ[H m] (R' ∪ U') → R =ᵐ[H m] R' ∧ U =ᵐ[H m] U'

end A056.RectifiableStructureSpec
