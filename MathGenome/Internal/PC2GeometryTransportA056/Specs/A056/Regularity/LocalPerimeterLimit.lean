import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData

open MeasureTheory Filter Set
open scoped ENNReal

namespace A056.LocalPerimeterLimitSpec

/-- Ambient measures may be extended arbitrarily outside the expanding domains.
Only their eventual values on relatively compact open sets are needed. -/
def statement : Prop :=
  ∀ {m : ℕ} {U s : ℕ → Set (E (m+1))} {F : Set (E (m+1))}
    {μ : ℕ → Measure (E (m+1))} {ν : Measure (E (m+1))},
    (∀ j, MinimizesPerimeter (U j) (s j)) →
    (∀ K, IsCompact K → ∀ᶠ j in atTop, K ⊆ U j) →
    TendstoL1Loc univ (fun j => characteristic (s j)) (characteristic F) →
    (∀ W, IsOpen W → IsCompact (closure W) →
      ∀ᶠ j in atTop, μ j W = perimeter (s j) W) →
    (∀ K, IsCompact K → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ j in atTop, μ j K ≤ C) →
    IsLocallyFiniteMeasure ν → VaguelyConverges atTop μ ν →
    GloballyMinimizesPerimeter F ∧
      ∃ ρ : Measure (univ : Set (E (m+1))), IsPerimeterMeasure F ρ ∧ ν = ρ.map Subtype.val

end A056.LocalPerimeterLimitSpec
