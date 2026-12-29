import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData

open MeasureTheory Filter
open scoped ENNReal
namespace A056

def integralCompactnessSpec : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)}, 1 ≤ m → m ≤ N → IsOpen U →
  ∀ (v : ℕ → Varifold U m) (ν : ℕ → LocalVectorMeasure U (E N)),
    (∀ i, (v i).IsIntegral) →
    (∀ i, (v i).HasFirstVariation (ν i)) →
    (∀ K : Set U, IsCompact K → (⨆ i, (v i).weight K) < ∞) →
    (∀ K : Set U, IsCompact K → (⨆ i, (ν i).variation K) < ∞) →
    ∃ (φ : ℕ → ℕ) (V : Varifold U m) (μ : LocalVectorMeasure U (E N)),
      StrictMono φ ∧ Varifold.WeaklyConverges atTop (v ∘ φ) V ∧
      V.IsIntegral ∧ V.HasFirstVariation μ ∧
      (∀ O : Set U, IsOpen O → V.weight O ≤ liminf (fun i => (v (φ i)).weight O) atTop) ∧
      ∀ O : Set U, IsOpen O → μ.variation O ≤ liminf (fun i => (ν (φ i)).variation O) atTop

end A056
