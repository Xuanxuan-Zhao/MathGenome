import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData

open MeasureTheory Filter
open scoped ENNReal
namespace A056

def weakCompactnessSpec : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)}, 1 ≤ m → m ≤ N → IsOpen U →
  ∀ v : ℕ → Varifold U m,
    (∀ K : Set U, IsCompact K → (⨆ i, (v i).weight K) < ∞) →
    ∃ (φ : ℕ → ℕ) (V : Varifold U m), StrictMono φ ∧
      Varifold.WeaklyConverges atTop (v ∘ φ) V ∧
      (∀ O : Set U, IsOpen O → V.weight O ≤ liminf (fun i => (v (φ i)).weight O) atTop) ∧
      ∀ ν : ℕ → LocalVectorMeasure U (E N),
        (∀ i, (v (φ i)).HasFirstVariation (ν i)) →
        (∀ K : Set U, IsCompact K → (⨆ i, (ν i).variation K) < ∞) →
        ∃ μ : LocalVectorMeasure U (E N), V.HasFirstVariation μ ∧
          ∀ O : Set U, IsOpen O → μ.variation O ≤ liminf (fun i => (ν i).variation O) atTop

end A056
