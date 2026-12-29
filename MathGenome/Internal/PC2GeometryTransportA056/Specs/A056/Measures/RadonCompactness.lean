import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RadonData

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported
namespace A056.RadonCompactnessSpec

def positiveRadonCompactness : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (μ : ℕ → Measure X) (hr : ∀ i, IsRadon (μ i))
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, μ i K) < ∞),
    ∃ (φ : ℕ → ℕ) (ν : Measure X), StrictMono φ ∧ IsRadon ν ∧
      VaguelyConverges atTop (μ ∘ φ) ν ∧
      (∀ O : Set X, IsOpen O → ν O ≤ liminf (fun i => μ (φ i) O) atTop) ∧
      (∀ K : Set X, IsCompact K → limsup (fun i => μ (φ i) K) atTop ≤ ν K)

def vectorRadonCompactness : Prop :=
  ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (μ : ℕ → LocalVectorMeasure X V)
    (hb : ∀ K : Set X, IsCompact K → (⨆ i, (μ i).variation K) < ∞),
    ∃ (φ : ℕ → ℕ) (ν : LocalVectorMeasure X V), StrictMono φ ∧ IsRadon ν.variation ∧
      LocalVectorMeasure.VaguelyConverges atTop (μ ∘ φ) ν ∧
      ∀ O : Set X, IsOpen O → ν.variation O ≤ liminf (fun i => (μ (φ i)).variation O) atTop

end A056.RadonCompactnessSpec
