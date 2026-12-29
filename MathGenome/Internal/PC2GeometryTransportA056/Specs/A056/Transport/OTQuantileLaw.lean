import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile

open MeasureTheory Set
noncomputable section
namespace A056.Transport.QuantileLawSpec

def quantile_le_iff : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ},
    u ∈ Ioo (0 : ℝ) 1 → ∀ x, quantile μ u ≤ x ↔ u ≤ cdf μ x

def quantile_monotoneOn : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    MonotoneOn (quantile μ) (Ioo 0 1)

def quantile_leftContinuous : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ},
    u ∈ Ioo (0 : ℝ) 1 → ContinuousWithinAt (quantile μ) (Iic u) u

def measurable_quantile : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    Measurable (quantile μ)

def map_quantile : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    uniform01.map (quantile μ) = μ

def quantile_marginals : Prop := ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν],
    let π := uniform01.map (fun u => (quantile μ u, quantile ν u))
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν

def quantile_joint_cdf : Prop := ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (x y : ℝ),
    (uniform01.map (fun u => (quantile μ u, quantile ν u))) (Iic x ×ˢ Iic y) =
      ENNReal.ofReal (min (cdf μ x) (cdf ν y))

def eq_quantile_joint : Prop := ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π],
    (∀ x y, π (Iic x ×ˢ Iic y) = ENNReal.ofReal (min (cdf μ x) (cdf ν y))) →
    π = uniform01.map (fun u => (quantile μ u, quantile ν u))

def cdf_quantile : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {u : ℝ},
    u ∈ Ioo (0 : ℝ) 1 → cdf μ (quantile μ u) = u

def cdf_endpoints_null : Prop := ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    μ {x | cdf μ x = 0 ∨ cdf μ x = 1} = 0

def measurable_quantile_extension : Prop := ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : ℝ → ℝ), Measurable g →
    Measurable (fun x => if cdf μ x ∈ Ioo (0 : ℝ) 1 then quantile ν (cdf μ x) else g x)

def quantile_graph : Prop := ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [NullSingletonClass μ] (T : ℝ → ℝ),
    (∀ x, cdf μ x ∈ Ioo (0 : ℝ) 1 → T x = quantile ν (cdf μ x)) →
    T =ᵐ[μ] quantile ν ∘ cdf μ ∧ AEMeasurable T μ ∧ μ.map T = ν ∧
    μ.map (fun x => (x, T x)) = uniform01.map (fun u => (quantile μ u, quantile ν u))

end A056.Transport.QuantileLawSpec
