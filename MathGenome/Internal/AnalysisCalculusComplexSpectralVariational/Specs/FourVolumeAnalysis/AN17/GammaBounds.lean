import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import Mathlib.Topology.Semicontinuity.Basic

open Filter Metric
open scoped Topology ENNReal

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaBallInfType := ∀ {X : Type u} [MetricSpace X],
  (ℕ → X → ℝ≥0∞) → X → ℝ → ℕ → ℝ≥0∞

def gammaEnvelopeType := ∀ {X : Type u} [MetricSpace X],
  (ℕ → X → ℝ≥0∞) → X → ℝ≥0∞

def gammaBallInf {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)
    (x : X) (r : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ y ∈ ball x r, F j y

def gammaLower {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, liminf (gammaBallInf F x r) atTop

def gammaUpper {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, limsup (gammaBallInf F x r) atTop

def gammaLower_le_upper : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞), gammaLower F ≤ gammaUpper F

def gammaLower_le_liminf : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) {x : X} {s : ℕ → X},
    Tendsto s atTop (𝓝 x) → gammaLower F x ≤ liminf (fun j => F j (s j)) atTop

def gammaUpper_le_limsup : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) {x : X} {s : ℕ → X},
    Tendsto s atTop (𝓝 x) → gammaUpper F x ≤ limsup (fun j => F j (s j)) atTop

def lowerSemicontinuous_gammaLower : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞), LowerSemicontinuous (gammaLower F)

def lowerSemicontinuous_gammaUpper : Prop :=
  ∀ {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞), LowerSemicontinuous (gammaUpper F)

end Specs.FourVolumeAnalysis.AN17
