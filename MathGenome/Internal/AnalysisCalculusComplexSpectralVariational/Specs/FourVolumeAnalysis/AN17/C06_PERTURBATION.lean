import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def gammaAddContinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ h : X → ℝ, Continuous h → (∀ x, 0 ≤ h x) →
      GammaConverges (fun j x => F j x + ENNReal.ofReal (h x))
        (fun x => L x + ENNReal.ofReal (h x))

def gammaAddUniformOnCompacts : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ (h : X → ℝ) (H : ℕ → X → ℝ),
      Continuous h → (∀ x, 0 ≤ h x) → (∀ j, Continuous (H j)) → (∀ j x, 0 ≤ H j x) →
      (∀ K : Set X, IsCompact K → TendstoUniformlyOn H h atTop K) →
      GammaConverges (fun j x => F j x + ENNReal.ofReal (H j x))
        (fun x => L x + ENNReal.ofReal (h x))

def gammaOfUniformError : Prop :=
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {L : X → ℝ≥0∞},
    GammaConverges F L → ∀ (G : ℕ → X → ℝ≥0∞) (ε : ℕ → ℝ),
      Antitone ε → Tendsto ε atTop (𝓝 0) →
      (∀ j x, F j x ≤ G j x + ENNReal.ofReal (ε j)) →
      (∀ j x, G j x ≤ F j x + ENNReal.ofReal (ε j)) →
      GammaConverges G L

end Specs.FourVolumeAnalysis.AN17
