import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Averages

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
universe u
namespace Specs.JointAnalysis.AN03.C05_04
open _root_.D11.Ch03
open Specs.D11.Ch03.LebesgueMeasures
open Averages

local instance (d : ℕ) [NeZero d] : MeasurableSpace (Point d) := lebesgueSpace_value d

def weak_type : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (f : Point d → 𝕜), Measurable f → Integrable f (lebesgue_value d) →
    ∃ hf : locallyIntegrableValue f, ∀ t : ℝ, 0 < t →
      lebesgue_value d {x | ENNReal.ofReal t < maximalValue f hf x} ≤
        (3 : ℝ≥0∞) ^ d * (ENNReal.ofReal t)⁻¹ *
          ENNReal.ofReal (∫ y, ‖f y‖ ∂(lebesgue_value d))

def differentiation : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (f : Point d → 𝕜) (hf : locallyIntegrableValue f),
    ∀ᵐ x ∂(lebesgue_value d), lebesguePointValue f hf x

def containing_balls : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (f : Point d → 𝕜) (hf : locallyIntegrableValue f) (x : Point d),
    lebesguePointValue f hf x →
    ∀ {ι : Type u} {l : Filter ι} (z : ι → Point d) (r : ι → ℝ),
      Tendsto (fun i => Metric.diam (Metric.ball (z i) (r i))) l (𝓝 (0 : ℝ)) →
      (∀ᶠ i in l, x ∈ Metric.ball (z i) (r i)) →
      Tendsto (fun i => (lebesgue_value d (Metric.ball (z i) (r i))).toReal⁻¹ *
        ∫ y in Metric.ball (z i) (r i), ‖f y - f x‖ ∂(lebesgue_value d)) l (𝓝 0)

def density : Prop :=
  ∀ {d : ℕ} [NeZero d] (A : Set (Point d)), MeasurableSet A →
    ∀ᵐ x ∂(lebesgue_value d), Tendsto
      (fun r : ℝ => (lebesgue_value d (A ∩ Metric.ball x r)).toReal /
        (lebesgue_value d (Metric.ball x r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (A.indicator (fun _ => (1 : ℝ)) x))

end Specs.JointAnalysis.AN03.C05_04
