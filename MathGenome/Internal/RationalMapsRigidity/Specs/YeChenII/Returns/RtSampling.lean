import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace YeChenII.RtSamplingSpec

/-- The total extension of the step is used only at points verified to lie in the time domain. -/
abbrev timeOrbitType := ℝ → (ℂ → ℂ) → ℕ → ℂ → ℂ

def timeOrbit : timeOrbitType :=
  fun η pert j => (fun z : ℂ => z + (η : ℂ) + pert z)^[j]

/-- Every point of the ideal horizontal time segment has the same ball margin. -/
abbrev timeSegmentMarginType := Set ℂ → ℝ → ℝ → ℕ → ℂ → Prop

def timeSegmentMargin : timeSegmentMarginType :=
  fun R δ η m w => ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) * η),
    Metric.ball (w + (t : ℂ)) δ ⊆ R

/-- Uniform sampling for a varying time domain, including the return rectangles.
The filter accommodates ordinary convergence and the free-ultrafilter conventions. -/
def TimeSampling : Prop :=
  ∀ {ι : Type} (l : Filter ι) (R : ι → Set ℂ)
    (η τ : ι → ℝ) (pert : ι → ℂ → ℂ) (δ : ℝ), 0 < δ →
    Tendsto η l (𝓝 0) → Tendsto τ l (𝓝 0) →
    (∀ᶠ i in l, 0 < η i ∧ 0 ≤ τ i ∧ DiskSpec.HolomorphicOn (R i) (pert i) ∧
      ∀ z ∈ R i, η i / 2 ≤ ((η i : ℂ) + pert i z).re) →
    (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in l,
      (∫⁻ z in R i, ENNReal.ofReal ‖pert i z‖ ∂DiskSpec.planeArea) ≤
        ENNReal.ofReal (A * η i ^ 3 * τ i)) →
    ∃ C : ℝ, 0 ≤ C ∧ (∀ᶠ i in l,
      (∀ m w, timeSegmentMargin (R i) δ (η i) m w →
        (∀ j ≤ m, timeOrbit (η i) (pert i) j w ∈ R i ∧
          ‖timeOrbit (η i) (pert i) j w - w - ((j : ℝ) * η i : ℝ)‖ ≤
            C * η i ^ 2 * τ i) ∧
        (∑ j ∈ Finset.range m, ‖pert i (timeOrbit (η i) (pert i) j w)‖) ≤
          C * η i ^ 2 * τ i) ∧
      ∀ m (B : Set ℂ), IsOpen B →
        (∀ w ∈ B, timeSegmentMargin (R i) δ (η i) m w) →
        (∀ j ≤ m, DiskSpec.HolomorphicOn B (timeOrbit (η i) (pert i) j)) ∧
        DiskSpec.HolomorphicOn B
          (fun w => timeOrbit (η i) (pert i) m w - w - ((m : ℝ) * η i : ℝ))) ∧
      ∀ ε > 0, ∀ᶠ i in l, ∀ m w, timeSegmentMargin (R i) δ (η i) m w →
        (∑ j ∈ Finset.range m, ‖pert i (timeOrbit (η i) (pert i) j w)‖) ≤ ε * η i ^ 2

end YeChenII.RtSamplingSpec
