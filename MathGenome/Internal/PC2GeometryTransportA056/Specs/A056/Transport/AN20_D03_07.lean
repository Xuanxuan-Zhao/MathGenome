import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalDensityBound
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTSineModel

open MeasureTheory Set
open scoped ENNReal
namespace A056.Transport.IntervalSpec
open Specs.A056.Transport.Distortion

def distortionBounds (a b K N : ℝ) (m : Measure ℝ) (w : ℝ → ℝ) : Prop :=
    ∀ (μ ν : Laws a b) (γ : ↥(Icc (0 : ℝ) 1) → Laws a b), Geodesic μ ν γ →
    ∀ ρ₀ ρ₁, HasDensity m μ ρ₀ → HasDensity m ν ρ₁ →
    ∀ t, (∃ ρ, Measurable ρ ∧ HasDensity m (γ t) ρ) ∧
    (0 < t.val → t.val < 1 → ∀ ρ, HasDensity m (γ t) ρ →
    let L := fun u => (ρ (Q (γ t) u)).toReal ^ (-(1/N))
    let R := fun u =>
      let r := |Q ν u - Q μ u|
      tau K N (1-t.val) r * (ρ₀ (Q μ u)).toReal ^ (-(1/N)) +
      tau K N t.val r * (ρ₁ (Q ν u)).toReal ^ (-(1/N))
    (∀ᵐ u ∂uniform01, Jacobian w μ ρ₀ u ∧ Jacobian w ν ρ₁ u ∧
      Jacobian w (γ t) ρ u ∧ R u ≤ L u) ∧
    (∫⁻ u, ENNReal.ofReal (R u) ∂uniform01) ≤ (∫⁻ u, ENNReal.ofReal (L u) ∂uniform01) ∧
    (∫⁻ u, ENNReal.ofReal (L u) ∂uniform01) =
      (∫⁻ x, ENNReal.ofReal ((ρ x).toReal ^ (1-1/N)) ∂m) ∧
    (∫⁻ x, ENNReal.ofReal ((ρ x).toReal ^ (1-1/N)) ∂m) < ∞)

def higherDimensions (a b K N : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, N ≤ M →
    let g := fun x => h x ^ ((N-1)/(M-1))
    (0 < K/(M-1) → b-a ≤ Real.pi / Real.sqrt (K/(M-1))) ∧
    (∀ x ∈ Ioo a b, deriv (deriv g) x + K/(M-1) * g x ≤ 0) ∧
    EqOn (weight a b M g) (weight a b N h) (Icc a b) ∧
    modelMeasure a b M g = modelMeasure a b N h ∧
    distortionBounds a b K M (modelMeasure a b N h) (weight a b M g)

def finiteModel : Prop :=
  ∀ (a b K N : ℝ) (h : ℝ → ℝ), a < b → 1 < N →
    (0 < K/(N-1) → b-a ≤ Real.pi / Real.sqrt (K/(N-1))) →
    ContinuousOn h (Icc a b) → (∀ x ∈ Icc a b, 0 ≤ h x) →
    (∀ x ∈ Ioo a b, 0 < h x) → ContDiffOn ℝ 2 h (Ioo a b) →
    (∀ x ∈ Ioo a b, deriv (deriv h) x + K/(N-1) * h x ≤ 0) →
    higherDimensions a b K N h

def sineFiniteModel : Prop :=
  Specs.A056.Transport.SineModel.model ∧
  ∀ K N : ℝ, 0 < K → 1 < N →
    higherDimensions 0 (Specs.A056.Transport.SineModel.length K N) K N
      (Specs.A056.Transport.SineModel.h K N)

end A056.Transport.IntervalSpec
