import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalComparison
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDensityVersions

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.Transport.IntervalSpec
open Specs.A056.Transport.Distortion

def HasDensity {a b : ℝ} (m : Measure ℝ) (μ : Laws a b) (ρ : ℝ → ℝ≥0∞) : Prop :=
  AEMeasurable ρ m ∧ m.withDensity ρ = intervalLaw μ.law.toMeasure

def Jacobian {a b : ℝ} (w : ℝ → ℝ) (μ : Laws a b) (ρ : ℝ → ℝ≥0∞) (u : ℝ) : Prop :=
  Q μ u ∈ Ioo a b ∧ 0 < ρ (Q μ u) ∧ ρ (Q μ u) < ∞ ∧
  DifferentiableAt ℝ (Q μ) u ∧ 0 < deriv (Q μ) u ∧ 0 < w (Q μ u) ∧
  (ρ (Q μ u)).toReal⁻¹ = w (Q μ u) * deriv (Q μ) u

def intervalDensityBound : Prop :=
  ∀ (a b K N : ℝ) (h : ℝ → ℝ), a < b → 1 < N →
    (0 < K/(N-1) → b-a ≤ Real.pi / Real.sqrt (K/(N-1))) →
    ContinuousOn h (Icc a b) → (∀ x ∈ Icc a b, 0 ≤ h x) →
    (∀ x ∈ Ioo a b, 0 < h x) → ContDiffOn ℝ 2 h (Ioo a b) →
    (∀ x ∈ Ioo a b, deriv (deriv h) x + K/(N-1) * h x ≤ 0) →
    let m := modelMeasure a b N h
    let w := weight a b N h
    IntegrableOn (fun x => h x ^ (N-1)) (Icc a b) ∧
    0 < (∫ x in Icc a b, h x ^ (N-1)) ∧ IsProbabilityMeasure m ∧
    m ≪ volume.restrict (Icc a b) ∧ volume.restrict (Icc a b) ≪ m ∧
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

end A056.Transport.IntervalSpec
