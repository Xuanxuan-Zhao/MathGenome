import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MeasureLimit

noncomputable section

open MeasureTheory Set Metric D12Complex
open scoped ENNReal Interval

namespace Specs.YeChenExp.MissingRadii

/-- The radial projection of a compact omitted set. -/
def radialDistances_type := ℂ → Set ℂ → Set ℝ

def radialDistances : radialDistances_type :=
  fun p C => (fun w => ‖w - p‖) '' C

/-- The Green potential of a probability on the omitted set, with pole at the
integration variable. On the domain under consideration the pole is avoided. -/
def diskGreenPotential_type :=
  (p : ℂ) → ℝ → (C : Set ℂ) → ProbabilityMeasure C → ℂ → ℝ

def diskGreenPotential : diskGreenPotential_type :=
  fun p ρ C σ z => ∫ w : C, Green.planeGreen (Base.disk p ρ) w z ∂(σ : Measure C)

/-- Normalized length on the radial projection lifts to a probability on C. -/
def radial_probability_lift_type : Prop :=
  ∀ (p : ℂ) (C : Set ℂ), IsCompact C → 0 < volume (radialDistances p C) →
    ∃ σ : ProbabilityMeasure C,
      Measure.map (fun w : C => ‖(w : ℂ) - p‖) (σ : Measure C) =
        (volume (radialDistances p C))⁻¹ • volume.restrict (radialDistances p C)

/-- Works for every compact omitted set, including
`closedBall p (ρ / 2) \ U` in the supplement. -/
def missing_radii_potential_type : Prop :=
  ∀ (p : ℂ) (ρ : ℝ) (U C : Set ℂ), 0 < ρ → IsDomain U → U ⊆ Base.disk p ρ →
    IsCompact C → C ⊆ Base.disk p ρ \ U →
    let J := radialDistances p C
    0 < volume J → ∀ σ : ProbabilityMeasure C,
    Measure.map (fun w : C => ‖(w : ℂ) - p‖) (σ : Measure C) =
      (volume J)⁻¹ • volume.restrict J →
    let P := diskGreenPotential p ρ C σ
    HarmonicOn U P ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z ∈ U, ρ - δ < ‖z - p‖ → |P z| < ε) ∧
      ∀ z ∈ U,
        0 < P z ∧
        P z ≤ (volume J).toReal⁻¹ *
          (∫ t in J, Real.log (2 * ρ / |‖z - p‖ - t|)) ∧
        (volume J).toReal⁻¹ * (∫ t in J, Real.log (2 * ρ / |‖z - p‖ - t|)) ≤
          (2 / (volume J).toReal) * (∫ t in 0..ρ, Real.log (2 * ρ / t)) ∧
        (2 / (volume J).toReal) * (∫ t in 0..ρ, Real.log (2 * ρ / t)) =
          2 * ρ * (1 + Real.log 2) / (volume J).toReal

end Specs.YeChenExp.MissingRadii
