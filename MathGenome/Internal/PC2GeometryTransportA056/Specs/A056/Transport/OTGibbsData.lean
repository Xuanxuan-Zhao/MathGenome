import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056.OT

variable {d : ℕ}

/-- Partition function for a Borel potential. The formulas extend to d = 0,
although AN-20 D02 uses them in positive dimensions. -/
def gibbsMass (V : E d → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂euclideanVolume d

/-- The normalized law of D02-06. Confinement supplies the mass bounds at use sites. -/
def gibbsLaw (V : E d → ℝ) (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞) :
    ProbabilityMeasure (E d) :=
  ⟨(gibbsMass V)⁻¹ • (euclideanVolume d).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-V x))), ⟨by
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel h₀.ne' hfin.ne⟩⟩

/-- Specify the differentiable representative of the Lebesgue density. -/
def PositiveC1Density (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ) : Prop :=
  (∀ x, 0 < ρ x) ∧ ContDiff ℝ 1 ρ ∧
    (μ : Measure (E d)) = (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- Relative Fisher information from D02-08, before any integrability estimate. -/
def relativeFisher (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ)
    (_hV : ContDiff ℝ 1 V) (_hρ : PositiveC1Density μ ρ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖gradient (fun y => Real.log (ρ y) + V y) x‖ ^ 2)
    ∂(μ : Measure (E d))

def relativeFisherReal (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ)
    (hV : ContDiff ℝ 1 V) (hρ : PositiveC1Density μ ρ)
    (_hfin : relativeFisher V μ ρ hV hρ < ∞) : ℝ :=
  (relativeFisher V μ ρ hV hρ).toReal

namespace GibbsSpec

def gibbsMassType := ∀ {d : ℕ}, (E d → ℝ) → ℝ≥0∞
def gibbsLawType := ∀ {d : ℕ} (V : E d → ℝ),
  0 < gibbsMass V → gibbsMass V < ∞ → ProbabilityMeasure (E d)
def PositiveC1DensityType := ∀ {d : ℕ}, ProbabilityMeasure (E d) → (E d → ℝ) → Prop
def relativeFisherType := ∀ {d : ℕ} (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) (ρ : E d → ℝ),
  ContDiff ℝ 1 V → PositiveC1Density μ ρ → ℝ≥0∞
def relativeFisherRealType := ∀ {d : ℕ} (V : E d → ℝ) (μ : ProbabilityMeasure (E d))
  (ρ : E d → ℝ) (hV : ContDiff ℝ 1 V) (hρ : PositiveC1Density μ ρ),
  relativeFisher V μ ρ hV hρ < ∞ → ℝ

end GibbsSpec
end A056.OT
