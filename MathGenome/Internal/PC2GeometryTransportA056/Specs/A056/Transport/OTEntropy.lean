import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegral
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace A056.OT

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- Real Borel version, set to zero at any infinite values of the derivative. -/
def entropyDensity (μ : ProbabilityMeasure X) (m : Measure X) (x : X) : ℝ :=
  ((μ : Measure X).rnDeriv m x).toReal

/-- Common formula for probability and Lebesgue references. Used with σ-finite
reference and integrable negative part in the absolutely continuous case. -/
def entropyAgainst (μ : ProbabilityMeasure X) (m : Measure X) : EReal := by
  classical
  exact if (μ : Measure X) ≪ m then
    integral m (fun x => ↑(entropyDensity μ m x * Real.log (entropyDensity μ m x)))
  else ⊤

/-- Relative entropy of Borel probability laws (AN-20 C06-04). -/
def relativeEntropy (μ m : ProbabilityMeasure X) : EReal :=
  entropyAgainst μ (m : Measure X)

/-- Lebesgue entropy, applied on P₂. Moment hypotheses are imposed at use sites. -/
def entropy (μ : ProbabilityMeasure (E d)) : EReal :=
  entropyAgainst μ (euclideanVolume d)

/-- For real Borel potentials with integrable negative part. -/
def potentialIntegral (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) : EReal :=
  integral (μ : Measure (E d)) (fun x => ↑(V x))

def freeEnergy (V : E d → ℝ) (μ : ProbabilityMeasure (E d)) : EReal :=
  entropy μ + potentialIntegral V μ

/-- Gaussian normalizing mass Z_α, used for α > 0. -/
def gaussianMass (d : ℕ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E d, ENNReal.ofReal (Real.exp (-α * ‖x‖ ^ 2)) ∂euclideanVolume d

def secondMoment (μ : ProbabilityMeasure (E d)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(μ : Measure (E d))

namespace EntropySpec

def densityType := ∀ {X : Type*} [MeasurableSpace X], ProbabilityMeasure X → Measure X → X → ℝ
def againstType := ∀ {X : Type*} [MeasurableSpace X], ProbabilityMeasure X → Measure X → EReal
def relativeType := ∀ {X : Type*} [MeasurableSpace X],
  ProbabilityMeasure X → ProbabilityMeasure X → EReal
def entropyType := ∀ {d : ℕ}, ProbabilityMeasure (E d) → EReal
def energyType := ∀ {d : ℕ}, (E d → ℝ) → ProbabilityMeasure (E d) → EReal
def gaussianType := ℕ → ℝ → ℝ≥0∞
def momentType := ∀ {d : ℕ}, ProbabilityMeasure (E d) → ℝ≥0∞

def densityLaw : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) (m : Measure X) [SigmaFinite m],
    (μ : Measure X) ≪ m →
    Measurable (entropyDensity μ m) ∧ (∀ x, 0 ≤ entropyDensity μ m x) ∧
    m.withDensity (fun x => ENNReal.ofReal (entropyDensity μ m x)) = (μ : Measure X)

def zeroLogZero : Prop := (0 : ℝ) * Real.log 0 = 0

end EntropySpec
end A056.OT
