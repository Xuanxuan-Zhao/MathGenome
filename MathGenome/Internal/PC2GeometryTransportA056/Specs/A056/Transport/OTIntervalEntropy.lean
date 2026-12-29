import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRelativeEntropy
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
open MeasureTheory Set A056.OT
open scoped ENNReal
namespace A056.Transport.IntervalSpec
variable {a b : ℝ}

def partition (V : Icc a b → ℝ) := ∫ x, Real.exp (-V x)

def weightedVolume (V : Icc a b → ℝ) : Measure (Icc a b) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V x) / partition V)

def normalization : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ V : Icc a b → ℝ, Continuous V →
    0 < partition V ∧ IsProbabilityMeasure (weightedVolume V) ∧
    (weightedVolume V).IsOpenPosMeasure ∧ weightedVolume V ≪ volume ∧ volume ≪ weightedVolume V

def entropySplit : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ V : Icc a b → ℝ, Continuous V →
    ∀ m μ : ProbabilityMeasure (Icc a b), m.toMeasure = weightedVolume V →
    ∀ p : Icc a b → ℝ, Measurable p → (∀ x, 0 ≤ p x) →
    volume.withDensity (fun x => ENNReal.ofReal (p x)) = μ.toMeasure →
    Admissible volume (fun x => ↑(p x * Real.log (p x))) ∧
    entropyAgainst μ volume = OT.integral volume (fun x => ↑(p x * Real.log (p x))) ∧
    Integrable (fun x => V x * p x) ∧
    relativeEntropy μ m = entropyAgainst μ volume +
      ((∫ x, V x * p x : ℝ) : EReal) + (Real.log (partition V) : EReal)

def quantileEntropy : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ μ : Laws a b, μ.law.toMeasure ≪ volume →
    Admissible uniform01 (fun s => ↑(-Real.log (deriv (Q μ) s))) ∧
    entropyAgainst μ.law volume =
      OT.integral uniform01 (fun s => ↑(-Real.log (deriv (Q μ) s)))

def entropyConvex : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (μ ν : Laws a b) γ, Geodesic μ ν γ →
    entropyAgainst μ.law volume ≠ ⊤ → entropyAgainst ν.law volume ≠ ⊤ →
    ∀ t, entropyAgainst (γ t).law volume ≤
      (↑(1 - t.val) : EReal) * entropyAgainst μ.law volume +
      (↑t.val : EReal) * entropyAgainst ν.law volume

end A056.Transport.IntervalSpec
