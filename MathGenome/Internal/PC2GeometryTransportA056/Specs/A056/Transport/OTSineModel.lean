import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDistortion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory Set
namespace Specs.A056.Transport.SineModel

def lengthType := ℝ → ℝ → ℝ
def length (K N : ℝ) : ℝ := Real.pi / Real.sqrt (K / (N - 1))

def hType := ℝ → ℝ → ℝ → ℝ
def h (K N x : ℝ) : ℝ := Real.sin (Real.sqrt (K / (N - 1)) * x)

def wType := ℝ → ℝ → ℝ → ℝ
def w (K N : ℝ) := Distortion.weight 0 (length K N) N (h K N)

def mType := ℝ → ℝ → Measure ℝ
def m (K N : ℝ) := Distortion.modelMeasure 0 (length K N) N (h K N)

def model : Prop :=
  ∀ K N : ℝ, 0 < K → 1 < N →
    0 < length K N ∧
    ContinuousOn (h K N) (Icc 0 (length K N)) ∧
    (∀ x ∈ Icc 0 (length K N), 0 ≤ h K N x) ∧
    (∀ x ∈ Ioo 0 (length K N), 0 < h K N x) ∧
    ContDiffOn ℝ 2 (h K N) (Ioo 0 (length K N)) ∧
    (∀ x ∈ Ioo 0 (length K N), deriv (deriv (h K N)) x + K / (N - 1) * h K N x = 0) ∧
    IsProbabilityMeasure (m K N) ∧ w K N 0 = 0 ∧ w K N (length K N) = 0

end Specs.A056.Transport.SineModel
