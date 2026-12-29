import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EllipticData
import Mathlib.Analysis.Calculus.Deriv.Basic

open Real Filter Topology
namespace Specs.JointExpansions.AN14.Legendre

def regular : Prop := ∀ (φ m n : ℝ), 0 < m → m < 1 → n < 1 →
  (∀ t, 0 < weight m t) ∧
  IntervalIntegrable (fun t => 1 / weight m t) MeasureTheory.volume 0 φ ∧
  IntervalIntegrable (weight m) MeasureTheory.volume 0 φ ∧
  IntervalIntegrable (fun t => 1 / ((1 - n * sin t ^ 2) * weight m t)) MeasureTheory.volume 0 φ

def identities : Prop := ∀ (m : ℝ), 0 < m → m < 1 →
  HasDerivAt completeE ((completeE m - K m) / (2*m)) m ∧
  HasDerivAt K ((completeE m - (1-m)*K m) / (2*m*(1-m))) m ∧
  completePi 0 m = K m ∧ completePi m m = completeE m / (1-m)

def endpoints : Prop :=
  K 0 = π/2 ∧ completeE 0 = π/2 ∧ completeE 1 = 1 ∧
  Tendsto K (𝓝[>] 0) (𝓝 (π/2)) ∧ Tendsto completeE (𝓝[>] 0) (𝓝 (π/2)) ∧
  Tendsto completeE (𝓝[<] 1) (𝓝 1) ∧ Tendsto K (𝓝[<] 1) atTop

def third_diverges : Prop := ∀ m : ℝ, 0 < m → m < 1 →
  Tendsto (fun φ => Pi 1 φ m) (𝓝[<] (π/2)) atTop

end Specs.JointExpansions.AN14.Legendre
