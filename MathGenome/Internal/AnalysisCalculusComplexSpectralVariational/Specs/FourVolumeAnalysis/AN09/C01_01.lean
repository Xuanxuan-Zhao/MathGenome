import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Resolvent
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN09

def resolventConclusions {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (T : A) : Prop :=
  (spectrum ℂ T).Nonempty ∧ IsCompact (spectrum ℂ T) ∧
  IsOpen (resolventSet ℂ T) ∧ DifferentiableOn ℂ (resolvent T) (resolventSet ℂ T) ∧
  (∀ z ∈ resolventSet ℂ T, ∀ w ∈ resolventSet ℂ T,
    resolvent T z - resolvent T w = (w - z) • (resolvent T z * resolvent T w) ∧
    Commute (resolvent T z) (resolvent T w)) ∧
  IsGreatest ((fun z : ℂ => ‖z‖) '' spectrum ℂ T) (realSpectralRadius T) ∧
  Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (realSpectralRadius T)) ∧
  ∀ z : ℂ, ‖T‖ < ‖z‖ → z ∈ resolventSet ℂ T ∧
    HasSum (fun n : ℕ => (z⁻¹) ^ (n + 1) • T ^ n) (resolvent T z)

def resolventAndSpectralRadius : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    (T : A), resolventConclusions T

def operatorResolventAndSpectralRadius : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (T : X →L[ℂ] X), resolventConclusions T

end Specs.FourVolumeAnalysis.AN09
