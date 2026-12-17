import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopologicalObserver
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Chowla
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FinitePhase

open Filter Function
open scoped Topology

namespace ComplexShiftLimits.OrthogonalitySpec

open ShiftSpec ChowlaSpec FinitePhaseSpec

noncomputable section

def weightedAverage {Y : Type*} (T : Y → Y) (φ : Y → ℂ) (y : Y)
    (u : Positive → ℂ) (N : Positive) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N.val,
    (if hn : 0 < n then u ⟨n, hn⟩ else 1) * φ (T^[n] y)) / (N.val : ℂ)

def liouvilleMoebiusStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y), Continuous T → Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (φ : Y → ℂ), Continuous φ → ∀ y : Y,
      Tendsto (weightedAverage T φ y liouvilleValue) atTop (𝓝 0) ∧
      Tendsto (weightedAverage T φ y moebiusValue) atTop (𝓝 0)

def finiteValuedStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (T : Y → Y), Continuous T → Dynamics.coverEntropy T Set.univ = 0 →
    ∀ (φ : Y → ℂ), Continuous φ → ∀ (y : Y) (f : Positive → ℂ),
      IsCompletelyMultiplicative f → (Set.range f).Finite →
      ∀ e : Positive, IsLeast {k : ℕ | 0 < k ∧ ExceptionalPower (phaseExtension f) k} (e : ℕ) →
        1 < (e : ℕ) → Tendsto (weightedAverage T φ y f) atTop (𝓝 0)

end
end ComplexShiftLimits.OrthogonalitySpec
