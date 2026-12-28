import Mathlib.Analysis.Normed.Module.Basic

open Filter Set Topology

universe u v

def Specs.FourVolumeAnalysis.AN02.compactModulus : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} {L : E → F},
    IsCompact K → IsOpen U → K ⊆ U → ContinuousOn L U →
    ∃ (ρ : ℝ) (ω : ℝ → ℝ) (M : ℝ), 0 < ρ ∧ 0 ≤ M ∧
      (∀ s ∈ Icc 0 ρ, 0 ≤ ω s) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ K, ∀ (v : E) (s : ℝ), ‖v‖ ≤ s → s ≤ ρ →
        x + v ∈ U ∧ ‖L (x + v) - L x‖ ≤ ω s ∧ ‖L (x + v)‖ ≤ M
