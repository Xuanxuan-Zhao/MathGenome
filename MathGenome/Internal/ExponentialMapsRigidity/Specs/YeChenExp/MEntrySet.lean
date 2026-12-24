import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M135
import Mathlib.Topology.ClusterPt

open Filter Function MeasureTheory Set

namespace Specs.YeChenExp.MEntrySet

/-- The positive-area source of Lebesgue points and the uniform first-entry
estimate (8.5). Accumulation refers to arbitrarily late visits near zero. -/
def exists_first_entry_set_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ) (S : Set ℂ),
    ¬ Exp.Hyperbolic c →
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    NullMeasurableSet S Base.planeArea → 0 < Base.planeArea S →
    (∀ᵐ x ∂Base.planeArea.restrict S,
      x ∈ Julia.J c ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Exp.f c)^[n] x)) →
    ∃ (E : Set ℂ) (C : ℝ) (ε : ℝ),
      E ⊆ S ∧ MeasurableSet E ∧ Bornology.IsBounded E ∧ 0 < Base.planeArea E ∧ 0 < ε ∧
      (∀ x ∈ E, x ∈ Julia.J c ∧ ‖μ x‖ = 1 ∧ Field.IsLebesguePoint μ x ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (Exp.f c)^[n] x) ∧
        ε ≤ ‖x‖ ∧ ∀ n : ℕ, 0 < n → MGaps.recordGap c n x ≤ C) ∧
      ∀ s : ℝ, 0 < s → s < ε → ∀ x ∈ E,
        ∃ j : ℕ, 0 < j ∧ (∀ i < j, s ≤ ‖(Exp.f c)^[i] x‖) ∧
          Real.exp (-C) * s ≤ ‖(Exp.f c)^[j] x‖ ∧ ‖(Exp.f c)^[j] x‖ < s

end Specs.YeChenExp.MEntrySet
