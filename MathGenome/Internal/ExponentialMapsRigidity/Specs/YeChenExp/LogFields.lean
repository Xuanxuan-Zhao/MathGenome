import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import Mathlib.Analysis.Complex.Exponential

noncomputable section

namespace Specs.YeChenExp.LogFields

/-- A branch of the logarithm is a holomorphic right inverse of the
exponential on the disk. The pullback is tested only on that disk. -/
def pullback_log_constant_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (L : ℂ → ℂ) (ω : ℂ),
    (0 : ℂ) ∉ Base.disk a r →
    D12Complex.HolomorphicOn (Base.disk a r) L →
    Set.EqOn (Complex.exp ∘ L) id (Base.disk a r) →
    ω ∈ Base.T →
    Set.EqOn (Field.pullback L (fun _ => ω))
      (fun z => ω * (z / starRingEnd ℂ z)) (Base.disk a r)

/-- In the unit-vector-square representation the positive constant gives
the real line spanned by the radius vector. -/
def radial_line_coefficient_type : Prop :=
  ∀ (z : ℂ), z ≠ 0 → ∀ u : Base.T,
    (u : ℂ) ^ 2 = z / starRingEnd ℂ z ↔ ∃ t : ℝ, (u : ℂ) = t • z

/-- The negative constant gives the real line spanned by the quarter-turn
of the radius vector, the tangent to the centered circle at `z`. -/
def tangent_line_coefficient_type : Prop :=
  ∀ (z : ℂ), z ≠ 0 → ∀ u : Base.T,
    (u : ℂ) ^ 2 = -(z / starRingEnd ℂ z) ↔ ∃ t : ℝ, (u : ℂ) = t • (Complex.I * z)

end Specs.YeChenExp.LogFields
