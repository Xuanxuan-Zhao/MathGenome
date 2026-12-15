import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalInversePeriodic
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Circle

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalInverse
open LocalUniformity

namespace OrdinaryV89.LocalInversePeriodic

/-- Apply local inversion on the fixed circle product, with the threshold
divided by the normalization factor of the periodic observable. -/
theorem periodicTwist_conditional.{u, v}
    (hInverse : LocalInverseSpec.originalTwistStatement.{u, v}) :
    LocalInversePeriodicSpec.periodicTwistStatement.{u, v} := by
  intro N k d M B F hF w hw η hη
  obtain ⟨_, A, _, W, _, _, _, B', _, π₁, π₂,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, hProduct⟩ :=
    Circle.periodicProduct B F hF w hw
  let F' := fun x => F (π₁ x) * AtomSpec.normalizeObservable W A (π₂ x)
  have hF' : AtomSpec.IsFixedObservable B' F' := hProduct.1
  have hScale : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _)
  unfold LocalInverseSpec.originalTwistStatement OriginalTwistSpec.originalTwistStatement
    at hInverse
  obtain ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc, hinv⟩ :=
    hInverse B' F' hF' (η / max 1 A) (div_pos hη hScale)
  refine ⟨X₀, H₀, Q, D, C, c, hX₀, hH₀, hQ, hD, hC, hc,
    fun X H f hX hH hHX hf hmul hlarge => ?_⟩
  have hcompare := ((hProduct.2.2 f).2.2 X H (hH₀.trans_le hH) hHX).2
  have hlarge' : η / max 1 A * X * H ≤ AtomSpec.localUniformity F' f X H := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hScale, mul_comm _ (max 1 A)]
    exact hlarge.trans hcompare
  simpa only [max_eq_left hF.1] using hinv X H f hX hH hHX hf hmul hlarge'

end OrdinaryV89.LocalInversePeriodic

universe v8_closure_77fc3d3afbd7279d_u0 v8_closure_77fc3d3afbd7279d_u1
theorem _root_.«OrdinaryV89».«LocalInversePeriodic».«periodicTwist» : _root_.«OrdinaryV89».«LocalInversePeriodicSpec».«periodicTwistStatement».{v8_closure_77fc3d3afbd7279d_u0, v8_closure_77fc3d3afbd7279d_u1} :=
  @_root_.«OrdinaryV89».«LocalInversePeriodic».«periodicTwist_conditional».{v8_closure_77fc3d3afbd7279d_u0, v8_closure_77fc3d3afbd7279d_u1} (@_root_.«OrdinaryV89».«LocalInverse».«originalTwist».{v8_closure_77fc3d3afbd7279d_u0, v8_closure_77fc3d3afbd7279d_u1})
