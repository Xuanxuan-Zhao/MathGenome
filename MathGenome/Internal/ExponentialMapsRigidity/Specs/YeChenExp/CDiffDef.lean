import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

noncomputable section

open Filter
open scoped Topology

namespace Specs.YeChenExp.CDiffDef

abbrev UniformDifferentiationOn_type := (ℂ → ℂ) → Set ℂ → Prop

/-- On a nonempty compact set the coefficient has unit modulus at every point,
and the supremum of the disk mean errors tends to zero as the radius decreases
to zero through positive values. Eventual boundedness ensures that the real
supremum is well defined for the radii used in the limit. -/
def UniformDifferentiationOn : UniformDifferentiationOn_type :=
  fun μ E => E.Nonempty ∧ IsCompact E ∧ (∀ x ∈ E, ‖μ x‖ = 1) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), BddAbove ((fun x => Field.meanNormError μ x t) '' E)) ∧
    Tendsto (fun t => sSup ((fun x => Field.meanNormError μ x t) '' E))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

end Specs.YeChenExp.CDiffDef
