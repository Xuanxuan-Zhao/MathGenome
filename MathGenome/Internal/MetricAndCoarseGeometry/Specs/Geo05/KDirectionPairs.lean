import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace Specs.Geo05.KDirectionPairs


def directionPairCongruence : Prop :=
  ∀ (u v u' v' : EuclideanSpace ℝ (Fin 2)),
    ‖u‖ = 1 → ‖v‖ = 1 → ‖u'‖ = 1 → ‖v'‖ = 1 →
      inner ℝ u v = inner ℝ u' v' →
        ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
          e u = u' ∧ e v = v'

def unitVectorsWithAngle : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ InnerProductGeometry.angle u v = θ

end Specs.Geo05.KDirectionPairs
