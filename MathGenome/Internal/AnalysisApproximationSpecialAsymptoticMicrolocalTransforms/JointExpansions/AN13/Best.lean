import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best

namespace JointExpansions.AN13

variable {X : Type*} [NormedAddCommGroup X]

/-- A best approximant belongs to the set and attains the distance to it.
Only the normed additive structure of the real or complex space is used. -/
def IsBest (f : X) (S : Set X) (v : X) : Prop :=
  Specs.JointExpansions.AN13.IsBest f S v

theorem isBest_iff (f : X) (S : Set X) (v : X) :
    IsBest f S v ↔ v ∈ S ∧ ∀ w ∈ S, ‖f - v‖ ≤ ‖f - w‖ := by
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv, fun w hw => ?_⟩
    rw [he, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hw
  · rintro ⟨hv, hmin⟩
    refine ⟨hv, le_antisymm ((Metric.le_infDist ⟨v, hv⟩).2 ?_) ?_⟩
    · intro w hw
      rw [dist_eq_norm]
      exact hmin w hw
    · rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hv

end JointExpansions.AN13
