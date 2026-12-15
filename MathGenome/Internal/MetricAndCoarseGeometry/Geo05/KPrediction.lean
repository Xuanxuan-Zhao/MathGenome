import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KChord
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPrediction

set_option autoImplicit false

noncomputable section

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {x p q : X}

abbrev Hinge (x p q : X) := PredictionSpec.Hinge x p q

namespace Hinge

abbrev totalLength (h : Hinge x p q) := PredictionSpec.totalLength h

abbrev prediction (h : Hinge x p q) := PredictionSpec.prediction h

abbrev SatisfiesComparison (h : Hinge x p q) := PredictionSpec.SatisfiesComparison h

abbrev FailsComparison (h : Hinge x p q) := PredictionSpec.FailsComparison h

theorem prediction_of_angle (h : Hinge x p q)
    (hp : 0 < dist x p) (hq : 0 < dist x q) {θ : ℝ}
    (hangle : HasGermAngle 0
      (GermRepresentative.toGerm ⟨p, hp, h.left⟩)
      (GermRepresentative.toGerm ⟨q, hq, h.right⟩) θ) :
    h.prediction = KChord.chord (dist x p) (dist x q) θ := by
  unfold prediction PredictionSpec.prediction
  rw [dite_eq_left hp, dite_eq_left hq]
  exact congrArg (KChord.chord (dist x p) (dist x q)) (germAngle_eq hangle)

theorem prediction_eq_dist_of_zero_leg (h : Hinge x p q)
    (hz : dist x p = 0 ∨ dist x q = 0) : h.prediction = dist p q := by
  rcases hz with hp | hq
  · have hxp := dist_eq_zero.mp hp
    subst p
    simp [prediction, PredictionSpec.prediction]
  · have hxq := dist_eq_zero.mp hq
    subst q
    by_cases hp : 0 < dist x p
    · simpa [prediction, PredictionSpec.prediction, hp] using dist_comm x p
    · have hp' := dist_eq_zero.mp (le_antisymm (le_of_not_gt hp) dist_nonneg)
      subst p
      simp [prediction, PredictionSpec.prediction]

theorem prediction_nonneg (h : Hinge x p q) : 0 ≤ h.prediction := by
  unfold prediction PredictionSpec.prediction
  split
  · split
    · change 0 ≤ KChord.chord _ _ _
      rw [KChord.chord_eq_sqrt]
      exact Real.sqrt_nonneg _
    · exact dist_nonneg
  · exact dist_nonneg

theorem comparison_of_same_endpoint (h : Hinge x p p) : h.SatisfiesComparison := by
  change dist p p ≤ h.prediction
  simpa only [dist_self] using h.prediction_nonneg

theorem failsComparison_iff_not (h : Hinge x p q) :
    h.FailsComparison ↔ ¬ h.SatisfiesComparison :=
  not_le.symm

end Hinge
end Geo05
