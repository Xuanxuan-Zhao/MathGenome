import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData

noncomputable section
namespace JointExpansions.AN13

abbrev ellQ : ScaleDataSpec.ellQType := @ScaleDataSpec.ellQ

abbrev weightedEllQ : ScaleDataSpec.weightedEllQType := @ScaleDataSpec.weightedEllQ

abbrev scaleIntegral : ScaleDataSpec.scaleIntegralType := @ScaleDataSpec.scaleIntegral

abbrev finiteLocus : ScaleDataSpec.finiteLocusType := @ScaleDataSpec.finiteLocus

abbrev finiteGauge : ScaleDataSpec.finiteGaugeType := @ScaleDataSpec.finiteGauge

abbrev scaleEquivalent : ScaleDataSpec.scaleEquivalentType := @ScaleDataSpec.scaleEquivalent

abbrev quasiNormOnFinite : ScaleDataSpec.quasiNormOnFiniteType := @ScaleDataSpec.quasiNormOnFinite

open scoped ENNReal

theorem ellQ_of_top {ι : Type*} {q : ScaleExponent} (h : q.val = ⊤) (a : ι → ℝ≥0∞) :
    ellQ q a = ⨆ i, a i := by
  simp [ellQ, ScaleDataSpec.ellQ, h]

theorem weightedEllQ_of_top {q : ScaleExponent} (h : q.val = ⊤) (a : ℕ+ → ℝ≥0∞) :
    weightedEllQ q a = ⨆ n, a n := by
  simp [weightedEllQ, ScaleDataSpec.weightedEllQ, h]

theorem scaleIntegral_of_top {q : ScaleExponent} (h : q.val = ⊤)
    (S : Set ℝ) (a : ℝ → ℝ≥0∞) :
    scaleIntegral q S a = ⨆ t ∈ S ∩ Set.Ioi 0, a t := by
  simp [scaleIntegral, ScaleDataSpec.scaleIntegral, h]

@[simp] theorem coe_finiteGauge {X : Type*} (F : X → ℝ≥0∞) (f : ↥(finiteLocus F)) :
    (finiteGauge F f : ℝ≥0∞) = F f.val :=
  ENNReal.coe_toNNReal (ne_of_lt f.property)

end JointExpansions.AN13
