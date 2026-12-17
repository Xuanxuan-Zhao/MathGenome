import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev RadialLogWeights := @RadialSpec.RadialLogWeights
abbrev AdmissibleRadial := @RadialSpec.AdmissibleRadial
abbrev radialLiveSet := @RadialSpec.radialLiveSet
abbrev radialMask := @RadialSpec.radialMask
abbrev radialDensity := @RadialSpec.radialDensity
abbrev smallRadialWeight := @RadialSpec.smallRadialWeight
abbrev largeRadialWeight := @RadialSpec.largeRadialWeight
abbrev radialCentre := @RadialSpec.radialCentre
abbrev largeRadialSeries := @RadialSpec.largeRadialSeries
abbrev unmaskedRadius := @RadialSpec.unmaskedRadius
abbrev radialRadius := @RadialSpec.radialRadius
abbrev unmaskedRadiusPath := @RadialSpec.unmaskedRadiusPath
abbrev radialRadiusPath := @RadialSpec.radialRadiusPath

theorem measurableRadialLiveSet : RadialSpec.measurableRadialLiveSetStatement := by
  intro B
  have h : RadialSpec.radialLiveSet B = ⋂ p : B, {z : ProfiniteInt | residue p.val.val z = 0}ᶜ := by
    ext z
    simp [RadialSpec.radialLiveSet]
  rw [h]
  exact MeasurableSet.iInter fun p =>
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet.compl

theorem measurableRadialMask : RadialSpec.measurableRadialMaskStatement := by
  intro B
  exact measurable_const.indicator (measurableRadialLiveSet B)

theorem measurableLargeRadialSeries : RadialSpec.measurableLargeRadialSeriesStatement := by
  intro B a
  unfold RadialSpec.largeRadialSeries
  apply Measurable.tsum
  intro p
  exact measurable_const.mul
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurableValuation p))

theorem measurableUnmaskedRadius : RadialSpec.measurableUnmaskedRadiusStatement := by
  intro B a
  exact Real.continuous_exp.measurable.comp
    ((measurableCentredSeries (smallRadialWeight B a)).add (measurableLargeRadialSeries B a))

theorem measurableRadialRadius : RadialSpec.measurableRadialRadiusStatement := by
  intro B a
  exact (measurableRadialMask B).mul (measurableUnmaskedRadius B a)

private theorem measurableRadialTranslate (h : ℤ) : Measurable (translate h) :=
  (continuous_id.add continuous_const).measurable

theorem measurableUnmaskedRadiusPath : RadialSpec.measurableUnmaskedRadiusPathStatement := by
  intro B a
  exact Measurable.of_eval fun h =>
    (measurableUnmaskedRadius B a).comp (measurableRadialTranslate h)

theorem measurableRadialRadiusPath : RadialSpec.measurableRadialRadiusPathStatement := by
  intro B a
  exact Measurable.of_eval fun h =>
    (measurableRadialRadius B a).comp (measurableRadialTranslate h)

theorem unmaskedRadiusPos : RadialSpec.unmaskedRadiusPosStatement := by
  intro B a z
  exact Real.exp_pos _

theorem radialRadiusPosIff : RadialSpec.radialRadiusPosIffStatement := by
  classical
  intro B a z
  by_cases hz : z ∈ radialLiveSet B
  · simp [RadialSpec.radialRadius, RadialSpec.radialMask, hz, unmaskedRadiusPos B a z]
  · simp [RadialSpec.radialRadius, RadialSpec.radialMask, hz]

end
end ComplexShiftLimits
