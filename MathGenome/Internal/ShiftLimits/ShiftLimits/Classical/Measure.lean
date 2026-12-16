import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApMeasure
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConvergence
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Measure

/-! The box-cover construction of Lebesgue measure and basic convergence theorems. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

universe u v

namespace ShiftLimits.Classical.Measure

abbrev Coordinates := Specs.ShiftLimits.Classical.Measure.Coordinates
abbrev Box := Specs.ShiftLimits.Classical.Measure.Box
abbrev BoxCover := Specs.ShiftLimits.Classical.Measure.BoxCover

def boxSet : Specs.ShiftLimits.Classical.Measure.BoxSetType :=
  OrdinaryV89.ApBoxOuter.boxSet

noncomputable def boxContent : Specs.ShiftLimits.Classical.Measure.BoxContentType :=
  OrdinaryV89.ApBoxOuter.boxContent

def coveredSet : Specs.ShiftLimits.Classical.Measure.CoveredSetType :=
  OrdinaryV89.ApBoxOuter.coveredSet

noncomputable def coverCost : Specs.ShiftLimits.Classical.Measure.CoverCostType :=
  OrdinaryV89.ApBoxOuter.coverCost

noncomputable def boxOuterContent : Specs.ShiftLimits.Classical.Measure.BoxOuterContentType :=
  OrdinaryV89.ApBoxOuter.boxOuterContent

def BoxCaratheodory : Specs.ShiftLimits.Classical.Measure.BoxCaratheodoryType :=
  OrdinaryV89.ApBoxOuter.BoxCaratheodory

noncomputable def borelVolume : Specs.ShiftLimits.Classical.Measure.BorelVolumeType :=
  OrdinaryV89.ApBoxOuter.borelVolume

noncomputable def completedVolume : Specs.ShiftLimits.Classical.Measure.CompletedVolumeType :=
  OrdinaryV89.ApBoxOuter.completedVolume

theorem boxOuterContent_empty : Specs.ShiftLimits.Classical.Measure.BoxOuterContentEmpty :=
  OrdinaryV89.ApBoxCover.boxOuterContent_empty

theorem boxOuterContent_mono : Specs.ShiftLimits.Classical.Measure.BoxOuterContentMono :=
  OrdinaryV89.ApBoxCover.boxOuterContent_mono

theorem boxOuterContent_iUnion_le : Specs.ShiftLimits.Classical.Measure.BoxOuterContentIUnionLe :=
  OrdinaryV89.ApBoxCover.boxOuterContent_iUnion_le

theorem boxOuterContent_box : Specs.ShiftLimits.Classical.Measure.BoxOuterContentBox :=
  OrdinaryV89.ApBoxCover.boxOuterContent_box

theorem isCompact_closedBox : Specs.ShiftLimits.Classical.Measure.ClosedBoxCompact :=
  OrdinaryV89.ApBoxCover.isCompact_closedBox

theorem boxes_caratheodory : Specs.ShiftLimits.Classical.Measure.BoxesCaratheodory :=
  OrdinaryV89.ApMeasure.boxes_caratheodory

theorem caratheodory_sigmaField : Specs.ShiftLimits.Classical.Measure.CaratheodorySigmaField :=
  OrdinaryV89.ApMeasure.caratheodory_sigmaField

theorem caratheodory_countablyAdditive : Specs.ShiftLimits.Classical.Measure.CaratheodoryCountablyAdditive :=
  OrdinaryV89.ApMeasure.caratheodory_countablyAdditive

theorem borel_caratheodory : Specs.ShiftLimits.Classical.Measure.BorelCaratheodory :=
  OrdinaryV89.ApMeasure.borel_caratheodory

theorem subsetsOfNull_caratheodory : Specs.ShiftLimits.Classical.Measure.SubsetsOfNullCaratheodory :=
  OrdinaryV89.ApMeasure.subsetsOfNull_caratheodory

theorem exists_open_superset_smallExcess : Specs.ShiftLimits.Classical.Measure.OpenSupersetSmallExcess :=
  OrdinaryV89.ApMeasure.exists_open_superset_smallExcess

theorem exists_borel_superset_nullExcess : Specs.ShiftLimits.Classical.Measure.BorelSupersetNullExcess :=
  OrdinaryV89.ApMeasure.exists_borel_superset_nullExcess

theorem caratheodory_iff_completionMeasurable : Specs.ShiftLimits.Classical.Measure.CaratheodoryIffCompletionMeasurable :=
  OrdinaryV89.ApMeasure.caratheodory_iff_completionMeasurable

theorem boxOuterContent_eq_lebesgueOuterMeasure : Specs.ShiftLimits.Classical.Measure.BoxOuterContentEqLebesgueOuterMeasure :=
  OrdinaryV89.ApMeasure.boxOuterContent_eq_lebesgueOuterMeasure

theorem boxOuterContent_eq_completedVolume : Specs.ShiftLimits.Classical.Measure.BoxOuterContentEqCompletedVolume :=
  OrdinaryV89.ApMeasure.boxOuterContent_eq_completedVolume

theorem simpleIntegralLevels : Specs.ShiftLimits.Classical.Measure.SimpleIntegralLevels.{u} :=
  OrdinaryV89.ApConvergence.simpleIntegralLevels

theorem simpleIntegralCommonRefinement : Specs.ShiftLimits.Classical.Measure.SimpleIntegralCommonRefinement.{u} :=
  OrdinaryV89.ApConvergence.simpleIntegralCommonRefinement

theorem simpleIntegralLinear : Specs.ShiftLimits.Classical.Measure.SimpleIntegralLinear.{u, v} :=
  OrdinaryV89.ApConvergence.simpleIntegralLinear

theorem simpleIntegralMonotone : Specs.ShiftLimits.Classical.Measure.SimpleIntegralMonotone.{u} :=
  OrdinaryV89.ApConvergence.simpleIntegralMonotone

theorem lowerIntegralConvention : Specs.ShiftLimits.Classical.Measure.LowerIntegralConvention.{u} :=
  OrdinaryV89.ApConvergence.lowerIntegralConvention

theorem dyadicSimpleApproximation : Specs.ShiftLimits.Classical.Measure.DyadicSimpleApproximation.{u} :=
  OrdinaryV89.ApConvergence.dyadicSimpleApproximation

theorem nonnegativeMonotoneConvergence : Specs.ShiftLimits.Classical.Measure.NonnegativeMonotoneConvergence.{u} :=
  OrdinaryV89.ApConvergence.nonnegativeMonotoneConvergence

theorem nonnegativeSeriesIntegral : Specs.ShiftLimits.Classical.Measure.NonnegativeSeriesIntegral.{u} :=
  OrdinaryV89.ApConvergence.nonnegativeSeriesIntegral

theorem fatou : Specs.ShiftLimits.Classical.Measure.Fatou.{u} :=
  OrdinaryV89.ApConvergence.fatou

theorem realIntegralParts : Specs.ShiftLimits.Classical.Measure.RealIntegralParts.{u} :=
  OrdinaryV89.ApConvergence.realIntegralParts

theorem complexIntegralParts : Specs.ShiftLimits.Classical.Measure.ComplexIntegralParts.{u} :=
  OrdinaryV89.ApConvergence.complexIntegralParts

theorem dominatedL1Convergence : Specs.ShiftLimits.Classical.Measure.DominatedL1Convergence.{u, v} :=
  OrdinaryV89.ApConvergence.dominatedL1Convergence

theorem firstBorelCantelli : Specs.ShiftLimits.Classical.Measure.FirstBorelCantelli.{u} :=
  OrdinaryV89.ApConvergence.firstBorelCantelli

theorem completedLebesgueMeasure : Specs.ShiftLimits.Classical.Measure.CompletedLebesgueMeasure := by
  intro d
  refine ⟨?_, caratheodory_iff_completionMeasurable d, fun E => ?_⟩
  · change ((borelVolume d).completion).IsComplete
    infer_instance
  · exact (boxOuterContent_eq_completedVolume d E).symm

theorem dyadicIntegralApproximation :
    Specs.ShiftLimits.Classical.Measure.DyadicIntegralApproximation := by
  intro α _ μ f hf
  obtain ⟨s, hs, hgrid, hsup⟩ := dyadicSimpleApproximation α f hf
  refine ⟨s, hs, hgrid, hsup, fun m n hmn => SimpleFunc.lintegral_mono_fun (hs hmn), ?_⟩
  have hlim := (nonnegativeMonotoneConvergence α μ (fun n x => s n x)
    (fun n => (s n).measurable.aemeasurable)
    (Filter.Eventually.of_forall fun x m n hmn => hs hmn x)).2
  simpa only [hsup, SimpleFunc.lintegral_eq_lintegral] using hlim

theorem realIntegralPartsFinite : Specs.ShiftLimits.Classical.Measure.RealIntegralPartsFinite := by
  intro α _ μ f hf
  exact ⟨(lintegral_ofReal_le_lintegral_enorm f).trans_lt hf.hasFiniteIntegral,
    (lintegral_ofReal_le_lintegral_enorm (-f)).trans_lt hf.neg.hasFiniteIntegral⟩

end ShiftLimits.Classical.Measure
