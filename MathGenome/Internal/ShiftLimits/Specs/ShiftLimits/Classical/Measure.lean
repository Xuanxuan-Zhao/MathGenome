import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApBoxCover
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApMeasure
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApConvergence

/-! Appendix A, “Integration and limits”, through the first Borel–Cantelli lemma. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology

universe u v

namespace Specs.ShiftLimits.Classical.Measure

abbrev Coordinates := OrdinaryV89.ApBoxOuter.Coordinates
abbrev BoxType := OrdinaryV89.ApBoxOuter.BoxType
abbrev BoxCoverType := OrdinaryV89.ApBoxOuter.BoxCoverType

/-- A bounded coordinate box is specified by finite real endpoints. -/
abbrev Box : BoxType := OrdinaryV89.ApBoxOuter.Box

/-- Empty slots allow finite covers, including the empty cover in dimension zero. -/
abbrev BoxCover : BoxCoverType := OrdinaryV89.ApBoxOuter.BoxCover

abbrev BoxSetType := OrdinaryV89.ApBoxOuter.BoxSetType
def boxSet : BoxSetType := OrdinaryV89.ApBoxOuter.boxSet

abbrev BoxContentType := OrdinaryV89.ApBoxOuter.BoxContentType
noncomputable def boxContent : BoxContentType := OrdinaryV89.ApBoxOuter.boxContent

abbrev CoveredSetType := OrdinaryV89.ApBoxOuter.CoveredSetType
def coveredSet : CoveredSetType := OrdinaryV89.ApBoxOuter.coveredSet

abbrev CoverCostType := OrdinaryV89.ApBoxOuter.CoverCostType
noncomputable def coverCost : CoverCostType := OrdinaryV89.ApBoxOuter.coverCost

abbrev BoxOuterContentType := OrdinaryV89.ApBoxOuter.BoxOuterContentType
noncomputable def boxOuterContent : BoxOuterContentType := OrdinaryV89.ApBoxOuter.boxOuterContent

abbrev BoxCaratheodoryType := OrdinaryV89.ApBoxOuter.BoxCaratheodoryType
def BoxCaratheodory : BoxCaratheodoryType := OrdinaryV89.ApBoxOuter.BoxCaratheodory

abbrev BorelVolumeType := OrdinaryV89.ApBoxOuter.BorelVolumeType
noncomputable def borelVolume : BorelVolumeType := OrdinaryV89.ApBoxOuter.borelVolume

abbrev CompletedVolumeType := OrdinaryV89.ApBoxOuter.CompletedVolumeType
noncomputable def completedVolume : CompletedVolumeType := OrdinaryV89.ApBoxOuter.completedVolume

def BoxOuterContentEmpty : Prop := OrdinaryV89.ApBoxCover.BoxOuterContentEmpty

def BoxOuterContentMono : Prop := OrdinaryV89.ApBoxCover.BoxOuterContentMono

def BoxOuterContentIUnionLe : Prop := OrdinaryV89.ApBoxCover.BoxOuterContentIUnionLe

def BoxOuterContentBox : Prop := OrdinaryV89.ApBoxCover.BoxOuterContentBox

def ClosedBoxCompact : Prop := OrdinaryV89.ApBoxCover.ClosedBoxCompact

def BoxesCaratheodory : Prop := OrdinaryV89.ApMeasure.BoxesCaratheodory

def CaratheodorySigmaField : Prop := OrdinaryV89.ApMeasure.CaratheodorySigmaField

def CaratheodoryCountablyAdditive : Prop := OrdinaryV89.ApMeasure.CaratheodoryCountablyAdditive

def BorelCaratheodory : Prop := OrdinaryV89.ApMeasure.BorelCaratheodory

def SubsetsOfNullCaratheodory : Prop := OrdinaryV89.ApMeasure.SubsetsOfNullCaratheodory

def OpenSupersetSmallExcess : Prop := OrdinaryV89.ApMeasure.OpenSupersetSmallExcess

def BorelSupersetNullExcess : Prop := OrdinaryV89.ApMeasure.BorelSupersetNullExcess

def CaratheodoryIffCompletionMeasurable : Prop := OrdinaryV89.ApMeasure.CaratheodoryIffCompletionMeasurable

def BoxOuterContentEqLebesgueOuterMeasure : Prop := OrdinaryV89.ApMeasure.BoxOuterContentEqLebesgueOuterMeasure

def BoxOuterContentEqCompletedVolume : Prop := OrdinaryV89.ApMeasure.BoxOuterContentEqCompletedVolume

def SimpleIntegralLevels : Prop := OrdinaryV89.ApConvergence.SimpleIntegralLevels.{u}

def SimpleIntegralCommonRefinement : Prop := OrdinaryV89.ApConvergence.SimpleIntegralCommonRefinement.{u}

def SimpleIntegralLinear : Prop := OrdinaryV89.ApConvergence.SimpleIntegralLinear.{u, v}

def SimpleIntegralMonotone : Prop := OrdinaryV89.ApConvergence.SimpleIntegralMonotone.{u}

def LowerIntegralConvention : Prop := OrdinaryV89.ApConvergence.LowerIntegralConvention.{u}

def DyadicSimpleApproximation : Prop := OrdinaryV89.ApConvergence.DyadicSimpleApproximation.{u}

def NonnegativeMonotoneConvergence : Prop := OrdinaryV89.ApConvergence.NonnegativeMonotoneConvergence.{u}

def NonnegativeSeriesIntegral : Prop := OrdinaryV89.ApConvergence.NonnegativeSeriesIntegral.{u}

def Fatou : Prop := OrdinaryV89.ApConvergence.Fatou.{u}

def RealIntegralParts : Prop := OrdinaryV89.ApConvergence.RealIntegralParts.{u}

def ComplexIntegralParts : Prop := OrdinaryV89.ApConvergence.ComplexIntegralParts.{u}

def DominatedL1Convergence : Prop := OrdinaryV89.ApConvergence.DominatedL1Convergence.{u, v}

def FirstBorelCantelli : Prop := OrdinaryV89.ApConvergence.FirstBorelCantelli.{u}

/-- The splitting criterion characterizes the measurable sets of the complete
measure obtained from the box-cover infimum. -/
def CompletedLebesgueMeasure : Prop :=
  ∀ d : ℕ, (completedVolume d).IsComplete ∧
    (∀ A : Set (Coordinates d),
      BoxCaratheodory A ↔
        MeasurableSet (α := NullMeasurableSpace (Coordinates d) (borelVolume d)) A) ∧
    (∀ E : Set (Coordinates d), completedVolume d E = boxOuterContent E)

/-- The integrals of the truncated dyadic simple minorants increase to the lower integral. -/
def DyadicIntegralApproximation : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞), Measurable f →
    ∃ s : ℕ → SimpleFunc α ℝ≥0∞, Monotone s ∧
      (∀ n x, IsGreatest
        {r : ℝ≥0∞ | r ≤ f x ∧
          ∃ k : ℕ, k ≤ n * 2 ^ n ∧ r = (k : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n}
        (s n x)) ∧
      (∀ x, (⨆ n, s n x) = f x) ∧
      Monotone (fun n => (s n).lintegral μ) ∧
      Tendsto (fun n => (s n).lintegral μ) atTop (𝓝 (∫⁻ x, f x ∂μ))

/-- Both nonnegative parts of an absolutely integrable real function have finite integrals. -/
def RealIntegralPartsFinite : Prop :=
  ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) (f : α → ℝ), Integrable f μ →
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ∞ ∧ (∫⁻ x, ENNReal.ofReal (-f x) ∂μ) < ∞

end Specs.ShiftLimits.Classical.Measure
