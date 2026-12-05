import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesovDifferences
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

noncomputable section

/-- Evaluation in the unique coordinate identifies Euclidean one-space with the line. -/
def lineCoordinate : Euclidean 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

theorem lineCoordinate_measurePreserving : MeasurePreserving lineCoordinate volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private def jumpInterval : Set (Euclidean 1) := lineCoordinate ⁻¹' Ioo (0 : ℝ) 1

private theorem jumpInterval_measurable : MeasurableSet jumpInterval :=
  lineCoordinate_measurePreserving.measurable measurableSet_Ioo

private theorem jumpInterval_measure : volume jumpInterval = 1 := by
  rw [jumpInterval, lineCoordinate_measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_Ioo]
  norm_num

/-- The Lebesgue class of the indicator of the open unit interval. -/
def jumpLp (p : ℝ≥0∞) : EuclideanLp 1 p :=
  indicatorConstLp p jumpInterval_measurable (by rw [jumpInterval_measure]; exact ENNReal.one_ne_top)
    (1 : ℂ)

theorem jumpLp_coeFn (p : ℝ≥0∞) :
    ⇑(jumpLp p) =ᵐ[volume] fun x => (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (lineCoordinate x) := by
  refine indicatorConstLp_coeFn.mono fun x hx => hx.trans ?_
  change jumpInterval.indicator (fun _ => (1 : ℂ)) x =
    (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) (lineCoordinate x)
  by_cases h : lineCoordinate x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (show x ∈ jumpInterval from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (show x ∉ jumpInterval from h)]

/-- The regular tempered distribution of the interval indicator, independent of the
Lebesgue exponent used to represent it. -/
def jumpDistribution : Tempered.Distribution 1 :=
  letI : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  Tempered.regularLp (jumpLp 1)

def lineCoordinateType : Type := Euclidean 1 ≃ₗᵢ[ℝ] ℝ

def lineCoordinateMeasurePreservingType : Prop :=
  MeasurePreserving lineCoordinate volume volume

def jumpLpType : Type := (p : ℝ≥0∞) → EuclideanLp 1 p

def jumpDistributionType : Type := Tempered.Distribution 1

def jumpDistributionApplyType : Prop :=
  ∀ φ : Schwartz 1, jumpDistribution φ =
    ∫ t, φ (lineCoordinate.symm t) * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) t ∂volume

def regularLpJumpType : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], Tempered.regularLp (jumpLp p) = jumpDistribution

def jumpTranslationModulusType : Prop :=
  ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ → ∀ (t : ℝ), 0 < t → t ≤ 1 →
    translationModulus (jumpLp p) t = ENNReal.ofReal ((2 * t) ^ (1 / p.toReal))

def jumpDifferenceIntegralFiniteType : Prop :=
  ∀ (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], p < ∞ → q < ∞ →
    ((∫⁻ t, weightedTranslationModulus s (jumpLp p) t ^ q.toReal ∂differenceScaleMeasure) < ∞
      ↔ s < 1 / p.toReal)

def jumpDifferenceSupFiniteType : Prop :=
  ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
    ((⨆ t : Ioo (0 : ℝ) 1, weightedTranslationModulus s (jumpLp p) t) < ∞ ↔ s ≤ 1 / p.toReal)

def jumpBesovIffType : Prop :=
  ∀ (χ : DyadicCutoff 1) (s : ℝ), 0 < s → s < 1 →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)], p < ∞ →
      (Besov χ s p q jumpDistribution ↔ s < 1 / p.toReal ∨ (s = 1 / p.toReal ∧ q = ∞))

end

end Specs.AN06.FunctionSpaces
