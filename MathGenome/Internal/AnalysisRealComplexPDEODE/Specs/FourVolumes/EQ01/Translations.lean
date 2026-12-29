import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import Mathlib.Analysis.Normed.Operator.Compact.Basic

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FourVolumes.EQ01.Translation
universe u v w

/-- The compact inclusion X into B followed by the continuous injection B into Y. -/
def IsCompactInclusionChain {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] B) (j : B →L[ℝ] Y) : Prop :=
  Function.Injective i ∧ IsCompactOperator i ∧ Function.Injective j

def IsCompactInclusionChainType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (_i : X →L[ℝ] B) (_j : B →L[ℝ] Y), Prop

/-- Common time interval for a forward shift with 0 < h < T. -/
def translationInterval (T : {t : ℝ // 0 < t}) (h : ℝ) : Set ℝ :=
  Set.Ioo 0 (T.val - h)

def translationIntervalType := ∀ (_T : {t : ℝ // 0 < t}) (_h : ℝ), Set ℝ

/-- Formula on representatives, used only on the common interval. -/
def translationDifference {Z : Type u} [NormedAddCommGroup Z] (u : ℝ → Z) (h t : ℝ) : Z :=
  u (t + h) - u t

def translationDifferenceType := ∀ {Z : Type u} [NormedAddCommGroup Z] (_u : ℝ → Z) (_h _t : ℝ), Z

/-- Bochner norm of the difference on the shortened interval, including p = ∞. -/
def translationNorm (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (u : Lp Z p (Time.timeMeasure T)) (h : ℝ) : ℝ≥0∞ :=
  eLpNorm (translationDifference u h) p (volume.restrict (translationInterval T h))

def translationNormType := ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (_u : Lp Z p (Time.timeMeasure T)) (_h : ℝ), ℝ≥0∞

/-- Uniform translation norm at a fixed positive shift h < T. -/
def supTranslationNorm (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : Set (Lp Z p (Time.timeMeasure T))) (h : ℝ) : ℝ≥0∞ :=
  ⨆ u ∈ F, translationNorm T p u h

def supTranslationNormType := ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (_F : Set (Lp Z p (Time.timeMeasure T))) (_h : ℝ), ℝ≥0∞

/-- The modulus m(d) for 0 < d < T, extended by zero outside this range. -/
def translationModulus (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (F : Set (Lp Z p (Time.timeMeasure T))) (d : ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ Set.Ioc (0 : ℝ) d, ⨆ (_ : d < T.val), supTranslationNorm T p F h

def translationModulusType := ∀ (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (_F : Set (Lp Z p (Time.timeMeasure T))) (_d : ℝ), ℝ≥0∞

end FourVolumes.EQ01.Translation
