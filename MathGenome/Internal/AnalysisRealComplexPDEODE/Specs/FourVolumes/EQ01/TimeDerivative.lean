import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace FourVolumes.EQ01.Time
universe uX

/-- The open interval with finite positive final time. -/
def timeInterval (T : {t : ℝ // 0 < t}) : Set ℝ :=
  Set.Ioo 0 T.val

def timeIntervalType := ∀ (_T : {t : ℝ // 0 < t}), Set ℝ

/-- Lebesgue measure on the time interval. -/
def timeMeasure (T : {t : ℝ // 0 < t}) : Measure ℝ :=
  volume.restrict (timeInterval T)

def timeMeasureType := ∀ (_T : {t : ℝ // 0 < t}), Measure ℝ

/-- Bochner classes modulo equality almost everywhere, including p = ∞. -/
def TimeLp (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) (X : Type uX) [NormedAddCommGroup X] : Type uX :=
  ↥(Lp X p (timeMeasure T))

def TimeLpType := ∀ (_T : {t : ℝ // 0 < t}) (_p : ℝ≥0∞) (X : Type uX) [NormedAddCommGroup X], Type uX

/-- Smooth real tests extended by zero outside the interval. -/
def IsTimeTest (T : {t : ℝ // 0 < t}) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ timeInterval T

def IsTimeTestType := ∀ (_T : {t : ℝ // 0 < t}) (_η : ℝ → ℝ), Prop

/-- Distributional derivative of a Banach-valued path, using real scalars also for complex X. -/
def HasTimeDeriv (T : {t : ℝ // 0 < t}) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (u g : ℝ → X) : Prop :=
  LocallyIntegrableOn u (timeInterval T) volume ∧
  LocallyIntegrableOn g (timeInterval T) volume ∧
  ∀ η : ℝ → ℝ, IsTimeTest T η →
    -(∫ t, deriv η t • u t ∂timeMeasure T) = ∫ t, η t • g t ∂timeMeasure T

def HasTimeDerivType := ∀ (_T : {t : ℝ // 0 < t}) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (_u _g : ℝ → X), Prop

/-- Membership of a representative in the first time Sobolev space. -/
def MemTimeW1p (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (u : ℝ → X) : Prop :=
  MemLp u p (timeMeasure T) ∧
  ∃ g : ℝ → X, MemLp g p (timeMeasure T) ∧ HasTimeDeriv T u g

def MemTimeW1pType := ∀ (_T : {t : ℝ // 0 < t}) (_p : ℝ≥0∞) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (_u : ℝ → X), Prop

/-- Time Sobolev membership at exponent two. -/
def MemTimeH1 (T : {t : ℝ // 0 < t}) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (u : ℝ → X) : Prop :=
  MemTimeW1p T 2 u

def MemTimeH1Type := ∀ (_T : {t : ℝ // 0 < t}) {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (_u : ℝ → X), Prop

end FourVolumes.EQ01.Time
