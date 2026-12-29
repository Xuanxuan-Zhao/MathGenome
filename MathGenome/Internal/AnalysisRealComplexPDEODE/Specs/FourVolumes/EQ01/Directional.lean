import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
namespace FourVolumes.EQ01.Directional.Spec
open FourVolumes.EQ01.Spatial.Spec
open P102.U4 (regularDistribution distributionPartial)

def Bound {n : ℕ} (U : Domain n) (j : Fin n) (p : ℝ≥0∞)
    (w : Space n → ℝ) (M : ℝ≥0) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < |h| → |h| < δ →
    MemLp (P201.differenceQuotient w j h) p (domainMeasure U) ∧
    eLpNorm (P201.differenceQuotient w j h) p (domainMeasure U) ≤ M

def directional : Prop :=
  ∀ {n : ℕ} (Ω U : Domain n) (j : Fin n) (p : ℝ≥0∞), 1 < p → p ≠ ⊤ →
    CompactlyContained U Ω → ∀ w : Space n → ℝ,
    (∀ V, CompactlyContained V Ω → MemLp w p (domainMeasure V)) →
    ∀ M : ℝ≥0, Bound U j p w M →
    ∃ g : Lp ℝ U p, distributionPartial {j} (regularDistribution U w) =
      regularDistribution U g ∧ eLpNorm g p (domainMeasure U) ≤ M

def localCriterion : Prop :=
  ∀ {n : ℕ} (Ω : Domain n) (j : Fin n) (p : ℝ≥0∞), 1 < p → p ≠ ⊤ →
    ∀ w : Space n → ℝ, (∀ V, CompactlyContained V Ω → MemLp w p (domainMeasure V)) →
    (∀ U, CompactlyContained U Ω → ∃ M, Bound U j p w M) →
    ∃ g : Space n → ℝ, distributionPartial {j} (regularDistribution Ω w) =
      regularDistribution Ω g ∧ ∀ U, CompactlyContained U Ω →
      MemLp g p (domainMeasure U) ∧ ∀ M, Bound U j p w M →
        eLpNorm g p (domainMeasure U) ≤ M

def step (x : ℝ) : ℝ := if 0 < x then 1 else 0
def interval : Set ℝ := Ioo (-1) 1
def IsTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interval

def endpoint : Prop :=
  IntegrableOn step interval ∧
  (∀ h : ℝ, h ≠ 0 → let D := fun x => (step (x + h) - step x) / h
                    Integrable D ∧ eLpNorm D 1 volume ≤ 1) ∧
  (∀ φ, IsTest φ → -(∫ x, step x * deriv φ x) = φ 0) ∧
  ¬ ∃ g : ℝ → ℝ, LocallyIntegrableOn g interval volume ∧
    ∀ φ, IsTest φ → ∫ x, φ x * g x = φ 0

end FourVolumes.EQ01.Directional.Spec
