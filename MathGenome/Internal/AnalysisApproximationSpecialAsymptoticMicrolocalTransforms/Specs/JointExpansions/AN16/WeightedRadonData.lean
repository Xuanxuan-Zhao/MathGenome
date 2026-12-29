import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16

/-- Smoothness on the embedded sphere times the offset and object spaces
is expressed by local smooth ambient extensions. The support bound is
uniform over the entire sphere. -/
def IsRadonWeight {n : ℕ} (w : Direction n → ℝ → E n → ℂ) : Prop :=
  (∀ (θ : Direction n) (p : ℝ) (x : E n),
    ∃ (U : Set (E n × ℝ × E n)) (W : E n × ℝ × E n → ℂ),
      IsOpen U ∧ (θ.val, p, x) ∈ U ∧ ContDiffOn ℝ ∞ W U ∧
      ∀ (v : Direction n) (q : ℝ) (y : E n),
        (v.val, q, y) ∈ U → W (v.val, q, y) = w v q y) ∧
  ∃ K : Set (ℝ × E n), IsCompact K ∧
    ∀ (θ : Direction n) (p : ℝ) (x : E n), (p, x) ∉ K → w θ p x = 0

def Expected.IsRadonWeightType := {n : ℕ} → (Direction n → ℝ → E n → ℂ) → Prop

/-- The weight and dimension hypotheses of AN16-D03-04. -/
abbrev RadonWeight (n : ℕ) :=
  {w : Direction n → ℝ → E n → ℂ // 2 ≤ n ∧ IsRadonWeight w}

def Expected.RadonWeightType := ℕ → Type

/-- Freeze the data variables before applying the induced-area integral. -/
def weightedRadon {n : ℕ} (w : RadonWeight n) (f : E n → ℂ)
    (θ : Direction n) (p : ℝ) : ℂ :=
  R (fun x => w.val θ p x * f x) θ p

def Expected.weightedRadonType :=
  {n : ℕ} → RadonWeight n → (E n → ℂ) → Direction n → ℝ → ℂ

/-- Full oriented data measure for the adjoint. -/
def weightedDataMeasure (n : ℕ) : Measure (Direction n × ℝ) :=
  (surfaceMeasure n).prod offsetVolume

def Expected.weightedDataMeasureType := (n : ℕ) → Measure (Direction n × ℝ)

abbrev weightedObjectMeasure (n : ℕ) : Measure (E n) := euclideanVolume n

def Expected.weightedObjectMeasureType := (n : ℕ) → Measure (E n)

end JointExpansions.AN16
