import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerModel

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean)
namespace Specs.JointAnalysis.AN11.VerticalProfiles
open Diagonal PowerModel

variable {n : ℕ}

def profile (a : Axis (n+1)) (η : SchwartzMap ℝ ℂ)
    (v : ℕ → Euclidean n → ℂ) (j : ℕ) (x : Euclidean (n+1)) :=
  η ((2 : ℝ) ^ ((j : ℝ) * a (Fin.last n)) * vertical x) * v j (tangential x)

def inputSize (t : ℝ) (p u : ℝ≥0∞) (v : ℕ → Euclidean n → ℂ) :=
  eLpNorm (fun j => factor t j * eLpNorm (v j) p volume) u Measure.count

def besovType : Prop :=
  ∀ {n : ℕ} {a : Axis (n+1)} {γ : ℝ} {p q : ℝ≥0∞}, besovRange a γ p q →
  ∀ η : SchwartzMap ℝ ℂ, eLpNorm η p (spatial (linePower γ) p) < ∞ ∧
  ∀ (s : ℝ) (v : ℕ → Euclidean n → ℂ), (∀ j, AEStronglyMeasurable (v j) volume) →
    bSize (weight γ) s p q (profile a η v) =
      eLpNorm η p (spatial (linePower γ) p) * inputSize (s - sigma a γ p) p q v

def triebelType : Prop :=
  ∀ {n : ℕ} {a : Axis (n+1)} {γ : ℝ} {p q : ℝ≥0∞}, triebelRange a γ p q →
  ∀ η : SchwartzMap ℝ ℂ, ∃ C : ℝ≥0∞, C < ∞ ∧
  ∀ (s : ℝ) (v : ℕ → Euclidean n → ℂ), (∀ j, AEStronglyMeasurable (v j) volume) →
    fSize (weight γ) s p q (profile a η v) ≤ C * inputSize (s - sigma a γ p) p p v
end Specs.JointAnalysis.AN11.VerticalProfiles
