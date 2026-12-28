import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
open scoped NNReal
namespace FourVolumeAnalysis.AN17.SobolevCutoff.Spec

def Multiplier : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent), 1 < p.real →
    ∀ (η : Domain d → ℝ) (L : ℝ≥0), LipschitzOnWith L η Ω →
    ∀ (B : ℝ), (∀ x ∈ Ω, ‖η x‖ ≤ B) → ∀ u : W1p Ω m p,
    ∃ v : W1p Ω m p, ∀ᵐ x ∂domainMeasure Ω,
      DifferentiableAt ℝ η x ∧ ‖fderiv ℝ η x‖ ≤ L ∧
      value Ω m p v x = η x • value Ω m p u x ∧
      ∀ i j, gradient Ω m p v x (i,j) =
        η x * gradient Ω m p u x (i,j) +
        value Ω m p u x i * fderiv ℝ η x (P102.U4.coordinateVector d j)

def Compact : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent), 1 < p.real →
    ∀ (f : Domain d → VariationalNotes.Sobolev.Vector m) (L : ℝ≥0),
    LipschitzOnWith L f Ω → ∀ K : Set (Domain d), IsCompact K →
    (∀ x ∈ Ω, x ∉ K → f x = 0) →
    ∃ u : W1p Ω m p, ∀ᵐ x ∂domainMeasure Ω,
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ L ∧
      value Ω m p u x = f x ∧
      ∀ i j, gradient Ω m p u x (i,j) =
        fderiv ℝ f x (P102.U4.coordinateVector d j) i

end FourVolumeAnalysis.AN17.SobolevCutoff.Spec
