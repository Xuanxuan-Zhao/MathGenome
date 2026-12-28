import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakEquality
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.DilatationAlgebra

open MeasureTheory
namespace FourVolumeAnalysis.AN04.D05_04.Expected

def locallyL2_mul : Prop :=
  ∀ {U : Set ℂ} {A μ : ℂ → ℂ} {c : ℝ}, LocallyL2On U A →
    AEStronglyMeasurable μ (volume.restrict U) →
    (∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ c) → LocallyL2On U (fun z => μ z * A z)

def beltrami : Prop :=
  ∀ {U V : Set ℂ} {f p q : ℂ → ℂ} {K : ℝ},
    IsPlaneHomeomorph U V f → PreservesPlaneOrientation U f →
    HasWeakPartialsL2 U f p q → 1 ≤ K →
    let k := (K - 1) / (K + 1)
    let A := weakWirtinger p q
    let B := weakDbar p q
    ((∀ᵐ z ∂volume.restrict U, ‖weakDifferential p q z‖ ^ 2 ≤ K * weakJacobian p q z) ↔
      ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ k) ∧
        B =ᵐ[volume.restrict U] (fun z => μ z * A z)) ∧
    LocallyL2On U A ∧ LocallyL2On U B ∧
    ∀ μ : ℂ → ℂ, Measurable μ → (∀ᵐ z ∂volume.restrict U, ‖μ z‖ ≤ k) →
      LocallyL2On U (fun z => μ z * A z) ∧
      (B =ᵐ[volume.restrict U] (fun z => μ z * A z) ↔
        EqOnPlaneTests U (planePairing U B) (planePairing U (fun z => μ z * A z)))

end FourVolumeAnalysis.AN04.D05_04.Expected
