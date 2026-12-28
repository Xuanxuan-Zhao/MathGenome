import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C03_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.SimplyConnectedCalculus

namespace FourVolumeAnalysis.AN04.C03_02
open D12Complex

theorem logarithm_criterion :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) →
    ((∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z) ↔
      ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed →
        γ.integral (fun z => deriv f z / f z) = 0) := by
  rw [← Exponential.E_eq_exp]
  exact GlobalLogarithmCriterion.global_logarithm_criterion

theorem root_criterion :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (n : ℕ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → 0 < n →
    ((∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z) ↔
      ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed →
        ∃ k : ℤ, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          γ.integral (fun z => deriv f z / f z) = (n : ℂ) * (k : ℂ)) :=
  GlobalRootCriterion.root_criterion

theorem logarithms_difference :
  ∀ (Ω : Set ℂ) (f L M : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → HolomorphicOn Ω L → HolomorphicOn Ω M →
    (∀ z ∈ Ω, Complex.exp (L z) = f z) → (∀ z ∈ Ω, Complex.exp (M z) = f z) →
    ∃ k : ℤ, ∀ z ∈ Ω, L z - M z = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by
  rw [← Exponential.E_eq_exp]
  exact GlobalLogarithmCriterion.holomorphic_logarithms_difference

theorem root_unique :
  ∀ (Ω : Set ℂ) (f g h : ℂ → ℂ) (n : ℕ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → 0 < n → HolomorphicOn Ω g → HolomorphicOn Ω h →
    (∀ z ∈ Ω, g z ^ n = f z) → (∀ z ∈ Ω, h z ^ n = f z) →
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ ∀ z ∈ Ω, g z = ζ * h z :=
  GlobalRootCriterion.root_unique

theorem exists_logarithm :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → IsSimplyConnected Ω →
    HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
    ∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z := by
  rw [← Exponential.E_eq_exp]
  exact SimplyConnectedCalculus.exists_logarithm

theorem exists_root :
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → IsSimplyConnected Ω →
    HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
    ∀ n : ℕ, 0 < n → ∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z :=
  SimplyConnectedCalculus.exists_root

end FourVolumeAnalysis.AN04.C03_02
