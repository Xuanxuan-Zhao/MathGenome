import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! AN04-C03-02. The integer in the period criterion may depend on the path.
The constants comparing branches are uniform on the whole domain. -/
namespace Specs.FourVolumeAnalysis.AN04.C03_02
open _root_.D12Complex

def logarithm_criterion_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) →
    ((∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z) ↔
      ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed →
        γ.integral (fun z => deriv f z / f z) = 0)

def root_criterion_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (n : ℕ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → 0 < n →
    ((∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z) ↔
      ∀ γ : PiecewiseC1Path, γ.trace ⊆ Ω → γ.IsClosed →
        ∃ k : ℤ, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          γ.integral (fun z => deriv f z / f z) = (n : ℂ) * (k : ℂ))

def logarithms_difference_type : Prop :=
  ∀ (Ω : Set ℂ) (f L M : ℂ → ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → HolomorphicOn Ω L → HolomorphicOn Ω M →
    (∀ z ∈ Ω, Complex.exp (L z) = f z) → (∀ z ∈ Ω, Complex.exp (M z) = f z) →
    ∃ k : ℤ, ∀ z ∈ Ω, L z - M z = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)

def root_unique_type : Prop :=
  ∀ (Ω : Set ℂ) (f g h : ℂ → ℂ) (n : ℕ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → 0 < n → HolomorphicOn Ω g → HolomorphicOn Ω h →
    (∀ z ∈ Ω, g z ^ n = f z) → (∀ z ∈ Ω, h z ^ n = f z) →
    ∃ ζ : ℂ, ζ ^ n = 1 ∧ ∀ z ∈ Ω, g z = ζ * h z

def exists_logarithm_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → IsSimplyConnected Ω →
    HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
    ∃ L : ℂ → ℂ, HolomorphicOn Ω L ∧ ∀ z ∈ Ω, Complex.exp (L z) = f z

def exists_root_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → IsSimplyConnected Ω →
    HolomorphicOn Ω f → (∀ z ∈ Ω, f z ≠ 0) →
    ∀ n : ℕ, 0 < n → ∃ g : ℂ → ℂ, HolomorphicOn Ω g ∧ ∀ z ∈ Ω, g z ^ n = f z

end Specs.FourVolumeAnalysis.AN04.C03_02
