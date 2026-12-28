import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.FiniteSphericalLimits
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.Marty

open D12Complex Set Filter

namespace FourVolumeAnalysis.AN04.C04_05

def meromorphic_limit_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℕ → ℂ → RiemannSphere) (F : ℂ → RiemannSphere),
    IsDomain Ω → (∀ n, ScalarMeromorphicOn Ω (f n)) →
    SphericalLimits.SphericalLocallyUniformOn f F Ω →
    ScalarMeromorphicOn Ω F ∨ EqOn F (fun _ => sphereInfty) Ω

def holomorphic_limit_type : Prop :=
  ∀ (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (F : ℂ → RiemannSphere),
    IsDomain Ω → (∀ n, HolomorphicOn Ω (f n)) →
    SphericalLimits.SphericalLocallyUniformOn (fun n z => sphereFinite (f n z)) F Ω →
    ((∀ z ∈ Ω, F z ≠ sphereInfty) ∧ HolomorphicOn Ω (scalarFinitePart F)) ∨
      EqOn F (fun _ => sphereInfty) Ω

def marty_type : Prop :=
  ∀ (Ω : Set ℂ) (𝓕 : Set (ℂ → RiemannSphere)),
    IsDomain Ω → (∀ F ∈ 𝓕, ScalarMeromorphicOn Ω F) →
    ((∀ f : ℕ → ℂ → RiemannSphere, (∀ n, f n ∈ 𝓕) →
      ∃ (φ : ℕ → ℕ) (F : ℂ → RiemannSphere), StrictMono φ ∧
        (ScalarMeromorphicOn Ω F ∨ EqOn F (fun _ => sphereInfty) Ω) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ z ∈ K, Chordal.chordal (F z) (f (φ n) z) < ε)) ↔
    ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∃ M : ℝ,
      ∀ F ∈ 𝓕, ∀ z ∈ K, SphericalDerivative.sphericalDeriv F z ≤ M)

end FourVolumeAnalysis.AN04.C04_05
