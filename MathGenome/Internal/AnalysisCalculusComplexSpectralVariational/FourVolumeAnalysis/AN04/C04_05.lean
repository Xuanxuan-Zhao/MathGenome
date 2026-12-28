import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C04_05
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.FiniteSphericalLimits
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Marty

open D12Complex Set Filter

namespace FourVolumeAnalysis.AN04.C04_05

theorem meromorphic_limit :
  ∀ (Ω : Set ℂ) (f : ℕ → ℂ → RiemannSphere) (F : ℂ → RiemannSphere),
    IsDomain Ω → (∀ n, ScalarMeromorphicOn Ω (f n)) →
    SphericalLimits.SphericalLocallyUniformOn f F Ω →
    ScalarMeromorphicOn Ω F ∨ EqOn F (fun _ => sphereInfty) Ω := by
  intro Ω f F hΩ hf hlim
  exact (SphericalLimits.scalar_meromorphic_limit Ω f F hΩ hf hlim).2

theorem holomorphic_limit :
  ∀ (Ω : Set ℂ) (f : ℕ → ℂ → ℂ) (F : ℂ → RiemannSphere),
    IsDomain Ω → (∀ n, HolomorphicOn Ω (f n)) →
    SphericalLimits.SphericalLocallyUniformOn (fun n z => sphereFinite (f n z)) F Ω →
    ((∀ z ∈ Ω, F z ≠ sphereInfty) ∧ HolomorphicOn Ω (scalarFinitePart F)) ∨
      EqOn F (fun _ => sphereInfty) Ω := by
  intro Ω f F hΩ hf hlim
  exact (FiniteSphericalLimits.finite_spherical_limit Ω f F hΩ hf hlim).imp_left
    fun h => ⟨h.1, h.2.1⟩

theorem marty :
  ∀ (Ω : Set ℂ) (𝓕 : Set (ℂ → RiemannSphere)),
    IsDomain Ω → (∀ F ∈ 𝓕, ScalarMeromorphicOn Ω F) →
    ((∀ f : ℕ → ℂ → RiemannSphere, (∀ n, f n ∈ 𝓕) →
      ∃ (φ : ℕ → ℕ) (F : ℂ → RiemannSphere), StrictMono φ ∧
        (ScalarMeromorphicOn Ω F ∨ EqOn F (fun _ => sphereInfty) Ω) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ z ∈ K, Chordal.chordal (F z) (f (φ n) z) < ε)) ↔
    ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∃ M : ℝ,
      ∀ F ∈ 𝓕, ∀ z ∈ K, SphericalDerivative.sphericalDeriv F z ≤ M) := by
  intro Ω 𝓕 hΩ h𝓕
  have criterion := Marty.marty Ω 𝓕 hΩ h𝓕
  constructor
  · intro h
    exact criterion.mp ⟨fun F hF => Or.inl (h𝓕 F hF), h⟩
  · intro h
    exact (criterion.mpr h).2

end FourVolumeAnalysis.AN04.C04_05
