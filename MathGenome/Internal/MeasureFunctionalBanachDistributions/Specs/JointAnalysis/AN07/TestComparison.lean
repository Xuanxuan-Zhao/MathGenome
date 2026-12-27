import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Distributions.DistributionLocalizationAndGluing

noncomputable section
namespace JointAnalysis.AN07
open TopologicalSpace P102.U4 ExpandedFA.Distributions

variable {d : ℕ}
abbrev coordinates (d : ℕ) : Space d ≃L[ℝ] Domain d := EuclideanSpace.equiv (Fin d) ℝ

def coordOpen (Ω : Opens (Space d)) : Opens (Domain d) :=
  ⟨(coordinates d).symm ⁻¹' (Ω : Set (Space d)), Ω.isOpen.preimage (coordinates d).symm.continuous⟩

def coordCompact (K : Compacts (Space d)) : Compacts (Domain d) :=
  ⟨(coordinates d).symm ⁻¹' (K : Set (Space d)),
    (coordinates d).symm.toHomeomorph.isCompact_preimage.mpr K.isCompact⟩

theorem coordSubset {Ω : Opens (Space d)} {K : Compacts (Space d)}
    (h : (K : Set (Space d)) ⊆ Ω) : (coordCompact K : Set (Domain d)) ⊆ coordOpen Ω :=
  fun _ hx => h hx

def Expected.testComparison : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜],
  ∃ (S : ∀ K : Compacts (Space d), FixedSupport d 𝕜 K ≃L[𝕜] Step 𝕜 (coordCompact K))
    (T : ∀ Ω : Opens (Space d), TestSpace 𝕜 Ω ≃L[𝕜] Tests 𝕜 (coordOpen Ω))
    (D : ∀ Ω : Opens (Space d), DistributionSpace 𝕜 Ω ≃ₗ[𝕜] ScalarDistribution 𝕜 (coordOpen Ω)),
  (∀ K f, ⇑(S K f) = f ∘ (coordinates d).symm ∧
    tsupport (S K f) = (coordinates d).symm ⁻¹' tsupport f ∧
    ∀ m, coordinateSupSeminorm 𝕜 K m f = stepSeminorm 𝕜 (coordCompact K) m (S K f)) ∧
  (∀ Ω f, ⇑(T Ω f) = f ∘ (coordinates d).symm ∧
    tsupport (T Ω f) = (coordinates d).symm ⁻¹' tsupport f) ∧
  (∀ (Ω : Opens (Space d)) (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Ω) (f : FixedSupport d 𝕜 K),
    T Ω (stageInclusion 𝕜 h f) = TestFunction.ofSupportedIn (coordSubset h) (S K f)) ∧
  (∀ Ω u, (∀ f, D Ω u (T Ω f) = u f) ∧
    distributionSupport (D Ω u) = (coordinates d).symm ⁻¹' relativeSupport u)

end JointAnalysis.AN07
