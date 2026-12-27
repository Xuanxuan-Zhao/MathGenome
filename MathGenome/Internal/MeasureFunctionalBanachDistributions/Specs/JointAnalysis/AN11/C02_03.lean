import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestOrder

open TopologicalSpace Set Filter Topology P102.U4
open scoped ContDiff
namespace JointAnalysis.AN11.Push
variable {d e f : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {U : Opens (Space d)} {V : Opens (Space e)} {W : Opens (Space f)}

def ProperOn (S : Set (Space d)) (F : Space d → Space e) (V : Opens (Space e)) : Prop :=
  ∀ K : Set (Space e), IsCompact K → K ⊆ V → IsCompact (S ∩ F ⁻¹' K)

def Graph (F : Space d → Space e) (u : DistributionSpace 𝕜 U)
    (v : DistributionSpace 𝕜 V) : Prop :=
  ∀ (φ : TestSpace 𝕜 V) (ψ : TestSpace 𝕜 U),
    (∀ x ∈ relativeSupport u, ψ =ᶠ[𝓝 x] (φ ∘ F)) → v φ = u ψ

def Result (F : Space d → Space e) (u : DistributionSpace 𝕜 U)
    (V : Opens (Space e)) : Prop :=
  IsClosed ((Subtype.val : V → Space e) ⁻¹' (F '' relativeSupport u)) ∧
  ∃ v : DistributionSpace 𝕜 V, Graph F u v ∧ relativeSupport v ⊆ F '' relativeSupport u ∧
    ∀ φ : TestSpace 𝕜 V,
      (∃ χ : TestSpace 𝕜 U, ∀ x ∈ relativeSupport u ∩ F ⁻¹' tsupport φ,
        ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∀ χ : TestSpace 𝕜 U, (∀ x ∈ relativeSupport u ∩ F ⁻¹' tsupport φ,
        ∀ᶠ y in 𝓝 x, χ y = 1) →
        ∃ ψ : TestSpace 𝕜 U, (∀ x, ψ x = χ x * φ (F x)) ∧ v φ = u ψ

namespace Expected
def pushforward : Prop :=
  ∀ {d e : ℕ} {𝕜 : Type} [RCLike 𝕜] {U : Opens (Space d)} {V : Opens (Space e)}
    (F : Space d → Space e) (u : DistributionSpace 𝕜 U),
    ContDiffOn ℝ ∞ F U → MapsTo F U V → ProperOn (relativeSupport u) F V → Result F u V

def compact : Prop :=
  ∀ {d e : ℕ} {𝕜 : Type} [RCLike 𝕜] {U : Opens (Space d)} {V : Opens (Space e)}
    (F : Space d → Space e) (u : DistributionSpace 𝕜 U),
    ContDiffOn ℝ ∞ F U → MapsTo F U V → IsCompact (relativeSupport u) → Result F u V

def composition : Prop :=
  ∀ {d e f : ℕ} {𝕜 : Type} [RCLike 𝕜] {U : Opens (Space d)} {V : Opens (Space e)}
    {W : Opens (Space f)} (F : Space d → Space e) (G : Space e → Space f)
    (u : DistributionSpace 𝕜 U) (v : DistributionSpace 𝕜 V),
    ContDiffOn ℝ ∞ F U → MapsTo F U V → ProperOn (relativeSupport u) F V →
    ContDiffOn ℝ ∞ G V → MapsTo G V W → ProperOn (F '' relativeSupport u) G W →
    Graph F u v →
    ProperOn (relativeSupport v) G W ∧ ProperOn (relativeSupport u) (G ∘ F) W ∧
    ∀ w z : DistributionSpace 𝕜 W, Graph G v w → Graph (G ∘ F) u z → w = z

end Expected
end JointAnalysis.AN11.Push
