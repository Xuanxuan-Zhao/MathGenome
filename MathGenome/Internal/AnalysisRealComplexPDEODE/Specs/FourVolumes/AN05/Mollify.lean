import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Distributions

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology
namespace FourVolumes.AN05

variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {U : Opens (Cn n)}

abbrev GlobalTest (n : ℕ) (F : Type) [RCLike F] :=
  SmoothTest (⊤ : Opens (Cn n)) F

def ProbabilityKernel (ρ : GlobalTest n ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ tsupport ρ ⊆ euclideanClosedBall 0 1 ∧
  (∫ x, ρ x ∂lebesgueVolume n) = 1

def scaledKernel (F : Type) [RCLike F] (ρ : GlobalTest n ℝ) (ε : ℝ) :
    GlobalTest n F := by
  classical
  by_cases h : ε = 0
  · exact 0
  let e := (LinearEquiv.smulOfNeZero ℝ (Cn n) ε⁻¹ (inv_ne_zero h)).toContinuousLinearEquiv
  let A : ℝ →L[ℝ] F := (ε⁻¹ ^ (2*n)) • RCLike.ofRealCLM
  refine ⟨A ∘ ρ ∘ e, A.contDiff.comp (ρ.contDiff.comp e.contDiff), ?_, Set.subset_univ _⟩
  exact (ρ.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left (map_zero A)

open Classical in
def smoothBy (T : ScalarDistribution U 𝕜) (ρ : GlobalTest n 𝕜) (z : Cn n) : 𝕜 :=
  if hz : z ∈ convolutionDomain U ρ then distConvolution T ρ z hz else 0

namespace Expected

def mollifyInterior : Prop :=
  ∀ {n : ℕ} {F : Type} [RCLike F] {U : Opens (Cn n)}
    (T : ScalarDistribution U F) (ρ : GlobalTest n F),
    IsOpen (convolutionDomain U ρ) ∧
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (smoothBy T ρ) (convolutionDomain U ρ) ∧
    ∀ v z, z ∈ convolutionDomain U ρ →
      lineDeriv ℝ (smoothBy T ρ) z v = smoothBy (distDeriv v T) ρ z ∧
      lineDeriv ℝ (smoothBy T ρ) z v =
        smoothBy T (TestFunction.lineDerivCLM F v ρ) z

def mollifyTests : Prop :=
  ∀ {n : ℕ} {F : Type} [RCLike F] {U : Opens (Cn n)}
    (T : ScalarDistribution U F) (ρ : GlobalTest n ℝ), ProbabilityKernel ρ →
    ∀ (K : Set (Cn n)), IsCompact K → K ⊆ U →
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ convolutionDomain U (scaledKernel F ρ ε)) ∧
    ∀ (S : Set (SmoothTest U F)), (∀ φ ∈ S, tsupport φ ⊆ K) →
      (∀ m : ℕ, ∃ C : ℝ, ∀ φ ∈ S, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ C) →
      TendstoUniformlyOn (fun ε φ =>
        ∫ x, φ x * smoothBy T (scaledKernel F ρ ε) x ∂lebesgueVolume n)
        (fun φ => T φ) (𝓝[>] (0 : ℝ)) S

def mollifyLp : Prop :=
  ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Opens (Cn n)} (ρ : GlobalTest n ℝ), ProbabilityKernel ρ →
    ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ → ∀ f : Cn n → E, memLocalLp U p f →
      tendstoLocalLp U p (fun ε z =>
        ∫ y, scaledKernel ℝ ρ ε (z - y) • f y ∂lebesgueVolume n) (𝓝[>] (0 : ℝ)) f

end Expected
end FourVolumes.AN05
