import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.MollifierTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.LocalLpSmoothing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_07
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.DistributionMollification

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory ExpandedFA.P1
open scoped Topology ContDiff ENNReal
namespace JointAnalysis.AN11
variable {d : ℕ}

abbrev RealKernel (d : ℕ) := TestSpace ℝ (⊤ : Opens (Space d))

def complexKernel (ρ : RealKernel d) : TestSpace ℂ (⊤ : Opens (Space d)) where
  toFun x := ρ x
  contDiff' := Complex.ofRealCLM.contDiff.comp ρ.contDiff
  hasCompactSupport' := ρ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  tsupport_subset' := Set.subset_univ _

/-- Equivalent to dist(x,Uᶜ) > ε by properness, including U = univ. -/
def innerDomain (U : Opens (Space d)) (ε : ℝ) : Set (Space d) :=
  {x | Metric.closedBall x ε ⊆ (U : Set (Space d))}

def regularize {U : Opens (Space d)} (u : DistributionSpace ℂ U) (ρ : RealKernel d)
    (ε : ℝ) := localConvolution u (Mollification.scaledKernel (complexKernel ρ) ε)

def Expected.regularization : Prop :=
  ∀ {d : ℕ} (U : Opens (Space d)) (u : DistributionSpace ℂ U)
    (ρ : RealKernel d), (∀ x, 0 ≤ ρ x) → (∫ x, ρ x) = 1 →
    tsupport ρ ⊆ Metric.closedBall 0 1 →
    (∀ ε : ℝ, 0 < ε →
      ContDiffOn ℝ ∞ (regularize u ρ ε) (innerDomain U ε) ∧
      ∀ x ∈ innerDomain U ε,
        (∃ ψ : TestSpace ℂ U, (∀ y, ψ y = (↑((ε ^ d)⁻¹ * ρ (ε⁻¹ • (x - y))) : ℂ)) ∧
          regularize u ρ ε x = u ψ) ∧
        ∀ α : MultiIndex d, multiPartial (regularize u ρ ε) α x =
          regularize (distributionPartial α u) ρ ε x) ∧
    (∀ φ : TestSpace ℂ U, Tendsto (fun ε => ∫ x, regularize u ρ ε x * φ x)
      (𝓝[>] 0) (𝓝 (u φ))) ∧
    (∀ B : Set (TestSpace ℂ U), Bounded B → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ φ ∈ B, tsupport φ ⊆ innerDomain U ε ∧
        Integrable (fun x => regularize u ρ ε x * φ x) ∧
        ‖(∫ x, regularize u ρ ε x * φ x) - u φ‖ < η) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : Space d → ℂ,
      (∀ K : Set (Space d), IsCompact K → K ⊆ U → MemLp f p (volume.restrict K)) →
      (∀ φ : TestSpace ℂ U, u φ = ∫ y in U, f y * φ y) →
      ∀ K : Set (Space d), IsCompact K → K ⊆ U →
        Tendsto (fun ε => eLpNorm (regularize u ρ ε - f) p (volume.restrict K))
          (𝓝[>] 0) (𝓝 0))
end JointAnalysis.AN11
