import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U080.TestInclusion

noncomputable section
open TopologicalSpace P102.U4
open scoped ENNReal Distributions
namespace NotesR057.P102.U080

/-- R057-P1-02-080. Restriction of the full dual at both endpoints, with
compatibility for every tuple that represents a functional. -/
def EndpointRestrictionStatement : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p = 1 ∨ p = ∞ →
    ∃ R : NegativeSobolev 𝕜 Ω p →ₗ[𝕜] DistributionSpace 𝕜 Ω,
      IsNegativeRealization Ω p R ∧
      (∀ f φ, R f φ = f (testSobolevZero Ω p φ)) ∧
      (∀ (a : NegativeCoefficients 𝕜 Ω p) (f : NegativeSobolev 𝕜 Ω p),
        NegativeRepresents a f → R f = divergenceDistribution a)

end NotesR057.P102.U080
