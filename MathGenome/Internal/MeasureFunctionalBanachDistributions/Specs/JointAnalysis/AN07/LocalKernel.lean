import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07.Expected

/-- Local existence in AN07-D04-08, for arbitrary relatively compact subopens. -/
def LocalKernel : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
  ∀ (U : Opens (Space a)) (V : Opens (Space b))
    (B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ),
    (∀ g, Continuous (fun f => B f g)) → (∀ f, Continuous (B f)) →
  ∀ (W : Opens (Space a)) (Z : Opens (Space b))
    (hW : W ≤ U) (hZ : Z ≤ V),
    IsCompact (closure (W : Set (Space a))) → closure (W : Set (Space a)) ⊆ U →
    IsCompact (closure (Z : Set (Space b))) → closure (Z : Set (Space b)) ⊆ V →
    ∃ K : DistributionSpace ℂ (productOpen W Z),
      ∀ (f : TestSpace ℂ W) (g : TestSpace ℂ Z) (h : TestSpace ℂ (productOpen W Z)),
        (∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) →
        B (zeroExtension ℂ hW f) (zeroExtension ℂ hZ g) = K h

end JointAnalysis.AN07.Expected
