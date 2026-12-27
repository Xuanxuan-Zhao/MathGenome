import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.MollifierTests

open P102.U4 TopologicalSpace Filter MeasureTheory Bornology
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Regularization
universe u

def LocalRegularization : Prop :=
  ∀ {d : ℕ} (U : Opens (Space d)) {E : Type u} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [CompleteSpace E] (T : TestSpace ℂ U →L[ℂ] E)
    (ρ : Space d → ℂ), ContDiff ℝ ∞ ρ → tsupport ρ ⊆ Metric.closedBall 0 1 →
    (∫ z, ρ z) = 1 →
    ∃ D : ℝ → List (Fin d) → Space d → E,
      (∀ ε : ℝ, 0 < ε → ∀ l x, Metric.closedBall x ε ⊆ (U : Set (Space d)) →
        (∃ φ : TestSpace ℂ U, (∀ y, φ y = partialWord (scaledKernel ρ ε) l (x - y)) ∧
          D ε l x = T φ) ∧ ContinuousAt (D ε l) x ∧
        ∀ i : Fin d, Tendsto (fun t : ℝ =>
          (t : ℂ)⁻¹ • (D ε l (x + t • coordinateVector d i) - D ε l x))
            (𝓝[≠] 0) (𝓝 (D ε (i :: l) x))) ∧
      ∀ V : Opens (Space d), IsCompact (closure (V : Set (Space d))) →
        ∀ h : closure (V : Set (Space d)) ⊆ U,
        ∃ R : ℝ → TestSpace ℂ V →L[ℂ] E,
          (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ V, Metric.closedBall x ε ⊆ (U : Set (Space d))) ∧
          (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ : TestSpace ℂ V,
            VectorIntegralSpec.Represents volume (fun x => φ x • D ε [] x) (R ε φ)) ∧
          ∀ (l : List (Fin d)) (H : Set (TestSpace ℂ V)), IsVonNBounded ℂ H →
            ∀ q : Seminorm ℂ E, Continuous q → ∀ a : ℝ, 0 < a →
              ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ φ ∈ H,
                q (((-1 : ℂ) ^ l.length) • R ε (testPartialWord V l φ) -
                  ((-1 : ℂ) ^ l.length) • T (zeroExtension ℂ (show V ≤ U from subset_closure.trans h)
                    (testPartialWord V l φ))) < a

end JointAnalysis.AN11.Regularization
