import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS

open ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases.Spec
universe u v w

def equivalenceCriterionType : Prop := EquivalentBases.Spec.EquivalenceCriterion.{u,v,w}

/-- The maps T represent the initial sums on the closed span. Their
existence follows from projectionBounds applied to h. -/
def quantitativePerturbationType : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {x y : ℕ → E}
    (h : IsBasicSequence (𝕜 := 𝕜) x)
    (T : ℕ → closedSpan (𝕜 := 𝕜) x →L[𝕜] closedSpan (𝕜 := 𝕜) x),
    (∀ N z, T N z = initialSumValue h N z) →
    Summable (fun i => ‖y i - x i‖ / ‖x i‖) →
    let δ := 2 * C15PartialSums.Spec.basisConstant T * (∑' i, ‖y i - x i‖ / ‖x i‖)
    δ < 1 →
    IsBasicSequence (𝕜 := 𝕜) y ∧ EquivalentFamilies (𝕜 := 𝕜) x y ∧
    ∃ U : E ≃L[𝕜] E, (∀ i, U (x i) = y i) ∧
      ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤ δ ∧
      ‖U.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ ∧
      ∀ Q : E →L[𝕜] E, Q.comp Q = Q → LinearMap.range Q.toLinearMap = closedSpan x →
        let R := U.toContinuousLinearMap.comp (Q.comp U.symm.toContinuousLinearMap)
        R.comp R = R ∧ LinearMap.range R.toLinearMap = closedSpan y ∧
        ‖R‖ ≤ (1 + δ) * (1 - δ)⁻¹ * ‖Q‖

end JointAnalysis.AN08.Bases.Spec
