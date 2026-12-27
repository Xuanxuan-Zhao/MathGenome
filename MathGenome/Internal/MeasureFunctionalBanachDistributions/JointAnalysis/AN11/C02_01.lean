import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionSupport

open P102.U4 MeasureTheory TopologicalSpace
open scoped Distributions ContDiff
namespace JointAnalysis.AN11.C02_01

theorem regularEmbedding : Expected.regularEmbedding :=
  ⟨regular_pairing, regular_injectivity⟩

theorem differentiation : Expected.differentiation := by
  refine ⟨derivative_formula, derivativeSupport, ?_⟩
  intro d 𝕜 _ Ω α
  -- Absorb the sign into the operator on tests before transposing.
  let A : TestSpace 𝕜 Ω →L[𝕜] TestSpace 𝕜 Ω :=
    (testMultiplier (Ω := Ω) ⟨fun _ => (-1 : 𝕜) ^ α.card, contDiffOn_const⟩).comp
      (testPartialWord Ω (α.sort (· ≤ ·)))
  have h : (distributionPartial α : DistributionSpace 𝕜 Ω → DistributionSpace 𝕜 Ω) =
      fun T => T.comp A := by
    funext T
    apply ContinuousLinearMap.ext
    intro φ
    exact (map_smul T ((-1 : 𝕜) ^ α.card) (testPartialWord (𝕜 := 𝕜) Ω (α.sort (· ≤ ·)) φ)).symm
  rw [h]
  exact transposeContinuity d 𝕜 Ω Ω A

theorem smoothMultiplication : Expected.smoothMultiplication := by
  refine ⟨multiplicationOperations, multiplierSupport, ?_⟩
  intro d 𝕜 _ Ω M hM a T φ
  change T (M a φ) = _
  apply congrArg T
  ext x
  exact hM a φ x

theorem restriction : Expected.restriction :=
  ⟨restrictionOperations, restrictionSupport, fun _ _ _ _ _ _ _ => rfl⟩

theorem weakRepresentative : Expected.weakRepresentative := by
  intro d 𝕜 _ Ω α T g hg
  constructor
  · intro h φ
    rw [← regular_pairing d 𝕜 Ω g hg φ, h]
    rfl
  · intro h
    apply ContinuousLinearMap.ext
    intro φ
    rw [regular_pairing d 𝕜 Ω g hg φ]
    exact h φ

theorem weakDerivative : Expected.weakDerivative := by
  intro d 𝕜 _ Ω α f g hf hg
  rw [weakRepresentative d 𝕜 Ω α (regularDistribution Ω f) g hg]
  apply forall_congr'
  intro φ
  rw [regular_pairing d 𝕜 Ω f hf, testPartialWord_coe]
  rfl

end JointAnalysis.AN11.C02_01
