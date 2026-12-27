import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_01

namespace JointAnalysis.AN07.BanachPresentation.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1 ExpandedFA.P1.C01Norm
open D02_01Spec Topology

def Presentation : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E],
    FrechetSpace 𝕜 E → ∀ p : ℕ → Seminorm 𝕜 E, Monotone p → WithSeminorms p →
    ∃ H : ∀ q : Seminorm 𝕜 E, NullQuotient.Spec.Realization q,
    letI ng : ∀ q : Seminorm 𝕜 E, NormedAddCommGroup (V q) :=
      fun q => normedGroup (H q).choose (H q).choose_spec.choose
    letI ns : ∀ q : Seminorm 𝕜 E, NormedSpace 𝕜 (V q) :=
      fun q => { norm_smul_le := fun c z => (map_smul_eq_mul (H q).choose c z).le }
    let B := fun n => Completion (V (p n))
    let j := fun n =>
      (Completion.toComplₗᵢ : V (p n) →ₗᵢ[𝕜] B n).toLinearMap.comp (proj (p n))
    ∃ a : ∀ i k : ℕ, i ≤ k → B k →L[𝕜] B i,
      (∀ i k (h : i ≤ k), (∀ x, a i k h (j k x) = j i x) ∧ ‖a i k h‖ ≤ 1) ∧
      (∀ i, a i i le_rfl = ContinuousLinearMap.id 𝕜 _) ∧
      (∀ i k l (h : i ≤ k) (g : k ≤ l), (a i k h).comp (a k l g) = a i l (h.trans g)) ∧
      ∃ f : E →L[𝕜] limit a, (∀ x i, (f x).val i = j i x ∧ ‖(f x).val i‖ = p i x) ∧
        IsEmbedding f ∧ DenseRange f ∧ IsClosed (Set.range f) ∧ Function.Surjective f

end JointAnalysis.AN07.BanachPresentation.Spec
