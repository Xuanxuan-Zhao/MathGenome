import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.L1Tensors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links

open scoped lp
namespace JointAnalysis.AN07.SummingLinks.Spec
open NullQuotient UniformSpace ExpandedFA.P1.C01Norm TensorTopologySpec

/-- The finite-family conclusion of the ℓ¹ test, uniform in all enlargements of q. -/
def Estimate : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E],
  topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜) →
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI _ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI _ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    ∃ J : ∀ {p r : Seminorm 𝕜 E}, p ≤ r → Completion (V r) →L[𝕜] Completion (V p),
      (∀ {p r : Seminorm 𝕜 E} (h : p ≤ r) (x : E), J h (j r x) = j p x) ∧
      ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∃ hpq : p ≤ q, ∃ C : ℝ, 0 < C ∧
      ∀ r : Seminorm 𝕜 E, Continuous r → ∀ hqr : q ≤ r,
      ∀ {n : ℕ} (z : Fin n → Completion (V r)),
        ∑ i, ‖J (hpq.trans hqr) (z i)‖ ≤
          C * sSup {a : ℝ | ∃ φ : Completion (V r) →L[𝕜] 𝕜,
            ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a}

end JointAnalysis.AN07.SummingLinks.Spec
