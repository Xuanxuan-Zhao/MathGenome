import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BanachPresentation
import Mathlib.Topology.Algebra.Module.Equiv.Basic

namespace JointAnalysis.AN07.D02_02.Spec
open NullQuotient UniformSpace ExpandedFA.P1 ExpandedFA.P1.C01Norm D02_01Spec

def CountableLimit : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (I : Type*) [Preorder I] [Nonempty I] [IsDirectedOrder I]
    [Countable I] (E : I → Type*) [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)],
    (∀ i, FrechetSpace 𝕜 (E i)) → ∀ a : ∀ i j, i ≤ j → E j →L[𝕜] E i,
    (∀ i, a i i le_rfl = ContinuousLinearMap.id 𝕜 (E i)) →
    (∀ i j k (h : i ≤ j) (g : j ≤ k), (a i j h).comp (a j k g) = a i k (h.trans g)) →
    FrechetSpace 𝕜 (limit a)

/-- Separation follows from metrizability and the defining topology. -/
def BanachIsomorphism : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E],
    FrechetSpace 𝕜 E → ∀ p : ℕ → Seminorm 𝕜 E, Monotone p → WithSeminorms p →
    ∃ H : ∀ q : Seminorm 𝕜 E, NullQuotient.Spec.Realization q,
    letI _ng : ∀ q : Seminorm 𝕜 E, NormedAddCommGroup (V q) :=
      fun q => normedGroup (H q).choose (H q).choose_spec.choose
    letI _ns : ∀ q : Seminorm 𝕜 E, NormedSpace 𝕜 (V q) :=
      fun q => { norm_smul_le := fun c z => (map_smul_eq_mul (H q).choose c z).le }
    let B := fun n => Completion (V (p n))
    let j := fun n =>
      (Completion.toComplₗᵢ : V (p n) →ₗᵢ[𝕜] B n).toLinearMap.comp (proj (p n))
    ∃ a : ∀ i k : ℕ, i ≤ k → B k →L[𝕜] B i,
      (∀ i k (h : i ≤ k), (∀ x, a i k h (j k x) = j i x) ∧ ‖a i k h‖ ≤ 1) ∧
      (∀ i, a i i le_rfl = ContinuousLinearMap.id 𝕜 _) ∧
      (∀ i k l (h : i ≤ k) (g : k ≤ l), (a i k h).comp (a k l g) = a i l (h.trans g)) ∧
      ∃ e : E ≃L[𝕜] limit a, ∀ x i, (e x).val i = j i x ∧ ‖(e x).val i‖ = p i x

end JointAnalysis.AN07.D02_02.Spec
