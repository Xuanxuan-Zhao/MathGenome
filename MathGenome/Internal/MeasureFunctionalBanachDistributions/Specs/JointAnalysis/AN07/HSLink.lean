import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HilbertCofinal
import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped lp
namespace JointAnalysis.AN07.HSLink.Spec
open NullQuotient UniformSpace ExpandedFA.P1.C01Norm TensorTopologySpec

def Bound {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [n : NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y) (C : ℝ) : Prop :=
  ∃ t : InnerProductSpace 𝕜 X, t.toNormedSpace = n ∧
    letI := t
    ∀ {I : Type*} (v : I → X), Orthonormal 𝕜 v → ∀ s : Finset I,
      ∑ i ∈ s, ‖T (v i)‖ ^ 2 ≤ C ^ 2

universe w

def Existence : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E],
  topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜) →
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI _ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI _ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    ∃ J : ∀ {p q : Seminorm 𝕜 E}, p ≤ q → Completion (V q) →L[𝕜] Completion (V p),
      (∀ {p q : Seminorm 𝕜 E} (h : p ≤ q) (x : E), J h (j q x) = j p x) ∧
      ∀ p : Seminorm 𝕜 E, HilbertGauges.Spec.HilbertianValue p →
      ∃ q : Seminorm 𝕜 E, HilbertGauges.Spec.HilbertianValue q ∧
        ∃ h : p ≤ q, ∃ C : ℝ, 0 < C ∧ Bound.{_,_,_,w} (J h) C

end JointAnalysis.AN07.HSLink.Spec
