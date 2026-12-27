import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearMap
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace JointAnalysis.AN07.D01_10.Spec
open JointAnalysis.AN07.NullQuotient UniformSpace ExpandedFA.P1.C01Norm

universe u v

def NuclearSpaceType :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E], Prop

/-- AN07-D01-10. The canonical contraction is specified by its values on
the images of E in the two completed normed quotients. -/
def NuclearSpaceValue : NuclearSpaceType :=
  fun 𝕜 E _ _ _ _ _ _ _ _ _ _ =>
  ∃ H : ∀ p : Seminorm 𝕜 E, NullQuotient.Spec.Realization p,
    letI _ng : ∀ p : Seminorm 𝕜 E, NormedAddCommGroup (V p) :=
      fun p => normedGroup (H p).choose (H p).choose_spec.choose
    letI _ns : ∀ p : Seminorm 𝕜 E, NormedSpace 𝕜 (V p) :=
      fun p => { norm_smul_le := fun a z => (map_smul_eq_mul (H p).choose a z).le }
    let j := fun p : Seminorm 𝕜 E =>
      (Completion.toComplₗᵢ : V p →ₗᵢ[𝕜] Completion (V p)).toLinearMap.comp (proj p)
    ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ p ≤ q ∧
        ∃ T : Completion (V q) →L[𝕜] Completion (V p),
          (∀ x, T (j q x) = j p x) ∧ ‖T‖ ≤ 1 ∧ Specs.JointAnalysis.AN07.IsNuclearMap T

end JointAnalysis.AN07.D01_10.Spec
