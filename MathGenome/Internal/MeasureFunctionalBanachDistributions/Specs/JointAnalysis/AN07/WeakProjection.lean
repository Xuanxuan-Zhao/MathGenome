import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_03
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

namespace JointAnalysis.AN07.WeakProjection.Spec

universe u v w

/-- The target tests are the continuous dual of the original quotient, i.e.
the functionals whose pullbacks belong to the annihilator. -/
def openness : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (M : Submodule 𝕜 E),
    IsOpenMap (WeakSpace.map M.mkQL)

/-- Finite evaluations, allowing any open set in the coordinate space.
The range restriction makes the projection live on D = V(E). -/
def finiteProjection : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (M : Submodule 𝕜 E)
    (ι : Type w) [Fintype ι] (V : E →L[𝕜] (ι → 𝕜)),
    let R := V.rangeRestrict
    let L := M.map R.toLinearMap
    ∃ W : (E ⧸ M) →L[𝕜] (V.range ⧸ L),
      (∀ x, W (M.mkQ x) = L.mkQ (R x)) ∧
      Continuous (W ∘ (toWeakSpace 𝕜 (E ⧸ M)).symm) ∧
      ∀ B : Set (ι → 𝕜), IsOpen B →
        IsOpen (L.mkQ '' (V.range.subtype ⁻¹' B)) ∧
        M.mkQ '' (V ⁻¹' B) = W ⁻¹' (L.mkQ '' (V.range.subtype ⁻¹' B))

end JointAnalysis.AN07.WeakProjection.Spec
