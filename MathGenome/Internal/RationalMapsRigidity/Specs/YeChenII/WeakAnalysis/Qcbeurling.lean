import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.CauchyKernel
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.MultiplierL2

open MeasureTheory Set

noncomputable section

namespace YeChenII.QcbeurlingSpec

open DiskSpec QcSpec MultiplierL2Spec

/-- The Beurling operator preserves the norm on the whole plane L² space. -/
def beurling_isometric_type : Prop :=
  ∀ u : PlaneL2, ‖beurling u‖ = ‖u‖

/-- Both distributional derivatives of the Cauchy transform, together with
local square integrability of the transform and its real weak derivatives. -/
def weak_derivatives_type : Prop :=
  ∀ (u : ℂ → ℂ) (hu : MemLp u 2 planeArea),
    (∃ K : Set ℂ, IsCompact K ∧ ∀ᵐ z ∂planeArea, z ∉ K → u z = 0) →
    HasWeakDz univ (CauchyKernelSpec.transform u) (beurling (hu.toLp u)) ∧
    HasWeakDbar univ (CauchyKernelSpec.transform u) u ∧
    W12Loc (𝕜 := ℂ) univ (CauchyKernelSpec.transform u)

end YeChenII.QcbeurlingSpec
