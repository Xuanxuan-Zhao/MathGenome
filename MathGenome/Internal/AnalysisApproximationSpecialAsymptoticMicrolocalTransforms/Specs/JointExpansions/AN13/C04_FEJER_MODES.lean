import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_PROJECTION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FejerLp

noncomputable section
open MeasureTheory Filter Topology

namespace Specs.JointExpansions.AN13
open Periodic

def symmetricFourierProjection : Prop :=
  ∀ F : Lp ℂ 2 haar,
    let e : ℤ → Lp ℂ 2 haar := fourierLp 2
    let S := fun n => ∑ k ∈ frequencies n, coefficient F k • e k
    (∀ (f : Periodic.Circle → ℂ), f =ᵐ[haar] F → ∀ n, ⇑(S n) =ᵐ[haar] partialSum n f) ∧
    (∀ n,
      let V := Submodule.span ℂ (e '' (frequencies n : Set ℤ))
      letI : FiniteDimensional ℂ V :=
        Module.Finite.span_of_finite ℂ ((frequencies n).finite_toSet.image e)
      S n = V.starProjection F) ∧
    Tendsto S atTop (𝓝 F)

def fejerConvergence : Prop :=
  FejerLp.uniformComplex ∧ FejerLp.uniformReal ∧ FejerLp.realValued ∧
  FejerLp.lpComplex ∧ FejerLp.lpReal ∧ FejerLp.classesComplex ∧ FejerLp.classesReal ∧
  FejerKernel.pointwise

end Specs.JointExpansions.AN13
