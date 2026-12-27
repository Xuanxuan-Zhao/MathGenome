import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TensorTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PiLinearize

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN08.TensorTrace
open AN07 C06_01 PiLinearize

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Curried evaluation is the identity on the continuous dual. -/
def trace : Projective 𝕜 (X →L[𝕜] 𝕜) X →L[𝕜] 𝕜 :=
  equiv 𝕜 (X →L[𝕜] 𝕜) X 𝕜 (ContinuousLinearMap.id 𝕜 (X →L[𝕜] 𝕜))

theorem norm_trace_le : ‖trace 𝕜 X‖ ≤ 1 := by
  rw [trace, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.norm_id_le

@[simp] theorem trace_tmul (f : X →L[𝕜] 𝕜) (x : X) :
    trace 𝕜 X (inclusion true 𝕜 (X →L[𝕜] 𝕜) X (f ⊗ₜ[𝕜] x)) = f x :=
  equiv_tmul (ContinuousLinearMap.id 𝕜 (X →L[𝕜] 𝕜)) f x

theorem traceLinearization : TensorTraceSpec.traceLinearization := by
  intro K E _ _ _
  exact ⟨D03_02.tensorCore true K (E →L[K] K) E,
    D03_02.tensorTopology_eq true K (E →L[K] K) E,
    trace K E, norm_trace_le K E, trace_tmul K E,
    fun S h => ext_tmul fun f x => (h f x).trans (trace_tmul K E f x).symm⟩

end JointAnalysis.AN08.TensorTrace
