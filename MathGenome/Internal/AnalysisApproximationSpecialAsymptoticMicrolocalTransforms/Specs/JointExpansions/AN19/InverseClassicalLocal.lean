import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData

open TopologicalSpace
namespace JointExpansions.AN19.InverseClassicalLocal
open AmplitudeReduction CompactSymbolTransform

def Expected.left : Prop :=
  ∀ {n : ℕ} {m : ℝ} {O W : Opens (E n)} {M : Kernel O} {L : Kernel W}
    {x : E n} {P : Amplitude n}, x ∈ W → KernelRestriction M L →
    ClassicalAmplitude W m P → IsAmplitudeKernel P L →
    ∃ V : Opens (E n), x ∈ V ∧ V ≤ W ∧
      ∃ a, HasLocalLeftSymbol V m M a ∧ ClassicalSymbol V m a

end JointExpansions.AN19.InverseClassicalLocal
