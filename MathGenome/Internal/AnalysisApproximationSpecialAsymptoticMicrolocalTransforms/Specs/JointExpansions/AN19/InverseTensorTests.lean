import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData

open TopologicalSpace
namespace JointExpansions.AN19.InverseTensorTests

def Expected.ext : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {K L : Kernel U},
    (∀ u v : TestSpace U, kernelAction K u v = kernelAction L u v) → K = L

end JointExpansions.AN19.InverseTensorTests
