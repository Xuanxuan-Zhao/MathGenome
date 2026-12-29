import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.LocalMapping

open TopologicalSpace
namespace JointExpansions.AN19.OperatorAction.Expected

/-- AN19-C04-04 for the distributional action of any proper kernel.
The two equivalences restrict the inclusions to the elliptic set. -/
def wavefront : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {P : Kernel U}, IsProperPsi m P →
    (∃ A, LocalMapping.DualAction P A) ∧
    ∀ A, LocalMapping.DualAction P A → ∀ (s : ℝ) (u : DistributionSpace U),
      sobolevWavefrontSet (s - m) (A u) ⊆ sobolevWavefrontSet s u ∩ kernelMicrosupport P ∧
      smoothWavefrontSet (A u) ⊆ smoothWavefrontSet u ∩ kernelMicrosupport P ∧
      ∀ q, KernelEllipticAt m P q →
        (q ∈ sobolevWavefrontSet (s - m) (A u) ↔ q ∈ sobolevWavefrontSet s u) ∧
        (q ∈ smoothWavefrontSet (A u) ↔ q ∈ smoothWavefrontSet u)

end JointExpansions.AN19.OperatorAction.Expected
