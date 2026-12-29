import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR_DEFINITION

namespace Specs.JointExpansions.AN13.Periodic.Expected

def complexTrig_finrank : Prop :=
  ∀ n : ℕ, Module.finrank ℂ (complexTrigDegree n) = 2 * n + 1

def realTrig_finrank : Prop :=
  ∀ n : ℕ, Module.finrank ℝ (realTrigDegree n) = 2 * n + 1

def complexTrig_zeros : Prop :=
  ∀ (n : ℕ) (v : complexTrigDegree n), v ≠ 0 →
    {x : Circle | v.val x = 0}.encard ≤ ↑(2 * n)

def realTrig_zeros : Prop :=
  ∀ (n : ℕ) (v : realTrigDegree n), v ≠ 0 →
    {x : Circle | v.val x = 0}.encard ≤ ↑(2 * n)

def realTrig_haar : Prop :=
  ∀ n : ℕ, _root_.JointExpansions.AN13.IsHaar (realTrigDegree n) (2 * n + 1)

end Specs.JointExpansions.AN13.Periodic.Expected
