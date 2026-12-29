import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SignedHull

namespace JointExpansions.AN13.Expected

def active : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
    {V : Submodule ℝ C(K, ℝ)} [FiniteDimensional ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (f v : C(K, ℝ)), 0 < d → v ∈ V → 0 < ‖f - v‖ →
    (Specs.JointExpansions.AN13.IsBest f V v ↔ 0 ∈ signedHull b (f - v)) ∧
    (Specs.JointExpansions.AN13.IsBest f V v ↔ HasCertificate V (f - v))

end JointExpansions.AN13.Expected
