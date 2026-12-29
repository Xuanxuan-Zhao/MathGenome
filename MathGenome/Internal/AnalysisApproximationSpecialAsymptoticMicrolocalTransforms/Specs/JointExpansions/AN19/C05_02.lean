import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseShells

open TopologicalSpace
namespace JointExpansions.AN19

def Expected.phaseWavefront : Prop :=
  Expected.phaseGeometry ∧
  ∀ {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {m : ℝ} {a : E d × E N → ℂ},
    Ω ⊆ (U : Set (E d)) ×ˢ Set.univ → NondegeneratePhase Ω φ →
    angularLocalization Ω a →
    classicalPhaseAmplitude U (phaseOrder (Module.finrank ℝ (E d)) N m) a →
    ∃ K : DistributionSpace U, phaseKernel U Ω φ m a K ∧
      (∀ L, phaseKernel U Ω φ m a L → L = K) ∧
      smoothWavefrontSet K ⊆ {p | ∃ q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a,
        (phaseLift φ q).1 = p.1 ∧ ∀ z, (phaseLift φ q).2 z = dot z p.2}

end JointExpansions.AN19
