import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CleanPhase
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.FlatPhaseKernel

def Expected.smoothLimit : Prop :=
  ∀ {d N e : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {Λ : Set (E d × (E d →L[ℝ] ℝ))} {μ : ℝ} {a : E d × E N → ℂ},
    0 < N → Ω ⊆ (U : Set (E d)) ×ˢ Set.univ → IsCleanPhase Ω φ e Λ →
    phaseSymbol U μ a → angularLocalization Ω a →
    (∀ u : E d × E N, ‖u.2‖ ≤ 1 → a u = 0) →
    (∃ M : ℝ, 0 < M ∧ ∀ u ∈ criticalSet Ω φ, M < ‖u.2‖ → u ∉ tsupport a) →
    ∃ (F : E d → ℂ) (K : Set (E d)), ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      IsCompact K ∧ tsupport F ⊆ K ∧
      ∀ χ : E N → ℂ, FrequencyCutoff χ →
        (∀ ε : ℝ, 0 < ε → tsupport (phaseCutoffKernel φ a χ ε) ⊆ K) ∧
        TendstoUniformly (phaseCutoffKernel φ a χ) F (𝓝[>] 0)

end JointExpansions.AN19.FlatPhaseKernel
