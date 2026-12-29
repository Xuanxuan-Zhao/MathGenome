import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ProjectedFlow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C06_01

open TopologicalSpace Set
namespace JointExpansions.AN19.HalfStepPropagation
open RealPrincipal.Geometry ProjectedFlow

/-- A single open conic region works simultaneously for all incoming
points, both directions, and all orders and data with the indicated
incoming and source regularity. -/
def Expected.propagate : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {q : Phase n → ℝ},
    RealHomogeneousOn (puncturedChart U) 1 q →
    ∀ S O, ConicPhaseOpen U S → ConicPhaseOpen U O →
    ∃ R, ConicPhaseOpen U R ∧ R ⊆ S ∧
      (∀ d : ℝ, d = 1 ∨ d = -1 → ∀ a b : ℝ, a ≤ b →
        ∀ γ, Trajectory U q d γ (Icc a b) → γ a ∈ O →
        (∀ t ∈ Icc a b, γ t ∈ S ∧ NonradialAt q (γ t)) →
        MapsTo γ (Icc a b) R) ∧
      ∀ (Q : Kernel U), IsProperPsi 1 Q → HasPrincipal 1 Q q →
        ∀ T, LocalMapping.DualAction Q T → ∀ (s : ℝ) (w : DistributionSpace U),
          microlocallySobolevOn s (T w) S → microlocallySobolevOn s w O →
          microlocallySobolevOn s w R

end JointExpansions.AN19.HalfStepPropagation
