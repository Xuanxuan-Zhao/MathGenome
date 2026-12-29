import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorBound

open TopologicalSpace Set
namespace JointExpansions.AN19.PropagationEstimate
open CommutatorSymbols RealPrincipal.Geometry LocalMapping

/-- AN19-C06-01. Only the principal class is prescribed. The incoming
neighborhood and the resulting open tube are given in flow coordinates. -/
def Expected.propagate : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {Q : Kernel U} {q : Phase n → ℝ}
    {W : Set (Phase n)} {V I : Set (Box n)} {F : Phase n → Box n}
    {u v : ℝ} {y : Trans n},
    IsProperPsi 1 Q → RealHomogeneousOn (puncturedChart U) 1 q →
    (∃ χ, SymbolCutoff χ ∧ CommutatorSquare.Leading 1 Q (fun z => χ z.2 * q z)) →
    HamiltonFlowBox U q W V F →
    u ≤ v → (∀ t ∈ Icc u v, (t,y) ∈ V) → IsOpen I → (u,y) ∈ I →
    ∀ T, DualAction Q T → ∀ (s : ℝ) (w : DistributionSpace U),
    microlocallySobolevOn s (T w) W → microlocallySobolevOn (s-1/2) w W →
    microlocallySobolevOn s w (W ∩ F ⁻¹' I) →
    microlocallySobolevOn s w (W ∩ F ⁻¹' (Icc u v ×ˢ {y})) ∧
    ∃ (l r : ℝ) (D : Set (Trans n)), l < u ∧ v < r ∧ IsOpen D ∧ y ∈ D ∧
      Ioo l r ×ˢ D ⊆ V ∧ microlocallySobolevOn s w (W ∩ F ⁻¹' (Ioo l r ×ˢ D))

end JointExpansions.AN19.PropagationEstimate
