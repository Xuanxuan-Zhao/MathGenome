import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData

open TopologicalSpace
namespace JointExpansions.AN19

def Expected.cutoffComplement : Prop :=
  ∀ (n : ℕ) (U : Opens (E n)) (K : Kernel U) (a : Sym n),
    ProperlySupported K → HasLeftSymbol 0 K a →
    ∃ P : Kernel U, ProperlySupported P ∧ HasLeftSymbol 0 P (1 - a) ∧
      ∀ u φ : TestSpace U, kernelAction P u φ + kernelAction K u φ = testPairing u φ

end JointExpansions.AN19
