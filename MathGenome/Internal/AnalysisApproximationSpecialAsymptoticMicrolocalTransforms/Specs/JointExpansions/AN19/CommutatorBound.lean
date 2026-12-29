import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorSquare
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevCore

open TopologicalSpace Set
namespace JointExpansions.AN19.CommutatorBound
open CommutatorSymbols CommutatorSquare RealPrincipal.Geometry LocalMapping

/-- L² representatives on the chart with a common norm bound. -/
def UniformL2 {n : ℕ} {U : Opens (E n)} (u : DistributionSpace U)
    (B : ℝ → Kernel U) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1,
    ∃ T, DualAction (B ε) T ∧ ∃ f : SobolevCore.Hilbert n, ‖f‖ ≤ C ∧
      ∀ φ : TestSpace U, T u φ = testPairing f φ

/-- The adjoint and the real order-zero representative used in the estimate
exist for every proper Q with real homogeneous principal symbol q. -/
def Expected.input_of_principal : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {Q : Kernel U} {μ : E n → ℝ} {q : Phase n → ℝ},
    Adjoint.Density U μ → IsProperPsi 1 Q → RealHomogeneousOn (puncturedChart U) 1 q →
    (∃ χ, SymbolCutoff χ ∧ Leading 1 Q (fun z => χ z.2 * q z)) →
    ∃ Qstar c, Input Q Qstar q c μ

/-- Keep the square construction and its exact right cutoff for the limit argument. -/
def Expected.bound : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {Q Qstar : Kernel U} {μ : E n → ℝ}
    {q c : Phase n → ℝ} {W : Set (Phase n)}
    {V I : Set (Box n)} {F : Phase n → Box n} {u v : ℝ} {y : Trans n},
    Input Q Qstar q c μ → HamiltonFlowBox U q W V F →
    u ≤ v → (∀ t ∈ Icc u v, (t,y) ∈ V) → IsOpen I → (u,y) ∈ I →
    ∀ T, DualAction Q T → ∀ (s : ℝ) (w : DistributionSpace U),
    microlocallySobolevOn s (T w) W → microlocallySobolevOn (s-1/2) w W →
    microlocallySobolevOn s w (W ∩ F ⁻¹' I) →
    ∃ (N : ℕ) (k : Cuts n) (L : ℝ) (a b d e : ℝ → Phase n → ℝ),
    Symbols q c W V I F u v y s N k L a b d e ∧
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ A B D Err R S : ℝ → Kernel U,
      Quantizes (2*s) (2*N) G A a ∧ Quantizes s N G B b ∧ Quantizes s N G D d ∧
      Quantizes (2*s) (2*N) J Err e ∧
      (∃ p, Order (2*s-1) (2*N) G R p) ∧ (∃ p, Order (2*s-1) (2*N) G S p) ∧
      (∃ h : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
        IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * h z.2.1) (B ε)) ∧
      (∀ ε ∈ Icc (0:ℝ) 1, Identities μ Q Qstar (A ε) (B ε) (D ε) (Err ε) (R ε) (S ε)) ∧
      UniformL2 w B

end JointExpansions.AN19.CommutatorBound
