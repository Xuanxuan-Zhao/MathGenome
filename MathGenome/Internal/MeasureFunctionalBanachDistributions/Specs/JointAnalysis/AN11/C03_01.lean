import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.FourierSobolev.Specs.P102.U3.TemperedFourier

open P102.Specs.U3 P102.Specs.U3.TemperedFourier
open scoped FourierTransform
namespace Specs.JointAnalysis.AN11.C03_01

def tests : Prop :=
  manuscriptSeminorm_apply_type ∧ manuscript_withSeminorms_type ∧
  fourier_integral_type ∧ check_integral_type ∧
  fourier_continuous_type ∧ check_continuous_type ∧
  ∀ (d : ℕ) (φ : Test d), 𝓕⁻ (𝓕 φ) = φ ∧ 𝓕 (𝓕⁻ φ) = φ

def dual : Prop :=
  transposition_type ∧ strongWeak_type ∧ continuity_type ∧
  strongInverse_type ∧ weakInverse_type

def regular : Prop :=
  regularL1_type ∧ l1Compatibility_type ∧ regularL2_type ∧ l2Compatibility_type

/-- A multi-index is presented by listing its coordinate directions with
multiplicities. Every ordering is allowed, including the empty list. -/
def identities : Prop :=
  ∀ {d : ℕ} (α : List (Fin d)) (u : Tempered d),
    fourierStrong_value d (α.foldr (fun j v => derivative_value j v) u) =
      α.foldr (fun j v => (2 * Real.pi * Complex.I) • multiply_value j v)
        (fourierStrong_value d u) ∧
    fourierStrong_value d (α.foldr (fun j v => multiply_value j v) u) =
      α.foldr (fun j v => (-(2 * Real.pi * Complex.I)⁻¹) • derivative_value j v)
        (fourierStrong_value d u)

end Specs.JointAnalysis.AN11.C03_01
