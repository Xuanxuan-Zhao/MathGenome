import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_01
import MathGenome.Internal.FourierSobolev.P102.U3.TemperedFourier

open P102.U3 P102.U3.TemperedFourier
open P102.Specs.U3.TemperedFourier
open FourierTransform

namespace JointAnalysis.AN11.C03_01

theorem tests : Specs.JointAnalysis.AN11.C03_01.tests :=
  ⟨@manuscriptSeminorm_apply, manuscript_withSeminorms,
    @fourier_integral, @check_integral, fourier_continuous, check_continuous,
    fun _ φ => ⟨fourierInv_fourier_eq φ, fourier_fourierInv_eq φ⟩⟩

theorem dual : Specs.JointAnalysis.AN11.C03_01.dual :=
  ⟨transposition, strong_weak, continuity, strong_inverse, weak_inverse⟩

theorem regular : Specs.JointAnalysis.AN11.C03_01.regular :=
  ⟨regular_l1, l1_compatibility, regular_l2, l2_compatibility⟩

theorem identities : Specs.JointAnalysis.AN11.C03_01.identities := by
  intro d α u
  induction α with
  | nil => exact ⟨rfl, rfl⟩
  | cons j α ih =>
    simp only [List.foldr_cons]
    constructor
    · rw [fourier_derivative, ih.1]
    · rw [fourier_multiply, ih.2]

end JointAnalysis.AN11.C03_01
