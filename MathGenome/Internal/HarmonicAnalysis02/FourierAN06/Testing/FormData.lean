import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData

/-! # Standard kernel forms, weak boundedness, and constant tests -/

open MeasureTheory Set

namespace FourierAN06.Testing

open Specs.AN06.SingularIntegrals (Kernel)

noncomputable section

abbrev Euclidean (d : ℕ) := Specs.FourierAN06.Testing.Euclidean d

abbrev Test (d : ℕ) := Specs.FourierAN06.Testing.Test d

abbrev RealTest (d : ℕ) := Specs.FourierAN06.Testing.RealTest d

abbrev TestForm (d : ℕ) := Specs.FourierAN06.Testing.TestForm d

abbrev TestForm.adjoint {d : ℕ} (T : TestForm d) : TestForm d :=
  Specs.FourierAN06.Testing.TestForm.adjoint T

@[simp]
theorem TestForm.adjoint_apply {d : ℕ} (T : TestForm d) (f g : Test d) :
    T.adjoint f g = star (T g f) :=
  rfl

abbrev SeparatedSupports {d : ℕ} (f g : Test d) : Prop :=
  Specs.FourierAN06.Testing.SeparatedSupports f g

abbrev kernelPairing {d : ℕ} (K : Kernel d) (f g : Test d) : ℂ :=
  Specs.FourierAN06.Testing.kernelPairing K f g

abbrev StandardKernelForm (d : ℕ) := Specs.FourierAN06.Testing.StandardKernelForm d

instance {d : ℕ} : Coe (StandardKernelForm d) (TestForm d) :=
  ⟨Specs.FourierAN06.Testing.StandardKernelForm.toTestForm⟩

@[simp]
theorem StandardKernelForm.coe_apply {d : ℕ} (T : StandardKernelForm d) (f g : Test d) :
    (T : TestForm d) f g = T f g :=
  rfl

abbrev coordinateDerivative {d : ℕ} (β : Fin d → ℕ) (f : Test d) : Test d :=
  Specs.FourierAN06.Testing.coordinateDerivative β f

@[simp]
theorem coordinateDerivative_zero {d : ℕ} (f : Test d) :
    coordinateDerivative (0 : Fin d → ℕ) f = f := by
  simp [coordinateDerivative, Specs.FourierAN06.Testing.coordinateDerivative]

abbrev NormalizedTest {d : ℕ} (N : ℕ) (x : Euclidean d) (r : ℝ) (f : Test d) : Prop :=
  Specs.FourierAN06.Testing.NormalizedTest N x r f

abbrev WeakBoundedness {d : ℕ} (T : TestForm d) : Prop :=
  Specs.FourierAN06.Testing.WeakBoundedness T

abbrev testIntegral {d : ℕ} : Test d →ₗ[ℂ] ℂ :=
  Specs.FourierAN06.Testing.testIntegral

@[simp]
theorem testIntegral_apply {d : ℕ} (f : Test d) :
    testIntegral f = ∫ x, f x ∂volume :=
  rfl

abbrev meanZeroTests (d : ℕ) : Submodule ℂ (Test d) :=
  Specs.FourierAN06.Testing.meanZeroTests d

@[simp]
theorem mem_meanZeroTests {d : ℕ} (g : Test d) :
    g ∈ meanZeroTests d ↔ (∫ x, g x ∂volume) = 0 :=
  Iff.rfl

abbrev IsAdmissibleCutoff {d : ℕ} (χ : RealTest d) : Prop :=
  Specs.FourierAN06.Testing.IsAdmissibleCutoff χ

abbrev Cutoff (d : ℕ) := Specs.FourierAN06.Testing.Cutoff d

abbrev scaleCutoff {d : ℕ} (χ : Cutoff d) (R : ℝ) : Test d :=
  Specs.FourierAN06.Testing.scaleCutoff χ R

@[simp]
theorem scaleCutoff_apply {d : ℕ} (χ : Cutoff d) {R : ℝ} (hR : R ≠ 0)
    (x : Euclidean d) :
    scaleCutoff χ R x = (χ.val (R⁻¹ • x) : ℂ) := by
  simp only [scaleCutoff, Specs.FourierAN06.Testing.scaleCutoff, dite_eq_right hR]
  rfl

abbrev referenceCutoff (d : ℕ) : Cutoff d :=
  Specs.FourierAN06.Testing.referenceCutoff d

abbrev HasConstantTestLimit {d : ℕ} (T : TestForm d) (χ : Cutoff d)
    (g : meanZeroTests d) (z : ℂ) : Prop :=
  Specs.FourierAN06.Testing.HasConstantTestLimit T χ g z

abbrev constantTestAction {d : ℕ} (T : TestForm d) (g : meanZeroTests d) : ℂ :=
  Specs.FourierAN06.Testing.constantTestAction T g

abbrev adjointConstantTestAction {d : ℕ} (T : TestForm d) (g : meanZeroTests d) : ℂ :=
  Specs.FourierAN06.Testing.adjointConstantTestAction T g

abbrev RepresentsConstantTest {d : ℕ} (T : TestForm d) (b : Euclidean d → ℂ) : Prop :=
  Specs.FourierAN06.Testing.RepresentsConstantTest T b

end

end FourierAN06.Testing
