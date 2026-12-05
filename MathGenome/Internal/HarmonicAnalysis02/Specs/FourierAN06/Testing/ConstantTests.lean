import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.FormData
import Mathlib.Topology.Algebra.Module.Star

/-! # Constant-test limits and distributions modulo constants (AN06-C05-07) -/

open MeasureTheory

namespace Specs.FourierAN06.Testing

/-- The conjugate transpose has the transposed conjugate kernel with the same bounds. -/
def adjointStandardKernelFormType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d), ∃ S : StandardKernelForm d,
    S.toTestForm = T.toTestForm.adjoint ∧
    (∀ x y, S.kernel x y = star (T.kernel y x)) ∧
    S.α = T.α ∧ S.kernelConstant = T.kernelConstant

/-- Every admissible cutoff gives the same action for the form and its adjoint. -/
def constantTestLimitsType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d) (χ : Cutoff d) (g : meanZeroTests d),
    HasConstantTestLimit T.toTestForm χ g (constantTestAction T.toTestForm g) ∧
    HasConstantTestLimit T.toTestForm.adjoint χ g (adjointConstantTestAction T.toTestForm g)

/-- Both actions are continuous conjugate-linear functionals in the induced test topology. -/
def constantTestFunctionalsType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d),
    ∃ A B : meanZeroTests d →L⋆[ℂ] ℂ, ∀ g : meanZeroTests d,
      A g = constantTestAction T.toTestForm g ∧
      B g = adjointConstantTestAction T.toTestForm g

/-- There is a test of integral one to use in extending the actions. -/
def existsIntegralOneTestType : Prop :=
  ∀ d : ℕ, ∃ u : Test d, testIntegral u = 1

/-- Subtracting the integral times any fixed integral-one test gives extensions to all tests. -/
def extendConstantTestsType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d) (u : Test d) (hu : testIntegral u = 1),
    ∃ A B : Test d →L⋆[ℂ] ℂ, ∀ f : Test d,
      let g : meanZeroTests d := ⟨f - testIntegral f • u, by
        change testIntegral (f - testIntegral f • u) = 0
        simp [hu]⟩
      A f = constantTestAction T.toTestForm g ∧
      B f = adjointConstantTestAction T.toTestForm g

/-- Two distributions with the same action on integral-zero tests differ by a constant. -/
def distributionDifferenceConstantType : Prop :=
  ∀ {d : ℕ} (A B : Test d →L⋆[ℂ] ℂ),
    (∀ g : meanZeroTests d, A g.val = B g.val) ↔
      ∃ c : ℂ, ∀ f : Test d, A f - B f = c * star (testIntegral f)

/-- A locally integrable representative gives exactly the indicated pairing for every cutoff. -/
def representsConstantTestIffType : Prop :=
  ∀ {d : ℕ} (T : StandardKernelForm d) (b : Euclidean d → ℂ),
    RepresentsConstantTest T.toTestForm b ↔
      LocallyIntegrable b volume ∧ ∀ (χ : Cutoff d) (g : meanZeroTests d),
        HasConstantTestLimit T.toTestForm χ g (∫ x, b x * star (g.val x) ∂volume)

end Specs.FourierAN06.Testing
