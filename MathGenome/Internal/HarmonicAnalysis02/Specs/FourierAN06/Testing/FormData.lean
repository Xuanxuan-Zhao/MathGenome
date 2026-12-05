import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Standard kernel forms and their testing data (AN06-C05-07) -/

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace Specs.FourierAN06.Testing

open Specs.AN06.SingularIntegrals

noncomputable section

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Smooth compactly supported complex tests with Mathlib's LF topology. -/
abbrev Test (d : ℕ) := TestFunction (⊤ : TopologicalSpace.Opens (Euclidean d)) ℂ ⊤

/-- Smooth compactly supported real tests on the same Euclidean space. -/
abbrev RealTest (d : ℕ) := TestFunction (⊤ : TopologicalSpace.Opens (Euclidean d)) ℝ ⊤

/-- A separately continuous sesquilinear form, linear in the first argument. -/
structure TestForm (d : ℕ) where
  toFun : Test d → Test d → ℂ
  add_left : ∀ f₁ f₂ g, toFun (f₁ + f₂) g = toFun f₁ g + toFun f₂ g
  smul_left : ∀ (c : ℂ) f g, toFun (c • f) g = c * toFun f g
  add_right : ∀ f g₁ g₂, toFun f (g₁ + g₂) = toFun f g₁ + toFun f g₂
  smul_right : ∀ (c : ℂ) f g, toFun f (c • g) = star c * toFun f g
  continuous_left : ∀ g, Continuous (fun f => toFun f g)
  continuous_right : ∀ f, Continuous (fun g => toFun f g)

instance {d : ℕ} : CoeFun (TestForm d) (fun _ => Test d → Test d → ℂ) :=
  ⟨TestForm.toFun⟩

/-- The conjugate transpose on tests. -/
def TestForm.adjoint {d : ℕ} (T : TestForm d) : TestForm d where
  toFun := fun f g => star (T g f)
  add_left := by
    intro f₁ f₂ g
    rw [T.add_right, star_add]
  smul_left := by
    intro c f g
    rw [T.smul_right, star_mul, star_star, mul_comm]
  add_right := by
    intro f g₁ g₂
    rw [T.add_left, star_add]
  smul_right := by
    intro c f g
    rw [T.smul_left, star_mul, mul_comm]
  continuous_left g := continuous_star.comp (T.continuous_right g)
  continuous_right f := continuous_star.comp (T.continuous_left f)

/-- The supports are compact, so disjoint supports are separated. -/
def SeparatedSupports {d : ℕ} (f g : Test d) : Prop :=
  Disjoint (tsupport (f : Euclidean d → ℂ)) (tsupport (g : Euclidean d → ℂ))

/-- The kernel pairing with Lebesgue measure in both variables. -/
def kernelPairing {d : ℕ} (K : Kernel d) (f g : Test d) : ℂ :=
  ∫ x, ∫ y, K x y * f y * star (g x) ∂volume ∂volume

/-- A standard kernel form on positive-dimensional Euclidean space. -/
structure StandardKernelForm (d : ℕ) extends TestForm d where
  dimension_pos : 0 < d
  kernel : Kernel d
  α : ℝ
  kernelConstant : ℝ≥0
  alpha_pos : 0 < α
  alpha_le_one : α ≤ 1
  measurable : KernelMeasurable kernel
  size : KernelSize kernel kernelConstant
  firstRegularity : KernelFirstRegularity kernel α kernelConstant
  secondRegularity : KernelSecondRegularity kernel α kernelConstant
  representation : ∀ f g, SeparatedSupports f g → toFun f g = kernelPairing kernel f g

instance {d : ℕ} : CoeFun (StandardKernelForm d) (fun _ => Test d → Test d → ℂ) :=
  ⟨fun T => T.toFun⟩

/-- The mixed coordinate derivative, with the factors taken in coordinate order. -/
def coordinateDerivative {d : ℕ} (β : Fin d → ℕ) (f : Test d) : Test d :=
  let coordinates := (List.ofFn fun i : Fin d => List.replicate (β i) i).flatten
  coordinates.foldr (fun i g => TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1) g) f

/-- Support and derivative normalization for a weak boundedness test. -/
def NormalizedTest {d : ℕ} (N : ℕ) (x : Euclidean d) (r : ℝ) (f : Test d) : Prop :=
  tsupport (f : Euclidean d → ℂ) ⊆ Metric.ball x r ∧
    ∀ β : Fin d → ℕ, (∑ i, β i) ≤ N →
      ∀ y, ‖coordinateDerivative β f y‖ ≤ r ^ (-(↑(∑ i, β i) : ℤ))

/-- One order and one constant work for all centers, radii, and normalized pairs. -/
def WeakBoundedness {d : ℕ} (T : TestForm d) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ ∃ C : ℝ≥0,
    ∀ (x : Euclidean d) (r : ℝ), 0 < r → ∀ f g : Test d,
      NormalizedTest N x r f → NormalizedTest N x r g → ‖T f g‖ ≤ (C : ℝ) * r ^ d

/-- Integration of a compactly supported smooth test. -/
def testIntegral {d : ℕ} : Test d →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂volume
  map_add' f g := integral_add
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_smul' c f := integral_smul c (f : Euclidean d → ℂ)

/-- The subspace of tests of integral zero, with its induced topology. -/
def meanZeroTests (d : ℕ) : Submodule ℂ (Test d) :=
  LinearMap.ker testIntegral

/-- An admissible cutoff is real, smooth, compactly supported, and one near zero. -/
def IsAdmissibleCutoff {d : ℕ} (χ : RealTest d) : Prop :=
  (χ : Euclidean d → ℝ) =ᶠ[𝓝 (0 : Euclidean d)] (fun _ => 1)

abbrev Cutoff (d : ℕ) := {χ : RealTest d // IsAdmissibleCutoff χ}

/-- The real cutoff at scale R, included in the complex test space.
The value at the unused scale zero is the zero test. -/
def scaleCutoff {d : ℕ} (χ : Cutoff d) (R : ℝ) : Test d :=
  if hR : R = 0 then 0 else
    let e := (LinearEquiv.smulOfNeZero ℝ (Euclidean d) R⁻¹ (inv_ne_zero hR))
      |>.toContinuousLinearEquiv
    { toFun := fun x => (χ.val (R⁻¹ • x) : ℂ)
      contDiff' := Complex.ofRealCLM.contDiff.comp (χ.val.contDiff.comp e.contDiff)
      hasCompactSupport' := (χ.val.hasCompactSupport.comp_isClosedEmbedding
        e.toHomeomorph.isClosedEmbedding).comp_left Complex.ofReal_zero
      tsupport_subset' := Set.subset_univ _ }

/-- A definite admissible cutoff for expressing the constant action as a function. -/
def referenceCutoff (d : ℕ) : Cutoff d :=
  let b : ContDiffBump (0 : Euclidean d) := ⟨1, 2, by norm_num, by norm_num⟩
  ⟨⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩, b.eventuallyEq_one⟩

/-- Convergence of the cutoff pairing for a specified admissible cutoff. -/
def HasConstantTestLimit {d : ℕ} (T : TestForm d) (χ : Cutoff d)
    (g : meanZeroTests d) (z : ℂ) : Prop :=
  Tendsto (fun R => T (scaleCutoff χ R) g) atTop (𝓝 z)

/-- The T1 pairing on mean-zero tests. Existence of this limit and independence of
the reference cutoff are the separate cutoff-limit assertions. -/
def constantTestAction {d : ℕ} (T : TestForm d) (g : meanZeroTests d) : ℂ :=
  Filter.limUnder atTop (fun R => T (scaleCutoff (referenceCutoff d) R) g)

/-- The adjoint's constant-test pairing on mean-zero tests. -/
def adjointConstantTestAction {d : ℕ} (T : TestForm d) (g : meanZeroTests d) : ℂ :=
  constantTestAction T.adjoint g

/-- The action of T1 equals the distribution of b modulo constants. -/
def RepresentsConstantTest {d : ℕ} (T : TestForm d) (b : Euclidean d → ℂ) : Prop :=
  LocallyIntegrable b volume ∧ ∀ g : meanZeroTests d,
    constantTestAction T g = ∫ x, b x * star (g.val x) ∂volume

/- Types for the independent specification bindings. -/
def euclideanType := ℕ → Type
def testType := ℕ → Type
def realTestType := ℕ → Type
def testFormType := ℕ → Type
def testFormAdjointType := ∀ {d : ℕ}, TestForm d → TestForm d
def separatedSupportsType := ∀ {d : ℕ}, Test d → Test d → Prop
def kernelPairingType := ∀ {d : ℕ}, Kernel d → Test d → Test d → ℂ
def standardKernelFormType := ℕ → Type
def coordinateDerivativeType := ∀ {d : ℕ}, (Fin d → ℕ) → Test d → Test d
def normalizedTestType := ∀ {d : ℕ}, ℕ → Euclidean d → ℝ → Test d → Prop
def weakBoundednessType := ∀ {d : ℕ}, TestForm d → Prop
def testIntegralType := ∀ {d : ℕ}, Test d →ₗ[ℂ] ℂ
def meanZeroTestsType := ∀ d : ℕ, Submodule ℂ (Test d)
def isAdmissibleCutoffType := ∀ {d : ℕ}, RealTest d → Prop
def cutoffType := ℕ → Type
def scaleCutoffType := ∀ {d : ℕ}, Cutoff d → ℝ → Test d
def referenceCutoffType := ∀ d : ℕ, Cutoff d
def hasConstantTestLimitType := ∀ {d : ℕ}, TestForm d → Cutoff d → meanZeroTests d → ℂ → Prop
def constantTestActionType := ∀ {d : ℕ}, TestForm d → meanZeroTests d → ℂ
def adjointConstantTestActionType := ∀ {d : ℕ}, TestForm d → meanZeroTests d → ℂ
def representsConstantTestType := ∀ {d : ℕ}, TestForm d → (Euclidean d → ℂ) → Prop

abbrev testFormValue : testFormType := TestForm
abbrev standardKernelFormValue : standardKernelFormType := StandardKernelForm

end

end Specs.FourierAN06.Testing
