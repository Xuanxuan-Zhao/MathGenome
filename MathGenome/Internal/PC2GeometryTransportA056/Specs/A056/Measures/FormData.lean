import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ExteriorData
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
open TopologicalSpace
open scoped Distributions
namespace A056

/-- Smooth ambient forms with compact support inside U, with the test-function topology. -/
abbrev TestForm {N : ℕ} (U : Opens (E N)) (m : ℤ) := 𝓓(U, Covector N m)

variable {N M : ℕ} {U : Opens (E N)}

/-- Degree zero identification, including the topology. -/
def scalarTestForm (U : Opens (E N)) : 𝓓(U, ℝ) ≃L[ℝ] TestForm U 0 :=
  ContinuousLinearEquiv.equivOfInverse
    (TestFunction.postcompCLM (scalarCovector N).toContinuousLinearMap)
    (TestFunction.postcompCLM (scalarCovector N).symm.toContinuousLinearMap)
    (by intro f; apply TestFunction.ext; intro x; exact (scalarCovector N).symm_apply_apply _)
    (by intro f; apply TestFunction.ext; intro x; exact (scalarCovector N).apply_symm_apply _)

/-- Alternating the derivative gives extDeriv. At top degree the target is trivial. -/
def formD (U : Opens (E N)) : (m : ℤ) → TestForm U m →L[ℝ] TestForm U (m+1)
  | .ofNat k =>
    (TestFunction.postcompCLM
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E N) ℝ)).comp
        (TestFunction.fderivCLM ℝ ⊤ ⊤)
  | .negSucc _ => 0

/-- The pullback formula for smooth maps, before any support cutoff. -/
def formPullback (m : ℤ) (f : E N → E M) (α : E M → Covector M m) (x : E N) :
    Covector N m :=
  exteriorPullback (fderiv ℝ f x) m (α (f x))

/-- The differential is the left factor in dg ∧ β. -/
def wedgeDifferential (m : ℤ) (g : E N → ℝ) (β : E N → Covector N (m-1)) (x : E N) :
    Covector N m :=
  wedgeOne m (fderiv ℝ g x) (β x)

namespace FormDataSpec

def TestFormType := {N : ℕ} → Opens (E N) → ℤ → Type
def scalarTestFormType := {N : ℕ} → (U : Opens (E N)) → 𝓓(U, ℝ) ≃L[ℝ] TestForm U 0
def formDType := {N : ℕ} → (U : Opens (E N)) → (m : ℤ) → TestForm U m →L[ℝ] TestForm U (m+1)
def formPullbackType := {N M : ℕ} → (m : ℤ) → (E N → E M) →
  (E M → Covector M m) → E N → Covector N m
def wedgeDifferentialType := {N : ℕ} → (m : ℤ) → (E N → ℝ) →
  (E N → Covector N (m-1)) → E N → Covector N m

def testForm_outside : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ}, m < 0 ∨ (N : ℤ) < m → Subsingleton (TestForm U m)

def formD_endpoint : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ}, m < 0 ∨ (N : ℤ) ≤ m → formD U m = 0

def formD_apply : Prop :=
  ∀ {N k : ℕ} {U : Opens (E N)} (α : TestForm U k) (x : E N),
    formD U k α x = extDeriv (n := k) α x

end FormDataSpec
end A056
