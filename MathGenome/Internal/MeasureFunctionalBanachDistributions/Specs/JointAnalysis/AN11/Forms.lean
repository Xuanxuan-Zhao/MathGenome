import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionOperations
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
open TopologicalSpace P102.U4
namespace JointAnalysis.AN11.Expected

universe u
variable {d k p : ℕ} {U : Opens (Space d)}

/-- Complex multilinear extension of the array on the real coordinate frame.
Only the coefficient module needs to carry values, with no norm or completeness. -/
abbrev ArrayFormValue (d k : ℕ) (A : Type u) [AddCommGroup A] [Module ℂ A] :=
  (Fin d → ℂ) [⋀^Fin k]→ₗ[ℂ] A

def ArrayFormType := (d k : ℕ) → (A : Type u) → [AddCommGroup A] → [Module ℂ A] → Type u

def coefficientValue {A : Type u} [AddCommGroup A] [Module ℂ A]
    (ω : ArrayFormValue d k A) (I : Fin k → Fin d) : A :=
  ω (fun j => Pi.basisFun ℂ (Fin d) (I j))

def coefficientType := {d k : ℕ} → {A : Type u} → [AddCommGroup A] → [Module ℂ A] →
  ArrayFormValue d k A → (Fin k → Fin d) → A

def zeroDegreeType := (d : ℕ) → (A : Type u) → [AddCommGroup A] → [Module ℂ A] →
  A ≃ₗ[ℂ] ArrayFormValue d 0 A

def zeroDegreeValue : zeroDegreeType.{u} := fun _ _ _ _ =>
  AlternatingMap.constLinearEquivOfIsEmpty

def aboveDimension : Prop :=
  ∀ {d k : ℕ} {A : Type u} [AddCommGroup A] [Module ℂ A],
    d < k → ∀ ω : ArrayFormValue d k A, ω = 0

def coefficientExt : Prop :=
  ∀ {d k : ℕ} {A : Type u} [AddCommGroup A] [Module ℂ A]
    {ω η : ArrayFormValue d k A}, (∀ I, coefficientValue ω I = coefficientValue η I) → ω = η

abbrev SmoothFormValue {d : ℕ} (U : Opens (Space d)) (k : ℕ) :=
  ArrayFormValue d k (SmoothFunctions ℂ U)
def SmoothFormType := {d : ℕ} → Opens (Space d) → ℕ → Type

abbrev ScalarFormValue {d : ℕ} (U : Opens (Space d)) (k : ℕ) :=
  ArrayFormValue d k (DistributionSpace ℂ U)
def ScalarFormType := {d : ℕ} → Opens (Space d) → ℕ → Type

abbrev DistFormValue {d : ℕ} (U : Opens (Space d)) (E : Type u)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] (k : ℕ) :=
  ArrayFormValue d k (TestSpace ℂ U →L[ℂ] E)

def DistFormType := {d : ℕ} → (U : Opens (Space d)) → (E : Type u) →
  [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] → [IsTopologicalAddGroup E] →
  [ContinuousSMul ℂ E] → ℕ → Type u

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

def coeffPartialValue (i : Fin d) :
    (TestSpace ℂ U →L[ℂ] E) →ₗ[ℂ] (TestSpace ℂ U →L[ℂ] E) :=
  -(ContinuousLinearMap.precomp E (TestFunction.lineDerivCLM ℂ (coordinateVector d i))).toLinearMap

def exteriorDValue (ω : DistFormValue U E k) : DistFormValue U E (k+1) :=
  AlternatingMap.alternatizeUncurryFin ((Pi.basisFun ℂ (Fin d)).constr ℂ
    (fun i => (coeffPartialValue i).compAlternatingMap ω))

def testMul (a : SmoothFunctions ℂ U) : TestSpace ℂ U →L[ℂ] TestSpace ℂ U :=
  testMultiplier ⟨a.val, a.property.1⟩

def coeffMulValue : SmoothFunctions ℂ U →ₗ[ℂ]
    (TestSpace ℂ U →L[ℂ] E) →ₗ[ℂ] (TestSpace ℂ U →L[ℂ] E) where
  toFun a := (ContinuousLinearMap.precomp E (testMul a)).toLinearMap
  map_add' a b := by
    apply LinearMap.ext
    intro T
    apply ContinuousLinearMap.ext
    intro φ
    change T (testMul (a + b) φ) = T (testMul a φ) + T (testMul b φ)
    rw [← map_add]
    congr 1
    apply TestFunction.ext
    intro x
    exact add_mul (a.val x) (b.val x) (φ x)
  map_smul' c a := by
    apply LinearMap.ext
    intro T
    apply ContinuousLinearMap.ext
    intro φ
    change T (testMul (c • a) φ) = c • T (testMul a φ)
    rw [← map_smul]
    congr 1
    apply TestFunction.ext
    intro x
    exact mul_assoc c (a.val x) (φ x)

/-- The signed shuffle sum uses the quotient by permutations within each block. -/
def smoothWedgeValue (α : SmoothFormValue U p) (ω : DistFormValue U E k) :
    DistFormValue U E (p+k) := by
  classical
  exact (TensorProduct.lift coeffMulValue).compAlternatingMap
    ((α.domCoprod ω).domDomCongr finSumFinEquiv)

def coeffPartialType := {d : ℕ} → {U : Opens (Space d)} →
  {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] →
  [IsTopologicalAddGroup E] → [ContinuousSMul ℂ E] → Fin d →
  (TestSpace ℂ U →L[ℂ] E) →ₗ[ℂ] (TestSpace ℂ U →L[ℂ] E)

def coeffMulType := {d : ℕ} → {U : Opens (Space d)} →
  {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] →
  [IsTopologicalAddGroup E] → [ContinuousSMul ℂ E] → SmoothFunctions ℂ U →ₗ[ℂ]
  (TestSpace ℂ U →L[ℂ] E) →ₗ[ℂ] (TestSpace ℂ U →L[ℂ] E)

def exteriorDType := {d k : ℕ} → {U : Opens (Space d)} →
  {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] →
  [IsTopologicalAddGroup E] → [ContinuousSMul ℂ E] →
  DistFormValue U E k → DistFormValue U E (k+1)

def smoothWedgeType := {d k p : ℕ} → {U : Opens (Space d)} →
  {E : Type u} → [AddCommGroup E] → [Module ℂ E] → [TopologicalSpace E] →
  [IsTopologicalAddGroup E] → [ContinuousSMul ℂ E] →
  SmoothFormValue U p → DistFormValue U E k → DistFormValue U E (p+k)

def exteriorD_coefficient : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ω : DistFormValue U E k) (I : Fin (k+1) → Fin d),
    coefficientValue (exteriorDValue ω) I =
      ∑ j : Fin (k+1), (-1 : ℤ) ^ (j : ℕ) •
        coeffPartialValue (I j) (coefficientValue ω (j.removeNth I))

end JointAnalysis.AN11.Expected
