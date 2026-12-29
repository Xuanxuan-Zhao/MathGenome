import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Forms
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Operations

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ComplexConjugate Topology ENNReal
namespace FourVolumes.AN05

/- Extend the functional by zero on the other bidegrees. The finite
product of scalar test spaces carries the product topology. -/
abbrev Current : {n : ℕ} → Opens (Cn n) → Type :=
  fun Ω => TestForm Ω →L[ℂ] ℂ

def typePart : {n : ℕ} → {E : Type} → [Zero E] → ℕ → ℕ → CoordForm n E → CoordForm n E :=
  fun p q α I J => if I.card = p ∧ J.card = q then α I J else 0

def CurrentDegree : {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → ℕ → Current Ω → Prop :=
  fun {n} {_} p q T => p ≤ n ∧ q ≤ n ∧ ∀ φ, T φ = T (typePart (n-p) (n-q) φ)

def unitForm : (n : ℕ) → CoordForm n ℂ :=
  fun _ => basisForm ∅ ∅

def wedgeProduct : {n : ℕ} → {q : ℕ} → (Fin q → CoordForm n ℂ) → CoordForm n ℂ :=
  fun {n} {_} a => (List.ofFn a).foldr formWedge (unitForm n)

def wedgePower : {n : ℕ} → CoordForm n ℂ → ℕ → CoordForm n ℂ :=
  fun α q => wedgeProduct (fun _ : Fin q => α)

/-- i ∂∂bar |z|² in the constant coordinate basis. -/
def beta : (n : ℕ) → CoordForm n ℂ :=
  fun n => ∑ j : Fin n, Complex.I • formWedge (dz j) (dzBar j)

def positivePair : {n : ℕ} → Cn n → CoordForm n ℂ :=
  fun a => Complex.I • formWedge (∑ j, a j • dz j) (∑ j, conj (a j) • dzBar j)

def elementaryProduct : {n : ℕ} → {q : ℕ} → (Fin q → Cn n) → CoordForm n ℂ :=
  fun a => wedgeProduct (fun j => positivePair (a j))

def StronglyPositive : {n : ℕ} → ℕ → CoordForm n ℂ → Prop :=
  fun {n} q α => ∃ (m : ℕ) (c : Fin m → ℝ) (a : Fin m → Fin q → Cn n),
    (∀ k, 0 ≤ c k) ∧ α = ∑ k, (c k : ℂ) • elementaryProduct (a k)

def StronglyPositiveTest : {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → TestForm Ω → Prop :=
  fun {_} {Ω} q φ => HasBidegree q q φ ∧
    ∀ z ∈ Ω, StronglyPositive q (fun I J => φ I J z)

def PositiveCurrent : {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → Prop :=
  fun {n} {_} p T => CurrentDegree p p T ∧
    ∀ φ, StronglyPositiveTest (n-p) φ → (T φ).im = 0 ∧ 0 ≤ (T φ).re

/-- d = ∂ + ∂bar, transposed. The overall sign is immaterial for vanishing. -/
def ClosedCurrent : {n : ℕ} → {Ω : Opens (Cn n)} → Current Ω → Prop :=
  fun T => ∀ φ, T (testDel φ + testDelBar φ) = 0

def weakCurrentLimit : {n : ℕ} → {Ω : Opens (Cn n)} → {ι : Type} → (ι → Current Ω) → Filter ι → Current Ω → Prop :=
  fun S l T => ∀ φ, Tendsto (fun i => S i φ) l (𝓝 (T φ))

/-- Duality formula for even currents, with d applied after dᶜ. -/
def currentDDcAction : {n : ℕ} → {Ω : Opens (Cn n)} → Current Ω → TestForm Ω → ℂ :=
  fun R φ => R (testD (testDc φ))

def constantTest : {n : ℕ} → {Ω : Opens (Cn n)} → CoordForm n ℂ → SmoothTest Ω ℂ → TestForm Ω :=
  fun α f I J => α I J • f

def traceAction : {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → SmoothTest Ω ℂ → ℂ :=
  fun {n} {_} p T => fun f => T (constantTest (wedgePower (beta n) (n-p)) f)

/-- Ambient extension by zero. Finiteness is imposed only inside Ω. -/
def RadonOn : {n : ℕ} → Opens (Cn n) → Measure (Cn n) → Prop :=
  fun Ω μ => μ.restrict Ω = μ ∧ ∀ K, IsCompact K → K ⊆ Ω →
    μ K < ∞ ∧ (μ.restrict K).Regular

def IsTraceMeasure : {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → Measure (Cn n) → Prop :=
  fun {_} {Ω} p T μ => RadonOn Ω μ ∧
    ∀ f, traceAction p T f = ∫ z, f z ∂μ

abbrev LocalOpen : {n : ℕ} → Opens (Cn n) → Type :=
  fun {n} Ω => {U : Opens (Cn n) // IsCompact (closure (U : Set (Cn n))) ∧
    closure (U : Set (Cn n)) ⊆ Ω}

abbrev ComplexRestrictions : {n : ℕ} → Opens (Cn n) → Type :=
  fun {n} Ω => LocalOpen Ω → VectorMeasure (Cn n) ℂ

def CompatibleRadon : {n : ℕ} → {Ω : Opens (Cn n)} → ComplexRestrictions Ω → Prop :=
  fun μ => (∀ U, (μ U).variation Set.univ < ∞ ∧ (μ U).variation.Regular) ∧
    ∀ U V, U.val ≤ V.val → (μ V).restrict (U.val : Set _) = μ U

def complexIntegral : {n : ℕ} → VectorMeasure (Cn n) ℂ → (Cn n → ℂ) → ℂ :=
  fun μ f => μ.integral f (ContinuousLinearMap.mul ℝ ℂ)

/-- Coefficients of the distributional form, paired in Euclidean orientation. -/
def RepresentsCurrent : {n : ℕ} → {Ω : Opens (Cn n)} → CoordForm n (ComplexRestrictions Ω) → Current Ω → Prop :=
  fun {_} {Ω} μ T => (∀ I J, CompatibleRadon (μ I J)) ∧
    ∀ U : LocalOpen Ω, ∀ φ : TestForm Ω, (∀ I J, tsupport (φ I J) ⊆ (U.val : Set _)) →
      T φ = topEvaluation (wedgeWith (fun (ν : ComplexRestrictions Ω) (f : SmoothTest Ω ℂ) => complexIntegral (ν U) f) μ φ)

def LocallyBoundedBorel : {n : ℕ} → Opens (Cn n) → (Cn n → ℂ) → Prop :=
  fun Ω u => Measurable ((Ω : Set _).domRestrict u) ∧
    ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ z ∈ K, ‖u z‖ ≤ C

def IsBorelProduct : {n : ℕ} → {Ω : Opens (Cn n)} → (Cn n → ℂ) → Current Ω → Current Ω → Prop :=
  fun {n} {Ω} u T S => LocallyBoundedBorel Ω u ∧
    ∃ μ : CoordForm n (ComplexRestrictions Ω), RepresentsCurrent μ T ∧
      ∀ U : LocalOpen Ω, ∀ φ : TestForm Ω, (∀ I J, tsupport (φ I J) ⊆ (U.val : Set _)) →
        S φ = topEvaluation (wedgeWith
          (fun (ν : ComplexRestrictions Ω) (f : SmoothTest Ω ℂ) => complexIntegral (ν U) (fun z => u z * f z)) μ φ)

namespace Expected

def CurrentType := {n : ℕ} → Opens (Cn n) → Type

def typePartType := {n : ℕ} → {E : Type} → [Zero E] → ℕ → ℕ → CoordForm n E → CoordForm n E

def CurrentDegreeType := {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → ℕ → Current Ω → Prop

def unitFormType := (n : ℕ) → CoordForm n ℂ

def wedgeProductType := {n : ℕ} → {q : ℕ} → (Fin q → CoordForm n ℂ) → CoordForm n ℂ

def wedgePowerType := {n : ℕ} → CoordForm n ℂ → ℕ → CoordForm n ℂ

def betaType := (n : ℕ) → CoordForm n ℂ

def positivePairType := {n : ℕ} → Cn n → CoordForm n ℂ

def elementaryProductType := {n : ℕ} → {q : ℕ} → (Fin q → Cn n) → CoordForm n ℂ

def StronglyPositiveType := {n : ℕ} → ℕ → CoordForm n ℂ → Prop

def StronglyPositiveTestType := {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → TestForm Ω → Prop

def PositiveCurrentType := {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → Prop

def ClosedCurrentType := {n : ℕ} → {Ω : Opens (Cn n)} → Current Ω → Prop

def weakCurrentLimitType := {n : ℕ} → {Ω : Opens (Cn n)} → {ι : Type} → (ι → Current Ω) → Filter ι → Current Ω → Prop

def currentDDcActionType := {n : ℕ} → {Ω : Opens (Cn n)} → Current Ω → TestForm Ω → ℂ

def constantTestType := {n : ℕ} → {Ω : Opens (Cn n)} → CoordForm n ℂ → SmoothTest Ω ℂ → TestForm Ω

def traceActionType := {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → SmoothTest Ω ℂ → ℂ

def RadonOnType := {n : ℕ} → Opens (Cn n) → Measure (Cn n) → Prop

def IsTraceMeasureType := {n : ℕ} → {Ω : Opens (Cn n)} → ℕ → Current Ω → Measure (Cn n) → Prop

def LocalOpenType := {n : ℕ} → Opens (Cn n) → Type

def ComplexRestrictionsType := {n : ℕ} → Opens (Cn n) → Type

def CompatibleRadonType := {n : ℕ} → {Ω : Opens (Cn n)} → ComplexRestrictions Ω → Prop

def complexIntegralType := {n : ℕ} → VectorMeasure (Cn n) ℂ → (Cn n → ℂ) → ℂ

def RepresentsCurrentType := {n : ℕ} → {Ω : Opens (Cn n)} → CoordForm n (ComplexRestrictions Ω) → Current Ω → Prop

def LocallyBoundedBorelType := {n : ℕ} → Opens (Cn n) → (Cn n → ℂ) → Prop

def IsBorelProductType := {n : ℕ} → {Ω : Opens (Cn n)} → (Cn n → ℂ) → Current Ω → Current Ω → Prop


def closedComponents : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} {p q : ℕ} {T : Current Ω},
    CurrentDegree p q T → ClosedCurrent T →
    ∀ φ, T (testDel φ) = 0 ∧ T (testDelBar φ) = 0

def existsDDc : Prop :=
  ∀ {n : ℕ} {Ω : Opens (Cn n)} (T : Current Ω),
    ∃ S : Current Ω, ∀ φ, S φ = currentDDcAction T φ

def betaFormula : Prop :=
  ∀ {n : ℕ} (z : Cn n), beta n =
    ∑ j, ∑ k, (Complex.I * partialZ j
      (partialZBar k (fun w : Cn n => ∑ i, w i * conj (w i))) z) •
      formWedge (dz j) (dzBar k)

end Expected
end FourVolumes.AN05
