import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section

namespace YeChenII.ClParamdefsSpec

open DiskSpec (S)
open RatdefsSpec (HomogeneousPair AdmissiblePair Rat IsAdmissible representedRat)

abbrev ParameterSpace_type := ℕ → Type
abbrev ParameterSpace : ParameterSpace_type := fun n => EuclideanSpace ℂ (Fin n)

abbrev CoefficientIndex_type := ℕ → Type
abbrev CoefficientIndex : CoefficientIndex_type := fun d => Fin (2 * d + 1 + 1)

abbrev ProjectiveCoefficients_type := ℕ → Type

/-- Nonzero coefficient vectors modulo common nonzero scalar multiplication. -/
abbrev ProjectiveCoefficients : ProjectiveCoefficients_type :=
  fun d => Projectivization ℂ (CoefficientIndex d → ℂ)

abbrev pairCoefficients_type :=
  (d : ℕ) → HomogeneousPair d ≃ (CoefficientIndex d → ℂ)

/-- The coefficients of the numerator followed by those of the denominator. -/
def pairCoefficients : pairCoefficients_type := fun d =>
  (Equiv.sumArrowEquivProdArrow (Fin (d + 1)) (Fin (d + 1)) ℂ).symm.trans
    ((finSumFinEquiv.trans (finCongr (by omega))).arrowCongr (Equiv.refl ℂ))

abbrev normalizedCoefficients_type :=
  {d : ℕ} → CoefficientIndex d → ParameterSpace (2 * d + 1) → CoefficientIndex d → ℂ

/-- Insert the coefficient one in the selected slot. -/
def normalizedCoefficients : normalizedCoefficients_type :=
  fun i t => i.insertNth 1 (WithLp.ofLp t)

abbrev coefficientChartSource_type := {d : ℕ} → CoefficientIndex d → Set (ProjectiveCoefficients d)

/-- The projective chart where the selected coefficient is nonzero. -/
def coefficientChartSource : coefficientChartSource_type := fun i => {p | p.rep i ≠ 0}

abbrev coefficientCoordinates_type :=
  {d : ℕ} → CoefficientIndex d → ProjectiveCoefficients d → ParameterSpace (2 * d + 1)

/-- Divide by the selected coefficient and retain the other coordinates. -/
def coefficientCoordinates : coefficientCoordinates_type :=
  fun i p => WithLp.toLp 2 (fun j => p.rep (i.succAbove j) / p.rep i)

abbrev coefficientChartPoint_type :=
  {d : ℕ} → CoefficientIndex d → ParameterSpace (2 * d + 1) → ProjectiveCoefficients d

def coefficientChartPoint : coefficientChartPoint_type := fun i t =>
  Projectivization.mk ℂ (normalizedCoefficients i t) (by
    intro h
    have hi := congrFun h i
    simp [normalizedCoefficients] at hi)

abbrev rationalChartDomain_type :=
  {d : ℕ} → CoefficientIndex d → Set (ParameterSpace (2 * d + 1))

/-- The allowed chart parameters are precisely those giving an admissible pair. -/
def rationalChartDomain : rationalChartDomain_type := fun {d} i =>
  {t | IsAdmissible ((pairCoefficients d).symm (normalizedCoefficients i t))}

abbrev ratInCoefficientChart_type := {d : ℕ} → 1 ≤ d → (i : CoefficientIndex d) →
  rationalChartDomain i → Rat d

def ratInCoefficientChart : ratInCoefficientChart_type := fun {d} hd i t =>
  representedRat hd (⟨(pairCoefficients d).symm (normalizedCoefficients i t.val), t.property⟩ :
    AdmissiblePair d)

abbrev ParameterSphereHolomorphicOn_type :=
  {n : ℕ} → Set (ParameterSpace n) → (ParameterSpace n → S) → Prop

/-- In a local sphere coordinate, the map is complex Fréchet differentiable. -/
def ParameterSphereHolomorphicOn : ParameterSphereHolomorphicOn_type := fun U f =>
  IsOpen U ∧ ∀ t ∈ U, ∃ (c : D12Complex.SphereCoordinate) (V : Set _),
    IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧ Set.MapsTo f V (D12Complex.sphereCoordinate c).source ∧
      DifferentiableOn ℂ (fun s => D12Complex.sphereCoordinate c (f s)) V

abbrev IsHolomorphicMotion_type := {n : ℕ} → ParameterSpace n → ℝ → ParameterSpace n →
  (E : Set S) → (ParameterSpace n → E → S) → Prop

/-- A motion on the open Euclidean ball, with the base evaluation equal to inclusion. -/
def IsHolomorphicMotion : IsHolomorphicMotion_type := fun center radius base E h =>
  base ∈ Metric.ball center radius ∧
    (∀ t ∈ Metric.ball center radius, Function.Injective (h t)) ∧
    (∀ x : E, h base x = x.val) ∧
    (∀ x : E, ParameterSphereHolomorphicOn (Metric.ball center radius) (fun t => h t x))

def coefficientChartSource_mk_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (v : CoefficientIndex d → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv ∈ coefficientChartSource i ↔ v i ≠ 0

def coefficientCoordinates_mk_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (v : CoefficientIndex d → ℂ) (hv : v ≠ 0),
    v i ≠ 0 →
    coefficientCoordinates i (Projectivization.mk ℂ v hv) =
      WithLp.toLp 2 (fun j => v (i.succAbove j) / v i)

def coefficientChartPoint_left_inv_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (p : ProjectiveCoefficients d),
    p ∈ coefficientChartSource i → coefficientChartPoint i (coefficientCoordinates i p) = p

def coefficientChartPoint_right_inv_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (t : ParameterSpace (2 * d + 1)),
    coefficientCoordinates i (coefficientChartPoint i t) = t

def coefficientChartPoint_mem_source_type : Prop :=
  ∀ {d : ℕ} (i : CoefficientIndex d) (t : ParameterSpace (2 * d + 1)),
    coefficientChartPoint i t ∈ coefficientChartSource i

end YeChenII.ClParamdefsSpec
