import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.EssSup

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace IndexGeometry.GEO12.WeakCylinders

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Point (n : ℕ) := ℝ × Space n
abbrev Scalar (n : ℕ) := Point n → ℝ
abbrev Field (n : ℕ) := Point n → Space n
abbrev Diffusion (n : ℕ) := Point n → Space n →L[ℝ] Space n

variable {n : ℕ}

def Q (R : ℝ) (z : Point n) : Set (Point n) :=
  Ioo (z.1 - R ^ 2) z.1 ×ˢ Metric.ball z.2 R

def measureOn (U : Set (Point n)) : Measure (Point n) :=
  ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict U

/-- For essentially bounded scalar functions on cylinders of positive radius. -/
def oscillation (U : Set (Point n)) (w : Scalar n) : ℝ :=
  essSup w (measureOn U) - essInf w (measureOn U)

def Test (U : Set (Point n)) (φ : Scalar n) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- L² in time with spatial H¹ norm, evaluated on a region using the
supplied spatial gradient. -/
def energyNorm (K : Set (Point n)) (w : Scalar n) (g : Field n) : ℝ≥0∞ :=
  (eLpNorm w 2 (measureOn K) ^ 2 + eLpNorm g 2 (measureOn K) ^ 2) ^ (1/2 : ℝ)

/-- Local L²(ds; H¹(dx)) on an open set. Test the spatial weak derivative
in every constant spatial direction, with no time regularity imposed. -/
def LocalEnergy (U : Set (Point n)) (w : Scalar n) (g : Field n) : Prop :=
  AEStronglyMeasurable w (measureOn U) ∧ AEStronglyMeasurable g (measureOn U) ∧
  (∀ K ⊆ U, IsCompact K → energyNorm K w g < ⊤) ∧
  ∀ φ, Test U φ → ∀ v : Space n,
    (∫ z, ⟪g z, v⟫_ℝ * φ z ∂measureOn U) =
      -(∫ z, w z * fderiv ℝ φ z (0, v) ∂measureOn U)

def Coefficients (U : Set (Point n)) (lam upper drift : ℝ)
    (A : Diffusion n) (B : Field n) : Prop :=
  0 < lam ∧ lam ≤ upper ∧ 0 ≤ drift ∧
  AEStronglyMeasurable A (measureOn U) ∧ AEStronglyMeasurable B (measureOn U) ∧
  ∀ᵐ z ∂measureOn U, ‖B z‖ ≤ drift ∧
    (∀ v u, ⟪A z v, u⟫_ℝ = ⟪v, A z u⟫_ℝ) ∧
    ∀ v, lam * ‖v‖ ^ 2 ≤ ⟪A z v, v⟫_ℝ ∧ ⟪A z v, v⟫_ℝ ≤ upper * ‖v‖ ^ 2

def Forcing (U : Set (Point n)) (F : ℝ) (f : Scalar n) : Prop :=
  0 ≤ F ∧ AEStronglyMeasurable f (measureOn U) ∧ ∀ᵐ z ∂measureOn U, |f z| ≤ F

/-- Pair w_s - div(A g) - B · g - f with φ. -/
def residual (U : Set (Point n)) (A : Diffusion n) (B : Field n)
    (f w : Scalar n) (g : Field n) (φ : Scalar n) : ℝ :=
  ∫ z, -w z * fderiv ℝ φ z (1, 0) + fderiv ℝ φ z (0, A z (g z)) -
    (⟪B z, g z⟫_ℝ + f z) * φ z ∂measureOn U

def WeakSolution (U : Set (Point n)) (lam upper drift F : ℝ)
    (A : Diffusion n) (B : Field n) (f w : Scalar n) : Prop :=
  Coefficients U lam upper drift A B ∧ Forcing U F f ∧ MemLp w ∞ (measureOn U) ∧
  ∃ g, LocalEnergy U w g ∧ ∀ φ, Test U φ → residual U A B f w g φ = 0

/-- Homogeneous inequality, also allowing locally finite energy subsolutions
without a global pointwise upper bound. -/
def Subsolution (U : Set (Point n)) (lam upper drift : ℝ)
    (A : Diffusion n) (B : Field n) (w : Scalar n) : Prop :=
  Coefficients U lam upper drift A B ∧
  ∃ g, LocalEnergy U w g ∧ ∀ φ, Test U φ → (∀ z, 0 ≤ φ z) →
    residual U A B 0 w g φ ≤ 0

end IndexGeometry.GEO12.WeakCylinders

namespace Specs.IndexGeometry.GEO12.WeakCylinders
open _root_.IndexGeometry.GEO12.WeakCylinders
def QType := {n : ℕ} → ℝ → Point n → Set (Point n)
def QValue := @_root_.IndexGeometry.GEO12.WeakCylinders.Q
def measureOnType := {n : ℕ} → Set (Point n) → Measure (Point n)
def measureOnValue := @_root_.IndexGeometry.GEO12.WeakCylinders.measureOn
def oscillationType := {n : ℕ} → Set (Point n) → Scalar n → ℝ
def oscillationValue := @_root_.IndexGeometry.GEO12.WeakCylinders.oscillation
def TestType := {n : ℕ} → Set (Point n) → Scalar n → Prop
def TestValue := @_root_.IndexGeometry.GEO12.WeakCylinders.Test
def energyNormType := {n : ℕ} → Set (Point n) → Scalar n → Field n → ℝ≥0∞
def energyNormValue := @_root_.IndexGeometry.GEO12.WeakCylinders.energyNorm
def LocalEnergyType := {n : ℕ} → Set (Point n) → Scalar n → Field n → Prop
def LocalEnergyValue := @_root_.IndexGeometry.GEO12.WeakCylinders.LocalEnergy
def CoefficientsType := {n : ℕ} → Set (Point n) → ℝ → ℝ → ℝ → Diffusion n → Field n → Prop
def CoefficientsValue := @_root_.IndexGeometry.GEO12.WeakCylinders.Coefficients
def ForcingType := {n : ℕ} → Set (Point n) → ℝ → Scalar n → Prop
def ForcingValue := @_root_.IndexGeometry.GEO12.WeakCylinders.Forcing
def residualType := {n : ℕ} → Set (Point n) → Diffusion n → Field n → Scalar n → Scalar n → Field n → Scalar n → ℝ
def residualValue := @_root_.IndexGeometry.GEO12.WeakCylinders.residual
def WeakSolutionType := {n : ℕ} → Set (Point n) → ℝ → ℝ → ℝ → ℝ → Diffusion n → Field n → Scalar n → Scalar n → Prop
def WeakSolutionValue := @_root_.IndexGeometry.GEO12.WeakCylinders.WeakSolution
def SubsolutionType := {n : ℕ} → Set (Point n) → ℝ → ℝ → ℝ → Diffusion n → Field n → Scalar n → Prop
def SubsolutionValue := @_root_.IndexGeometry.GEO12.WeakCylinders.Subsolution
end Specs.IndexGeometry.GEO12.WeakCylinders
