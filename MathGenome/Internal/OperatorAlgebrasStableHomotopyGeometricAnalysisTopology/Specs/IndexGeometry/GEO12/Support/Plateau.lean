import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace IndexGeometry.GEO12.Plateau

abbrev Target (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev interiorDisk := Metric.ball (0 : ℂ) 1
abbrev closedDisk := Metric.closedBall (0 : ℂ) 1

/-- The curve is the range of γ, oriented by increasing angle.
Smoothness and immersion are tested in the local angular coordinate. -/
structure JordanCurve (m : ℕ) where
  γ : Circle → Target m
  embedding : Topology.IsEmbedding γ
  smooth : ContDiff ℝ ∞ (fun t : ℝ => γ (Circle.exp t))
  regular : ∀ t : ℝ, deriv (fun s : ℝ => γ (Circle.exp s)) t ≠ 0

variable {m : ℕ}

def admissibleTrace (Γ : JordanCurve m) (f : Circle → Target m) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ Monotone θ ∧
    (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
    ∀ t, f (Circle.exp t) = Γ.γ (Circle.exp (θ t))

/-- The order-one Euclidean distributional test, with no restriction
on the trace. The derivatives are representatives modulo a.e. equality. -/
def weakPartial (e : ℂ) (u v : ℂ → Target m) : Prop :=
  MemLp v 2 (volume.restrict interiorDisk) ∧
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interiorDisk →
    (∫ z in interiorDisk, φ z • v z) =
      -(∫ z in interiorDisk, (fderiv ℝ φ z e) • u z)

/-- Ambient representatives are only used on the closed disk.
Keep both weak partials explicit for the energy and Gram determinant. -/
structure Disk (m : ℕ) where
  u : ℂ → Target m
  dx : ℂ → Target m
  dy : ℂ → Target m
  continuous : ContinuousOn u closedDisk
  squareIntegrable : MemLp u 2 (volume.restrict interiorDisk)
  partialX : weakPartial 1 u dx
  partialY : weakPartial Complex.I u dy

def admissible (Γ : JordanCurve m) (U : Disk m) : Prop :=
  admissibleTrace Γ (fun z => U.u (z : ℂ))

def energy (U : Disk m) : ℝ≥0∞ :=
  ∫⁻ z in interiorDisk, ENNReal.ofReal ((‖U.dx z‖ ^ 2 + ‖U.dy z‖ ^ 2) / 2)

def parametricArea (U : Disk m) : ℝ≥0∞ :=
  ∫⁻ z in interiorDisk, ENNReal.ofReal (Real.sqrt
    (‖U.dx z‖ ^ 2 * ‖U.dy z‖ ^ 2 - ⟪U.dx z, U.dy z⟫ ^ 2))

def weaklyConformal (U : Disk m) : Prop :=
  ∀ᵐ z ∂volume.restrict interiorDisk,
    ‖U.dx z‖ = ‖U.dy z‖ ∧ ⟪U.dx z, U.dy z⟫ = 0

/-- The new map is weakly conformal. The change of parameters itself
need not be conformal for the original flat metric. -/
def conformalReparametrization (Γ : JordanCurve m) (U V : Disk m) : Prop :=
  admissible Γ U ∧ admissible Γ V ∧ weaklyConformal V ∧
  parametricArea V = parametricArea U ∧
  ∃ h : closedDisk ≃ₜ closedDisk, ∀ z : closedDisk, V.u z = U.u (h z)

def comparisonDisk (Γ : JordanCurve m) (U : Disk m) : Prop :=
  ∃ V, conformalReparametrization Γ U V

end IndexGeometry.GEO12.Plateau

namespace Specs.IndexGeometry.GEO12.Plateau
open _root_.IndexGeometry.GEO12.Plateau
def JordanCurveType := ℕ → Type
def JordanCurveValue : JordanCurveType := @_root_.IndexGeometry.GEO12.Plateau.JordanCurve

def admissibleTraceType := {m : ℕ} → JordanCurve m → (Circle → Target m) → Prop
def admissibleTraceValue : admissibleTraceType := @_root_.IndexGeometry.GEO12.Plateau.admissibleTrace

def weakPartialType := {m : ℕ} → ℂ → (ℂ → Target m) → (ℂ → Target m) → Prop
def weakPartialValue : weakPartialType := @_root_.IndexGeometry.GEO12.Plateau.weakPartial

def DiskType := ℕ → Type
def DiskValue : DiskType := @_root_.IndexGeometry.GEO12.Plateau.Disk

def admissibleType := {m : ℕ} → JordanCurve m → Disk m → Prop
def admissibleValue : admissibleType := @_root_.IndexGeometry.GEO12.Plateau.admissible

def energyType := {m : ℕ} → Disk m → ℝ≥0∞
def energyValue : energyType := @_root_.IndexGeometry.GEO12.Plateau.energy

def parametricAreaType := {m : ℕ} → Disk m → ℝ≥0∞
def parametricAreaValue : parametricAreaType := @_root_.IndexGeometry.GEO12.Plateau.parametricArea

def weaklyConformalType := {m : ℕ} → Disk m → Prop
def weaklyConformalValue : weaklyConformalType := @_root_.IndexGeometry.GEO12.Plateau.weaklyConformal

def conformalReparametrizationType := {m : ℕ} → JordanCurve m → Disk m → Disk m → Prop
def conformalReparametrizationValue : conformalReparametrizationType := @_root_.IndexGeometry.GEO12.Plateau.conformalReparametrization

def comparisonDiskType := {m : ℕ} → JordanCurve m → Disk m → Prop
def comparisonDiskValue : comparisonDiskType := @_root_.IndexGeometry.GEO12.Plateau.comparisonDisk

end Specs.IndexGeometry.GEO12.Plateau
