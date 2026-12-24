import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Mollify

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

noncomputable section

namespace YeChenII.CauchyKernelSpec

open DiskSpec QcSpec

abbrev kernel_type := ℂ → ℂ

/-- The plane Cauchy kernel, with value zero at its null singular point. -/
def kernel : kernel_type := fun z => 1 / ((Real.pi : ℂ) * z)

abbrev transform_type := (ℂ → ℂ) → ℂ → ℂ

/-- Convolution with the plane Cauchy kernel using Euclidean area. -/
def transform : transform_type := fun u z => ∫ w, kernel (z - w) * u w ∂planeArea

def locally_integrable : Prop := LocallyIntegrable kernel planeArea

def integral_norm_ball : Prop :=
  ∀ r : ℝ, 0 ≤ r → (∫ z in Metric.ball (0 : ℂ) r, ‖kernel z‖ ∂planeArea) = 2 * r

/-- The bilinear distributional derivative of the kernel acts by evaluation at zero. -/
def dbar_kernel : Prop :=
  ∀ φ : PlaneTest (⊤ : Opens ℂ) ℂ,
    -(∫ z, kernel z * planeDbar φ z ∂planeArea) = φ 0

def smooth_transform : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ContDiff ℝ ∞ (transform u) ∧ planeDbar (transform u) = u

/-- Decay estimates outside a disk containing the support. -/
def smooth_transform_decay : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    ∃ R > 0, ∃ C ≥ 0, ∀ z : ℂ, R < ‖z‖ →
      ‖transform u z‖ ≤ C / ‖z‖ ∧ ‖planeDz (transform u) z‖ ≤ C / ‖z‖ ^ 2

/-- Local square integrability and the common-support continuity bound. The
truncation disk of radius `R + S` contains every difference of the two disks. -/
def local_L2_bound : Prop :=
  ∀ (R S : ℝ), 0 < R → 0 < S → ∀ u : ℂ → ℂ, MemLp u 2 planeArea →
    (∀ᵐ w ∂planeArea, w ∉ Metric.closedBall (0 : ℂ) S → u w = 0) →
    MemLp (transform u) 2 (planeArea.restrict (Metric.ball 0 R)) ∧
    eLpNorm (transform u) 2 (planeArea.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal (2 * (R + S)) * eLpNorm u 2 planeArea

/-- The local Lipschitz estimate for two inputs supported almost everywhere in a common disk. -/
def local_L2_continuity : Prop :=
  ∀ (R S : ℝ), 0 < R → 0 < S → ∀ u v : ℂ → ℂ, MemLp u 2 planeArea → MemLp v 2 planeArea →
    (∀ᵐ w ∂planeArea, w ∉ Metric.closedBall (0 : ℂ) S → u w = 0) →
    (∀ᵐ w ∂planeArea, w ∉ Metric.closedBall (0 : ℂ) S → v w = 0) →
    eLpNorm (transform u - transform v) 2 (planeArea.restrict (Metric.ball 0 R)) ≤
      ENNReal.ofReal (2 * (R + S)) * eLpNorm (u - v) 2 planeArea

/-- The derivatives used in the plane Fourier multiplier argument are square integrable. -/
def smooth_transform_derivatives_L2 : Prop :=
  ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → HasCompactSupport u →
    MemLp (planeDz (transform u)) 2 planeArea ∧ MemLp (planeDbar (transform u)) 2 planeArea

end YeChenII.CauchyKernelSpec
