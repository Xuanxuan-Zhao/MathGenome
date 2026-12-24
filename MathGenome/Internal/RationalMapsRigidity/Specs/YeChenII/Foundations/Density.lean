import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Null
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace YeChenII.DensitySpec

open DiskSpec (disk planeArea)
open GermSpec (Model ConformalChartAt)
open ChangeSpec (area)

/-- Uniform mean oscillation over disks whose centers have bounded displacement
relative to their radii. Taking the center equal to the point gives the usual
Lebesgue point condition. -/
def LebesguePoint (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (y : ℂ) (r : ℝ), 0 < r → r < δ → dist x y ≤ K * r →
      (∫ z in disk y r, ‖f z - f x‖ ∂planeArea) / (Real.pi * r ^ 2) < ε

def LebesguePoint_type := (ℂ → ℂ) → ℂ → Prop

def plane_lebesgue_points_type : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ}, IsOpen U → LocallyIntegrableOn f U planeArea →
    ∀ᵐ x ∂planeArea.restrict U, LebesguePoint f x

/-- A locally integrable coefficient expressed in a conformal coordinate has
Lebesgue points at area-almost every physical point in that coordinate patch. -/
def chart_lebesgue_points_type : Prop :=
  ∀ {M : Model} (e : OpenPartialHomeomorph M.Point ℂ) {U : Set ℂ} {f : ℂ → ℂ},
    (∀ x ∈ e.source, ConformalChartAt (M := M) e x) →
    IsOpen U → U ⊆ e.target → LocallyIntegrableOn f U planeArea →
    ∀ᵐ x ∂(area M).restrict (e.source ∩ e ⁻¹' U), LebesguePoint f (e x)

/-- Area bound for the strict superlevel set of centered Euclidean disk averages. -/
def centered_maximal_weak11_type : Prop :=
  ∀ {u : ℂ → ℝ}, Integrable u planeArea → (∀ᵐ z ∂planeArea, 0 ≤ u z) →
    ∀ t : ℝ, 0 < t →
      planeArea {x | ∃ r : ℝ, 0 < r ∧
        t < (∫ z in disk x r, u z ∂planeArea) / (Real.pi * r ^ 2)} ≤
        25 * ENNReal.ofReal (∫ z, u z ∂planeArea) / ENNReal.ofReal t

end YeChenII.DensitySpec
