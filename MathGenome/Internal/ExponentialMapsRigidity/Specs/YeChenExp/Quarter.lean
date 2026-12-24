import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

noncomputable section

namespace Specs.YeChenExp.Quarter

open Set
open Base (disk unitDisk UnivalentOn)
open Geometry (conformalRadius)

/-- The second Taylor coefficient of a normalized univalent disk map. -/
def second_coefficient_bound_type : Prop :=
  ∀ f : ℂ → ℂ, UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    ‖deriv (deriv f) 0 / 2‖ ≤ 2

/-- Every value omitted by a normalized univalent disk map has modulus at least one quarter. -/
def omitted_value_bound_type : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ), UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    c ∉ f '' unitDisk → (1 : ℝ) / 4 ≤ ‖c‖

/-- Koebe's quarter theorem in arbitrary Euclidean disk coordinates. -/
def quarter_type : Prop :=
  ∀ (F : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk z R) F →
    disk (F z) (R * ‖deriv F z‖ / 4) ⊆ F '' disk z R

/-- Conformal radius compared to Euclidean distance to the boundary. -/
def conformalRadius_boundary_bounds_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ → x ∈ U →
    Metric.infDist x (frontier U) ≤ conformalRadius U x ∧
      conformalRadius U x ≤ 4 * Metric.infDist x (frontier U)

end Specs.YeChenExp.Quarter
