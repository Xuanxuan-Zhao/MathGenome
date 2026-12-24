import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk

noncomputable section

namespace YeChenII.QuarterSpec

open DiskSpec

/-- The second Taylor coefficient of a normalized univalent function. -/
def secondCoefficient_bound_type : Prop :=
  ∀ f : ℂ → ℂ, UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2

/-- Every finite value omitted by a normalized univalent function has modulus at least one quarter. -/
def omittedValue_bound_type : Prop :=
  ∀ f : ℂ → ℂ, UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    ∀ c : ℂ, c ∉ f '' unitDisk → 1 / 4 ≤ ‖c‖

/-- Koebe's quarter theorem in a Euclidean disk. -/
def quarter_type : Prop :=
  ∀ (F : ℂ → ℂ) (z : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk z R) F →
    disk (F z) (R * ‖deriv F z‖ / 4) ⊆ F '' disk z R

end YeChenII.QuarterSpec
