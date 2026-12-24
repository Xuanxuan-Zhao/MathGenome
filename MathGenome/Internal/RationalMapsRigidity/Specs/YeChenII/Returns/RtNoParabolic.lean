import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtLargest
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Cycles

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtNoParabolicSpec

open DiskSpec (sphereFinite sphereInfty unitDisk)
open CoefficientSpec (SphereCoefficient)
open DegreeDefsSpec (criticalSet)
open FieldsSpec (NormalizedJuliaField)
open KoebeSpec (NormalizedUnivalent)
open LimitSpec (TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat ratIterate)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open RtShiftSpec (SmallReturnShift largestDiskReturn smallReturnAffineChart smallReturnAffineDomain)
open CyclesSpec (returnMultiplier)

/-- The multiplier test along the same filter as the compact limits. -/
def nearCenterMultipliersProp (l : Filter ℕ) : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (hi : sphereInfty ∈ criticalSet univ f.val)
    (μ : SphereCoefficient univ) (x ℓ : ℕ → ℂ) (h : ℕ → ℕ)
    (η : ℕ → ℝ) (v : ℂ) (hh : ∀ n, 1 ≤ h n),
    NormalizedJuliaField hd f μ →
    SmallReturnShift l f x ℓ h η v →
    (∃ D : Set ℂ, 0 ∈ D ∧
      CoefficientSpec.SphereRegularPatch l (fun _ => univ)
        (fun n => sphereFinite ∘ smallReturnAffineChart (x n) (ℓ n)) μ D) →
    let R := fun n => iterateUnivalenceRadius f (h n) hd hi (hh n) (x n)
    let H := fun n => largestDiskReturn f (h n) hd hi (hh n) (x n)
    ∀ (g : ℂ → ℂ), NormalizedUnivalent g →
      TendstoLocallyUniformlyOn l dist
        (fun n => smallReturnAffineDomain f (h n) (x n) (R n : ℂ)) H unitDisk g →
      ∀ α : ℕ → ℝ, (∀ n, 0 < α n) → Tendsto α l (𝓝 0) →
        ∀ᶠ n in l, ∀ a : ℂ, ‖a - x n‖ ≤ α n * R n →
          ratIterate f (h n) (sphereFinite a) = sphereFinite a →
          1 ≤ ‖returnMultiplier f (sphereFinite a) (h n)‖ ∧
            returnMultiplier f (sphereFinite a) (h n) ≠ 1

def nearCenterMultipliersAlong_type : Prop :=
  ∀ l : Filter ℕ, nearCenterMultipliersProp l

/-- The ordinary-sequence multiplier test. -/
def nearCenterMultipliers_type : Prop :=
  nearCenterMultipliersProp atTop

end YeChenII.RtNoParabolicSpec
