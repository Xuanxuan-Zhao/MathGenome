import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRadiusDef

open Filter
open scoped Topology

noncomputable section

namespace YeChenII.RtShiftSpec

open DiskSpec (disk finiteChart sphereFinite sphereInfty)
open CoefficientSpec (SphereCoefficient SphereRegularPatch)
open DegreeDefsSpec (criticalSet)
open FieldsSpec (NormalizedJuliaField)
open LimitSpec (ScaleIsBigO TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat ratIterate)
open RtRadiusDefSpec (iterateUnivalenceRadius)

abbrev smallReturnAffineChart_type := ℂ → ℂ → ℂ → ℂ

/-- The affine chart `B(u) = x + ℓ * u` before inclusion in the sphere. -/
def smallReturnAffineChart : smallReturnAffineChart_type := fun x ℓ u => x + ℓ * u

abbrev smallReturnAffineDomain_type := {d : ℕ} → Rat d → ℕ → ℂ → ℂ → Set ℂ

/-- The inputs on which the affine conjugate is defined, including finiteness
of the image of the iterate in the chosen affine coordinate. -/
def smallReturnAffineDomain : smallReturnAffineDomain_type := fun f h x ℓ =>
  {u | ℓ ≠ 0 ∧ ratIterate f h (sphereFinite (smallReturnAffineChart x ℓ u)) ∈ finiteChart.source}

abbrev smallReturnAffineConjugate_type := {d : ℕ} → Rat d → ℕ → ℂ → ℂ → ℂ → ℂ

/-- The expression for `B⁻¹ ∘ f^[h] ∘ B` on `smallReturnAffineDomain`. -/
def smallReturnAffineConjugate : smallReturnAffineConjugate_type := fun f h x ℓ u =>
  (finiteChart (ratIterate f h (sphereFinite (smallReturnAffineChart x ℓ u))) - x) / ℓ

abbrev SmallReturnShift_type :=
  {d : ℕ} → Filter ℕ → Rat d → (ℕ → ℂ) → (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℝ) → ℂ → Prop

/-- The bounded centers, shrinking affine scales, and positive times of (8.2).
The displacement divided by the positive step size tends to a fixed unit
direction uniformly on each plane compact, where all values are eventually finite. -/
def SmallReturnShift : SmallReturnShift_type := fun l f x ℓ h η v =>
  ScaleIsBigO l x (fun _ => 1) ∧
  (∀ n, 0 < ‖ℓ n‖) ∧ Tendsto (fun n => ‖ℓ n‖) l (𝓝 0) ∧
  (∀ n, 0 < h n) ∧ (∀ n, 0 < η n) ∧ Tendsto η l (𝓝 0) ∧ ‖v‖ = 1 ∧
  TendstoLocallyUniformlyOn l dist
    (fun n => smallReturnAffineDomain f (h n) (x n) (ℓ n))
    (fun n u => (smallReturnAffineConjugate f (h n) (x n) (ℓ n) u - u) / (η n : ℂ))
    Set.univ (fun _ => v)

abbrev SmallReturnHypotheses_type :=
  {d : ℕ} → Filter ℕ → Rat d → SphereCoefficient Set.univ →
    (ℕ → ℂ) → (ℕ → ℂ) → (ℕ → ℕ) → (ℕ → ℝ) → ℂ → Prop

/-- The small-shift setup for a fixed map in critical-infinity coordinates,
with a normalized Julia field and a fixed regular patch containing zero. -/
def SmallReturnHypotheses : SmallReturnHypotheses_type := fun {d} l f μ x ℓ h η v =>
  (∃ hd : 2 ≤ d, NormalizedJuliaField hd f μ) ∧
  sphereInfty ∈ criticalSet Set.univ f.val ∧
  SmallReturnShift l f x ℓ h η v ∧
  ∃ D : Set ℂ, 0 ∈ D ∧
    SphereRegularPatch l (fun _ => Set.univ)
      (fun n => sphereFinite ∘ smallReturnAffineChart (x n) (ℓ n)) μ D

abbrev SmallReturnSeparation_type :=
  {d : ℕ} → Filter ℕ → Rat d → (ℕ → ℂ) → (ℕ → ℂ) → (ℕ → ℕ) → Prop

/-- For each fixed positive radius in `B` coordinates, all earlier positive
iterates of the center eventually avoid the disk. At time `h n = 1` the
condition on earlier iterates is vacuous. -/
def SmallReturnSeparation : SmallReturnSeparation_type := fun l f x ℓ h =>
  ∀ M : ℝ, 0 < M → ∀ᶠ n in l, ∀ j : ℕ, 0 < j → j < h n →
    ratIterate f j (sphereFinite (x n)) ∉ sphereFinite '' disk (x n) (M * ‖ℓ n‖)

abbrev largestDiskReturn_type :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ), 2 ≤ d →
    sphereInfty ∈ criticalSet Set.univ f.val → 1 ≤ h → ℂ → ℂ → ℂ

/-- The affine conjugate `H` at scale `ρ_h(x)`, on the finite-value
domain of the corresponding chart. -/
def largestDiskReturn : largestDiskReturn_type := fun f h hd hinfty hh x =>
  smallReturnAffineConjugate f h x (iterateUnivalenceRadius f h hd hinfty hh x : ℂ)

end YeChenII.RtShiftSpec
