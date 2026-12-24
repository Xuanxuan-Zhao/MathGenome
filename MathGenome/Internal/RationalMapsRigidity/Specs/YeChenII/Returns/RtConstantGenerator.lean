import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.GenCompact
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

noncomputable section

open Set Filter Metric
open scoped Topology

namespace YeChenII.RtConstantGeneratorSpec

open DiskSpec RatdefsSpec FieldsSpec DegreeDefsSpec CoefficientSpec LagSpec LimitSpec

/-- In the period-one coordinates at either height, the displacement of the
designated positive return has a subsequential constant unit limit after
normalization by its maximum on the closed unit disk. -/
def rtConstantGenerator_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ →
    sphereInfty ∈ criticalSet univ f.val →
    ∀ (p : ℕ → ℕ), (∀ n, 1 ≤ p n) →
    ∀ (R : ℕ → ℝ) (Z W : ℕ → ℂ → ℂ) (ν : ℂ), ν ≠ 0 →
    Tendsto R atTop atTop →
    let U := fun n => ball (0 : ℂ) (R n)
    let Y := fun n z => sphereFinite (Z n z)
    (∀ᶠ n in atTop, UnivalentOn (U n) (Z n)) →
    CoefficientTendstoLocallyL1 atTop U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => ν) →
    NearDiagonalSeparation atTop f U Y p →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧
      ratIterate f (p n) (Y n z) = Y n (z + W n z)) →
    TendstoLocallyUniformlyOn atTop dist U W univ (fun _ => 0) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in atTop, ∀ z ∈ K, W n (z + 1) = W n z) →
    ∃ (θ : ℕ → ℝ) (φ : ℕ → ℕ) (v : ℂ),
      (∀ n, 0 < θ n) ∧ Tendsto θ atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,
        IsGreatest ((fun z => ‖W n z‖) '' closedBall (0 : ℂ) 1) (θ n)) ∧
      StrictMono φ ∧ ‖v‖ = 1 ∧
      TendstoLocallyUniformlyOn atTop dist (fun n => U (φ n))
        (fun n z => W (φ n) z / (θ (φ n) : ℂ)) univ (fun _ => v)

/-- The constant normalized generator in the prescribed free ultrafilter. -/
def rtConstantGeneratorAlong_type : Prop :=
  ∀ u : FreeUltrafilter, let l := freeFilter u;
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ →
    sphereInfty ∈ criticalSet univ f.val →
    ∀ (p : ℕ → ℕ), (∀ n, 1 ≤ p n) →
    ∀ (R : ℕ → ℝ) (Z W : ℕ → ℂ → ℂ) (ν : ℂ), ν ≠ 0 →
    Tendsto R l atTop →
    let U := fun n => ball (0 : ℂ) (R n)
    let Y := fun n z => sphereFinite (Z n z)
    (∀ᶠ n in l, UnivalentOn (U n) (Z n)) →
    CoefficientTendstoLocallyL1 l U (fun n => planeSphereBeltramiPull (Y n) μ)
      univ (fun _ => ν) →
    NearDiagonalSeparation l f U Y p →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K,
      z ∈ U n ∧ z + W n z ∈ U n ∧
      ratIterate f (p n) (Y n z) = Y n (z + W n z)) →
    TendstoLocallyUniformlyOn l dist U W univ (fun _ => 0) →
    (∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, ∀ z ∈ K, W n (z + 1) = W n z) →
    ∃ (θ : ℕ → ℝ) (v : ℂ),
      (∀ n, 0 < θ n) ∧ Tendsto θ l (𝓝 0) ∧
      (∀ᶠ n in l,
        IsGreatest ((fun z => ‖W n z‖) '' closedBall (0 : ℂ) 1) (θ n)) ∧
      ‖v‖ = 1 ∧
      TendstoLocallyUniformlyOn l dist U
        (fun n z => W n z / (θ n : ℂ)) univ (fun _ => v)

end YeChenII.RtConstantGeneratorSpec
