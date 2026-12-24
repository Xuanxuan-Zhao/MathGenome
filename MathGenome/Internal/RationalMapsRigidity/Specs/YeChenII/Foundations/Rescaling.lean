import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence

open Set Filter
open scoped Topology
open D12Complex.Mobius (Coefficients Regular mobiusMap)

namespace YeChenII.RescalingSpec

open DiskSpec RatdefsSpec DynSpec CompactConvergenceSpec

/-- Weighted-maximizer rescaling at a Julia point in a fixed Möbius coordinate.
The derivatives of both the iterates in this coordinate and the rescaled maps
use Euclidean source length and spherical target length. -/
def juliaRescaling_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ (M : Coefficients), Regular M → ∀ a : ℂ,
      mobiusMap M (sphereFinite a) ∈ juliaSet f →
    ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
    ∃ (k : ℕ → ℕ) (z : ℕ → ℂ) (t : ℕ → ℝ)
      (σ : ℕ → ℕ) (g : ℂ → S),
      let T := fun n w => ratIterate f (k n) (mobiusMap M (sphereFinite w))
      let H := fun n w => T n (z n + (t n : ℂ) * w)
      let m := fun n => (r n - ‖z n - a‖) * planeSphericalDeriv (T n) (z n)
      (∀ n, z n ∈ Metric.ball a (r n) ∧
        IsMaxOn (fun w => (r n - ‖w - a‖) * planeSphericalDeriv (T n) w)
          (Metric.closedBall a (r n)) (z n) ∧
        0 < t n ∧ t n = (planeSphericalDeriv (T n) (z n))⁻¹) ∧
      Tendsto m atTop atTop ∧ Tendsto z atTop (𝓝 a) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, planeSphericalDeriv (H n) 0 = 1) ∧
      (∀ K : Set ℂ, IsCompact K →
        ∀ᶠ n in atTop, ∀ w ∈ K, planeSphericalDeriv (H n) w ≤ 2) ∧
      StrictMono σ ∧
      HolomorphicConvergence (M := .plane) (N := .sphere) atTop
        (fun _ => univ) (H ∘ σ) univ g ∧
      PlaneSphereHolomorphicOn univ g ∧ planeSphericalDeriv g 0 = 1 ∧
      (¬ ∃ c : S, g = fun _ => c)

end YeChenII.RescalingSpec
