import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.HiShrinkInverseSpec

open DiskSpec RatdefsSpec DegreeDefsSpec DynSpec LimitSpec

def inverseData {d : ℕ} (f : Rat d) (p : S) (B s : ℝ) (L : ℕ) (I : S → S) : Prop :=
  0 < s ∧ 1 ≤ L ∧ SphereUnivalentOn (sphericalDisk p (s / B)) I ∧
    EqOn (ratIterate f L ∘ I) id (sphericalDisk p (s / B))

/-- Shrinkage of the branches on compact subsets in the input scale, and
vanishing of their derivative scales. -/
def inverseBranchesShrink_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (p : S) (B : ℝ), 2 ≤ d → 8 ≤ B →
    p ∈ criticalSet univ f.val → p ∈ juliaSet f →
    ∀ (u : FreeUltrafilter) (s : ℕ → ℝ) (L : ℕ → ℕ) (I : ℕ → S → S),
    Tendsto s (freeFilter u) (𝓝 0) →
    (∀ᶠ n in freeFilter u, inverseData f p B (s n) (L n) (I n)) →
    ∀ (c : SphereCoordinate) (v : UnitPhase), p ∈ (sphereCoordinate c).source →
    (∀ᶠ n in freeFilter u, I n p ∈ juliaSet f ∧ 0 < s n * sphereSphericalDeriv (I n) p) ∧
    Tendsto (fun n => s n * sphereSphericalDeriv (I n) p) (freeFilter u) (𝓝 0) ∧
    ∃ q ∈ juliaSet f,
      TendstoLocallyUniformlyOn (freeFilter u) sphericalDist
        (fun _ => disk 0 (1 / B)) (fun n => I n ∘ A c v p (s n))
        (disk 0 (1 / B)) (fun _ => q)

/-- The inverse branch in derivative-normalized physical charts, with the
output chart inverted on its image. The chart and phase at the output are
fixed near the limiting center. -/
def inverseBranchesNormalize_type : Prop :=
  ∀ B : ℝ, 8 ≤ B → ∃ θ : ℝ, 0 < θ ∧ θ < 1 / B ∧
    ∀ {d : ℕ} (f : Rat d) (p : S), 2 ≤ d →
    p ∈ criticalSet univ f.val → p ∈ juliaSet f →
    ∀ (u : FreeUltrafilter) (s : ℕ → ℝ) (L : ℕ → ℕ) (I : ℕ → S → S),
    Tendsto s (freeFilter u) (𝓝 0) →
    (∀ᶠ n in freeFilter u, inverseData f p B (s n) (L n) (I n)) →
    ∀ (c : SphereCoordinate) (v : UnitPhase), p ∈ (sphereCoordinate c).source →
    ∃ q ∈ juliaSet f, Tendsto (fun n => I n p) (freeFilter u) (𝓝 q) ∧
    ∀ (c' : SphereCoordinate) (v' : UnitPhase), q ∈ (sphereCoordinate c').source →
    let T := fun n => A c' v' (I n p) (s n * sphereSphericalDeriv (I n) p)
    let F := fun n => I n ∘ A c v p (s n)
    let G := fun n => chartInverse univ (T n) ∘ F n
    (∀ᶠ n in freeFilter u, I n p ∈ (sphereCoordinate c').source ∧
      MapsTo (F n) (disk 0 θ) (T n '' univ)) ∧
    ∃ g : ℂ → ℂ, UnivalentOn (disk 0 θ) g ∧ g 0 = 0 ∧ ‖deriv g 0‖ = 1 ∧
      CompactConvergenceSpec.HolomorphicConvergence
        (M := .plane) (N := .plane) (freeFilter u) (fun _ => disk 0 θ) G (disk 0 θ) g

end YeChenII.HiShrinkInverseSpec
