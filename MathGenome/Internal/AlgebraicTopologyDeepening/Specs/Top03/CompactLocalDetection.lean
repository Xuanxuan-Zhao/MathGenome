import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactOrientation

namespace Top03Specs.CompactLocalDetection

open CategoryTheory.Limits
open P202Specs.LocalOrientation (Manifold supportedPair)
open P202Specs.RelativeSingularChains (relativeHomology)
open P202Specs.CompactOrientation (localRestrictions)

universe u

/-- Ordinary integral relative homology with support in K vanishes above
the dimension of the manifold. -/
def aboveDimension : Prop :=
  ∀ (n : ℕ) (N : Type u) [TopologicalSpace N] (_A : Manifold n N)
    (K : Set N), IsCompact K →
      ∀ j : ℤ, (n : ℤ) < j → IsZero (relativeHomology ℤ ℤ (supportedPair N K) j)

/-- A top-degree integral class is determined by its images in the local
groups under restriction to the individual points of K. -/
def localDetection : Prop :=
  ∀ (n : ℕ) (N : Type u) [TopologicalSpace N] (_A : Manifold n N)
    (K : Set N), IsCompact K → Function.Injective (localRestrictions ℤ K n)

end Top03Specs.CompactLocalDetection
