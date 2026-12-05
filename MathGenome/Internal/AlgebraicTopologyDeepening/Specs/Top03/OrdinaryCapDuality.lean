import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CapCochain
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactOrientation
import Mathlib.Algebra.Homology.QuasiIso

/-! Ordinary integral cap duality for closed manifolds. -/

open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation (Manifold Orientation)
open P202Specs.CompactOrientation (HasLocalValues absoluteToSupported)
open Top03Specs.CapCochain (ChainsOf capCochainMap)

namespace Top03Specs.OrdinaryCapDuality

universe u

/-- Cap by any cycle with the prescribed local orientation values is a
quasi-isomorphism to the signed complementary grading of singular chains.
The manifold can be disconnected, and the assertion is in all integer degrees. -/
def capCochainMap_quasiIso_type : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M]
    (A : Manifold n M) (o : Orientation ℤ A),
    IsCompact (Set.univ : Set M) →
    ∀ z : (ChainsOf (TopCat.of M)).cycles (n : ℤ),
      HasLocalValues ℤ o.val Set.univ
        (absoluteToSupported ℤ M n ((ChainsOf (TopCat.of M)).homologyπ (n : ℤ) z)) →
      QuasiIso (capCochainMap (TopCat.of M) (n : ℤ) z)

end Top03Specs.OrdinaryCapDuality
