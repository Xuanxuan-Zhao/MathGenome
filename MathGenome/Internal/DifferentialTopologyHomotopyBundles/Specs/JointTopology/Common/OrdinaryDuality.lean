import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DCup
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.CohomologyPairs P202Specs.CupProduct
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.UniversalCoefficientsCohomology (evaluation)
namespace JointTopology.OrdinaryDualitySpec
universe u w

def dualityType : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (M : Type w) [TopologicalSpace M]
    (A : P202Specs.LocalOrientation.Manifold n M) (o : P202Specs.LocalOrientation.Orientation R A),
    IsCompact (Set.univ : Set M) →
    ∀ μ : P202Specs.SingularChains.homology R R (TopCat.of M) n,
    HasLocalValues R o.val Set.univ (absoluteToSupported R M n μ) →
    ∃ D : ∀ p : ℤ, ordinaryCohomology R R (TopCat.of M) p ≃ₗ[R]
        P202Specs.SingularChains.homology R R (TopCat.of M) ((n : ℤ)-p),
    ∀ (p : ℕ) (a : (ordinaryCochains R R (TopCat.of M)).cycles (p : ℤ))
      (z : (ordinaryComplex R R (TopCat.of M)).cycles (n : ℤ)),
      (ordinaryComplex R R (TopCat.of M)).homologyπ _ z = μ →
      ∃ c : (ordinaryComplex R R (TopCat.of M)).cycles ((n : ℤ)-p),
        (ordinaryComplex R R (TopCat.of M)).iCycles _ c =
          P202Specs.CapProducts.cap R (TopCat.of M) p n (cocycleValue R (TopCat.of M) p a)
            ((ordinaryComplex R R (TopCat.of M)).iCycles _ z) ∧
        D p ((ordinaryCochains R R (TopCat.of M)).homologyπ _ a) =
          (ordinaryComplex R R (TopCat.of M)).homologyπ _ c

def pairingType : Prop :=
  ∀ (p k : ℕ) (M : Type w) [TopologicalSpace M]
    (A : P202Specs.LocalOrientation.Manifold (p+k) M)
    (o : P202Specs.LocalOrientation.Orientation ℚ A),
    IsCompact (Set.univ : Set M) →
    ∀ μ : P202Specs.SingularChains.homology ℚ ℚ (TopCat.of M) ((p+k : ℕ) : ℤ),
    HasLocalValues ℚ o.val Set.univ (absoluteToSupported ℚ M (p+k) μ) →
    FiniteDimensional ℚ (P202Specs.SingularChains.homology ℚ ℚ (TopCat.of M) (k : ℤ)) →
    ∀ B : CohomologyRing ℚ (TopCat.of M),
    ∃ e : H ℚ (TopCat.of M) p ≃ₗ[ℚ] Module.Dual ℚ (H ℚ (TopCat.of M) k),
    ∀ a b, e a b = evaluation ℚ ℚ (ordinaryComplex ℚ ℚ (TopCat.of M))
      ((p+k : ℕ) : ℤ) (B.product p k a b) μ

end JointTopology.OrdinaryDualitySpec
