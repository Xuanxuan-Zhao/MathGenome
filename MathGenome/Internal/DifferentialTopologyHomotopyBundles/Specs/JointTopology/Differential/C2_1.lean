import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.UniversalCoefficientsCohomology
namespace JointTopology.FiniteSupport
universe u v

/-- The finite dependent product represents the finite direct sum.
The dual coordinates are characterized by the Kronecker pairing. -/
def restrictionType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) (M : Type v) [TopologicalSpace M] (A : P202Specs.LocalOrientation.Manifold n M)
    (P : Set M) [Fintype P],
    Function.Bijective (localRestrictions R P n) ∧
    (∃ D : (dualChain R R (P202Specs.RelativeSingularChains.ordinary R R
        (supportedPair M P))).homology (n : ℤ) ≃ₗ[R]
        ((x : P) → LocalGroup R M x.val n →ₗ[R] R),
      (∀ a (z : SupportedGroup R M P n),
        evaluation R R (P202Specs.RelativeSingularChains.ordinary R R (supportedPair M P))
          (n : ℤ) a z = ∑ x : P, D a x (restrictPoint R x.property n z)) ∧
      ∀ g : (x : P) → LocalGroup R M x.val n, (∀ x, IsGenerator R (g x)) →
        Function.Bijective (fun a (x : P) => D a x (g x))) ∧
    (∀ (o : P202Specs.LocalOrientation.Orientation R A), IsCompact (Set.univ : Set M) →
      ∃! z : homology R R (TopCat.of M) (n : ℤ),
        HasLocalValues R o.val Set.univ (absoluteToSupported R M n z) ∧
        HasLocalValues R o.val P (((relativeHomologyFunctor R R (n : ℤ)).map
          (supportMap (Set.subset_univ P))) (absoluteToSupported R M n z)))
end JointTopology.FiniteSupport
