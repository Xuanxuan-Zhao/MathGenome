import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.CellularChains

open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CellularChains
namespace JointTopology.CellPair
universe u v

/-- A characteristic map for attaching a single disk. The sum with the
inclusion of A gives the quotient topology, and the interior maps bijectively
onto the complement of A. Boundary identifications are unrestricted. -/
def comparisonType : Prop :=
  ∀ (K : Type u) [Field K] (n : ℕ) (Y : Pair.{v})
    [T2Space Y.space] (_ : IsCompact Y.subspace)
    (f : referenceDiskPair n ⟶ Y),
    Set.BijOn f.map (referenceDiskPair n).subspaceᶜ Y.subspaceᶜ →
    ∀ j : ℕ, IsIso ((relativeHomologyFunctor K K (j : ℤ)).map f)

end JointTopology.CellPair
