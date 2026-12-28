import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.ParametricTransversality

namespace JointTopology.Contracts
open SmoothManifolds ModelData ParametricTransversalityData DoubleData BundleDefs
universe u

/-- Lemma 5.6. ULift puts the standard Euclidean target in the universe
of the source for the pullback and quotient bundle constructions. -/
def nowhereZeroNormalType : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
    [ConnectedSpace M] (S : Manifold m a M), IsClosedManifold S →
    ∃ T : Manifold (m+m) .euclidean (ULift.{u} (Euclidean (m+m))),
      liftedEuclideanChart (m+m) ∈ T.smoothStructure.val ∧
      ∃ f : M → ULift.{u} (Euclidean (m+m)), IsSmoothImmersion S T f ∧ TripleFree f ∧
        (∀ x y, DoublePair f x y → TransverseDouble S T f x y) ∧
        ∃ (B : NormalBundle S T f) (p : NormalSection B), ∀ x, p.val x ≠ 0

end JointTopology.Contracts
