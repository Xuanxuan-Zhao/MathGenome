import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCoverGrid

open CategoryTheory ComplexShape
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.SmallChainHomology (OpenCover)
open JointTopology.LocalSystems (System)
open JointTopology.BCoverGrid

namespace JointTopology.BGridRows
universe u v w z

def exactRowsType : Prop :=
  ∀ {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]
    (L : System.{u,v} R P.space) (U : OpenCover P.space ι),
    Geo0702.TotalComparison.Spec.ExactAugmentedRows (K := grid L U)
      (smallComplex L U) (augment L U)

def augmentationType : Prop :=
  ∀ {R : Type u} [CommRing R] {P : Pair.{w}} {ι : Type z} [LinearOrder ι]
    (L : System.{u,v} R P.space) (U : OpenCover P.space ι),
    (∀ q, (smallToTotal L U).f q =
      augment L U q ≫ (grid L U).ιTotal (up ℕ) 0 q q (Nat.zero_add q)) ∧
    QuasiIso (smallToTotal L U)

end JointTopology.BGridRows
