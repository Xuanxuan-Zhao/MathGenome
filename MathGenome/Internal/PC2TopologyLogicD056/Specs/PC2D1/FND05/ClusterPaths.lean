import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Pruning

namespace PC2D1.FND05.ClusterPaths
open Weihrauch MetricNames CompactExamples BinaryTrees SequenceTrees Pruning
open FND04.PairData Filter
noncomputable section
attribute [local instance] PiNat.metricSpace

def sequenceName {X : Type} [MetricSpace X] (a : ℕ → X) (p : Name) (x : ℕ → X) : Prop :=
  ∀ i, Valid a (fun n => p (pairT i n)) (x i)

def clusterChoice {X : Type} [MetricSpace X] (a : ℕ → X) : Problem :=
  represented (sequenceName a) (Valid a) (fun _ => True)
    (fun x y => MapClusterPt y atTop x)

def limitName (p : Name) (T : BitTree) : Prop :=
  (∀ i, p i ≤ 1) ∧ ∀ i, ∀ᶠ s in atTop, p (pairT s i) = treeName T i

def jumpedPath : Problem :=
  represented limitName (Valid point) IsInfinite IsPath

def equivalenceSpec : Prop := Equivalent (clusterChoice point) jumpedPath
end
end PC2D1.FND05.ClusterPaths
