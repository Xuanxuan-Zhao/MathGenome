import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.IntervalClosedChoice

namespace PC2D1.FND05.ClusterInterval
open Weihrauch SequenceTrees MetricNames RationalCodes CompactExamples FND04.PairData Filter
noncomputable section
attribute [local instance] PiNat.metricSpace

def seqName {X : Type} [MetricSpace X] (a : ℕ → X) (p : Name) (s : ℕ → X) : Prop :=
  ∀ i, Valid a (fun n => p (pairT i n)) (s i)

def cluster {X : Type} [MetricSpace X] (a : ℕ → X) : Problem :=
  represented (seqName a) (Valid a) (fun _ => True) (fun s x => MapClusterPt x atTop s)

def existenceSpec : Prop :=
  (∀ s : ℕ → Cantor, ∃ x, MapClusterPt x atTop s) ∧
  (∀ s : ℕ → UnitSeg, ∃ x, MapClusterPt x atTop s)

def equivalenceSpec : Prop := Equivalent (cluster unitCenter) (cluster point)
end
end PC2D1.FND05.ClusterInterval
