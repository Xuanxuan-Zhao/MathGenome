import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NetCoverage
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactExamples
import Mathlib.Topology.Instances.Int

namespace PC2D1.FND05.D02_04
open MetricNames CompactData CompactExamples RationalCodes
attribute [local instance] PiNat.metricSpace
universe u

def effectiveCompactnessSpec : Prop := NetCoverage.equivalenceSpec.{u}

def examplesSpec : Prop :=
  intervalSpec ∧ CompactAndEnumerable unitCenter ∧ SemidecidableCoverage unitCenter ∧
  cantorSpec ∧ CompactAndEnumerable point ∧ SemidecidableCoverage point ∧ conversionSpec

def integersSpec : Prop :=
  (∀ m n : ℤ, dist m n = |(m : ℝ) - n|) ∧
  Function.Surjective integer ∧ Computable (fun i => zCode (integer i)) ∧
  Presentation integer ∧ CompleteSpace ℤ ∧
  (∀ l, ¬ BasicCover integer l) ∧
  (∃ f : ℕ → Option (List ℕ), Computable f ∧ (∀ t, f t = none) ∧
    ∀ l, BasicCover integer l ↔ ∃ t, f t = some l) ∧
  EnumerableCovers integer ∧ ¬ IsCompact (Set.univ : Set ℤ) ∧
  (∀ l, ¬ IsNet integer 0 l) ∧ ¬ HasNets integer

end PC2D1.FND05.D02_04
