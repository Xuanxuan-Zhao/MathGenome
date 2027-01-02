import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddIndependence

namespace IndexGeometry.TOP05.OddCyclicDetectorSpec
open JointGeometry.Spectra.Specs UniversalHomologySpec OddPowerSpec SmashSpec

def detector : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
  ∀ B : Beta.{0} p, IsBeta B →
  ∃ (L : BasedSpace.{0}) (x : Coh p (pt L) 1), x ≠ 0 ∧
    ∀ c : Cups p (pt L), IsCup c → ∀ k : ℕ, iterateCup c (B (pt L) 1 x) k ≠ 0

end IndexGeometry.TOP05.OddCyclicDetectorSpec
