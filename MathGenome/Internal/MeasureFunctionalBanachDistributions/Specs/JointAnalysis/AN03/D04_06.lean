import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_05

open scoped ENNReal

namespace Specs.JointAnalysis.AN03.D04_06

universe u

def choquet : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (c : Set X → ℝ≥0∞),
    IsCapacity c → ∀ A : Set X, D04_01.analyticSetValue A → IsCapacitable c A

def choquetCompact : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] (c : Set X → ℝ≥0∞),
    c ∅ = 0 → Monotone c → ContinuousFromBelow c →
    (∀ K : ℕ → Set X, Antitone K → (∀ n, IsCompact (K n)) →
      c (⋂ n, K n) = ⨅ n, c (K n)) →
    ∀ A : Set X, D04_01.analyticSetValue A → IsCapacitable c A

end Specs.JointAnalysis.AN03.D04_06
