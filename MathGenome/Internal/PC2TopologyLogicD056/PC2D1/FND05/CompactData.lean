import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.CompactData

namespace PC2D1.FND05.CompactData.Impl
universe u

abbrev IsNet : {X : Type u} → [MetricSpace X] → (ℕ → X) → ℕ → List ℕ → Prop :=
  @CompactData.IsNet

abbrev HasNets : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop :=
  @CompactData.HasNets

abbrev ComputablyCompact : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop :=
  @CompactData.ComputablyCompact

abbrev BasicCover : {X : Type u} → [MetricSpace X] → (ℕ → X) → List ℕ → Prop :=
  @CompactData.BasicCover

abbrev EnumerableCovers : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop :=
  @CompactData.EnumerableCovers

abbrev CompactAndEnumerable : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop :=
  @CompactData.CompactAndEnumerable

abbrev SemidecidableCoverage : {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop :=
  @CompactData.SemidecidableCoverage

end PC2D1.FND05.CompactData.Impl
