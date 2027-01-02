import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_5

namespace PC2D1.TOP01

theorem realIntervalCompact (a b : ℝ) : IsCompact (Set.Icc a b) :=
  isCompact_Icc

theorem euclideanClosedBoundedCompact (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (hc : IsClosed s) (hb : Bornology.IsBounded s) : IsCompact s :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc, hb⟩

end PC2D1.TOP01
