import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Separation.Hausdorff

namespace Geo05.Specs

universe u v

/-- The quotient of a compact metrizable space by a closed equivalence relation
is compact, Hausdorff, and metrizable. The relation is given by the fibers of
the quotient map. -/
def closedQuotientType : Prop :=
  ∀ {P : Type u} {Q : Type v} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [TopologicalSpace.MetrizableSpace P] (π : P → Q),
    Topology.IsQuotientMap π →
    IsClosed {p : P × P | π p.1 = π p.2} →
    CompactSpace Q ∧ T2Space Q ∧ TopologicalSpace.MetrizableSpace Q

end Geo05.Specs
