import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a

namespace PC2D1.FND06.ClosedIntersections.Expected
open TopologicalSpace
universe u v

def closed_intersection : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [SigmaCompactSpace X]
    (ι : Type v) [Countable ι] [Nonempty ι],
    Measurable (fun F : ι → Closeds X => iInf F)

/-- Compacta carry the trace of the Effros structure, including the empty compactum. -/
def compact_intersection : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (ι : Type v) [Countable ι] [Nonempty ι],
    let K := {F : Closeds X // IsCompact (F : Set X)}
    Measurable (fun F : ι → K =>
      (⟨⨅ i, (F i).val, by
        obtain ⟨j⟩ := ‹Nonempty ι›
        exact (F j).property.of_isClosed_subset (Closeds.isClosed _)
          (iInf_le (fun i => (F i).val) j)⟩ : K))

end PC2D1.FND06.ClosedIntersections.Expected
