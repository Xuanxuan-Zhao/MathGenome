import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.AsdimEmbedding
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseInverse

namespace Geo05

universe u v

/-- Coarse equivalences preserve asymptotic dimension, including infinite dimension. -/
theorem asdim_eq_of_coarseEquivalence {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y] {f : X → Y}
    (hf : IsCoarseEquivalence f) : asdim X = asdim Y := by
  obtain ⟨g, hg, _⟩ := (coarseEquivalence_iff_exists_coarseInverse hf.1).mp hf
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  change (asdim X ≤ (n : ℕ∞)) ↔ asdim Y ≤ (n : ℕ∞)
  rw [asdim_le_iff, asdim_le_iff]
  exact ⟨asdimLE_of_coarseEmbedding hg, asdimLE_of_coarseEmbedding hf.1⟩

end Geo05
