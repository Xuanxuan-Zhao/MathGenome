import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactApprox
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactTotalBound
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CompactUniformBounds
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GHMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.CompactCriterion

open GromovHausdorff Set

namespace Geo05

/-- Uniform diameter and net bounds characterize subsequential compactness in the
whole-space approximation sense. -/
theorem compactCriterion : Specs.Geo05.compactCriterion := by
  intro J X _ _ _
  constructor
  · exact compactUniformBounds X
  · rintro ⟨hDiam, hNet⟩ s
    let : CompleteSpace GHSpace := ghClass_complete
    have hCompact : IsCompact (closure (range fun j => toGHSpace (X j))) :=
      isCompact_iff_totallyBounded_isComplete.2
        ⟨(totallyBounded_range_toGHSpace X hDiam hNet).closure, isClosed_closure.isComplete⟩
    obtain ⟨p, _, φ, hφ, hConv⟩ :=
      hCompact.tendsto_subseq (x := fun n => toGHSpace (X (s n)))
        (fun n => subset_closure (mem_range_self (s n)))
    refine ⟨φ, hφ, p.Rep, inferInstance, inferInstance, inferInstance, ?_⟩
    apply (compactApproxConverges_iff_gh (fun n => X (s (φ n))) p.Rep).2
    unfold CompactGHConverges Specs.Geo05.CompactGHConverges ghDist
    simpa only [ghClass_representative, Function.comp_apply] using
      tendsto_iff_dist_tendsto_zero.mp hConv

end Geo05
