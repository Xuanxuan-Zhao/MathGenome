import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Flow
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.EscapeCompleteness

namespace JointTopology.Flow
open SmoothManifolds FlowContracts
universe u

theorem curves : curvesType.{u} :=
  ⟨IntegralCurves.maximal_exists, IntegralCurves.overlap_unique, IntegralCurves.maximal_unique⟩

theorem flow : flowType.{u} :=
  ⟨MaximalFlow.maximal_family_exists, MaximalFlow.domain_open_smooth,
    MaximalFlow.lifespan_flow_law, MaximalFlow.time_diffeomorph⟩

theorem escape : escapeType.{u} :=
  ⟨EscapeCompleteness.escape_left, EscapeCompleteness.escape_right,
    EscapeCompleteness.compact_support_complete⟩

theorem continuation : continuationType.{u} := by
  intro n M _ S B X F hF K hK
  exact ⟨EscapeCompleteness.uniform_lifespan_extension X F hF K hK,
    fun p => EscapeCompleteness.family_complete_of_compact_range X F hF p K hK⟩

theorem stationary : stationaryType.{u} := by
  intro n M _ S B X p hp I γ hγ
  obtain ⟨hI, heq⟩ := IntegralCurves.maximal_unique S B X p I
    D13Unified.OpenTimeInterval.whole γ (fun _ => p) hγ
    (IntegralCurves.equilibrium_maximal X p hp)
  have hall : I.carrier = Set.univ := hI
  exact ⟨hall, fun t => heq (show t ∈ I.carrier by rw [hall]; exact Set.mem_univ t)⟩

end JointTopology.Flow
