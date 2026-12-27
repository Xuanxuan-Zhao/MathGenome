import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsUbp
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C07UniformBoundedness

open ExpandedFA.P1 Set TopologicalSpace
open scoped Topology

namespace JointAnalysis.AN07.C05_02

theorem nonmeagreOrbits : C05_02Spec.NonmeagreOrbits :=
  topological_banach_steinhaus

theorem baireOrbits : C05_02Spec.BaireOrbits := by
  intro 𝕜 E F ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A h
  apply (nonmeagreOrbits 𝕜 E F ι A _).2
  rw [show {x : E | Bounded (range fun i => A i x)} = univ from eq_univ_of_forall h]
  exact not_isMeagre_of_isOpen isOpen_univ ⟨0, mem_univ _⟩

theorem fSpaceOrbits : C05_02Spec.FSpaceOrbits := by
  intro 𝕜 E F ι _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE
  let := C05_01.fSpaceBaire 𝕜 E hE
  exact baireOrbits 𝕜 E F ι

theorem boundedImages : C05_02Spec.BoundedImages := by
  intro 𝕜 E F ι _ _ _ _ _ _ _ _ _ _ _ A h B hB
  exact bounded_iUnion_image_of_equicontinuousAtZero
    (fun i => (A i).restrictScalars ℝ) h hB

theorem normSupremum : C05_02Spec.NormSupremum := by
  intro 𝕜 E F ι _ _ _ _ _ _ A h
  exact (C07UniformBoundedness.operator_norm_supremum_finite_iff 𝕜 E F ι A).2
    (C07UniformBoundedness.uniform_boundedness 𝕜 E F ι A h)

theorem normSupremumOfNonmeagre : C05_02Spec.NormSupremumOfNonmeagre := by
  intro 𝕜 E F ι _ _ _ _ _ _ _ _ A h
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hall := (nonmeagreOrbits 𝕜 E F ι A h).1
  apply normSupremum 𝕜 E F ι A
  intro x
  obtain ⟨s, hs, hscale⟩ := hall x (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
  refine ⟨s, fun i => ?_⟩
  obtain ⟨y, hy, heq⟩ := hscale s le_rfl (mem_range_self i)
  have hy' : ‖y‖ < 1 := by simpa using hy
  change s • y = A i x at heq
  rw [← heq, ← IsScalarTower.algebraMap_smul 𝕜 s y, norm_smul,
    RCLike.norm_ofReal, abs_of_pos hs]
  exact mul_le_of_le_one_right hs.le hy'.le

end JointAnalysis.AN07.C05_02
