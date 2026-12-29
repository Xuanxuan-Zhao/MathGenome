import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open MeasureTheory
namespace A056

-- Expose the shared objects for definition checking in the implementation.
-- These abbreviations reuse the canonical declarations used by downstream Specs.
namespace EuclideanData

noncomputable section
abbrev E := A056.E
abbrev EProd := A056.EProd
abbrev euclideanVolume := A056.euclideanVolume
abbrev lebesgueVolume := A056.lebesgueVolume
abbrev ω := A056.ω
abbrev planeVolume {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) := A056.planeVolume f
end

end EuclideanData

theorem euclideanVolume_zero : euclideanVolume 0 = Measure.dirac 0 :=
  volume_euclideanSpace_eq_dirac (Fin 0)

@[simp] theorem ω_zero : ω 0 = 1 := by
  rw [ω, euclideanVolume_zero, Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos)]

@[simp] theorem lebesgueVolume_apply {d : ℕ} (s : Set (E d)) :
    lebesgueVolume d s = euclideanVolume d s :=
  Measure.completion_apply _ s

/-- Closed embedding gives the formula even for nonmeasurable sets. -/
theorem planeVolume_apply {d n : ℕ} (f : E d →ᵃⁱ[ℝ] E n) (s : Set (E n)) :
    planeVolume f s = euclideanVolume d (f ⁻¹' s) :=
  f.isometry.isClosedEmbedding.measurableEmbedding.map_apply _ s

end A056

