import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.SphericalDerivative

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YeChenExp

abbrev planeArea := Specs.YeChenExp.Base.planeArea
abbrev Jac := Specs.YeChenExp.Base.Jac
abbrev T := Specs.YeChenExp.Base.T
abbrev disk := Specs.YeChenExp.Base.disk
abbrev unitDisk := Specs.YeChenExp.Base.unitDisk
abbrev UnivalentOn := Specs.YeChenExp.Base.UnivalentOn

abbrev Sphere := Specs.YeChenExp.Base.Sphere
abbrev finiteChart := Specs.YeChenExp.Base.finiteChart
abbrev infinityChart := Specs.YeChenExp.Base.infinityChart
abbrev chordal := Specs.YeChenExp.Base.chordal
abbrev sphericalLineElement := Specs.YeChenExp.Base.sphericalLineElement
abbrev sphericalAreaDensity := Specs.YeChenExp.Base.sphericalAreaDensity
abbrev sphericalArea := Specs.YeChenExp.Base.sphericalArea

/-- Install the chordal metric locally using the supplied equality of topologies. -/
theorem chordal_metric : Specs.YeChenExp.Base.chordal_metric_type :=
  D12Complex.Chordal.chordal_metric

theorem finite_line_element : Specs.YeChenExp.Base.finite_line_element_type := by
  intro z v
  obtain ⟨V, hV, hnorm⟩ := D12Complex.SphericalDerivative.stereographic_line_element z v
  refine ⟨V, hV, ?_⟩
  change ‖V‖ / 2 = ‖v‖ / (1 + ‖z‖ ^ 2)
  rw [hnorm]
  ring

theorem reciprocal_line_element : Specs.YeChenExp.Base.reciprocal_line_element_type := by
  intro z v
  obtain ⟨V, hV, hnorm⟩ := D12Complex.SphericalDerivative.reciprocal_line_element z v
  refine ⟨V, hV, ?_⟩
  change ‖V‖ / 2 = ‖v‖ / (1 + ‖z‖ ^ 2)
  rw [hnorm]
  ring

private theorem measurableEmbedding_sphereFinite : MeasurableEmbedding D12Complex.sphereFinite :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- The finite chart formula also holds for sets measurable in the completion. -/
theorem sphericalArea_finite : Specs.YeChenExp.Base.sphericalArea_finite_type := by
  intro s
  change Measure.map D12Complex.sphereFinite (planeArea.withDensity sphericalAreaDensity)
    (D12Complex.sphereFinite '' s) = _
  rw [measurableEmbedding_sphereFinite.map_apply,
    Set.preimage_image_eq _ measurableEmbedding_sphereFinite.injective]
  exact withDensity_apply' _ _

@[simp]
theorem sphericalArea_infty : Specs.YeChenExp.Base.sphericalArea_infty_type := by
  change Measure.map D12Complex.sphereFinite (planeArea.withDensity sphericalAreaDensity)
    {D12Complex.sphereInfty} = 0
  rw [measurableEmbedding_sphereFinite.map_apply]
  have h : D12Complex.sphereFinite ⁻¹' {D12Complex.sphereInfty} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun z hz => OnePoint.coe_ne_infty z hz
  rw [h, measure_empty]

end YeChenExp
