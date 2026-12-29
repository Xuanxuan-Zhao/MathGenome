import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056
namespace RectifiableData

abbrev CountablyRectifiable {n : ℕ} (m : ℕ) (S : Set (E n)) :=
  A056.CountablyRectifiable m S
abbrev PurelyUnrectifiable {n : ℕ} (m : ℕ) (S : Set (E n)) :=
  A056.PurelyUnrectifiable m S
abbrev HasApproxTangent {n m : ℕ} (S : Set (E n)) (x : E n) (P : G n m) :=
  A056.HasApproxTangent S x P
abbrev HasChartTangents {n m : ℕ} (S : Set (E n)) (T : E n → G n m) :=
  A056.HasChartTangents S T
abbrev zeroPlane := A056.HasApproxTangent.zeroPlane

end RectifiableData

theorem hasApproxTangent_isolated {n : ℕ} {S : Set (E n)} {x : E n} {δ : ℝ}
    (hδ : 0 < δ) (h : S ∩ Metric.ball x δ = {x}) :
    HasApproxTangent S x (HasApproxTangent.zeroPlane n) := by
  have hx : x ∈ S := (show x ∈ S ∩ Metric.ball x δ by rw [h]; exact rfl).1
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), S ∩ Metric.ball x r = {x} := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with r hr hrδ
    exact Set.Subset.antisymm
      ((Set.inter_subset_inter_right S (Metric.ball_subset_ball (le_of_lt hrδ))).trans h.le)
      (Set.singleton_subset_iff.mpr ⟨hx, Metric.mem_ball_self hr⟩)
  constructor
  · have hw : ω 0 = 1 := by
      rw [ω, euclideanVolume, volume_euclideanSpace_eq_dirac (Fin 0),
        Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos)]
    have hd : Tendsto (setDensityRatio 0 S x) (𝓝[>] 0) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hs] with r hr
      simp [setDensityRatio, hr, H, c, hw,
        Measure.hausdorffMeasure_zero_singleton]
    rw [setUpperDensity, hd.limsup_eq]
    exact zero_lt_one
  · intro a _
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with r hr
    rw [hr, Set.sdiff_eq_empty.mpr Set.subset_union_right, measure_empty, mul_zero]

end A056
