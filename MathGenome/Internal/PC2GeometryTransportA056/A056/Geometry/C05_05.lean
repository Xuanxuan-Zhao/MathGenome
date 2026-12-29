import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCellRadii
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes

open MeasureTheory Metric
open scoped ENNReal Pointwise
namespace A056.Geometry.C05_05
open GLattice

theorem geometry : C05_05Spec.geometry :=
  ⟨@GCellTiling.shape, @GCellTiling.tiling, @GCellTiling.volume_eq,
    @GCellRadii.packing_iff, @GCellRadii.covering_iff, @GCellRadii.radius_eq,
    @GCellRadii.bounds⟩

variable {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (r : ℝ)

theorem integral_multiplicity :
    (∫⁻ x in cell B, ballMultiplicity (lattice B) r x ∂euclideanVolume n) =
    ∑' v : lattice B, euclideanVolume n (closedBall v.val r ∩ cell B) := by
  unfold ballMultiplicity
  rw [lintegral_tsum (f := fun v : lattice B => (closedBall v.val r).indicator (fun _ => (1 : ℝ≥0∞)))
    (fun _ => (measurable_const.indicator measurableSet_closedBall).aemeasurable)]
  refine tsum_congr fun v => ?_
  rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one,
    Measure.restrict_apply measurableSet_closedBall]

theorem mean [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ) (hr : 0 ≤ r) :
    spatialMean B r = ω n * ENNReal.ofReal r ^ n / covolume B := by
  let _ : Countable (lattice B).toAddSubgroup := lattice_countable B
  have h := lebesgueVolume_closedBall (0 : E n) hr
  rw [lebesgueVolume_apply, (cell_isAddFundamentalDomain B).measure_eq_tsum] at h
  rw [spatialMean, integral_multiplicity, ← h]
  congr 1
  refine tsum_congr fun v => ?_
  have e : (v : (lattice B).toAddSubgroup) +ᵥ closedBall (0 : E n) r =
      closedBall v.val r := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change -v.val + x ∈ closedBall (0 : E n) r ↔ _
    rw [mem_closedBall, dist_zero_right, add_comm, ← sub_eq_add_neg, mem_closedBall, dist_eq_norm]
  rw [e]

theorem packing [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ) (_hr : 0 ≤ r) (hp : ballPacking (lattice B) r) :
    let U := ⋃ v : lattice B, closedBall v.val r
    (ballMultiplicity (lattice B) r =ᵐ[euclideanVolume n] U.indicator (fun _ => 1)) ∧
    spatialMean B r = euclideanVolume n (U ∩ cell B) / covolume B := by
  intro U
  have ha : ∀ᵐ x ∂euclideanVolume n, ∀ v : lattice B, x ∉ sphere v.val r := by
    apply ae_all_iff.mpr
    intro v
    exact ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using Measure.addHaar_sphere (euclideanVolume n) v.val r)
  have he : ballMultiplicity (lattice B) r =ᵐ[euclideanVolume n] U.indicator (fun _ => 1) := by
    filter_upwards [ha] with x hx
    have hi (v : lattice B) (hv : x ∈ closedBall v.val r) : x ∈ interior (closedBall v.val r) :=
      ball_subset_interior_closedBall (mem_ball.mpr ((mem_closedBall.mp hv).lt_of_ne (hx v)))
    unfold ballMultiplicity
    by_cases hu : x ∈ U
    · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hu
      rw [Set.indicator_of_mem hu, tsum_eq_single v, Set.indicator_of_mem hv]
      intro w hw
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp (hp hw) (hi w h) (hi v hv)) _
    · rw [Set.indicator_of_notMem hu]
      trans ∑' _ : lattice B, (0 : ℝ≥0∞)
      · exact tsum_congr fun v => Set.indicator_of_notMem (fun h => hu (Set.mem_iUnion.mpr ⟨v,h⟩)) _
      · exact tsum_zero
  have hm : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  refine ⟨he, ?_⟩
  rw [spatialMean, lintegral_congr_ae (ae_restrict_of_ae he), lintegral_indicator hm,
    setLIntegral_one, Measure.restrict_apply hm]

theorem covering [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ) (_hr : 0 ≤ r) (hc : ballCovering (lattice B) r) :
    (∀ x, 1 ≤ ballMultiplicity (lattice B) r x) ∧
    (∑' v : lattice B, euclideanVolume n (closedBall v.val r ∩ cell B)) / covolume B =
      spatialMean B r := by
  constructor
  · intro x
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hc x)
    unfold ballMultiplicity
    refine le_trans ?_ (ENNReal.le_tsum v)
    rw [Set.indicator_of_mem hv]
  · rw [spatialMean, integral_multiplicity]

end A056.Geometry.C05_05
