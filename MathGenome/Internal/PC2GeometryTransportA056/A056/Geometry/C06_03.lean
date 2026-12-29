import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GCauchy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GProjectionValuation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C06_02

open MeasureTheory
namespace A056.Geometry.C06_03

theorem cauchy : C06_03Spec.cauchy := @cauchy_projection

private theorem unit_volume {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {k : ℕ} (hd : Module.finrank ℝ H = k) :
    volume.real (unitBody H : Set H) = (κ k).toReal := by
  simpa only [intrinsicVolume_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, ite_self, mixedVolume_diagonal hd] using
      (intrinsicVolume_coeff hd (Nat.zero_le k) (unitBody H)).symm

variable {n k : ℕ}

theorem projectedVolume_unit (W : G n k) :
    projectedVolume (unitBody (E n)) W = (κ k).toReal := by
  let U := planeSubspace W
  have h : U.orthogonalProjectionOnto '' (unitBody (E n) : Set (E n)) =
      (unitBody U : Set U) := by
    change U.orthogonalProjectionOnto '' Metric.closedBall 0 1 = Metric.closedBall 0 1
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (U.norm_orthogonalProjectionOnto_apply_le x).trans hx
    · intro hy
      exact ⟨y.val, hy, U.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  unfold projectedVolume
  rw [h]
  exact unit_volume W.property.2

theorem kubota : C06_03Spec.kubota := by
  intro n k hk V K hc hv
  obtain ⟨c, h⟩ := C06_02.homogeneous (meanProjectedVolume_valuation V) hk
    (fun L hl hl' t ht => meanProjectedVolume_smul V L hl hl' t ht.le)
  let B := unitBody (E n)
  have hb := h B B.isCompact B.convex
  have hm : meanProjectedVolume V B = (κ k).toReal := by
    simp [meanProjectedVolume, B, projectedVolume_unit]
  rw [hm, intrinsicVolumeSet_coe] at hb
  have hd : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hi : (κ (n-k)).toReal * intrinsicVolume k B =
      (n.choose k : ℝ) * (κ n).toReal := by
    simpa only [B, ite_self, mixedVolume_diagonal hd, unit_volume hd] using
      intrinsicVolume_coeff hd hk B
  have hp : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have he : c = (κ k).toReal * (κ (n-k)).toReal / ((n.choose k : ℝ) * (κ n).toReal) := by
    apply (eq_div_iff (mul_pos hp (kappaReal_pos n)).ne').mpr
    rw [← hi, hb]
    ring
  rw [h K hc hv, he]

end A056.Geometry.C06_03
