import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GGridVolume
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolytopeHull

open Filter MeasureTheory
open scoped Topology Pointwise

namespace A056.Geometry
open GLattice

private theorem standardCovolume (d : ℕ) :
    ZLattice.covolume (lattice (LinearEquiv.refl ℝ (E d))) volume = 1 := by
  let B := LinearEquiv.refl ℝ (E d)
  have h := (covolume_eq_zlattice B).symm.trans (covolume_eq_det B)
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (ZLattice.covolume_pos _ _).le,
    ENNReal.toReal_ofReal (abs_nonneg _)] at ht
  simpa [B] using ht

private theorem dilateCard {d : ℕ} (Q L : Set (E d)) {a : ℝ} (ha : a ≠ 0) :
    Nat.card (Q ∩ a⁻¹ • L : Set (E d)) = Nat.card (a • Q ∩ L : Set (E d)) := by
  refine Nat.card_congr ((LinearEquiv.smulOfNeZero ℝ (E d) a ha).toEquiv.subtypeEquiv ?_)
  intro x
  change x ∈ Q ∩ a⁻¹ • L ↔ a • x ∈ a • Q ∩ L
  rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_inv_smul_set_iff₀ ha,
    Set.mem_smul_set_iff_inv_smul_mem₀ ha, inv_smul_smul₀ ha]

theorem gridVolume {d : ℕ} {Q : Set (E d)} (hn : Q.Nonempty) (hp : IsPolytope Q)
    (hf : affineSpan ℝ Q = ⊤) :
    Tendsto (fun k : ℕ => (Nat.card (((k : ℝ) • Q) ∩ integerGrid : Set (E d)) : ℝ) / (k : ℝ) ^ d)
      atTop (𝓝 (volume.real Q)) ∧ 0 < volume.real Q := by
  obtain ⟨S, hs, _, he⟩ := nonempty_isPolytope_iff.mp ⟨hn, hp⟩
  have hc : IsCompact Q := he.symm ▸ hs.isCompact_convexHull ℝ
  have hv : Convex ℝ Q := he.symm ▸ convex_convexHull ℝ S
  constructor
  · have ht := ZLattice.covolume.tendsto_card_div_pow' (lattice (LinearEquiv.refl ℝ (E d)))
      hc.isBounded hc.measurableSet (volume_frontier_eq_zero Q hc hv)
    rw [standardCovolume, div_one] at ht
    have hd : Module.finrank ℝ (E d) = d := by simp [E]
    rw [hd] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hg : (lattice (LinearEquiv.refl ℝ (E d)) : Set (E d)) = integerGrid := by
      rw [lattice_eq_image]
      exact Set.image_id _
    rw [hg, dilateCard Q integerGrid (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)]
  · have hi := (interior_nonempty_iff_affineSpan_top Q hc hv).mpr hf
    exact ENNReal.toReal_pos ((volume_pos_iff_interior_nonempty Q hc hv).mpr hi).ne'
      hc.measure_lt_top.ne

end A056.Geometry
