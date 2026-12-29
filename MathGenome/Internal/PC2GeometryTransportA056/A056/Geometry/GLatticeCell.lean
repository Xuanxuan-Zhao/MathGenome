import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeCell
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeData

open MeasureTheory
open scoped ENNReal
namespace A056.GLattice

variable {n : ℕ} (B : E n ≃ₗ[ℝ] E n)

instance lattice_discrete : DiscreteTopology (lattice B) := by
  unfold lattice
  infer_instance

instance lattice_isZLattice [DiscreteTopology (lattice B)] : IsZLattice ℝ (lattice B) :=
  ⟨ZSpan.span_top (columns B)⟩

instance lattice_countable : Countable (lattice B) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

theorem lattice_finite_inter {s : Set (E n)} (hs : Bornology.IsBounded s) :
    (s ∩ (lattice B : Set (E n))).Finite :=
  ZSpan.setFinite_inter (columns B) hs

theorem cell_eq_fundamentalDomain : cell B = ZSpan.fundamentalDomain (columns B) := by
  rw [cell, columns, ← ZSpan.map_fundamentalDomain]
  congr 1

theorem cell_partition (x : E n) : ∃! v : lattice B, x - (v : E n) ∈ cell B := by
  rw [cell_eq_fundamentalDomain]
  have h (v : lattice B) : x - (v : E n) ∈ ZSpan.fundamentalDomain (columns B) ↔
      v = ZSpan.floor (columns B) x := by
    rw [sub_eq_add_neg, add_comm]
    exact (ZSpan.vadd_mem_fundamentalDomain (columns B) (-v) x).trans neg_inj
  exact ⟨_, (h _).mpr rfl, fun v hv => (h v).mp hv⟩

theorem cell_measurable : MeasurableSet (cell B) := by
  rw [cell_eq_fundamentalDomain]
  exact ZSpan.fundamentalDomain_measurableSet _

theorem cell_isAddFundamentalDomain :
    IsAddFundamentalDomain (lattice B).toAddSubgroup (cell B) (euclideanVolume n) := by
  rw [cell_eq_fundamentalDomain]
  exact ZSpan.isAddFundamentalDomain' (columns B) _

private theorem cube_volume (n : ℕ) :
    euclideanVolume n {x : E n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} = 1 := by
  let D := Set.pi Set.univ fun _ : Fin n => Set.Ico (0 : ℝ) 1
  have hD : MeasurableSet D := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
  have he : {x : E n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} = WithLp.ofLp ⁻¹' D := by
    ext x
    simp [D, Set.mem_pi]
  have hp := PiLp.volume_preserving_ofLp (Fin n)
  rw [he, euclideanVolume, ← Measure.map_apply hp.measurable hD, hp.map_eq]
  unfold D
  rw [volume_pi, Measure.pi_pi]
  simp

theorem covolume_eq_det : covolume B = ENNReal.ofReal |B.toLinearMap.det| := by
  change euclideanVolume n (B.toLinearMap '' {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}) = _
  rw [Measure.addHaar_image_linearMap, cube_volume, mul_one]

theorem translate_cell_volume (v : E n) :
    euclideanVolume n ((v + ·) '' cell B) = covolume B := by
  rw [← measure_preimage_add (euclideanVolume n) v,
    Set.preimage_image_eq _ (add_right_injective v)]
  rfl

theorem covolume_eq_zlattice :
    covolume B = ENNReal.ofReal (ZLattice.covolume (lattice B) (euclideanVolume n)) := by
  have h : IsAddFundamentalDomain (lattice B) (cell B) (euclideanVolume n) :=
    cell_isAddFundamentalDomain B
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ h, measureReal_def]
  change covolume B = ENNReal.ofReal (covolume B).toReal
  rw [ENNReal.ofReal_toReal (by rw [covolume_eq_det]; exact ENNReal.ofReal_ne_top)]

theorem covolume_congr (C : E n ≃ₗ[ℝ] E n) (h : lattice B = lattice C) :
    covolume B = covolume C := by
  rw [covolume_eq_zlattice, covolume_eq_zlattice C, h]

end A056.GLattice
