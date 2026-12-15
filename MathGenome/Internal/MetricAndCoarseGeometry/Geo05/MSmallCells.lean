import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MSmallCells
import Mathlib.Order.Disjointed

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace Geo05

private theorem null_frontier_sdiff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {s t : Set X} (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s \ t)) = 0 := by
  rw [sdiff_eq]
  apply measure_mono_null (frontier_inter_subset s tᶜ)
  rw [measure_union_null_iff]
  exact ⟨measure_mono_null inter_subset_left hs,
    measure_mono_null inter_subset_right (by rwa [frontier_compl])⟩

theorem exists_small_cells : Specs.SmallCellsSpec := by
  intro X _ _ _ _ μ ε hε
  classical
  have goodRadius (x : X) :
      ∃ r ∈ Ioo 0 (ε / 2), (μ : Measure X) (frontier (ball x r)) = 0 := by
    simpa only [thickening_singleton] using
      exists_null_frontier_thickening (μ : Measure X) ({x} : Set X) (half_pos hε)
  choose r hr hnull using goodRadius
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let e := Fintype.equivFin ↥t
  let x := fun i => (e.symm i).val
  let B := fun i => ball (x i) (r (x i))
  have hcover : (⋃ i, B i) = univ := by
    apply Subset.antisymm (subset_univ _)
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion.mpr ⟨e ⟨z, hz⟩, by simpa [B, x] using hyz⟩
  let C := disjointed B
  have hCcover : (⋃ i, C i) = univ := by
    change (⨆ i, disjointed B i) = univ
    rw [iSup_disjointed]
    exact hcover
  have hCmeas i : MeasurableSet (C i) := by
    change MeasurableSet (disjointed B i)
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact isOpen_ball.measurableSet.diff
      (MeasurableSet.biUnion (Finset.Iio i).countable_toSet
        (fun _ _ => isOpen_ball.measurableSet))
  have hCnull i : (μ : Measure X) (frontier (C i)) = 0 := by
    change (μ : Measure X) (frontier (disjointed B i)) = 0
    rw [disjointed_apply, Finset.sup_eq_iSup]
    apply null_frontier_sdiff _ (hnull (x i))
    apply measure_mono_null ((Finset.Iio i).frontier_biUnion_subset B)
    exact (measure_biUnion_null_iff (Finset.Iio i).countable_toSet).mpr
      (fun j _ => hnull (x j))
  have hCdiam i : diam (C i) ≤ ε := calc
    diam (C i) ≤ diam (B i) := diam_mono (disjointed_le B i) isBounded_ball
    _ ≤ 2 * r (x i) := diam_ball (hr (x i)).1.le
    _ ≤ ε := by linarith [(hr (x i)).2]
  let f := Fintype.equivFin {i // (C i).Nonempty}
  refine ⟨_, fun i => C (f.symm i).val, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_disjointed B
      (fun h => hij (f.symm.injective (Subtype.ext h)))
  · apply Subset.antisymm (subset_univ _)
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCcover.symm ▸ hy)
    exact mem_iUnion.mpr ⟨f ⟨i, ⟨y, hi⟩⟩, by simpa using hi⟩
  · intro i
    exact ⟨(f.symm i).property, hCmeas _, hCdiam _, hCnull _⟩

theorem tendsto_small_cell_mass : Specs.SmallCellMassesSpec := by
  intro X _ _ _ _ μs μ h A hA
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) A)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA)

end Geo05
