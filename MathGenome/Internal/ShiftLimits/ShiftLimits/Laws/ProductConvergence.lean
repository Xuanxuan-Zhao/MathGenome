import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ProductConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits

theorem probabilityMeasure_ext_finiteMarginals : ProductConvergenceSpec.extStatement := by
  intro ι E _ μ ν h
  let P (H : Finset ι) := ((ν.map H.restrict : ProbabilityMeasure (∀ i : H, E i)) :
    Measure (∀ i : H, E i))
  have hμ : IsProjectiveLimit (μ : Measure (∀ i, E i)) P :=
    fun H => congrArg ProbabilityMeasure.toMeasure (h H)
  have hν : IsProjectiveLimit (ν : Measure (∀ i, E i)) P := fun _ => rfl
  exact Subtype.ext (hμ.unique hν)

theorem isTightMeasureSet_pi_of_coordinates : ProductConvergenceSpec.tightStatement := by
  intro ι _ E _ _ _ _ S hS
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  -- The complement of the compact product is the union of the coordinate escapes.
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have hcomp i := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hS i))
    (δ i) (hδ i)
  choose K hK hbound using hcomp
  refine ⟨Set.pi univ K, isCompact_univ_pi hK, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hcompl : (Set.pi univ K)ᶜ = ⋃ i, (fun x : ∀ i, E i => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp [Set.mem_pi]
  have hcoord i :
      (μ : Measure (∀ i, E i)) ((fun x => x i) ⁻¹' (K i)ᶜ) ≤ δ i := by
    rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
    exact hbound i _ ⟨μ, hμ, rfl⟩
  rw [hcompl]
  exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hcoord)).trans hsum.le

private theorem tight_insert_range_of_tendsto {E : Type*}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ insert μ (range μs)} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure h.isCompact_insert_range.closure

theorem weakConverges_pi_iff_finiteMarginals : ProductConvergenceSpec.tendstoStatement := by
  intro ι _ E _ _ _ _ μs μ
  constructor
  · intro h H
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ h
      (Finset.continuous_restrict H)
  · intro h
    -- Include the proposed limit when obtaining uniform tightness.
    let S := insert μ (range μs)
    have htight : IsTightMeasureSet
        {((ν : ProbabilityMeasure (∀ i, E i)) : Measure (∀ i, E i)) | ν ∈ S} := by
      apply isTightMeasureSet_pi_of_coordinates S
      intro i
      let H : Finset ι := {i}
      let j : H := ⟨i, Finset.mem_singleton_self i⟩
      have hcoord : Tendsto (fun n => (μs n).map (fun x => x i)) atTop
          (𝓝 (μ.map (fun x => x i))) := by
        have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
          (fun n => (μs n).map H.restrict) (μ.map H.restrict) (h H) (continuous_apply j)
        have hcomp (ν : ProbabilityMeasure (∀ i, E i)) :
            (ν.map H.restrict).map (fun x => x j) = ν.map (fun x => x i) := by
          apply Subtype.ext
          exact Measure.map_map (measurable_pi_apply j) (Finset.measurable_restrict H)
        simpa only [hcomp] using hmap
      have ht := tight_insert_range_of_tendsto hcoord
      refine ht.subset ?_
      rintro _ ⟨ν, hν, rfl⟩
      refine ⟨ν.map (fun x => x i), ?_, rfl⟩
      rcases mem_insert_iff.mp hν with rfl | ⟨n, rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self n)
    -- Prokhorov gives a compact closure. Continuity of the finite projections
    -- identifies each cluster point there by its finite marginals.
    have hc := isCompact_closure_of_isTightMeasureSet htight
    apply hc.tendsto_nhds_of_unique_mapClusterPt
    · exact Eventually.of_forall fun n => subset_closure (mem_insert_of_mem _ (mem_range_self n))
    · intro ν _ hν
      apply probabilityMeasure_ext_finiteMarginals
      intro H
      have hmap := ProbabilityMeasure.continuous_map (Finset.continuous_restrict (A := E) H)
      have hcluster := hν.continuousAt_comp hmap.continuousAt
      exact eq_of_nhds_neBot (hcluster.clusterPt.mono (h H))

theorem weakConverges_iff_finiteMarginals : ProductConvergenceSpec.processTendstoStatement := by
  intro E _ _ _ _ μs μ
  exact weakConverges_pi_iff_finiteMarginals (E := fun _ : ℤ => E) μs μ

theorem eq_iid_iff_finiteMarginals : ProductConvergenceSpec.iidStatement := by
  intro E _ μ ν
  have hiid (H : Finset ℤ) :
      (finiteMarginal H (iid ν) : Measure (H → E)) = Measure.pi (fun _ : H => (ν : Measure E)) :=
    Measure.infinitePi_map_restrict (fun _ : ℤ => (ν : Measure E))
  refine ⟨fun h H => h.symm ▸ hiid H, fun h => ?_⟩
  apply probabilityMeasure_ext_finiteMarginals (E := fun _ : ℤ => E)
  intro H
  exact Subtype.ext ((h H).trans (hiid H).symm)

end ShiftLimits
