import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_10

namespace PC2D1.TOP01.G1_10
universe u v

theorem metricPartition {X : Type u} {ι : Type v} [MetricSpace X]
    (U : ι → Set X) (hU : Covers.OpenCover U) :
    ∃ φ : PartitionOfUnity ι X Set.univ,
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (LocallyFinite fun i => closure {x | φ i x ≠ 0}) ∧
      (∀ i, closure {x | φ i x ≠ 0} ⊆ U i) ∧
      ∀ x, ∑ i ∈ φ.finsupport x, φ i x = 1 := by
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU.2
    (fun x _ => Set.mem_iUnion.mpr (hU.1 x))
  exact ⟨φ, fun i x => ⟨φ.nonneg i x, φ.le_one i x⟩, φ.locallyFinite_tsupport,
    hφ, fun x => φ.sum_finsupport (Set.mem_univ x)⟩

end PC2D1.TOP01.G1_10
